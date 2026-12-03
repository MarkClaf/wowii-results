import Wowii.Spec.C111

namespace Wowii.Proofs.C111.Component

open Wowii.Spec.C111
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev induced (G : SimpleGraph V) (S : Finset V) := G.induce (↑S : Set V)

noncomputable def componentCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (induced G S).ConnectedComponent

instance inducedFiniteComponents (G : SimpleGraph V) (S : Finset V) :
    Finite (induced G S).ConnectedComponent := by
  unfold SimpleGraph.ConnectedComponent
  infer_instance

omit [Fintype V] [DecidableEq V] in
theorem has_rep {T : SimpleGraph V} (C : T.ConnectedComponent) :
    ∃ w, T.connectedComponentMk w = C := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h w => exact ⟨w,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem walk_closed {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (Q : V → Prop) (hstep : ∀ ⦃x y⦄, G.Adj x y → Q x → Q y)
    (ha : Q a) : Q b := by
  induction p with
  | nil => exact ha
  | cons h q ih => exact ih (hstep h ha)

omit [DecidableEq V] in
theorem local_bound {G : SimpleGraph V} {v : V} {A : Finset V}
    (hAdj : ∀ a ∈ A, G.Adj v a) (hInd : IndependentOn G A) :
    A.card ≤ localIndependence G v := by
  classical
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hInd⟩
  intro a ha
  simp [neighbors,hAdj a ha]

theorem component_insert (G : SimpleGraph V) (S : Finset V) (x : V) (hx : x ∉ S) :
    componentCount G S + 1 ≤ componentCount G (insert x S) + localIndependence G x := by
  classical
  let H := induced G S
  let K := induced G (insert x S)
  letI := Fintype.ofFinite H.ConnectedComponent
  letI := Fintype.ofFinite K.ConnectedComponent
  let i : H →g K := ⟨fun a => ⟨a.val,Finset.mem_insert_of_mem a.property⟩, fun e => e⟩
  let x' : (↑(insert x S) : Set V) := ⟨x,Finset.mem_insert_self _ _⟩
  let root := K.connectedComponentMk x'
  let Touch (C : H.ConnectedComponent) :=
    ∃ w : (↑S : Set V), G.Adj x w.val ∧ H.connectedComponentMk w = C
  let A : Finset H.ConnectedComponent := Finset.univ.filter Touch
  let B : Finset H.ConnectedComponent := Finset.univ \ A
  have hparts : A.card + B.card = Fintype.card H.ConnectedComponent := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hh : A.card ≤ Fintype.card H.ConnectedComponent := by
      simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ A)
    omega
  have hA (C : A) : Touch C.val := (Finset.mem_filter.mp C.property).2
  let v (C : A) : (↑S : Set V) := Classical.choose (hA C)
  have hv (C : A) : G.Adj x (v C).val ∧ H.connectedComponentMk (v C) = C.val :=
    Classical.choose_spec (hA C)
  let N := A.attach.image (fun C => (v C).val)
  have hNinj : Function.Injective (fun C : A => (v C).val) := by
    intro C D h
    have he : v C = v D := Subtype.ext h
    apply Subtype.ext
    exact (hv C).2.symm.trans (he ▸ (hv D).2)
  have hNAdj (u : V) (hu : u ∈ N) : G.Adj x u := by
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hu
    exact (hv C).1
  have hNInd : IndependentOn G N := by
    intro u w hu hw he
    obtain ⟨C,hC,hu'⟩ := Finset.mem_image.mp hu
    obtain ⟨D,_,hw'⟩ := Finset.mem_image.mp hw
    have hadj : H.Adj (v C) (v D) := by simpa only [← hu',← hw'] using he
    have hEq : C = D := Subtype.ext ((hv C).2.symm.trans
      ((SimpleGraph.ConnectedComponent.sound hadj.reachable).trans (hv D).2))
    subst D
    exact hadj.ne rfl
  have hNcard : N.card = A.card := by
    rw [Finset.card_image_of_injective _ hNinj, Finset.card_attach]
  have hAlocal := local_bound hNAdj hNInd
  rw [hNcard] at hAlocal
  let f (C : H.ConnectedComponent) := SimpleGraph.ConnectedComponent.map i C
  have hclosed (C : H.ConnectedComponent) (hC : ¬Touch C) {a b : (↑(insert x S) : Set V)}
      (h : K.Adj a b) (ha : ∃ w : (↑S : Set V), i w = a ∧ H.connectedComponentMk w = C) :
      ∃ w : (↑S : Set V), i w = b ∧ H.connectedComponentMk w = C := by
    obtain ⟨w,hw,hCw⟩ := ha
    have hwb : G.Adj w.val b.val := by
      change G.Adj a.val b.val at h
      exact (congrArg Subtype.val hw).symm ▸ h
    rcases Finset.mem_insert.mp b.property with hbx | hbS
    · have htouch : G.Adj x w.val := hbx ▸ hwb.symm
      exact False.elim (hC ⟨w,htouch,hCw⟩)
    · let w' : (↑S : Set V) := ⟨b.val,hbS⟩
      have hHw' : H.Adj w w' := hwb
      exact ⟨w',Subtype.ext rfl,(SimpleGraph.ConnectedComponent.sound hHw'.reachable).symm.trans hCw⟩
  have hlift (C : H.ConnectedComponent) (hC : ¬Touch C) {b : (↑(insert x S) : Set V)}
      (hb : f C = K.connectedComponentMk b) :
      ∃ w : (↑S : Set V), i w = b ∧ H.connectedComponentMk w = C := by
    obtain ⟨a,ha⟩ := has_rep C
    have hEq : K.connectedComponentMk (i a) = K.connectedComponentMk b := by
      rw [← SimpleGraph.ConnectedComponent.map_mk,ha]
      exact hb
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hEq
    exact walk_closed p
      (fun y => ∃ w : (↑S : Set V), i w = y ∧ H.connectedComponentMk w = C)
      (fun {a b} e => hclosed C hC (a := a) (b := b) e) ⟨a,rfl,ha⟩
  have hUntouched (C : H.ConnectedComponent) (hC : C ∈ B) : ¬ Touch C := by
    intro h
    exact (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hfInj : Set.InjOn f (↑B : Set H.ConnectedComponent) := by
    intro C hC D _ he
    obtain ⟨d,hd⟩ := has_rep D
    have he' : f C = K.connectedComponentMk (i d) := by
      rw [← SimpleGraph.ConnectedComponent.map_mk,hd]
      exact he
    obtain ⟨w,hw,hCw⟩ := hlift C (hUntouched C hC) he'
    have hwv : (i w).val = (i d).val := congrArg (fun z : (↑(insert x S) : Set V) => z.val) hw
    have hwd : w = d := Subtype.ext hwv
    exact hCw.symm.trans (hwd ▸ hd)
  have hRootNot : root ∉ B.image f := by
    intro hr
    obtain ⟨C,hC,he⟩ := Finset.mem_image.mp hr
    obtain ⟨w,hw,_⟩ := hlift C (hUntouched C hC) he
    have hVal : w.val = x := congrArg Subtype.val hw
    exact hx (hVal ▸ w.property)
  have hBcard : B.card + 1 ≤ Fintype.card K.ConnectedComponent := by
    have hle := Finset.card_le_card (Finset.subset_univ (insert root (B.image f)))
    simpa only [Finset.card_insert_of_notMem hRootNot, Finset.card_univ,
      Finset.card_image_of_injOn hfInj] using hle
  have hOld : componentCount G S = Fintype.card H.ConnectedComponent := Nat.card_eq_fintype_card
  have hNew : componentCount G (insert x S) = Fintype.card K.ConnectedComponent :=
    Nat.card_eq_fintype_card
  omega


omit [DecidableEq V] in
theorem components_of_full {G : SimpleGraph V} (hG : G.Connected) :
    componentCount G Finset.univ = 1 := by
  classical
  let H := induced G Finset.univ
  letI := Fintype.ofFinite H.ConnectedComponent
  obtain ⟨a⟩ := hG.nonempty
  let i : G →g H := ⟨fun x => ⟨x,Finset.mem_univ x⟩,fun h => h⟩
  have hc : Fintype.card H.ConnectedComponent = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨H.connectedComponentMk (i a),?_⟩
    intro C
    obtain ⟨x,hx⟩ := has_rep C
    have he : i x.val = x := Subtype.ext rfl
    have hr : H.Reachable x (i a) := by
      rw [← he]
      exact (hG.preconnected x.val a).map i
    exact hx.symm.trans (SimpleGraph.ConnectedComponent.sound hr)
  exact Nat.card_eq_fintype_card.trans hc

omit [Fintype V] [DecidableEq V] in
theorem components_of_independent {G : SimpleGraph V} {S : Finset V}
    (hI : IndependentOn G S) : componentCount G S = S.card := by
  classical
  let H := induced G S
  have hbot : H = ⊥ := by
    ext x y
    rw [SimpleGraph.bot_adj]
    exact ⟨fun he => hI x.property y.property he,False.elim⟩
  let f : (↑S : Set V) → H.ConnectedComponent := H.connectedComponentMk
  have hi : Function.Injective f := by
    intro x y he
    have hr : H.Reachable x y := SimpleGraph.ConnectedComponent.exact he
    rwa [hbot,SimpleGraph.reachable_bot] at hr
  have hs : Function.Surjective f := fun C => has_rep C
  let e : (↑S : Set V) ≃ ↥S :=
    ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.val,x.property⟩,fun _ => rfl,fun _ => rfl⟩
  calc
    componentCount G S = Nat.card (↑S : Set V) := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm
    _ = Nat.card ↥S := Nat.card_congr e
    _ = S.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S)

theorem component_budget {G : SimpleGraph V} (hG : G.Connected) (S : Finset V) :
    componentCount G S + (Finset.univ \ S).card ≤
      1 + ∑ x ∈ Finset.univ \ S, localIndependence G x := by
  classical
  induction hk : (Finset.univ \ S).card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rw [← hk]
    by_cases hEq : S = Finset.univ
    · subst S
      simp [components_of_full hG]
    let R : Finset V := Finset.univ \ S
    have hr : R.Nonempty := by
      by_contra hn
      have er : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      apply hEq
      refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
      intro x hx
      by_contra hnx
      have him : x ∈ R := Finset.mem_sdiff.mpr ⟨hx,hnx⟩
      rw [er] at him
      exact Finset.notMem_empty _ him
    obtain ⟨x,hx⟩ := hr
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hR : Finset.univ \ insert x S = R.erase x := by
      ext y
      simp only [Finset.mem_sdiff,Finset.mem_univ, true_and,Finset.mem_insert,
        not_or,Finset.mem_erase,R]
    have hErase := Finset.card_erase_add_one hx
    have hLt : (Finset.univ \ insert x S).card < k := by
      rw [hR]
      change R.card = k at hk
      omega
    have hb := ih (Finset.univ \ insert x S).card hLt (insert x S) rfl
    rw [hR] at hb
    have hstep := component_insert G S x hxS
    have hsum := Finset.sum_erase_add R (localIndependence G) hx
    change componentCount G S + R.card ≤ 1 + ∑ v ∈ R, localIndependence G v
    omega

omit [DecidableEq V] in
theorem local_nonzero {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (v : V) : 1 ≤ localIndependence G v := by
  classical
  obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hG.preconnected v w
  obtain ⟨x,hx,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hw.symm p
  have hh : ∀ a ∈ ({x} : Finset V), G.Adj v a := by simpa using hx
  have hI : IndependentOn G {x} := by
    intro a b ha hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact G.loopless _
  simpa only [Finset.card_singleton] using local_bound hh hI

omit [DecidableEq V] in
theorem component_baseline {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    independence G + Fintype.card V - 1 ≤ ∑ v, localIndependence G v := by
  classical
  let K : Finset (Finset V) := Finset.univ.powerset.filter (IndependentOn G)
  have he : (∅ : Finset V) ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp [IndependentOn]⟩
  obtain ⟨I,hI,hi⟩ := Finset.exists_mem_eq_sup K ⟨∅,he⟩ Finset.card
  have hAlpha : independence G = I.card := hi
  let R := Finset.univ \ I
  have hComp := component_budget hG I
  rw [components_of_independent (Finset.mem_filter.mp hI).2] at hComp
  change I.card + R.card ≤ 1 + ∑ v ∈ R, localIndependence G v at hComp
  have hIcard : I.card ≤ ∑ v ∈ I, localIndependence G v := by
    have hhh := Finset.sum_le_sum (s := I) (fun v _ => local_nonzero hG hn v)
    simpa using hhh
  have hd : Disjoint I R := Finset.disjoint_left.mpr (fun v hi hr => (Finset.mem_sdiff.mp hr).2 hi)
  have hUnion : I ∪ R = Finset.univ := by
    ext v
    simp [R]
  have hc := Finset.card_union_of_disjoint hd
  rw [hUnion,Finset.card_univ] at hc
  have hSum := Finset.sum_union (f := localIndependence G) hd
  rw [hUnion] at hSum
  omega

omit [DecidableEq V] in
theorem component_baseline_excess {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    independence G - 1 ≤ (∑ v, localIndependence G v) - Fintype.card V := by
  have h := component_baseline hG hn
  omega

end Wowii.Proofs.C111.Component

namespace Wowii.Proofs.C111
open Wowii.Spec.C111
open scoped BigOperators
universe u
variable {V : Type u} [Fintype V]

noncomputable def priorIndicator (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact ∑ w, if G.Adj v w then 1 else 0

theorem numeric_bound (a n c t : ℚ) (ha : 2 ≤ a) (hn : 0 < n)
    (ht : a - 1 ≤ t) (hc : a * c ≤ n + t - a + 1)
    (hm : a - 1 ≤ n - c) :
    (a-1)^2 / a ≤ (n-c) * (t/n) := by
  have ha0 : 0 < a := by linarith
  have hma : 0 ≤ n-c := by linarith
  by_cases h : n ≤ t
  · have h1 : 1 ≤ t / n := (le_div_iff₀ hn).2 (by simpa)
    have hb : (a-1)^2 / a ≤ a-1 := (div_le_iff₀ ha0).2 (by nlinarith)
    exact hb.trans (hm.trans (by simpa using mul_le_mul_of_nonneg_left h1 hma))
  · have hsign : 0 ≤ t / n := div_nonneg (by linarith) hn.le
    have ht1 : t / n ≤ 1 := (div_le_iff₀ hn).2 (by push_neg at h; simpa using h.le)
    have hs : 0 ≤ t - a + 1 := by linarith
    have hc' := mul_le_mul_of_nonneg_right hc hsign
    have hq : (t/n)*n = t := div_mul_cancel₀ _ hn.ne'
    have hsmall := mul_le_mul_of_nonneg_left ht1 hs
    have hmono := mul_le_mul_of_nonneg_left ht (show 0 ≤ a-2 by linarith)
    apply (div_le_iff₀ ha0).2
    rw [mul_comm ((n-c)*(t/n)) a]
    calc
      (a-1)^2 ≤ (a-2)*t+a-1 := by nlinarith
      _ ≤ a*((n-c)*(t/n)) := by
        rw [show a*((n-c)*(t/n)) = a*t-(a*c)*(t/n) by
          calc
            a*((n-c)*(t/n)) = a*((t/n)*n)-(a*c)*(t/n) := by ring
            _ = _ := by rw [hq]]
        calc
          (a-2)*t+a-1 = a*t - (t+(t-a+1)) := by ring
          _ ≤ a*t - (a*c)*(t/n) := by
            gcongr
            calc
              a*c*(t/n) ≤ (n+t-a+1)*(t/n) := hc'
              _ = t + (t-a+1)*(t/n) := by rw [show n+t-a+1 = n + (t-a+1) by ring, add_mul, mul_comm n, hq]
              _ ≤ t + (t-a+1) := by simpa using add_le_add_left hsmall t

theorem ceil_from_sharp_bound (a : ℕ) (p : ℚ) (ha : 2 ≤ a)
    (h : ((a : ℚ) - 1)^2/a ≤ p) :
    (a : ℤ) ≤ ⌈1+p⌉ := by
  have ha0 : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hh : (a : ℚ) - 2 < ((a : ℚ)-1)^2/a := by
    apply (lt_div_iff₀ ha0).2
    nlinarith
  have h2 : (a : ℚ)-1 < 1+p := by linarith
  have hc : (1+p : ℚ) ≤ (⌈1+p⌉ : ℤ) := Int.le_ceil _
  have hi : (((a : ℤ)-1 : ℤ) : ℚ) < (⌈1+p⌉ : ℤ) := by push_cast; exact h2.trans_le hc
  exact_mod_cast (show (a : ℤ) ≤ ⌈1+p⌉ by
    have hInt : (a : ℤ) - 1 < ⌈1+p⌉ := by exact_mod_cast hi
    omega)

theorem product_from_sum (G : SimpleGraph V) (t : ℚ) (hn : 0 < Fintype.card V)
    (ht : t = (∑ v, (localIndependence G v : ℚ)) - Fintype.card V) :
    product G = (m G : ℚ) * (t / Fintype.card V) := by
  unfold product avgLocalIndependence
  rw [ht, sub_div]
  have hn' : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_self hn']

theorem mem_neighbors_iff (G : SimpleGraph V) (v x : V) :
    x ∈ neighbors G v ↔ G.Adj v x := by
  classical
  simp [neighbors]

theorem mem_neighborhood_iff (G : SimpleGraph V) (S : Finset V) (v : V) :
    v ∈ neighborhood G S ↔ ∃ s ∈ S, G.Adj s v := by
  classical
  simp [neighborhood]

omit [Fintype V] in
theorem independent_lower (G : SimpleGraph V) {S T : Finset V} (hS : S ⊆ T)
    (hI : IndependentOn G S) : S.card ≤ independenceOn G T := by
  classical
  unfold independenceOn
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hI⟩)

omit [Fintype V] in
theorem maximum_independent_exists (G : SimpleGraph V) (S : Finset V) :
    ∃ T : Finset V, T ⊆ S ∧ IndependentOn G T ∧ T.card = independenceOn G S := by
  classical
  have he : (∅ : Finset V) ∈ S.powerset.filter (IndependentOn G) := by
    simp [IndependentOn]
  obtain ⟨T, hT, hEq⟩ := Finset.exists_mem_eq_sup _ ⟨_,he⟩ Finset.card
  exact ⟨T, Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1,
    (Finset.mem_filter.mp hT).2, hEq.symm⟩

theorem degree_compl_sum (G : SimpleGraph V) (v : V) :
    degree G v + degree Gᶜ v + 1 = Fintype.card V := by
  classical
  have disj : Disjoint (neighbors G v) (neighbors Gᶜ v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h₁ : G.Adj v x := (mem_neighbors_iff G v x).mp hx
    have h₂ : Gᶜ.Adj v x := (mem_neighbors_iff Gᶜ v x).mp hy
    exact h₂.2 h₁
  have hn : v ∉ neighbors G v ∪ neighbors Gᶜ v := by simp [neighbors]
  have he : insert v (neighbors G v ∪ neighbors Gᶜ v) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_cases e : x = v
    · simp [e]
    by_cases h : G.Adj v x
    · simp [neighbors, h]
    · have hh : Gᶜ.Adj v x := ⟨fun hEq => e hEq.symm,h⟩
      simp [neighbors, hh]
  have h := congrArg Finset.card he
  rw [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint disj,
    Finset.card_univ] at h
  exact h

theorem mem_maxDegree_compl (G : SimpleGraph V) (s : V) :
    s ∈ maxDegreeSet Gᶜ ↔ ∀ v, degree G s ≤ degree G v := by
  classical
  simp only [maxDegreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h v
    have hv := h v
    have h1 := degree_compl_sum G s
    have h2 := degree_compl_sum G v
    omega
  · intro h v
    have hv := h v
    have h1 := degree_compl_sum G s
    have h2 := degree_compl_sum G v
    omega

theorem maxDegree_nonempty [Nonempty V] (G : SimpleGraph V) :
    (maxDegreeSet G).Nonempty := by
  classical
  obtain ⟨v, _, hv⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (degree G)
  refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro x
  rw [← hv]
  exact Finset.le_sup (Finset.mem_univ x)

theorem m_ge_alpha_sub_one [Nonempty V] (G : SimpleGraph V) :
    independence G ≤ m G + 1 := by
  classical
  obtain ⟨I, _, hI, hCard⟩ := maximum_independent_exists G Finset.univ
  obtain ⟨s, hs⟩ := maxDegree_nonempty Gᶜ
  by_cases hne : I.Nonempty
  · obtain ⟨x,hx⟩ := hne
    have hsub : I.erase x ⊆ neighbors Gᶜ x := by
      intro y hy
      obtain ⟨hne', hy'⟩ := Finset.mem_erase.mp hy
      exact (mem_neighbors_iff Gᶜ x y).mpr ⟨fun hEq => hne' hEq.symm, hI hx hy'⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at h1
    have h2 : degree Gᶜ x ≤ degree Gᶜ s := (Finset.mem_filter.mp hs).2 x
    have h3 : degree Gᶜ s ≤ m G := by
      apply Finset.card_le_card
      intro y hy
      exact (mem_neighborhood_iff Gᶜ _ y).mpr ⟨s, hs, (mem_neighbors_iff Gᶜ s y).mp hy⟩
    change I.card = independence G at hCard
    change I.card - 1 ≤ degree Gᶜ x at h1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hCard
    change 0 = independence G at hCard
    rw [← hCard]
    exact Nat.zero_le _

theorem common_subset_closed [DecidableEq V] (G : SimpleGraph V) {s : V} (hs : s ∈ maxDegreeSet Gᶜ) :
    (Finset.univ \ neighborhood Gᶜ (maxDegreeSet Gᶜ)) ⊆ insert s (neighbors G s) := by
  classical
  intro v hv
  have hnot := (Finset.mem_sdiff.mp hv).2
  by_cases e : v = s
  · exact Finset.mem_insert.mpr (Or.inl e)
  · apply Finset.mem_insert.mpr
    right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra! h
    exact hnot ((mem_neighborhood_iff Gᶜ _ v).mpr ⟨s, hs, ⟨fun hEq => e hEq.symm,h⟩⟩)

theorem common_bound [DecidableEq V] (G : SimpleGraph V) {s : V} (hs : s ∈ maxDegreeSet Gᶜ) :
    (Finset.univ \ neighborhood Gᶜ (maxDegreeSet Gᶜ)).card ≤ degree G s + 1 := by
  classical
  have hh := Finset.card_le_card (common_subset_closed G hs)
  rw [Finset.card_insert_of_notMem (by simp [neighbors])] at hh
  exact hh
theorem common_card_eq (G : SimpleGraph V) :
    letI : DecidableEq V := Classical.decEq V
    (Finset.univ \ neighborhood Gᶜ (maxDegreeSet Gᶜ)).card + m G = Fintype.card V := by
  classical
  simpa [m] using Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (neighborhood Gᶜ (maxDegreeSet Gᶜ)))

theorem degree_sum_near_common (G : SimpleGraph V) [Nonempty V]
    (I : Finset V) (hI : IndependentOn G I) :
    letI : DecidableEq V := Classical.decEq V
    I.card * (Finset.univ \ neighborhood Gᶜ (maxDegreeSet Gᶜ)).card ≤
      (∑ v ∈ I, degree G v) + 1 := by
  classical
  let C := Finset.univ \ neighborhood Gᶜ (maxDegreeSet Gᶜ)
  obtain ⟨s,hs⟩ := maxDegree_nonempty Gᶜ
  have hmin := (mem_maxDegree_compl G s).mp hs
  have hc : C.card ≤ degree G s + 1 := common_bound G hs
  change I.card * C.card ≤ (∑ v ∈ I, degree G v) + 1
  by_cases h : C.card ≤ degree G s
  · have hh : ∑ v ∈ I, C.card ≤ ∑ v ∈ I, degree G v :=
      Finset.sum_le_sum fun i _ => h.trans (hmin i)
    simpa [Finset.sum_const, nsmul_eq_mul] using hh.trans (Nat.le_succ _)
  · have hcs : C.card = degree G s + 1 := by omega
    have low_min : ∀ v, degree G v < C.card → v ∈ maxDegreeSet Gᶜ := by
      intro v hv
      rw [mem_maxDegree_compl]
      intro w
      have hh := hmin w
      omega
    have closed_eq : ∀ v ∈ maxDegreeSet Gᶜ, C = insert v (neighbors G v) := by
      intro v hv
      have h1 := (mem_maxDegree_compl G v).mp hv s
      have h2 := hmin v
      apply Finset.eq_of_subset_of_card_le (common_subset_closed G hv)
      rw [Finset.card_insert_of_notMem (by simp [neighbors])]
      change degree G v + 1 ≤ C.card
      omega
    have le_unique : ∀ ⦃v w⦄, v ∈ I → w ∈ I → degree G v < C.card →
        degree G w < C.card → v = w := by
      intro v w hv hw hlv hlw
      have cv := closed_eq v (low_min v hlv)
      have cw := closed_eq w (low_min w hlw)
      have hmem : w ∈ insert v (neighbors G v) := by rw [← cv, cw]; simp
      rcases Finset.mem_insert.mp hmem with he | he
      · exact he.symm
      · exact False.elim (hI hv hw ((mem_neighbors_iff G v w).mp he))
    by_cases hl : ∃ v ∈ I, degree G v < C.card
    · obtain ⟨x,hx,hxd⟩ := hl
      have hsum : (∑ v ∈ I.erase x, C.card) ≤ ∑ v ∈ I.erase x, degree G v := by
        apply Finset.sum_le_sum
        intro v hv
        by_contra! hlt
        exact (Finset.mem_erase.mp hv).1 (le_unique (Finset.mem_erase.mp hv).2 hx hlt hxd)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx] at hsum
      have hs' := Finset.sum_erase_add I (fun v => degree G v) hx
      have hw := hmin x
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨x,hx⟩
      change (I.card - 1) * C.card ≤ ∑ v ∈ I.erase x, degree G v at hsum
      change (∑ v ∈ I.erase x, degree G v) + degree G x = ∑ v ∈ I, degree G v at hs'
      have hprod : I.card * C.card = (I.card-1) * C.card + C.card := by
        rw [← Nat.succ_mul, show (I.card-1).succ = I.card by omega]
      rw [hprod]
      omega
    · have hh : ∑ v ∈ I, C.card ≤ ∑ v ∈ I, degree G v := by
        apply Finset.sum_le_sum
        intro v hv
        by_contra! he
        exact hl ⟨v,hv,he⟩
      simpa [Finset.sum_const, nsmul_eq_mul] using hh.trans (Nat.le_succ _)
theorem local_positive (G : SimpleGraph V) (hc : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ localIndependence G v := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w,hne⟩ := exists_ne v
  have he : ∃ z, G.Adj v z := by
    obtain ⟨p⟩ := hc v w
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons h p => exact ⟨_,h⟩
  obtain ⟨z,hz⟩ := he
  simpa [localIndependence] using
    (independent_lower G (S := {z}) (T := neighbors G v)
      (by simpa [mem_neighbors_iff]) (by intro x y hx hy; simp at hx hy; simp [hx,hy]))

theorem degree_eq_indicator (G : SimpleGraph V) (v : V) :
    degree G v = priorIndicator G v := by
  classical
  unfold priorIndicator
  rw [← Finset.sum_filter]
  simp [degree, neighbors]

theorem independent_degree_sum (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (I : Finset V) (hI : IndependentOn G I) :
    (∑ v ∈ I, degree G v) + I.card ≤ ∑ v, localIndependence G v := by
  classical
  let J := (Finset.univ : Finset V) \ I
  have hs : (∑ v ∈ I, degree G v) = ∑ v ∈ J, (I.filter (G.Adj v)).card := by
    calc
      (∑ v ∈ I, degree G v) =
          ∑ v ∈ I, ∑ w ∈ J, if G.Adj v w then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [degree_eq_indicator]
        unfold priorIndicator
        symm
        apply Finset.sum_subset (Finset.subset_univ J)
        intro w _ hw
        have hi : w ∈ I := by simpa [J] using hw
        simp [hI hv hi]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        calc
          (∑ w ∈ I, if G.Adj w v then 1 else 0) =
              ∑ w ∈ I, (if G.Adj v w then 1 else 0 : ℕ) := by
            apply Finset.sum_congr rfl
            intro w _
            rw [G.adj_comm]
          _ = _ := by rw [← Finset.sum_filter]; simp
  have hJ : (∑ v ∈ J, (I.filter (G.Adj v)).card) ≤ ∑ v ∈ J, localIndependence G v := by
    apply Finset.sum_le_sum
    intro v _
    apply independent_lower G
    · intro z hz
      exact (mem_neighbors_iff G v z).2 (Finset.mem_filter.mp hz).2
    · intro x y hx hy
      exact hI (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
  have hIn : I.card ≤ ∑ v ∈ I, localIndependence G v := by
    simpa using (Finset.sum_le_sum fun v (_ : v ∈ I) => local_positive G hc hn v)
  have hh := Finset.sum_sdiff (Finset.subset_univ I) (f := localIndependence G)
  change (∑ v ∈ J, localIndependence G v) + (∑ v ∈ I, localIndependence G v) = _ at hh
  omega

theorem m_zero_if_alpha_small (G : SimpleGraph V) (ha : independence G ≤ 1) : m G = 0 := by
  classical
  have hnone : ∀ x y, ¬ Gᶜ.Adj x y := by
    intro x y h
    have he : IndependentOn G ({x,y} : Finset V) := by
      intro u v hu hv
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact G.loopless _
        · obtain rfl := Finset.mem_singleton.mp hv
          exact h.2
      · obtain rfl := Finset.mem_singleton.mp hu
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact fun e => h.2 e.symm
        · obtain rfl := Finset.mem_singleton.mp hv
          exact G.loopless _
    have hh := independent_lower G (Finset.subset_univ ({x,y} : Finset V)) he
    rw [Finset.card_pair h.1] at hh
    change 2 ≤ independence G at hh
    omega
  have he : neighborhood Gᶜ (maxDegreeSet Gᶜ) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro v hv
    obtain ⟨w,_,hh⟩ := (mem_neighborhood_iff Gᶜ _ v).mp hv
    exact hnone w v hh
  simp [m, he]

theorem official_from_strong : strongStatement.{u} → statement.{u} := by
  intro h W _ G hc
  by_cases htwo : 2 ≤ independence G
  · exact ceil_from_sharp_bound _ _ htwo (h W G hc htwo)
  · have hm := m_zero_if_alpha_small G (by omega)
    have hp : product G = 0 := by simp [product, hm]
    rw [hp, add_zero]
    norm_num
    omega
theorem strong_from_component_baseline
    (baseline : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      H.Connected → 2 ≤ Fintype.card W →
      independence H + Fintype.card W - 1 ≤ ∑ v, localIndependence H v) :
    strongStatement.{u} := by
  intro W _ G hc hTwo
  classical
  letI : Nonempty W := hc.nonempty
  obtain ⟨I, _, hI, hcard⟩ := maximum_independent_exists G Finset.univ
  change I.card = independence G at hcard
  have hUniv : I.card ≤ Fintype.card W := Finset.card_le_univ _
  have hn : 2 ≤ Fintype.card W := by omega
  let a := independence G
  let n := Fintype.card W
  let c := (Finset.univ \ neighborhood Gᶜ (maxDegreeSet Gᶜ)).card
  let t : ℚ := (∑ v, (localIndependence G v : ℚ)) - n
  have hb := baseline W G hc hn
  have hc1 := common_card_eq G
  change c + m G = n at hc1
  have hC := degree_sum_near_common G I hI
  change I.card * c ≤ (∑ v ∈ I, degree G v) + 1 at hC
  have hD := independent_degree_sum G hc hn I hI
  have hm := m_ge_alpha_sub_one G
  have haQ : (2:ℚ) ≤ a := by exact_mod_cast hTwo
  have hnQ : (0:ℚ) < n := by exact_mod_cast (show 0 < n by exact Nat.lt_of_lt_of_le (by decide) hn)
  have htQ : (a:ℚ) - 1 ≤ t := by
    have hh : a + n ≤ (∑ v, localIndependence G v) + 1 := by change a + n - 1 ≤ _ at hb; omega
    have hh' : (a:ℚ) + n ≤ (∑ v, (localIndependence G v : ℚ)) + 1 := by exact_mod_cast hh
    dsimp [t]
    linarith
  have hcQ : (a:ℚ)*c ≤ (n:ℚ)+t-a+1 := by
    have hh : a * c + a ≤ (∑ v, localIndependence G v) + 1 := by
      change I.card = a at hcard
      rw [hcard] at hC hD
      omega
    have hh' : (a:ℚ)*c+a ≤ (∑ v, (localIndependence G v : ℚ))+1 := by exact_mod_cast hh
    dsimp [t]
    linarith
  have hcQ' : (c:ℚ) + m G = n := by exact_mod_cast hc1
  have hmQ : (a:ℚ)-1 ≤ (n:ℚ)-c := by
    have hh : (a:ℚ) ≤ (m G:ℚ)+1 := by exact_mod_cast hm
    linarith
  rw [product_from_sum G t (by omega) rfl, show (m G:ℚ) = (n:ℚ)-c by linarith]
  exact numeric_bound a n c t haQ hnQ htQ hcQ hmQ

end Wowii.Proofs.C111

namespace Wowii.Proofs.C111

def sharpHub {a : ℕ} (ha : 2 ≤ a) : Fin a × Bool := (⟨0, by omega⟩, true)
def sharpPendant {a : ℕ} (ha : 2 ≤ a) : Fin a × Bool := (⟨0, by omega⟩, false)

def sharpGraph {a : ℕ} (ha : 2 ≤ a) : SimpleGraph (Fin a × Bool) where
  Adj x y := x ≠ y ∧ (x = sharpHub ha ∨ y = sharpHub ha ∨ x.1 = y.1)
  symm := by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  loopless _ h := h.1 rfl

theorem sharpGraph_adj {a : ℕ} (ha : 2 ≤ a) (x y : Fin a × Bool) :
    (sharpGraph ha).Adj x y ↔ x ≠ y ∧ (x = sharpHub ha ∨ y = sharpHub ha ∨ x.1 = y.1) := Iff.rfl

theorem sharpGraph_hub_ne_pend {a : ℕ} (ha : 2 ≤ a) :
    sharpHub ha ≠ sharpPendant ha := by
  intro h
  have := congrArg Prod.snd h
  simp [sharpHub, sharpPendant] at this

theorem sharpGraph_hub_adj {a : ℕ} (ha : 2 ≤ a) {x : Fin a × Bool}
    (hx : x ≠ sharpHub ha) : (sharpGraph ha).Adj (sharpHub ha) x :=
  (sharpGraph_adj ha _ _).2 ⟨hx.symm, Or.inl rfl⟩

theorem sharpGraph_connected {a : ℕ} (ha : 2 ≤ a) : (sharpGraph ha).Connected := by
  letI : Nonempty (Fin a × Bool) := ⟨sharpHub ha⟩
  have h (x : Fin a × Bool) : (sharpGraph ha).Reachable (sharpHub ha) x := by
    by_cases hx : x = sharpHub ha
    · subst x
      exact SimpleGraph.Reachable.refl _
    exact (sharpGraph_hub_adj ha hx).reachable
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

theorem sharpGraph_pend_adj {a : ℕ} (ha : 2 ≤ a) (x : Fin a × Bool) :
    (sharpGraph ha).Adj (sharpPendant ha) x ↔ x = sharpHub ha := by
  constructor
  · intro h
    rcases (sharpGraph_adj ha _ _).1 h with ⟨hne, he | he | he⟩
    · exact False.elim ((sharpGraph_hub_ne_pend ha) he.symm)
    · exact he
    · rcases x with ⟨i,b⟩
      have hi : i = (sharpPendant ha).1 := he.symm
      subst i
      cases b
      · exact False.elim (hne rfl)
      · rfl
  · rintro rfl
    exact (sharpGraph_hub_adj ha (sharpGraph_hub_ne_pend ha).symm).symm

theorem sharpGraph_neigh_pair {a : ℕ} (ha : 2 ≤ a) {v : Fin a × Bool}
    (hv : v ≠ sharpPendant ha) :
    ∃ x y, x ≠ y ∧ (sharpGraph ha).Adj v x ∧ (sharpGraph ha).Adj v y := by
  by_cases hh : v = sharpHub ha
  · subst v
    let w : Fin a × Bool := (⟨1, by omega⟩, false)
    have hw : w ≠ sharpHub ha := by
      intro h
      have := congrArg Prod.snd h
      simp [w, sharpHub] at this
    have he : sharpPendant ha ≠ w := by
      intro h
      have h' := congrArg (fun p : Fin a × Bool => p.1.val) h
      change 0 = 1 at h'
      omega
    exact ⟨sharpPendant ha, w, he, sharpGraph_hub_adj ha (sharpGraph_hub_ne_pend ha).symm,
      sharpGraph_hub_adj ha hw⟩
  let w : Fin a × Bool := (v.1, !v.2)
  have hvw : v ≠ w := by
    intro h
    have h' := congrArg Prod.snd h
    change v.2 = !v.2 at h'
    cases v.2 <;> simp at h'
  have hwh : w ≠ sharpHub ha := by
    intro h
    apply hv
    rcases v with ⟨i,b⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change i = (sharpPendant ha).1 at h1
    change (!b) = true at h2
    have hb : b = false := by cases b <;> simp_all
    exact Prod.ext h1 hb
  exact ⟨sharpHub ha, w, hwh.symm, (sharpGraph_hub_adj ha hh).symm,
    (sharpGraph_adj ha _ _).2 ⟨hvw, Or.inr (Or.inr rfl)⟩⟩

theorem sharpGraph_local_clique {a : ℕ} (ha : 2 ≤ a) {v x y : Fin a × Bool}
    (hv : v ≠ sharpHub ha) (hx : (sharpGraph ha).Adj v x) (hy : (sharpGraph ha).Adj v y)
    (hxy : x ≠ y) : (sharpGraph ha).Adj x y := by
  apply (sharpGraph_adj ha _ _).2
  refine ⟨hxy, ?_⟩
  have hx' := (sharpGraph_adj ha _ _).1 hx |>.2
  have hy' := (sharpGraph_adj ha _ _).1 hy |>.2
  rcases hx' with h | h | h
  · exact False.elim (hv h)
  · exact Or.inl h
  rcases hy' with hy | hy | hy
  · exact False.elim (hv hy)
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr (h.symm.trans hy))

end Wowii.Proofs.C111

namespace Wowii.Proofs.C111
open Wowii.Spec.C111

theorem sharp_indep_lower {V : Type*} {G : SimpleGraph V} {S U : Finset V}
    (h : U ⊆ S) (hi : IndependentOn G U) : U.card ≤ independenceOn G S := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hi⟩)

theorem sharp_indep_upper {V : Type*} {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (h : ∀ U ⊆ S, IndependentOn G U → U.card ≤ k) : independenceOn G S ≤ k := by
  classical
  apply Finset.sup_le
  intro U hU
  obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hU
  exact h U (Finset.mem_powerset.mp hs) hi

theorem sharp_false_independent {a : ℕ} (ha : 2 ≤ a) :
    ∃ S : Finset (Fin a × Bool), S.card = a ∧ IndependentOn (sharpGraph ha) S ∧
      S ⊆ neighbors (sharpGraph ha) (sharpHub ha) := by
  classical
  let e : Fin a ↪ (Fin a × Bool) := ⟨fun i => (i, false), fun i j h => congrArg Prod.fst h⟩
  refine ⟨Finset.univ.map e, by simp, ?_, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    rcases (sharpGraph_adj ha _ _).mp hxy with ⟨hne, h | h | h⟩
    · have hh := congrArg Prod.snd h
      change false = true at hh
      contradiction
    · have hh := congrArg Prod.snd h
      change false = true at hh
      contradiction
    · have h' : i = j := h
      exact hne (congrArg e h')
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    have hne : e i ≠ sharpHub ha := by
      intro h
      have hh := congrArg Prod.snd h
      change false = true at hh
      contradiction
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sharpGraph_hub_adj ha hne⟩

theorem sharp_independent_card {a : ℕ} (ha : 2 ≤ a)
    {S : Finset (Fin a × Bool)} (hS : IndependentOn (sharpGraph ha) S) : S.card ≤ a := by
  classical
  have hinj : Set.InjOn (Prod.fst : Fin a × Bool → Fin a) (↑S : Set (Fin a × Bool)) := by
    intro x hx y hy he
    by_contra hne
    exact hS hx hy ((sharpGraph_adj ha _ _).mpr ⟨hne, Or.inr (Or.inr he)⟩)
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin a)))
    Prod.fst (fun _ _ => Finset.mem_univ _) hinj
  simpa using h

theorem sharp_independence_eq {a : ℕ} (ha : 2 ≤ a) : independence (sharpGraph ha) = a := by
  classical
  obtain ⟨S,hSc,hS,_⟩ := sharp_false_independent ha
  apply le_antisymm
  · exact sharp_indep_upper (fun _ _ h => sharp_independent_card ha h)
  · simpa [hSc] using sharp_indep_lower (Finset.subset_univ S) hS

theorem sharp_local_hub {a : ℕ} (ha : 2 ≤ a) :
    localIndependence (sharpGraph ha) (sharpHub ha) = a := by
  classical
  obtain ⟨S,hSc,hS,hsub⟩ := sharp_false_independent ha
  apply le_antisymm
  · exact sharp_indep_upper (fun _ _ h => sharp_independent_card ha h)
  · simpa [hSc] using sharp_indep_lower hsub hS

theorem sharp_local_other {a : ℕ} (ha : 2 ≤ a) {v : Fin a × Bool}
    (hv : v ≠ sharpHub ha) : localIndependence (sharpGraph ha) v = 1 := by
  classical
  apply le_antisymm
  · apply sharp_indep_upper
    intro S hsub hS
    by_contra! hc
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hc
    exact hS hx hy (sharpGraph_local_clique ha hv
      (Finset.mem_filter.mp (hsub hx)).2 (Finset.mem_filter.mp (hsub hy)).2 hne)
  · have hsub : ({sharpHub ha} : Finset (Fin a × Bool)) ⊆ neighbors (sharpGraph ha) v := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sharpGraph_hub_adj ha hv).symm⟩
    have hS : IndependentOn (sharpGraph ha) {sharpHub ha} := by
      intro x y hx hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact (sharpGraph ha).loopless _
    simpa [localIndependence] using sharp_indep_lower hsub hS

theorem sharp_compl_neighbors {a : ℕ} (ha : 2 ≤ a) (v : Fin a × Bool) :
    neighbors (sharpGraph ha)ᶜ v = Finset.univ \ insert v (neighbors (sharpGraph ha) v) := by
  classical
  ext w
  simp [neighbors, SimpleGraph.compl_adj, ne_comm]

theorem sharp_compl_degree {a : ℕ} (ha : 2 ≤ a) (v : Fin a × Bool) :
    degree (sharpGraph ha)ᶜ v = 2*a - (degree (sharpGraph ha) v + 1) := by
  classical
  unfold degree
  rw [sharp_compl_neighbors, Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem]
  · simp [Fintype.card_prod, Nat.mul_comm]
  · simp [neighbors]

theorem sharp_pendant_degree {a : ℕ} (ha : 2 ≤ a) :
    degree (sharpGraph ha) (sharpPendant ha) = 1 := by
  classical
  have e : neighbors (sharpGraph ha) (sharpPendant ha) = {sharpHub ha} := by
    ext x
    simp [neighbors, sharpGraph_pend_adj]
  simp [degree, e]

theorem sharp_other_degree {a : ℕ} (ha : 2 ≤ a) {v : Fin a × Bool}
    (hv : v ≠ sharpPendant ha) : 2 ≤ degree (sharpGraph ha) v := by
  classical
  obtain ⟨x,y,hne,hx,hy⟩ := sharpGraph_neigh_pair ha hv
  have hc : 1 < (neighbors (sharpGraph ha) v).card :=
    Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
      y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hne⟩
  exact hc

theorem sharp_max_compl {a : ℕ} (ha : 2 ≤ a) :
    maxDegreeSet (sharpGraph ha)ᶜ = {sharpPendant ha} := by
  classical
  ext v
  simp only [maxDegreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hv
    by_contra hn
    have h := hv (sharpPendant ha)
    rw [sharp_compl_degree, sharp_compl_degree, sharp_pendant_degree] at h
    have hd := sharp_other_degree ha hn
    omega
  · rintro rfl w
    rw [sharp_compl_degree, sharp_compl_degree, sharp_pendant_degree]
    by_cases hw : w = sharpPendant ha
    · simp [hw, sharp_pendant_degree]
    have hd := sharp_other_degree ha hw
    omega

theorem sharp_m_eq {a : ℕ} (ha : 2 ≤ a) :
    m (sharpGraph ha) = 2*a - 2 := by
  classical
  unfold m
  rw [sharp_max_compl]
  have h : neighborhood (sharpGraph ha)ᶜ {sharpPendant ha} =
      neighbors (sharpGraph ha)ᶜ (sharpPendant ha) := by
    ext v
    simp [neighborhood, neighbors]
  rw [h]
  change degree (sharpGraph ha)ᶜ (sharpPendant ha) = _
  rw [sharp_compl_degree, sharp_pendant_degree]

theorem sharp_avg {a : ℕ} (ha : 2 ≤ a) :
    avgLocalIndependence (sharpGraph ha) =
      ((2*a-1 : ℕ) + (a : ℚ)) / (2*(a : ℚ)) := by
  classical
  unfold avgLocalIndependence
  rw [← Finset.sum_erase_add Finset.univ (fun v => (localIndependence (sharpGraph ha) v : ℚ))
    (Finset.mem_univ (sharpHub ha)), sharp_local_hub]
  have hsum : (∑ v ∈ (Finset.univ : Finset (Fin a × Bool)).erase (sharpHub ha),
      (localIndependence (sharpGraph ha) v : ℚ)) =
      ∑ v ∈ (Finset.univ : Finset (Fin a × Bool)).erase (sharpHub ha), (1 : ℚ) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [sharp_local_other ha (Finset.mem_erase.mp hv).1]
    norm_num
  rw [hsum]
  simp [Finset.card_erase_of_mem, Fintype.card_prod, mul_comm]

theorem sharpness : sharpStatement := by
  intro a ha
  refine ⟨sharpGraph ha, sharpGraph_connected ha, sharp_independence_eq ha, ?_⟩
  unfold product
  rw [sharp_m_eq, sharp_avg]
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  push_cast [Nat.cast_sub (show 2 ≤ 2*a by omega), Nat.cast_sub (show 1 ≤ 2*a by omega)]
  field_simp
  ring

end Wowii.Proofs.C111

namespace Wowii.Proofs.C111
open Wowii.Spec.C111
open scoped BigOperators
universe u

theorem verified_strong : strongStatement.{u} := by
  apply strong_from_component_baseline
  intro W _ G hc hn
  classical
  exact Component.component_baseline hc hn

theorem verified : statement.{u} :=
  official_from_strong verified_strong

end Wowii.Proofs.C111
