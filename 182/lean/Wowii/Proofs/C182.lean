import Wowii.Spec.C182

namespace Wowii.Proofs.C182.Foundation

variable {V : Type*} [DecidableEq V]

def Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (↑S : Set V)).Connected

def Covered (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ ∃ y ∈ S, G.Adj y x

def ColorOK (G : SimpleGraph V) (S : Finset V) (c : V → Bool) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y

def TwoColor (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ c : V → Bool, ColorOK G S c

omit [DecidableEq V] in
theorem conn_nonempty {G : SimpleGraph V} {S : Finset V} (hc : Conn G S) :
    S.Nonempty := by
  obtain ⟨x⟩ := hc.nonempty
  exact ⟨x.1, x.2⟩

omit [DecidableEq V] in
theorem cover_mono {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) {x : V} :
    Covered G S x → Covered G T x := by
  rintro (hx | ⟨y,hy,he⟩)
  · exact Or.inl (h hx)
  · exact Or.inr ⟨y,h hy,he⟩

omit [DecidableEq V] in
theorem connect_inside {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T)
    (hc : Conn G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    (G.induce (↑T : Set V)).Reachable ⟨x,h hx⟩ ⟨y,h hy⟩ := by
  let f : G.induce (↑S : Set V) →g G.induce (↑T : Set V) :=
    ⟨fun z => ⟨z.1,h z.2⟩, fun e => e⟩
  exact (hc.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map f

omit [DecidableEq V] in
theorem conn_singleton (G : SimpleGraph V) (x : V) : Conn G {x} := by
  apply (SimpleGraph.connected_iff _).mpr
  refine ⟨?_,⟨⟨x,Finset.mem_singleton_self x⟩⟩⟩
  intro u v
  have hu : u.val = x := Finset.mem_singleton.mp u.property
  have hv : v.val = x := Finset.mem_singleton.mp v.property
  have huv : u = v := Subtype.ext (hu.trans hv.symm)
  subst v
  exact SimpleGraph.Reachable.rfl

theorem conn_union {G : SimpleGraph V} {S T : Finset V}
    (hS : Conn G S) (hT : Conn G T) {a b : V} (ha : a ∈ S) (hb : b ∈ T)
    (he : G.Adj a b) : Conn G (S ∪ T) := by
  apply (SimpleGraph.connected_iff _).mpr
  have hSubS : S ⊆ S ∪ T := fun _ h => Finset.mem_union_left _ h
  have hSubT : T ⊆ S ∪ T := fun _ h => Finset.mem_union_right _ h
  let a' : (↑(S ∪ T) : Set V) := ⟨a,hSubS ha⟩
  let b' : (↑(S ∪ T) : Set V) := ⟨b,hSubT hb⟩
  have hAB : (G.induce (↑(S ∪ T) : Set V)).Reachable a' b' := by
    exact SimpleGraph.Adj.reachable he
  refine ⟨?_,⟨a'⟩⟩
  have reach (z : (↑(S ∪ T) : Set V)) :
      (G.induce (↑(S ∪ T) : Set V)).Reachable a' z := by
    obtain ⟨z,hz⟩ := z
    obtain hs | ht := Finset.mem_union.mp hz
    · exact connect_inside hSubS hS ha hs
    · exact hAB.trans (connect_inside hSubT hT hb ht)
  intro x y
  exact (reach x).symm.trans (reach y)

theorem conn_insert {G : SimpleGraph V} {S : Finset V} (hS : Conn G S) {x : V}
    (hx : Covered G S x) : Conn G (insert x S) := by
  obtain h | ⟨y,hy,hey⟩ := hx
  · rwa [Finset.insert_eq_of_mem h]
  have h := conn_union (conn_singleton G x) hS (Finset.mem_singleton_self x) hy hey.symm
  rwa [Finset.singleton_union] at h

omit [DecidableEq V] in
theorem crossing_walk {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (P : V → Prop)
    (hx : P x) (hy : ¬P y) : ∃ a b, P a ∧ ¬P b ∧ G.Adj a b := by
  classical
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c he q ih =>
    by_cases hb : P b
    · exact ih hb hy
    · exact ⟨a,b,hx,hb,he⟩

omit [DecidableEq V] in
theorem crossing {G : SimpleGraph V} {x y : V} (p : G.Reachable x y) (P : V → Prop)
    (hx : P x) (hy : ¬P y) : ∃ a b, P a ∧ ¬P b ∧ G.Adj a b := by
  obtain ⟨w⟩ := p
  exact crossing_walk w P hx hy

omit [DecidableEq V] in
theorem crossing_inside {G : SimpleGraph V} {T S : Finset V}
    (hc : Conn G T) (hx : S.Nonempty) (hst : S ⊆ T) {y : V} (hy : y ∈ T)
    (hyn : y ∉ S) : ∃ a ∈ S, ∃ b ∈ T, b ∉ S ∧ G.Adj a b := by
  obtain ⟨x,hx⟩ := hx
  let x' : (↑T : Set V) := ⟨x,hst hx⟩
  let y' : (↑T : Set V) := ⟨y,hy⟩
  obtain ⟨a,b,ha,hb,he⟩ := crossing (hc.preconnected x' y')
    (fun z => z.val ∈ S) hx hyn
  exact ⟨a.val,ha,b.val,b.property,hb,he⟩

theorem colorOK_insert {G : SimpleGraph V} {S : Finset V} {c : V → Bool}
    (hc : ColorOK G S c) {x : V} (hx : x ∉ S) {k : Bool}
    (hk : ∀ y ∈ S, G.Adj x y → k ≠ c y) :
    ColorOK G (insert x S) (Function.update c x k) := by
  intro y z hy hz he
  rcases Finset.mem_insert.mp hy with rfl | hyS
  · rcases Finset.mem_insert.mp hz with rfl | hz
    · exact False.elim (G.loopless _ he)
    · have hn : z ≠ y := he.ne.symm
      simpa [Function.update,hn] using hk z hz he
  · rcases Finset.mem_insert.mp hz with rfl | hz
    · have hn : y ≠ z := he.ne
      simpa [Function.update,hn] using (hk y hyS he.symm).symm
    · have hny : y ≠ x := fun h => hx (h ▸ hyS)
      have hnz : z ≠ x := fun h => hx (h ▸ hz)
      simpa [Function.update,hny,hnz] using hc hyS hz he

theorem insert_sub {S T : Finset V} {x : V} (hx : x ∈ T) (hS : S ⊆ T) : insert x S ⊆ T := by
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hx
  · exact hS hz


omit [DecidableEq V] in

theorem core_expand {G : SimpleGraph V} {S T : Finset V}
    (hSub : S ⊆ T) (hS : Conn G S) (hCov : ∀ x ∈ T, Covered G S x) :
    Conn G T := by
  apply (SimpleGraph.connected_iff _).mpr
  obtain ⟨a,ha⟩ := conn_nonempty hS
  let a' : (↑T : Set V) := ⟨a,hSub ha⟩
  refine ⟨?_,⟨a'⟩⟩
  have hReach (x : (↑T : Set V)) : (G.induce (↑T : Set V)).Reachable a' x := by
    obtain ⟨x,hx⟩ := x
    rcases hCov x hx with hxs | ⟨y,hy,he⟩
    · exact connect_inside hSub hS ha hxs
    · have h₁ := connect_inside hSub hS ha hy
      have h₂ : (G.induce (↑T : Set V)).Adj ⟨y,hSub hy⟩ ⟨x,hx⟩ := he
      exact h₁.trans h₂.reachable
  intro x y
  exact (hReach x).symm.trans (hReach y)

theorem grow_core {G : SimpleGraph V} {T X C : Finset V} {m : ℕ}
    (hT : Conn G T) (hXT : X ⊆ T) (hCX : C ⊆ X) (hC : Conn G C)
    (hCXcov : ∀ x ∈ X, Covered G C x) (hsize : C.card + m ≤ X.card) :
    ∃ D ⊆ T, C ⊆ D ∧ Conn G D ∧ (∀ x ∈ T, Covered G D x) ∧ D.card + m ≤ T.card := by
  classical
  let P (Y : Finset V) := Y ⊆ T ∧
    ∃ D ⊆ Y, C ⊆ D ∧ Conn G D ∧ (∀ x ∈ Y, Covered G D x) ∧ D.card + m ≤ Y.card
  let K : Finset (Finset V) := T.powerset.filter P
  have hX : X ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hXT,hXT,C,hCX,fun _ h => h,hC,hCXcov,hsize⟩
  obtain ⟨Y,hY,hmax⟩ := Finset.exists_max_image K Finset.card ⟨X,hX⟩
  obtain ⟨hYT,D,hDY,hCD,hD,hCov,hCount⟩ := (Finset.mem_filter.mp hY).2
  by_cases he : Y = T
  · subst Y
    exact ⟨D,hDY,hCD,hD,hCov,hCount⟩
  have hnot : ¬ T ⊆ Y := fun h => he (Finset.Subset.antisymm hYT h)
  have ex : ∃ w ∈ T, w ∉ Y := by
    by_contra hn
    apply hnot
    intro w hw
    by_contra h
    exact hn ⟨w,hw,h⟩
  obtain ⟨w,hwT,hwY⟩ := ex
  have hYne : Y.Nonempty := (conn_nonempty hD).mono hDY
  obtain ⟨a,ha,b,hbT,hbY,hab⟩ := crossing_inside hT hYne hYT hwT hwY
  have hYins : insert b Y ⊆ T := insert_sub hbT hYT
  have hDins : insert a D ⊆ insert b Y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_insert_of_mem ha
    · exact Finset.mem_insert_of_mem (hDY h)
  have hCins : C ⊆ insert a D := fun z hz => Finset.mem_insert_of_mem (hCD hz)
  have hConn := conn_insert hD (hCov a ha)
  have hCov' (x : V) (hx : x ∈ insert b Y) : Covered G (insert a D) x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨a,Finset.mem_insert_self _ _,hab⟩
    · exact cover_mono (fun _ h => Finset.mem_insert_of_mem h) (hCov x hx)
  have hDCount := Finset.card_insert_le a D
  have hYCount := Finset.card_insert_of_notMem hbY
  have hK : insert b Y ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hYins,hYins,insert a D,hDins,hCins,hConn,hCov',by omega⟩
  have hcontra := hmax _ hK
  omega

def MaxBlock (G : SimpleGraph V) (R H : Finset V) (c : V → Bool) : Prop :=
  H ⊆ R ∧ Conn G H ∧ ColorOK G H c ∧
  ∀ W ⊆ R, Conn G W → TwoColor G W → H ⊆ W → W.card ≤ H.card

theorem choose_block {G : SimpleGraph V} {R X : Finset V}
    (hXR : X ⊆ R) (hX : Conn G X) (hcolor : TwoColor G X) :
    ∃ H c, X ⊆ H ∧ MaxBlock G R H c := by
  classical
  let K := R.powerset.filter (fun H => X ⊆ H ∧ Conn G H ∧ TwoColor G H)
  have hx : X ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hXR,(fun _ h => h),hX,hcolor⟩
  obtain ⟨H,hH,hmax⟩ := Finset.exists_max_image K Finset.card ⟨X,hx⟩
  obtain ⟨hP,hXH,hConn,c,hCol⟩ := Finset.mem_filter.mp hH
  refine ⟨H,c,hXH,Finset.mem_powerset.mp hP,hConn,hCol,?_⟩
  intro W hWR hCW hColor hHW
  exact hmax W (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hWR,hXH.trans hHW,hCW,hColor⟩)

theorem maximal_both_colors {G : SimpleGraph V} {R H : Finset V} {c : V → Bool}
    (h : MaxBlock G R H c) {x : V} (hxR : x ∈ R) (hxH : x ∉ H)
    (hxCov : Covered G H x) (k : Bool) :
    ∃ y ∈ H, G.Adj y x ∧ c y = k := by
  classical
  by_contra hn
  have hCol := colorOK_insert h.2.2.1 hxH
    (k := k) (fun y hy hadj heq => hn ⟨y,hy,hadj.symm,heq.symm⟩)
  have hWR := insert_sub hxR h.1
  have hCW := conn_insert h.2.1 hxCov
  have hHW : H ⊆ insert x H := fun _ hy => Finset.mem_insert_of_mem hy
  have hsize := h.2.2.2 (insert x H) hWR hCW ⟨_,hCol⟩ hHW
  rw [Finset.card_insert_of_notMem hxH] at hsize
  omega

theorem trim_color {G : SimpleGraph V} {R H C : Finset V} {c : V → Bool} {m : ℕ}
    (h : MaxBlock G R H c) (hCH : C ⊆ H) (hC : Conn G C)
    (hCov : ∀ x ∈ H, Covered G C x) (hsize : C.card + m ≤ H.card) :
    ∃ S ⊆ H, C ⊆ S ∧ Conn G S ∧
      (∀ x ∈ R, Covered G S x ↔ Covered G H x) ∧ S.card + (m+1)/2 ≤ H.card := by
  classical
  let F (k : Bool) := H.filter (fun x => x ∉ C ∧ c x = k)
  have hFsub (k : Bool) : F k ⊆ H := fun _ hx => (Finset.mem_filter.mp hx).1
  have hparts : F false ∪ F true = H \ C := by
    ext x
    simp only [F,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff]
    cases c x <;> simp
  have hdisj : Disjoint (F false) (F true) := by
    apply Finset.disjoint_left.mpr
    intro x hl hr
    have h₁ := (Finset.mem_filter.mp hl).2.2
    have h₂ := (Finset.mem_filter.mp hr).2.2
    rw [h₁] at h₂
    contradiction
  have hFsum := Finset.card_union_of_disjoint hdisj
  rw [hparts, Finset.card_sdiff_of_subset hCH] at hFsum
  have hchoose : ∃ k : Bool, (m+1)/2 ≤ (F k).card := by
    by_cases hlarge : (F false).card ≤ (F true).card
    · exact ⟨true,by omega⟩
    · exact ⟨false,by omega⟩
  obtain ⟨k,hk⟩ := hchoose
  let S := H \ F k
  have hSH : S ⊆ H := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hCS : C ⊆ S := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hCH hx,fun hf => (Finset.mem_filter.mp hf).2.1 hx⟩
  have hConn := core_expand hCS hC (fun x hx => hCov x (hSH hx))
  refine ⟨S,hSH,hCS,hConn,?_,?_⟩
  · intro x hx
    refine ⟨cover_mono hSH,?_⟩
    intro hH
    by_cases hh : x ∈ H
    · exact cover_mono hCS (hCov x hh)
    obtain ⟨y,hy,he,hyc⟩ := maximal_both_colors h hx hh hH (!k)
    have hyn : y ∉ F k := by
      intro hf
      have heq := (Finset.mem_filter.mp hf).2.2
      rw [hyc] at heq
      cases k <;> contradiction
    exact Or.inr ⟨y,Finset.mem_sdiff.mpr ⟨hy,hyn⟩,he⟩
  · dsimp [S]
    rw [Finset.card_sdiff_of_subset (hFsub k)]
    have hh := Finset.card_le_card (hFsub k)
    omega

theorem cover_union {G : SimpleGraph V} {S T : Finset V} {x : V} :
    Covered G (S ∪ T) x ↔ Covered G S x ∨ Covered G T x := by
  constructor
  · rintro (h | ⟨y,hy,he⟩)
    · rcases Finset.mem_union.mp h with hS | hT
      · exact Or.inl (Or.inl hS)
      · exact Or.inr (Or.inl hT)
    · rcases Finset.mem_union.mp hy with hS | hT
      · exact Or.inl (Or.inr ⟨y,hS,he⟩)
      · exact Or.inr (Or.inr ⟨y,hT,he⟩)
  · rintro (hs | ht)
    · exact cover_mono (fun _ h => Finset.mem_union_left _ h) hs
    · exact cover_mono (fun _ h => Finset.mem_union_right _ h) ht

theorem color_union {G : SimpleGraph V} {S T : Finset V}
    (hs : TwoColor G S) (ht : TwoColor G T)
    (hd : ∀ x ∈ T, ¬ Covered G S x) : TwoColor G (S ∪ T) := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨d,hd'⟩ := ht
  refine ⟨fun x => if x ∈ S then c x else d x,?_⟩
  intro x y hx hy he
  rcases Finset.mem_union.mp hx with hxS | hxT
  · rcases Finset.mem_union.mp hy with hyS | hyT
    · simpa [hxS,hyS] using hc hxS hyS he
    · exact False.elim (hd y hyT (Or.inr ⟨x,hxS,he⟩))
  · rcases Finset.mem_union.mp hy with hyS | hyT
    · exact False.elim (hd x hxT (Or.inr ⟨y,hyS,he.symm⟩))
    · have hnx : x ∉ S := fun h => hd x hxT (Or.inl h)
      have hny : y ∉ S := fun h => hd y hyT (Or.inl h)
      simpa [hnx,hny] using hd' hxT hyT he

theorem star_seed {G : SimpleGraph V} {x : V} {A : Finset V}
    (hA : ∀ y ∈ A, G.Adj x y)
    (hInd : ∀ y ∈ A, ∀ z ∈ A, ¬ G.Adj y z) :
    Conn G (insert x A) ∧ TwoColor G (insert x A) ∧
      (∀ w ∈ insert x A, Covered G {x} w) ∧ (insert x A).card = A.card + 1 := by
  have hnx : x ∉ A := fun h => G.loopless _ (hA x h)
  have hCov : ∀ w ∈ insert x A, Covered G {x} w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Or.inl (Finset.mem_singleton_self _)
    · exact Or.inr ⟨x,Finset.mem_singleton_self _,hA w hw⟩
  have hSub : ({x} : Finset V) ⊆ insert x A := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact Finset.mem_insert_self _ _
  refine ⟨core_expand hSub (conn_singleton G x) hCov,?_,hCov,
    Finset.card_insert_of_notMem hnx⟩
  refine ⟨fun y => decide (y = x),?_⟩
  intro y z hy hz he
  rcases Finset.mem_insert.mp hy with rfl | ha
  · have hn : z ≠ y := he.ne.symm
    simp [hn]
  rcases Finset.mem_insert.mp hz with rfl | hb
  · have hn : y ≠ z := he.ne
    simp [hn]
  exact False.elim (hInd y ha z hb he)

theorem fresh_block {G : SimpleGraph V} {R : Finset V} {x : V} (hx : x ∈ R) :
    ∃ W S, W ⊆ R ∧ TwoColor G W ∧ S ⊆ W ∧ S.card + 1 ≤ W.card ∧
      (S = ∅ ∨ Conn G S ∧ x ∈ S) ∧
      (∀ z ∈ R, Covered G W z → z = x ∨ Covered G S z) := by
  classical
  have hsg : ({x} : Finset V) ⊆ R := by simpa using hx
  have hcolor : TwoColor G {x} := by
    refine ⟨fun _ => false,?_⟩
    intro y z hy hz he
    have heq : y = z := (Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hz).symm
    exact False.elim (he.ne heq)
  obtain ⟨W,c,hxW,hW⟩ := choose_block hsg (conn_singleton G x) hcolor
  have hx' : x ∈ W := hxW (Finset.mem_singleton_self _)
  by_cases hsingleton : W = {x}
  · refine ⟨W,∅,hW.1,⟨c,hW.2.2.1⟩,Finset.empty_subset _,by simp [hsingleton],Or.inl rfl,?_⟩
    intro z hz hzcov
    by_cases hzx : z = x
    · exact Or.inl hzx
    have hn : z ∉ W := by simpa [hsingleton] using hzx
    obtain ⟨a,ha,_,hacolor⟩ := maximal_both_colors hW hz hn hzcov (!c x)
    have ha' : a = x := by simpa [hsingleton] using ha
    subst a
    cases hval : c x <;> simp [hval] at hacolor
  have hdiff : ∃ w ∈ W, w ∉ ({x} : Finset V) := by
    by_contra hn
    apply hsingleton
    apply Finset.Subset.antisymm _ hxW
    intro w hw
    by_contra hn'
    exact hn ⟨w,hw,hn'⟩
  obtain ⟨w,hw,hwn⟩ := hdiff
  obtain ⟨a,ha,b,hb,_,hab⟩ := crossing_inside hW.2.1 ⟨x,Finset.mem_singleton_self _⟩ hxW hw hwn
  have ha' := Finset.mem_singleton.mp ha
  subst a
  have hA : ∀ y ∈ ({b} : Finset V), G.Adj x y := fun y hy =>
    (Finset.mem_singleton.mp hy).symm ▸ hab
  have hInd : ∀ y ∈ ({b} : Finset V), ∀ z ∈ ({b} : Finset V), ¬G.Adj y z := by
    intro y hy z hz
    rw [Finset.mem_singleton.mp hy,Finset.mem_singleton.mp hz]
    exact G.loopless _
  obtain ⟨_,_,hcover,hsize⟩ := star_seed hA hInd
  have hpair : ({x,b} : Finset V) ⊆ W := insert_sub hx' (by simpa using hb)
  have hsSub : ({x} : Finset V) ⊆ {x,b} := by simp
  obtain ⟨C,hCW,hxC,hConn,hCcov,hCs⟩ := grow_core hW.2.1 hpair hsSub
    (conn_singleton G x) hcover (m := 1) (by simp [hsize])
  obtain ⟨S,hSW,hCS,hS,hSCov,hSs⟩ := trim_color hW hCW hConn hCcov hCs
  have hxS := hCS (hxC (Finset.mem_singleton_self x))
  exact ⟨W,S,hW.1,⟨c,hW.2.2.1⟩,hSW,by omega,Or.inr ⟨hS,hxS⟩,
    fun z hz hCov => Or.inr ((hSCov z hz).mpr hCov)⟩

variable [Fintype V]

theorem seeded_extension {G : SimpleGraph V} (hG : G.Connected) {H S : Finset V} {t : ℕ}
    (hH : TwoColor G H) (hS : Conn G S)
    (hCov : ∀ x, Covered G H x → Covered G S x) (hsize : S.card + t ≤ H.card) :
    ∃ D U : Finset V, Conn G D ∧ (∀ x, Covered G D x) ∧
      TwoColor G U ∧ D.card + t ≤ U.card := by
  classical
  let P (U : Finset V) := H ⊆ U ∧ TwoColor G U ∧
    ∃ D, Conn G D ∧ (∀ x, Covered G U x → Covered G D x) ∧ D.card + t ≤ U.card
  let K : Finset (Finset V) := Finset.univ.filter P
  have hh : H ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(fun _ h => h),hH,S,hS,hCov,hsize⟩
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image K Finset.card ⟨H,hh⟩
  obtain ⟨hHU,hUColor,D,hD,hDCov,hBudget⟩ := (Finset.mem_filter.mp hU).2
  by_cases hUCov : ∀ x, Covered G U x
  · exact ⟨D,U,hD,fun x => hDCov x (hUCov x),hUColor,hBudget⟩
  push_neg at hUCov
  obtain ⟨w,hw⟩ := hUCov
  have hpos := Finset.card_pos.mpr (conn_nonempty hS)
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hzH⟩ := hHne
  have hz : Covered G U z := Or.inl (hHU hzH)
  obtain ⟨y,x,hy,hx,he⟩ := crossing (hG.preconnected z w) (Covered G U) hz hw
  let R := Finset.univ.filter (fun v => ¬ Covered G U v)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  obtain ⟨W,E,hWR,hWColor,hEW,hStep,hEc,hWCov⟩ := fresh_block hxR
  have hWanti (u : V) (hu : u ∈ W) : ¬Covered G U u := (Finset.mem_filter.mp (hWR hu)).2
  have hDisj : Disjoint U W := Finset.disjoint_left.mpr (fun u hu huw => hWanti u huw (Or.inl hu))
  have hSum := Finset.card_union_of_disjoint hDisj
  let D' := insert y D ∪ E
  have hyCov : Covered G D y := hDCov y hy
  have hDy : Conn G (insert y D) := conn_insert hD hyCov
  have hD' : Conn G D' := by
    rcases hEc with hE | ⟨hConn,hxe⟩
    · simpa [D',hE] using hDy
    · exact conn_union hDy hConn (Finset.mem_insert_self _ _) hxe he
  have hSub : insert y D ⊆ D' := fun _ hu => Finset.mem_union_left _ hu
  have hSubD : D ⊆ D' := fun _ hu => hSub (Finset.mem_insert_of_mem hu)
  have hSubE : E ⊆ D' := fun _ hu => Finset.mem_union_right _ hu
  have hCover (v : V) (hv : Covered G (U ∪ W) v) : Covered G D' v := by
    by_cases hU' : Covered G U v
    · exact cover_mono hSubD (hDCov v hU')
    have hW' := (cover_union.mp hv).resolve_left hU'
    rcases hWCov v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU'⟩) hW' with hEq | hEcov
    · subst v
      exact Or.inr ⟨y,hSub (Finset.mem_insert_self _ _),he⟩
    · exact cover_mono hSubE hEcov
  have hCard := Finset.card_union_le (insert y D) E
  change D'.card ≤ (insert y D).card + E.card at hCard
  have hIns := Finset.card_insert_le y D
  have hWpos : 0 < W.card := by omega
  have hBudget' : D'.card + t ≤ (U ∪ W).card := by omega
  have hK : U ∪ W ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (fun _ hv => Finset.mem_union_left _ (hHU hv)),color_union hUColor hWColor hWanti,
    D',hD',hCover,hBudget'⟩
  have hcontra := hmax _ hK
  omega



theorem dw_seed_witness {G : SimpleGraph V} (hG : G.Connected)
    {v : V} {A : Finset V} (hA : ∀ y ∈ A, G.Adj v y)
    (hInd : ∀ y ∈ A, ∀ z ∈ A, ¬ G.Adj y z) :
    ∃ D U : Finset V, Conn G D ∧ (∀ x, Covered G D x) ∧
      TwoColor G U ∧ D.card + (A.card+1)/2 ≤ U.card := by
  classical
  obtain ⟨hXS,hBip,hCov,hcard⟩ := star_seed hA hInd
  obtain ⟨H,c,hSub,hH⟩ := choose_block (R := Finset.univ)
    (Finset.subset_univ _) hXS hBip
  have hCX : ({v} : Finset V) ⊆ insert v A := by simp
  obtain ⟨C,hCH,_,hC,hCCov,hCcard⟩ :=
    grow_core hH.2.1 hSub hCX (conn_singleton G v) hCov (m := A.card) (by simp [hcard, Nat.add_comm])
  obtain ⟨S,_,_,hS,hSCov,hScard⟩ := trim_color hH hCH hC hCCov hCcard
  exact seeded_extension hG ⟨c,hH.2.2.1⟩ hS
    (fun x hx => (hSCov x (Finset.mem_univ _)).mpr hx) hScard

theorem dw_one_witness {G : SimpleGraph V} (hG : G.Connected) {v w : V} (he : G.Adj v w) :
    ∃ D U : Finset V, Conn G D ∧ (∀ x, Covered G D x) ∧
      TwoColor G U ∧ D.card + 1 ≤ U.card := by
  have hA : ∀ y ∈ ({w} : Finset V), G.Adj v y := by simpa using he
  have hInd : ∀ y ∈ ({w} : Finset V), ∀ z ∈ ({w} : Finset V), ¬ G.Adj y z := by
    simp
  obtain ⟨D,U,hD,hCov,hU,hcard⟩ := dw_seed_witness hG hA hInd
  exact ⟨D,U,hD,hCov,hU,by simpa using hcard⟩

open Wowii.Spec.C182

omit [Fintype V] [DecidableEq V] in
theorem bipartite_iff_twoColor {G : SimpleGraph V} {S : Finset V} :
    (G.induce (↑S : Set V)).IsBipartite ↔ TwoColor G S := by
  classical
  constructor
  · rintro ⟨c⟩
    let color (v : V) := if hv : v ∈ S then finTwoEquiv (c ⟨v,hv⟩) else false
    refine ⟨color,?_⟩
    intro x y hx hy he
    have hs : (G.induce (↑S : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ := he
    simpa [color,hx,hy] using (fun h => c.valid hs (finTwoEquiv.injective h) :
      finTwoEquiv (c ⟨x,hx⟩) ≠ finTwoEquiv (c ⟨y,hy⟩))
  · rintro ⟨c,hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x => finTwoEquiv.symm (c x.val)) ?_⟩
    intro x y he
    exact fun h => hc x.2 y.2 he (finTwoEquiv.symm.injective h)

omit [DecidableEq V] in
theorem bipMax_lower {G : SimpleGraph V} {S : Finset V} (hS : TwoColor G S) :
    S.card ≤ bipMax G := by
  classical
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    bipartite_iff_twoColor.mpr hS⟩

def leafAttachment (D : Finset V) (T : SimpleGraph (↑D : Set V))
    (p : V → (↑D : Set V)) : SimpleGraph V where
  Adj x y := (∃ (hx : x ∈ D) (hy : y ∈ D), T.Adj ⟨x,hx⟩ ⟨y,hy⟩) ∨
    (x ∉ D ∧ (p x).val = y) ∨ (y ∉ D ∧ (p y).val = x)
  symm := by
    intro x y he
    rcases he with ⟨hx,hy,ht⟩ | ⟨hx,hp⟩ | ⟨hy,hp⟩
    · exact Or.inl ⟨hy,hx,ht.symm⟩
    · exact Or.inr (Or.inr ⟨hx,hp⟩)
    · exact Or.inr (Or.inl ⟨hy,hp⟩)
  loopless := by
    intro x he
    rcases he with ⟨hx,_,ht⟩ | ⟨hx,hp⟩ | ⟨hx,hp⟩
    · exact T.loopless ⟨x,hx⟩ ht
    · exact hx (hp ▸ (p x).2)
    · exact hx (hp ▸ (p x).2)

omit [Fintype V] [DecidableEq V] in
theorem leafAttachment_outside {D : Finset V} {T : SimpleGraph (↑D : Set V)}
    {p : V → (↑D : Set V)} {x y : V} (hx : x ∉ D) :
    (leafAttachment D T p).Adj x y ↔ (p x).val = y := by
  constructor
  · rintro (⟨hx',_,_⟩ | ⟨_,hp⟩ | ⟨_,hp⟩)
    · exact False.elim (hx hx')
    · exact hp
    · exact False.elim (hx (hp ▸ (p y).2))
  · intro hp
    exact Or.inr (Or.inl ⟨hx,hp⟩)

omit [Fintype V] [DecidableEq V] in
theorem leafAttachment_le {D : Finset V} {G : SimpleGraph V}
    {T : SimpleGraph (↑D : Set V)} (hT : T ≤ G.induce (↑D : Set V)) {p : V → (↑D : Set V)}
    (hp : ∀ x ∉ D, G.Adj x (p x).val) : leafAttachment D T p ≤ G := by
  intro x y he
  rcases he with ⟨_,_,ht⟩ | ⟨hx,he⟩ | ⟨hy,he⟩
  · exact hT ht
  · exact he ▸ hp x hx
  · exact he ▸ (hp y hy).symm

omit [Fintype V] [DecidableEq V] in
theorem leafAttachment_connected {D : Finset V} {T : SimpleGraph (↑D : Set V)}
    (hT : T.Connected) (p : V → (↑D : Set V)) : (leafAttachment D T p).Connected := by
  obtain ⟨a⟩ := hT.nonempty
  let T' := leafAttachment D T p
  let f : T →g T' := ⟨Subtype.val,fun {x y} h => Or.inl ⟨x.2,y.2,h⟩⟩
  have hreach (x : V) : T'.Reachable x a.val := by
    classical
    by_cases hx : x ∈ D
    · exact (hT.preconnected ⟨x,hx⟩ a).map f
    · have hxp : T'.Adj x (p x).val := (leafAttachment_outside hx).mpr rfl
      exact hxp.reachable.trans ((hT.preconnected (p x) a).map f)
  exact (SimpleGraph.connected_iff T').mpr
    ⟨fun x y => (hreach x).trans (hreach y).symm,⟨a.val⟩⟩

omit [DecidableEq V] in
theorem leafAttachment_tree {D : Finset V} {T : SimpleGraph (↑D : Set V)}
    (hT : T.IsTree) (p : V → (↑D : Set V)) : (leafAttachment D T p).IsTree := by
  classical
  let T' := leafAttachment D T p
  let O := Finset.univ \ D
  let A := T.edgeFinset.image (Sym2.map Subtype.val)
  let B := O.attach.image (fun x => s(x.val,(p x.val).val))
  have hSub : T'.edgeFinset ⊆ A ∪ B := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y he
    have hadj := (T'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
    rcases hadj with ⟨hx,hy,ht⟩ | ⟨hx,hp⟩ | ⟨hy,hp⟩
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨s(⟨x,hx⟩,⟨y,hy⟩),
        SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr ht),rfl⟩
    · apply Finset.mem_union_right
      have hxo : x ∈ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
      exact Finset.mem_image.mpr ⟨⟨x,hxo⟩,Finset.mem_attach _ _,by rw [hp]⟩
    · apply Finset.mem_union_right
      have hyo : y ∈ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hy⟩
      exact Finset.mem_image.mpr ⟨⟨y,hyo⟩,Finset.mem_attach _ _,
        Sym2.eq_iff.mpr (Or.inr ⟨rfl,hp⟩)⟩
  have hA : A.card ≤ T.edgeFinset.card := Finset.card_image_le
  have hB : B.card ≤ O.card := by
    have hh : B.card ≤ O.attach.card := Finset.card_image_le
    simpa only [Finset.card_attach] using hh
  have hO : O.card = Fintype.card V - D.card := by
    simp [O,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hUpper := (Finset.card_le_card hSub).trans (Finset.card_union_le A B)
  have hD : D.card ≤ Fintype.card V := by simpa using Finset.card_le_card (Finset.subset_univ D)
  have hEdge := hT.card_edgeFinset
  have hDCard : Fintype.card (↑D : Set V) = D.card := by
    let e : (↑D : Set V) ≃ {x // x ∈ D} :=
      ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.val,x.property⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_coe D)
  rw [hDCard] at hEdge
  have hC : T'.Connected := leafAttachment_connected hT.isConnected p
  have hLower := hC.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at hLower
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hC,?_⟩
  simp only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  change T'.edgeFinset.card + 1 = Fintype.card V
  omega

omit [DecidableEq V] in
theorem leafAttachment_count {D : Finset V} {T : SimpleGraph (↑D : Set V)}
    (p : V → (↑D : Set V)) :
    Fintype.card V - D.card ≤ leafCount (leafAttachment D T p) := by
  classical
  let T' := leafAttachment D T p
  have hSub : Finset.univ \ D ⊆ Finset.univ.filter (fun v => degreeOn T' Finset.univ v = 1) := by
    intro x hx
    have hxo := (Finset.mem_sdiff.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hEq : Finset.univ.filter (T'.Adj x) = {(p x).val} := by
      ext y
      simp [T',leafAttachment_outside hxo,eq_comm]
    unfold degreeOn
    rw [hEq,Finset.card_singleton]
  simpa [leafCount,T',Finset.card_sdiff_of_subset (Finset.subset_univ _)] using Finset.card_le_card hSub

omit [DecidableEq V] in
theorem leafMax_lower {G T : SimpleGraph V} (hT : T ≤ G) (ht : T.IsTree) :
    leafCount T ≤ leafMax G := by
  classical
  have hb : leafCount T ≤ Fintype.card V := by
    unfold leafCount
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset V))
      (p := fun v => degreeOn T Finset.univ v = 1)
  apply Finset.le_sup (f := id) (b := leafCount T)
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (by omega),T,hT,ht,rfl⟩

omit [DecidableEq V] in
theorem domination_gives_leaves {G : SimpleGraph V} {D : Finset V}
    (hD : Conn G D) (hCov : ∀ x, Covered G D x) :
    Fintype.card V ≤ leafMax G + D.card := by
  classical
  obtain ⟨T,hT,ht⟩ := hD.exists_isTree_le
  obtain ⟨a,ha⟩ := conn_nonempty hD
  have ex (x : V) (hx : x ∉ D) : ∃ y : (↑D : Set V), G.Adj x y.val := by
    rcases hCov x with h | ⟨y,hy,he⟩
    · exact False.elim (hx h)
    · exact ⟨⟨y,hy⟩,he.symm⟩
  let p (x : V) : (↑D : Set V) := if hx : x ∉ D then Classical.choose (ex x hx) else ⟨a,ha⟩
  have hp (x : V) (hx : x ∉ D) : G.Adj x (p x).val := by
    simpa [p,hx] using Classical.choose_spec (ex x hx)
  have hB := leafMax_lower (leafAttachment_le hT hp) (leafAttachment_tree ht p)
  have hC := leafAttachment_count (T := T) p
  omega

omit [DecidableEq V] in
theorem seeded_extension_numbers {G : SimpleGraph V} (hG : G.Connected) {H S : Finset V} {t : ℕ}
    (hH : (G.induce (↑H : Set V)).IsBipartite) (hS : Conn G S)
    (hCov : ∀ x, Covered G H x → Covered G S x) (hsize : S.card + t ≤ H.card) :
    Fintype.card V + t ≤ leafMax G + bipMax G := by
  classical
  obtain ⟨D,U,hD,hDCov,hU,hBd⟩ :=
    seeded_extension hG (bipartite_iff_twoColor.mp hH) hS hCov hsize
  have hLeaf := domination_gives_leaves hD hDCov
  have hBip := bipMax_lower hU
  omega

omit [DecidableEq V] in
theorem dw_star_bound {G : SimpleGraph V} (hG : G.Connected)
    {v : V} {A : Finset V} (hA : ∀ y ∈ A, G.Adj v y)
    (hInd : ∀ y ∈ A, ∀ z ∈ A, ¬G.Adj y z) :
    Fintype.card V + (A.card+1)/2 ≤ leafMax G + bipMax G := by
  classical
  obtain ⟨D,U,hD,hCov,hU,hBd⟩ := dw_seed_witness hG hA hInd
  have hLeaf := domination_gives_leaves hD hCov
  have hBip := bipMax_lower hU
  omega

omit [DecidableEq V] in
theorem dw4 {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Fintype.card V + 1 ≤ leafMax G + bipMax G := by
  classical
  obtain ⟨v⟩ := hG.nonempty
  obtain ⟨w,hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hG.preconnected v w
  obtain ⟨u,hu,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hvw.symm p
  obtain ⟨D,U,hD,hCov,hU,hBd⟩ := dw_one_witness hG hu
  have hLeaf := domination_gives_leaves hD hCov
  have hBip := bipMax_lower hU
  omega

def NeighborhoodIndependent (G : SimpleGraph V) (v : V) (A : Finset V) : Prop :=
  (∀ y ∈ A, G.Adj v y) ∧ ∀ y ∈ A, ∀ z ∈ A, ¬G.Adj y z

noncomputable def localIndep (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact ((Finset.univ.powerset).filter (NeighborhoodIndependent G v)).sup Finset.card

noncomputable def localIndepMax (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (localIndep G)

omit [DecidableEq V] in
theorem dw5 {G : SimpleGraph V} (hG : G.Connected) :
    Fintype.card V + (localIndepMax G + 1)/2 ≤ leafMax G + bipMax G := by
  classical
  obtain ⟨x⟩ := hG.nonempty
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨x,Finset.mem_univ _⟩ (localIndep G)
  let H := Finset.univ.powerset.filter (NeighborhoodIndependent G v)
  have hEmp : (∅ : Finset V) ∈ H := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp [NeighborhoodIndependent]⟩
  obtain ⟨A,hHA,hA⟩ := Finset.exists_mem_eq_sup H ⟨∅,hEmp⟩ Finset.card
  have hA' : localIndep G v = A.card := hA
  have hStar := (Finset.mem_filter.mp hHA).2
  unfold localIndepMax
  rw [hv,hA']
  exact dw_star_bound hG hStar.1 hStar.2

omit [DecidableEq V] in
theorem only_neighbor_degree_one {G : SimpleGraph V} {x y z : V}
    (hx : degreeOn G Finset.univ x = 1) (hy : G.Adj x y) (hz : G.Adj x z) :
    y = z := by
  classical
  unfold degreeOn at hx
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hx
  have hym : y ∈ Finset.univ.filter (G.Adj x) := by simp [hy]
  have hzm : z ∈ Finset.univ.filter (G.Adj x) := by simp [hz]
  rw [ha] at hym hzm
  exact (Finset.mem_singleton.mp hym).trans (Finset.mem_singleton.mp hzm).symm

omit [DecidableEq V] in
theorem adjacent_leaves_order_le_two {G : SimpleGraph V} (hG : G.Connected) {a b : V}
    (hab : G.Adj a b) (ha : degreeOn G Finset.univ a = 1)
    (hb : degreeOn G Finset.univ b = 1) : Fintype.card V ≤ 2 := by
  classical
  have h : ∀ x : V, x = a ∨ x = b := by
    intro x
    by_contra hn
    obtain ⟨y,z,hy,hz,he⟩ := crossing (hG.preconnected a x) (fun t => t = a ∨ t = b)
      (Or.inl rfl) hn
    rcases hy with rfl | rfl
    · exact hz (Or.inr (only_neighbor_degree_one ha he hab))
    · exact hz (Or.inl (only_neighbor_degree_one hb he hab.symm))
  have hsub : (Finset.univ : Finset V) ⊆ {a,b} := fun x _ => by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h x
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_univ,Finset.card_pair hab.ne] using hc

omit [Fintype V] [DecidableEq V] in
theorem lift_reachable {G : SimpleGraph V} {S : Finset V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (hb : b ∈ S) (hS : ∀ x ∈ p.support, x ∈ S) :
    (G.induce (↑S : Set V)).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons y z w he q ih =>
    have hz : z ∈ S := hS z (by simp [SimpleGraph.Walk.support_cons])
    have hq (x : V) (hx : x ∈ q.support) : x ∈ S :=
      hS x (by simp [SimpleGraph.Walk.support_cons,hx])
    have hz' : (G.induce (↑S : Set V)).Adj ⟨y,ha⟩ ⟨z,hz⟩ := he
    exact hz'.reachable.trans (ih hz hb hq)

omit [DecidableEq V] in
theorem interior_has_two_neighbors {G : SimpleGraph V} {a b x : V} {p : G.Walk a b}
    (hp : p.IsPath) (hx : x ∈ p.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    degreeOn G Finset.univ x ≠ 1 := by
  obtain ⟨i,hi,hib⟩ := p.mem_support_iff_exists_getVert.mp hx
  have hii : i ≠ 0 := by
    intro h
    subst i
    exact hxa (by simpa using hi.symm)
  have hij : i < p.length := by
    by_contra hn
    have he : i = p.length := by omega
    rw [he, SimpleGraph.Walk.getVert_length] at hi
    exact hxb hi.symm
  have hai : i - 1 + 1 = i := by omega
  have h₁ := p.adj_getVert_succ (i := i-1) (by omega : i-1 < p.length)
  have h₂ := p.adj_getVert_succ (i := i) hij
  rw [hai,hi] at h₁
  rw [hi] at h₂
  intro hdeg
  have hEq := only_neighbor_degree_one hdeg h₁.symm h₂
  have hIdx := hp.getVert_injOn
    (show i-1 ≤ p.length from by omega) (show i+1 ≤ p.length from by omega) hEq
  omega

noncomputable def internals (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => degreeOn G Finset.univ x ≠ 1)

omit [DecidableEq V] in
theorem mem_internals {G : SimpleGraph V} {x : V} :
    x ∈ internals G ↔ degreeOn G Finset.univ x ≠ 1 := by
  classical
  simp [internals]

omit [DecidableEq V] in
theorem internals_connected_dominating {G : SimpleGraph V} (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    Conn G (internals G) ∧ (∀ x, Covered G (internals G) x) := by
  classical
  have hCov (x : V) : Covered G (internals G) x := by
    by_cases hx : x ∈ internals G
    · exact Or.inl hx
    have hd : degreeOn G Finset.univ x = 1 := by simpa [mem_internals] using hx
    obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x
    obtain ⟨p⟩ := hG.preconnected x y
    obtain ⟨z,hz,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hy.symm p
    have hzd : degreeOn G Finset.univ z ≠ 1 := by
      intro h
      have hh := adjacent_leaves_order_le_two hG hz hd h
      omega
    exact Or.inr ⟨z,mem_internals.mpr hzd,hz.symm⟩
  obtain ⟨a⟩ := hG.nonempty
  have hne : (internals G).Nonempty := by
    rcases hCov a with h | ⟨b,hb,_⟩
    · exact ⟨a,h⟩
    · exact ⟨b,hb⟩
  refine ⟨(SimpleGraph.connected_iff _).mpr ⟨?_,?_⟩,hCov⟩
  · intro u v
    obtain ⟨p,hp⟩ := hG.exists_isPath u.val v.val
    apply lift_reachable p u.property v.property
    intro x hx
    by_cases hu : x = u.val
    · exact hu.symm ▸ u.property
    by_cases hv : x = v.val
    · exact hv.symm ▸ v.property
    exact mem_internals.mpr (interior_has_two_neighbors hp hx hu hv)
  · obtain ⟨x,hx⟩ := hne
    exact ⟨⟨x,hx⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem conn_graph_mono {G T : SimpleGraph V} {D : Finset V}
    (hTG : T ≤ G) (hD : Conn T D) : Conn G D := by
  let f : T.induce (↑D : Set V) →g G.induce (↑D : Set V) :=
    ⟨id,fun h => hTG h⟩
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun x y => (hD.preconnected x y).map f,hD.nonempty⟩

omit [DecidableEq V] in
theorem internals_card {G : SimpleGraph V} :
    (internals G).card + leafCount G = Fintype.card V := by
  classical
  unfold internals leafCount
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset V)) (p := fun x => degreeOn G Finset.univ x = 1)
  simpa [Nat.add_comm] using h

omit [DecidableEq V] in
theorem spanning_tree_gives_domination {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) :
    ∃ D, Conn G D ∧ (∀ x, Covered G D x) ∧ D.card + leafCount T = Fintype.card V := by
  obtain ⟨hD,hCov⟩ := internals_connected_dominating hT.isConnected hn
  refine ⟨internals T,conn_graph_mono hTG hD,?_,internals_card⟩
  intro x
  rcases hCov x with h | ⟨y,hy,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨y,hy,hTG he⟩

omit [DecidableEq V] in
theorem leafMax_attained {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = leafMax G := by
  classical
  let S := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k)
  obtain ⟨T,hTG,hTree⟩ := hG.exists_isTree_le
  have hBound : leafCount T ≤ Fintype.card V := by
    unfold leafCount
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset V))
      (p := fun v => degreeOn T Finset.univ v = 1)
  have hMem : leafCount T ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),T,hTG,hTree,rfl⟩
  obtain ⟨k,hk,hEq⟩ := Finset.exists_mem_eq_sup S ⟨_,hMem⟩ id
  obtain ⟨T',hT'G,hT',hT'count⟩ := (Finset.mem_filter.mp hk).2
  exact ⟨T',hT'G,hT',hT'count.trans hEq.symm⟩

omit [DecidableEq V] in
theorem optimal_leaf_tree_gives_domination {G : SimpleGraph V} (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    ∃ D, Conn G D ∧ (∀ x, Covered G D x) ∧ D.card + leafMax G = Fintype.card V := by
  obtain ⟨T,hTG,hT,hEq⟩ := leafMax_attained hG
  rw [← hEq]
  exact spanning_tree_gives_domination hTG hT hn

end Wowii.Proofs.C182.Foundation

namespace Wowii.Proofs.C182
open Wowii.Spec.C182

universe u

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}

variable {Q : Type*} {H : SimpleGraph Q} {f : V → Q}

def chordlessPath {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Fin k → V) : Prop :=
  Function.Injective f ∧
    ∀ i j, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

def throughPair {V : Type*} {k : ℕ} (f : Fin k → V) (a b : V) : Prop :=
  a ∈ Set.range f ∧ b ∈ Set.range f

omit [Fintype V] in
theorem square_lower_bound (hG : G.Connected) (p : (square G).Walk u v) :
    G.dist u v ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    have hs := h.2
    have ht : G.dist a c ≤ G.dist a b + G.dist b c := hG.dist_triangle
    simp only [SimpleGraph.Walk.length_cons]
    omega

omit [Fintype V] in
theorem square_upper_walk (hG : G.Connected) {u v : V} (p : G.Walk u v) :
    ∃ q : (square G).Walk u v, q.length ≤ (p.length + 1) / 2 := by
  generalize hk : p.length = k
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    cases p with
    | nil => exact ⟨.nil, by simp⟩
    | @cons a b c h p =>
      cases p with
      | nil =>
        have ha : (square G).Adj u v := ⟨h.ne, by
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]; omega⟩
        exact ⟨.cons ha .nil, by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at *; omega⟩
      | @cons b d c h₂ r =>
        simp only [SimpleGraph.Walk.length_cons] at hk
        obtain ⟨q, hq⟩ := ih r.length (by omega) r rfl
        by_cases had : u = d
        · subst d
          exact ⟨q, by omega⟩
        · have ha : (square G).Adj u d := ⟨had, by
            have htri : G.dist u d ≤ G.dist u b + G.dist b d := hG.dist_triangle
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr h,
              SimpleGraph.dist_eq_one_iff_adj.mpr h₂] at htri
            omega⟩
          exact ⟨.cons ha q, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

omit [Fintype V] in
theorem square_dist_exact (hG : G.Connected) (u v : V) :
    (square G).dist u v = (G.dist u v + 1) / 2 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := square_upper_walk hG p
  obtain ⟨r, hr⟩ := (show (square G).Reachable u v from ⟨q⟩).exists_walk_length_eq_dist
  have hlo := square_lower_bound hG r
  have hhi := (square G).dist_le q
  omega


omit [Fintype V] in
theorem prefix_dist (hG : G.Connected) {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) (i : ℕ) (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have ha := G.dist_le (p.take i)
  have hb := G.dist_le (p.drop i)
  rw [SimpleGraph.Walk.take_length, min_eq_left hi] at ha
  rw [SimpleGraph.Walk.drop_length] at hb
  have hc : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b :=
    hG.dist_triangle
  omega


theorem ambient_degree_count (hG : G.Connected) (a b : V) :
    degreeOn (square G) Finset.univ a + 1 + (G.dist a b - 2) ≤ Fintype.card V := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  have hv := fun i hi => prefix_dist hG p hp i hi
  let F : Fin (G.dist a b - 2) → V := fun i => p.getVert (i.val + 3)
  have fi : Function.Injective F := by
    intro x y h
    have hx := hv (x.val + 3) (by have := x.isLt; omega)
    have hy := hv (y.val + 3) (by have := y.isLt; omega)
    change p.getVert (x.val + 3) = p.getVert (y.val + 3) at h
    rw [h, hy] at hx
    exact Fin.ext (by omega)
  let S := Finset.univ.filter ((square G).Adj a)
  let U := (Finset.univ : Finset (Fin (G.dist a b - 2))).map ⟨F, fi⟩
  have na : a ∉ S := by simp [S]
  have dc : Disjoint (insert a S) U := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    have hd : G.dist a (F i) = i.val + 3 := hv _ (by have := i.isLt; omega)
    rcases Finset.mem_insert.mp hz with h | h
    · change F i = a at h
      rw [h, SimpleGraph.dist_self] at hd
      omega
    · have hh : G.dist a (F i) ≤ 2 := ((Finset.mem_filter.mp h).2).2
      omega
  have bound : ((insert a S) ∪ U).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint dc, Finset.card_insert_of_notMem na,
    Finset.card_map, Finset.card_univ, Fintype.card_fin] at bound
  exact bound

omit [Fintype V] in
theorem fin_sup_half (S : Finset V) (f : V → ℕ) :
    S.sup (fun x => (f x + 1) / 2) = (S.sup f + 1) / 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    simp only [Finset.sup_insert, ih]
    change max ((f a + 1) / 2) ((s.sup f + 1) / 2) = (max (f a) (s.sup f) + 1) / 2
    simp only [max_def]
    split <;> split <;> omega

theorem square_ecc_exact (hG : G.Connected) (u : V) :
    ecc (square G) u = (ecc G u + 1) / 2 := by
  unfold ecc
  rw [show (square G).dist u = (fun x => (G.dist u x + 1) / 2) from funext (square_dist_exact hG u)]
  exact fin_sup_half _ _

theorem square_diameter_exact (hG : G.Connected) :
    diameter (square G) = (diameter G + 1) / 2 := by
  unfold diameter
  rw [show ecc (square G) = (fun x => (ecc G x + 1) / 2) from funext (square_ecc_exact hG)]
  exact fin_sup_half _ _

theorem square_peripheral_ecc_bounds (hG : G.Connected) (u : V)
    (hu : u ∈ periphery (square G)) :
    ecc G u ≤ diameter G ∧ diameter G ≤ ecc G u + 1 ∧
      (ecc G u < diameter G → diameter G % 2 = 0) := by
  have hh := (Finset.mem_filter.mp hu).2
  rw [square_ecc_exact hG, square_diameter_exact hG] at hh
  have hd : ecc G u ≤ diameter G := Finset.le_sup (Finset.mem_univ u)
  omega

omit [Fintype V] in
theorem degreeOn_mono (G : SimpleGraph V) (S T : Finset V) (h : S ⊆ T) (v : V) :
    degreeOn G S v ≤ degreeOn G T v := by
  classical
  unfold degreeOn
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem induced_from_ambient : ambientStatement.{u} → statement.{u} := by
  intro hav W _ G hn hc
  have hdeg : peripheralDegree G ≤ ambientPeripheralDegree G := by
    classical
    unfold peripheralDegree ambientPeripheralDegree
    refine Finset.sup_le ?_
    intro w hw
    exact (degreeOn_mono _ _ _ (Finset.subset_univ _) _).trans (Finset.le_sup hw)
  exact (Nat.add_le_add_right hdeg _).trans (hav W G hn hc)

theorem ambient_reduction
    (baseline : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      2 ≤ Fintype.card W → H.Connected → Fintype.card W + 1 ≤ leafMax H + bipMax H)
    (nonSelfCenteredGap : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      H.Connected → 4 ≤ diameter H → (∃ x, ecc H x < diameter H) →
      Fintype.card W + 2 ≤ leafMax H + bipMax H) :
    ambientStatement.{u} := by
  intro W _ H hn hc
  classical
  have hv : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have allNonempty : (Finset.univ : Finset W).Nonempty := Finset.univ_nonempty
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ allNonempty (ecc (square H))
  have hp : (periphery (square H)).Nonempty := by
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact hx.symm
  obtain ⟨v, hv', hd⟩ := Finset.exists_mem_eq_sup _ hp (degreeOn (square H) Finset.univ)
  obtain ⟨w, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ allNonempty (H.dist v)
  have he' : ecc H v = H.dist v w := he
  have hdeg := ambient_degree_count hc v w
  have hplain := ambient_degree_count hc v v
  rw [SimpleGraph.dist_self] at hplain
  have hper := square_peripheral_ecc_bounds hc v hv'
  have hbase := baseline W H hn hc
  unfold ambientPeripheralDegree
  rw [hd]
  by_cases hD : diameter H ≤ 2
  · omega
  by_cases hE : ecc H v = diameter H
  · omega
  have hgap := nonSelfCenteredGap W H hc (by omega) ⟨v, by omega⟩
  omega

omit [Fintype V] in
theorem project_blowup_walk
    (hF : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ H.Adj (f x) (f y)))
    {a b : V} (p : G.Walk a b) :
    ∃ q : H.Walk (f a) (f b), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x y z h p ih =>
    obtain ⟨q, hq⟩ := ih
    rcases ((hF x y).mp h).2 with hf | he
    · rw [hf]
      exact ⟨q, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · exact ⟨.cons he q, by simpa using hq⟩

omit [Fintype V] in
theorem lift_blowup_walk
    (hF : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ H.Adj (f x) (f y)))
    (hs : Function.Surjective f)
    {u v : Q} (q : H.Walk u v) :
    ∀ a b : V, f a = u → f b = v → q.length > 0 →
      ∃ p : G.Walk a b, p.length = q.length := by
  induction q with
  | nil => simp
  | @cons x y z h q ih =>
    intro a b ha hb hlen
    cases q with
    | nil =>
      have hed : H.Adj (f a) (f b) := by rwa [ha, hb]
      have e : G.Adj a b := (hF a b).mpr ⟨fun eq => hed.ne (congrArg f eq), Or.inr hed⟩
      exact ⟨.cons e .nil, by simp⟩
    | @cons y w z h₂ r =>
      obtain ⟨c, hc⟩ := hs y
      obtain ⟨p, hp⟩ := ih c b hc hb (by simp)
      have hed : H.Adj (f a) (f c) := by rwa [ha, hc]
      have e : G.Adj a c := (hF a c).mpr ⟨fun eq => hed.ne (congrArg f eq), Or.inr hed⟩
      exact ⟨.cons e p, by simp only [SimpleGraph.Walk.length_cons] at hp ⊢; omega⟩

omit [Fintype V] in
theorem blowup_dist_between_fibers
    (hF : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ H.Adj (f x) (f y)))
    (hs : Function.Surjective f) (hG : G.Connected) (a b : V) (hab : f a ≠ f b) :
    G.dist a b = H.dist (f a) (f b) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ := project_blowup_walk hF p
  have hreach : H.Reachable (f a) (f b) := ⟨q⟩
  obtain ⟨r, hr⟩ := hreach.exists_walk_length_eq_dist
  have hpos : r.length > 0 := by
    rw [hr]
    exact Nat.pos_of_ne_zero fun hz => hab (hreach.dist_eq_zero_iff.mp hz)
  obtain ⟨s, hh⟩ := lift_blowup_walk hF hs r a b rfl rfl hpos
  have h1 := G.dist_le s
  have h2 := H.dist_le q
  omega


omit [Fintype V] in
theorem quotientGraph_connected
    (hF : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ H.Adj (f x) (f y)))
    (hs : Function.Surjective f) (hG : G.Connected) :
    H.Connected := by
  have reach : H.Preconnected := by
    intro x y
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    obtain ⟨p⟩ := hG a b
    obtain ⟨q, _⟩ := project_blowup_walk hF p
    exact ⟨q⟩
  obtain ⟨a⟩ := hG.nonempty
  letI : Nonempty Q := ⟨f a⟩
  exact ⟨reach⟩

omit [Fintype V] in
theorem blowup_ecc
    [Fintype V] [Fintype Q] [Nontrivial Q]
    (hF : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ H.Adj (f x) (f y)))
    (hs : Function.Surjective f) (hG : G.Connected) (a : V) :
    ecc G a = ecc H (f a) := by
  have hH := quotientGraph_connected hF hs hG
  obtain ⟨z, hz⟩ := exists_ne (f a)
  have hp : 1 ≤ ecc H (f a) := by
    have hh : H.dist (f a) z ≠ 0 := fun eq => hz ((hH.dist_eq_zero_iff.mp eq).symm)
    exact (Nat.pos_of_ne_zero hh).trans_le (Finset.le_sup (Finset.mem_univ z))
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro b _
    by_cases hf : f a = f b
    · have hab : G.dist a b ≤ 1 := by
        by_cases he : a = b
        · rw [he, SimpleGraph.dist_self]; omega
        · have hd : G.Adj a b := (hF a b).2 ⟨he, Or.inl hf⟩
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hd]
      exact hab.trans hp
    · rw [blowup_dist_between_fibers hF hs hG a b hf]
      exact Finset.le_sup (Finset.mem_univ (f b))
  · apply Finset.sup_le
    intro z _
    obtain ⟨b, rfl⟩ := hs z
    by_cases hf : f a = f b
    · rw [← hf, SimpleGraph.dist_self]
      exact Nat.zero_le _
    · rw [← blowup_dist_between_fibers hF hs hG a b hf]
      exact Finset.le_sup (Finset.mem_univ b)


theorem cyclic_shift_dist_le (k : ℕ) (d x y : Fin (k + 2)) :
    (SimpleGraph.cycleGraph (k + 2)).dist (x + d) (y + d) ≤
      (SimpleGraph.cycleGraph (k + 2)).dist x y := by
  let C := SimpleGraph.cycleGraph (k + 2)
  let F : C →g C :=
    { toFun := fun x => x + d
      map_rel' := by
        intro a b h
        simpa only [C, SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub] using h }
  have hC : C.Connected := SimpleGraph.cycleGraph_connected
  obtain ⟨p, hp⟩ := hC.exists_walk_length_eq_dist x y
  simpa only [SimpleGraph.Walk.length_map, hp] using C.dist_le (p.map F)

theorem cycle_ecc_le (k : ℕ) (a b : Fin (k + 2)) :
    ecc (SimpleGraph.cycleGraph (k + 2)) b ≤ ecc (SimpleGraph.cycleGraph (k + 2)) a := by
  apply Finset.sup_le
  intro z hz
  let d := b - a
  have h1 : a + d = b := by dsimp [d]; abel
  have h2 : (z - d) + d = z := sub_add_cancel z d
  have h3 := cyclic_shift_dist_le k d a (z - d)
  rw [h1, h2] at h3
  exact h3.trans (Finset.le_sup (Finset.mem_univ _))

theorem cycle_adj_iff_neighbors (k : ℕ) (a b : Fin (k + 2)) :
    (SimpleGraph.cycleGraph (k + 2)).Adj a b ↔ neighboringIndices a b := by
  rw [SimpleGraph.cycleGraph_adj]
  have ha : (a.val + 1) % (k + 2) = b.val ↔ a + 1 = b := by
    rw [Fin.ext_iff, Fin.val_add]
    simp
  have hb : (b.val + 1) % (k + 2) = a.val ↔ b + 1 = a := by
    rw [Fin.ext_iff, Fin.val_add]
    simp
  unfold neighboringIndices
  rw [ha, hb, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  constructor
  · rintro (h | h)
    · exact Or.inr (by simpa [add_comm] using h.symm)
    · exact Or.inl (by simpa [add_comm] using h.symm)
  · rintro (h | h)
    · exact Or.inr (by simpa [add_comm] using h.symm)
    · exact Or.inl (by simpa [add_comm] using h.symm)

omit [Fintype V] in
theorem long_odd_blowup_ecc_eq_diam [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (h : isLongOddCliqueBlowup G) (a : V) : ecc G a = diameter G := by
  obtain ⟨m, hm, _, f, hs, hf⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hF : ∀ x y, G.Adj x y ↔
      x ≠ y ∧ (f x = f y ∨ (SimpleGraph.cycleGraph (k + 2)).Adj (f x) (f y)) := by
    intro x y
    rw [cycle_adj_iff_neighbors]
    exact hf x y
  apply le_antisymm
  · exact Finset.le_sup (Finset.mem_univ a)
  · apply Finset.sup_le
    intro b _
    rw [blowup_ecc hF hs hG a, blowup_ecc hF hs hG b]
    exact cycle_ecc_le k (f a) (f b)

omit [Fintype V] in
theorem ambient_size_certificate [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hD : 4 ≤ diameter G) : 2 ≤ Fintype.card V := by
  classical
  letI : Nonempty V := hG.nonempty
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ hne (ecc G)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup Finset.univ hne (G.dist a)
  have hd : diameter G = G.dist a b := ha.trans hb
  have hc := ambient_degree_count hG a b
  omega

theorem ambient_from_baseline_and_classification
    (baseline : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      2 ≤ Fintype.card W → H.Connected → Fintype.card W + 1 ≤ leafMax H + bipMax H)
    (forward : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      H.Connected → 4 ≤ diameter H → leafMax H + bipMax H = Fintype.card W + 1 →
      isLongOddCliqueBlowup H) :
    ambientStatement.{u} := by
  apply ambient_reduction baseline
  intro W _ H hH hD h
  have hc := (ambient_size_certificate hH hD)
  have hbase := baseline W H hc hH
  by_contra! hlt
  have he : leafMax H + bipMax H = Fintype.card W + 1 := by omega
  obtain ⟨a, ha⟩ := h
  have eq := long_odd_blowup_ecc_eq_diam hH (forward W H hH hD he) a
  omega

omit [Fintype V] in
theorem segment_dist_of_geodesic (hG : G.Connected) {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hpi := prefix_dist hG p hp i (hij.trans hj)
  have hpj := prefix_dist hG p hp j hj
  have htri : G.dist a (p.getVert j) ≤
      G.dist a (p.getVert i) + G.dist (p.getVert i) (p.getVert j) := hG.dist_triangle
  let w := (p.drop i).take (j - i)
  have hlen : w.length = j - i := by
    dsimp only [w]
    rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length, min_eq_left (by omega)]
  have he : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [SimpleGraph.Walk.drop_getVert, show i + (j-i) = j by omega]
  have hle := G.dist_le w
  change G.dist (p.getVert i) ((p.drop i).getVert (j - i)) ≤ w.length at hle
  rw [hlen, he] at hle
  omega

omit [Fintype V] in
theorem exists_induced_path_of_diam_pair (hG : G.Connected) (a b : V) :
    ∃ f : Fin (G.dist a b + 1) → V, Function.Injective f ∧
      (∃ i, f i = a) ∧ (∃ i, f i = b) ∧
      (∀ i j, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  let f : Fin (G.dist a b + 1) → V := fun i => p.getVert i.val
  refine ⟨f, ?_, ⟨⟨0, by omega⟩, p.getVert_zero⟩,
    ⟨⟨p.length, by omega⟩, p.getVert_length⟩, ?_⟩
  · intro i j he
    apply Fin.ext
    change p.getVert i.val = p.getVert j.val at he
    have hi : i.val ≤ p.length := by have := i.isLt; omega
    have hj : j.val ≤ p.length := by have := j.isLt; omega
    have hdi := prefix_dist hG p hp i.val hi
    have hdj := prefix_dist hG p hp j.val hj
    rw [he, hdj] at hdi
    exact hdi.symm
  · intro i j
    change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
    rw [← SimpleGraph.dist_eq_one_iff_adj]
    have hi : i.val ≤ p.length := by have := i.isLt; omega
    have hj : j.val ≤ p.length := by have := j.isLt; omega
    rcases le_total i.val j.val with h | h
    · rw [segment_dist_of_geodesic hG p hp i.val j.val h hj]
      omega
    · rw [SimpleGraph.dist_comm, segment_dist_of_geodesic hG p hp j.val i.val h hi]
      omega

theorem longest_induced_path_through (hG : G.Connected) (a b : V) :
    ∃ (k : ℕ) (f : Fin k → V), chordlessPath G f ∧ throughPair f a b ∧
      G.dist a b + 1 ≤ k ∧
      ∀ (l : ℕ) (g : Fin l → V), chordlessPath G g → throughPair g a b → l ≤ k := by
  classical
  let T := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ f : Fin k → V, chordlessPath G f ∧ throughPair f a b)
  have mem {l : ℕ} (g : Fin l → V) (hg : chordlessPath G g) (hpair : throughPair g a b) :
      l ∈ T := by
    have hl := Fintype.card_le_of_injective g hg.1
    rw [Fintype.card_fin] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨g,hg,hpair⟩⟩
  obtain ⟨f, hf, ha, hb, hedge⟩ := exists_induced_path_of_diam_pair hG a b
  have hn : (G.dist a b + 1) ∈ T := mem f ⟨hf,hedge⟩ ⟨ha,hb⟩
  obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup T ⟨_,hn⟩ id
  obtain ⟨g, hg, hp⟩ := (Finset.mem_filter.mp hk).2
  have bound {l : ℕ} (hl : l ∈ T) : l ≤ k := by
    change T.sup id = k at hsup
    rw [← hsup]
    exact Finset.le_sup (f := id) hl
  exact ⟨k,g,hg,hp,bound hn,fun _ u hu hpu => bound (mem u hu hpu)⟩

omit [Fintype V] in
theorem prepend_chordless {k : ℕ} {f : Fin k → V} (hf : chordlessPath G f)
    {z : V} (hz : z ∉ Set.range f) (hzi : ∀ i, G.Adj z (f i) ↔ i.val = 0) :
    chordlessPath G (Fin.cases z f) := by
  constructor
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp
    · intro h
      exact False.elim (hz ⟨_,h.symm⟩)
    · intro h
      exact False.elim (hz ⟨_,h⟩)
    · intro h
      exact congrArg Fin.succ (hf.1 h)
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp
    · simp only [Fin.cases_zero, Fin.cases_succ, hzi, Fin.val_zero, Fin.val_succ]
      omega
    · rw [G.adj_comm]
      simp only [Fin.cases_zero, Fin.cases_succ, hzi, Fin.val_zero, Fin.val_succ]
      omega
    · simp only [Fin.cases_succ, Fin.val_succ, hf.2]
      omega

omit [Fintype V] in
theorem longest_path_no_one_sided_attachment {k : ℕ} {f : Fin k → V} {a b z : V}
    (hf : chordlessPath G f) (hp : throughPair f a b)
    (hmax : ∀ l (g : Fin l → V), chordlessPath G g → throughPair g a b → l ≤ k)
    (hz : z ∉ Set.range f) :
    ¬ (∀ i, G.Adj z (f i) ↔ i.val = 0) := by
  intro hzi
  have hh := prepend_chordless hf hz hzi
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hp
  have hg : throughPair (Fin.cases z f) a b := ⟨⟨i.succ,hi⟩,⟨j.succ,hj⟩⟩
  have hle := hmax (k + 1) _ hh hg
  omega

omit [Fintype V] in
theorem reverse_chordless {k : ℕ} {f : Fin k → V} (hf : chordlessPath G f) :
    chordlessPath G (fun i => f i.rev) := by
  constructor
  · intro i j h
    have h' := hf.1 h
    simpa using congrArg Fin.rev h'
  · intro i j
    rw [hf.2]
    simp only [Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega

omit [Fintype V] in
theorem longest_path_no_last_only {k : ℕ} {f : Fin k → V} {a b z : V}
    (hf : chordlessPath G f) (hp : throughPair f a b)
    (hmax : ∀ l (g : Fin l → V), chordlessPath G g → throughPair g a b → l ≤ k)
    (hz : z ∉ Set.range f) :
    ¬ (∀ i, G.Adj z (f i) ↔ i.val + 1 = k) := by
  intro h
  have hp' : throughPair (fun i => f i.rev) a b := by
    rcases hp with ⟨⟨i, hi⟩, ⟨j,hj⟩⟩
    exact ⟨⟨i.rev, by simpa using hi⟩, ⟨j.rev, by simpa using hj⟩⟩
  have hz' : z ∉ Set.range (fun (i : Fin k) => f i.rev) := by
    rintro ⟨i, hi⟩
    exact hz ⟨i.rev,hi⟩
  exact longest_path_no_one_sided_attachment (reverse_chordless hf) hp' hmax hz' (by
    intro i
    rw [h i.rev, Fin.val_rev]
    have hi := i.isLt
    omega)

omit [Fintype V] in
theorem longest_path_end_attachment {k : ℕ} {f : Fin k → V} {a b z : V}
    (hf : chordlessPath G f) (hp : throughPair f a b)
    (hmax : ∀ l (g : Fin l → V), chordlessPath G g → throughPair g a b → l ≤ k)
    (hz : z ∉ Set.range f)
    (hneigh : ∃ i, G.Adj z (f i))
    (hends : ∀ i, G.Adj z (f i) → i.val = 0 ∨ i.val + 1 = k) :
    ∀ i, G.Adj z (f i) ↔ i.val = 0 ∨ i.val + 1 = k := by
  have hfirst : ∃ i : Fin k, i.val = 0 ∧ G.Adj z (f i) := by
    by_contra! ha
    apply longest_path_no_last_only hf hp hmax hz
    intro j
    constructor
    · intro h
      exact (hends j h).resolve_left (fun hj => ha j hj h)
    · intro h
      obtain ⟨i,hi⟩ := hneigh
      have hvi := (hends i hi).resolve_left (fun h0 => ha i h0 hi)
      have e : j = i := Fin.ext (by omega)
      rwa [e]
  have hlast : ∃ i : Fin k, i.val + 1 = k ∧ G.Adj z (f i) := by
    by_contra! ha
    apply longest_path_no_one_sided_attachment hf hp hmax hz
    intro j
    constructor
    · intro h
      exact (hends j h).resolve_right (fun hj => ha j hj h)
    · intro h
      obtain ⟨i,hi⟩ := hneigh
      have hvi := (hends i hi).resolve_right (fun h0 => ha i h0 hi)
      have e : j = i := Fin.ext (by omega)
      rwa [e]
  intro j
  refine ⟨hends j, ?_⟩
  rintro (h|h)
  · obtain ⟨i,hi,hN⟩ := hfirst
    have e : j = i := Fin.ext (by omega)
    rwa [e]
  · obtain ⟨i,hi,hN⟩ := hlast
    have e : j = i := Fin.ext (by omega)
    rwa [e]

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182 Foundation

noncomputable def pathRange {V : Type*} {k : ℕ} (f : Fin k → V) : Finset V := by
  classical exact Finset.univ.image f

noncomputable def pathInterior {V : Type*} {k : ℕ} (f : Fin k → V) : Finset V := by
  classical exact (Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val + 1 < k)).image f

theorem mem_pathRange {V : Type*} {k : ℕ} (f : Fin k → V) (x : V) :
    x ∈ pathRange f ↔ ∃ i, f i = x := by
  classical
  simp [pathRange]

theorem mem_pathInterior {V : Type*} {k : ℕ} (f : Fin k → V) (x : V) :
    x ∈ pathInterior f ↔ ∃ i, (0 < i.val ∧ i.val + 1 < k) ∧ f i = x := by
  classical
  simp [pathInterior]

theorem pathRange_twoColor {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : chordlessPath G f) : TwoColor G (pathRange f) := by
  classical
  refine ⟨fun x => if h : ∃ i, f i = x then decide (h.choose.val % 2 = 0) else false, ?_⟩
  intro x y hx hy he
  have hx' := (mem_pathRange f x).mp hx
  have hy' := (mem_pathRange f y).mp hy
  have he₁ : G.Adj (f hx'.choose) (f hy'.choose) := by
    rw [hx'.choose_spec, hy'.choose_spec]
    exact he
  have he' := (hf.2 hx'.choose hy'.choose).mp he₁
  dsimp only
  rw [dif_pos hx', dif_pos hy']
  rcases he' with he' | he' <;>
    by_cases hi : hx'.choose.val % 2 = 0 <;>
    by_cases hj : hy'.choose.val % 2 = 0 <;>
    simp [hi, hj] <;> omega

theorem pathInterior_connected {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : chordlessPath G f) (hk : 3 ≤ k) : Conn G (pathInterior f) := by
  classical
  let S := pathInterior f
  let p (i : ℕ) (hi : 0 < i ∧ i + 1 < k) : (↑S : Set V) :=
    ⟨f ⟨i, by omega⟩, (mem_pathInterior f _).mpr ⟨_, hi, rfl⟩⟩
  have base : 0 < (1 : ℕ) ∧ 1 + 1 < k := by omega
  have connect (i : ℕ) (hi : 0 < i ∧ i + 1 < k) :
      (G.induce (↑S : Set V)).Reachable (p 1 base) (p i hi) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : i = 0
      · subst i
        exact SimpleGraph.Reachable.rfl
      · have hi' : 0 < i ∧ i + 1 < k := by omega
        have e : (G.induce (↑S : Set V)).Adj (p i hi') (p (i+1) hi) :=
          (hf.2 _ _).mpr (Or.inl rfl)
        exact (ih hi').trans e.reachable
  refine (SimpleGraph.connected_iff _).mpr ⟨?_,⟨p 1 base⟩⟩
  intro x y
  obtain ⟨i,hi,hx⟩ := (mem_pathInterior f x.val).mp x.property
  obtain ⟨j,hj,hy⟩ := (mem_pathInterior f y.val).mp y.property
  have ex : p i.val hi = x := Subtype.ext hx
  have ey : p j.val hj = y := Subtype.ext hy
  rw [← ex, ← ey]
  exact (connect i.val hi).symm.trans (connect j.val hj)

theorem pathInterior_saves_two {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : chordlessPath G f) (hk : 3 ≤ k) :
    (pathInterior f).card + 2 ≤ (pathRange f).card := by
  classical
  let a := f ⟨0, by omega⟩
  let b := f ⟨k-1, by omega⟩
  have ha : a ∉ pathInterior f := by
    intro hm
    obtain ⟨i,hi,he⟩ := (mem_pathInterior f a).mp hm
    have hv := congrArg Fin.val (hf.1 he)
    change i.val = 0 at hv
    omega
  have hb : b ∉ pathInterior f := by
    intro hm
    obtain ⟨i,hi,he⟩ := (mem_pathInterior f b).mp hm
    have hv := congrArg Fin.val (hf.1 he)
    change i.val = k-1 at hv
    omega
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val (hf.1 h)
    change 0 = k-1 at hv
    omega
  have hincl : insert a (insert b (pathInterior f)) ⊆ pathRange f := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact (mem_pathRange f _).mpr ⟨_,rfl⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact (mem_pathRange f _).mpr ⟨_,rfl⟩
    obtain ⟨i,_,he⟩ := (mem_pathInterior f _).mp h
    exact (mem_pathRange f _).mpr ⟨i,he⟩
  have hc := Finset.card_le_card hincl
  rw [Finset.card_insert_of_notMem (by simp [hab,ha]),
    Finset.card_insert_of_notMem hb] at hc
  omega

theorem path_range_covered_by_interior {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : Fin k → V} (hf : chordlessPath G f) (hk : 3 ≤ k) (i : Fin k) :
    Covered G (pathInterior f) (f i) := by
  classical
  by_cases hi : 0 < i.val ∧ i.val + 1 < k
  · exact Or.inl ((mem_pathInterior f _).mpr ⟨i,hi,rfl⟩)
  · let j : Fin k := ⟨if i.val = 0 then 1 else k-2, by split <;> omega⟩
    have hj : 0 < j.val ∧ j.val + 1 < k := by
      dsimp [j]
      split <;> omega
    refine Or.inr ⟨f j, (mem_pathInterior f _).mpr ⟨j,hj,rfl⟩, (hf.2 _ _).mpr ?_⟩
    dsimp [j]
    split <;> omega

theorem equality_longest_path_closes {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    {k : ℕ} {f : Fin k → V} {a b : V}
    (hf : chordlessPath G f) (hp : throughPair f a b) (hk : 3 ≤ k)
    (hmax : ∀ l (g : Fin l → V), chordlessPath G g → throughPair g a b → l ≤ k) :
    ∃ z ∉ Set.range f, ∀ i, G.Adj z (f i) ↔ i.val = 0 ∨ i.val + 1 = k := by
  classical
  have hn : ¬ ∀ z, Covered G (pathRange f) z → Covered G (pathInterior f) z := by
    intro h
    have hsave := seeded_extension_numbers hG
      (bipartite_iff_twoColor.mpr (pathRange_twoColor hf)) (pathInterior_connected hf hk)
      h (pathInterior_saves_two hf hk)
    omega
  push_neg at hn
  obtain ⟨z,hz,hnot⟩ := hn
  have hz' : z ∉ Set.range f := by
    rintro ⟨i,rfl⟩
    exact hnot (path_range_covered_by_interior hf hk i)
  have hneigh : ∃ i, G.Adj z (f i) := by
    rcases hz with hi | ⟨y,hy,he⟩
    · exact False.elim (hz' ((mem_pathRange f z).mp hi))
    · obtain ⟨i,rfl⟩ := (mem_pathRange f y).mp hy
      exact ⟨i,he.symm⟩
  have hends (i) (hi : G.Adj z (f i)) : i.val = 0 ∨ i.val + 1 = k := by
    by_contra! h
    exact hnot (Or.inr ⟨f i,(mem_pathInterior f _).mpr ⟨i,by omega,rfl⟩,hi.symm⟩)
  exact ⟨z,hz',longest_path_end_attachment hf hp hmax hz' hneigh hends⟩

theorem fin_mod_succ_cases {m : ℕ} (i j : Fin m) :
    (i.val + 1) % m = j.val ↔ i.val + 1 = j.val ∨ (i.val + 1 = m ∧ j.val = 0) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have e : i.val + 1 = m := by omega
    rw [e,Nat.mod_self]
    omega

theorem close_chordless_path {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : Fin k → V} {z : V} (hf : chordlessPath G f) (hk : 3 ≤ k)
    (hz : z ∉ Set.range f) (he : ∀ i, G.Adj z (f i) ↔ i.val = 0 ∨ i.val + 1 = k) :
    Function.Injective (Fin.cases z f) ∧
    ∀ i j, G.Adj (Fin.cases z f i) (Fin.cases z f j) ↔ neighboringIndices i j := by
  constructor
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp
    · intro h
      exact False.elim (hz ⟨_,h.symm⟩)
    · intro h
      exact False.elim (hz ⟨_,h⟩)
    · intro h
      exact congrArg Fin.succ (hf.1 h)
  · intro i j
    unfold neighboringIndices
    simp only [fin_mod_succ_cases]
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp; omega
    · rename_i j
      have hj := j.isLt
      simp only [Fin.cases_zero, Fin.cases_succ, he, Fin.val_zero, Fin.val_succ, zero_add, and_true]
      omega
    · rename_i i
      have hi := i.isLt
      rw [G.adj_comm]
      simp only [Fin.cases_zero, Fin.cases_succ, he, Fin.val_zero, Fin.val_succ, zero_add, and_true]
      omega
    · simp only [Fin.cases_succ, Fin.val_succ, hf.2]
      omega

theorem equality_has_induced_cycle_through_diametral_pair
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1) (a b : V)
    (hD : 4 ≤ G.dist a b) :
    ∃ (k : ℕ) (f : Fin (k+1) → V),
      G.dist a b + 1 ≤ k ∧ throughPair f a b ∧ Function.Injective f ∧
      (∀ i j, G.Adj (f i) (f j) ↔ neighboringIndices i j) := by
  obtain ⟨k,g,hg,hp,hkd,hm⟩ := longest_induced_path_through hG a b
  have hk : 3 ≤ k := by omega
  obtain ⟨z,hz,he⟩ := equality_longest_path_closes hG hEq hg hp hk hm
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hp
  have hp' : throughPair (Fin.cases z g) a b := ⟨⟨i.succ,hi⟩,⟨j.succ,hj⟩⟩
  exact ⟨k,Fin.cases z g,hkd,hp',close_chordless_path hg hk hz he⟩

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182

def RingIndex (m x y : ℕ) : Prop :=
  x + 1 = y ∨ (x + 1 = m ∧ y = 0) ∨ y + 1 = x ∨ (y + 1 = m ∧ x = 0)

def rotateIndex {m : ℕ} (a i : Fin m) : Fin m :=
  ⟨if a.val + i.val < m then a.val + i.val else a.val + i.val - m, by
    have ha := a.isLt
    have hi := i.isLt
    split <;> omega⟩

def cycleCut {V : Type*} {k : ℕ} (g : Fin (k+1) → V) (i : Fin k) : V :=
  g i.succ

theorem ringIndex_iff {m : ℕ} (i j : Fin m) :
    neighboringIndices i j ↔ RingIndex m i.val j.val := by
  simp only [neighboringIndices, fin_mod_succ_cases, RingIndex]
  tauto

theorem rotateIndex_at_zero {m : ℕ} (a : Fin (m+1)) :
    rotateIndex a 0 = a := by
  apply Fin.ext
  simp [rotateIndex, a.isLt]

theorem rotateIndex_injective {m : ℕ} (a : Fin m) :
    Function.Injective (rotateIndex a) := by
  intro i j h
  have ha := a.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hv := congrArg Fin.val h
  apply Fin.ext
  change (if a.val + i.val < m then a.val + i.val else a.val + i.val - m) =
    (if a.val + j.val < m then a.val + j.val else a.val + j.val - m) at hv
  split_ifs at hv <;> omega

theorem rotateIndex_neighbors {m : ℕ} (a i j : Fin m) :
    neighboringIndices (rotateIndex a i) (rotateIndex a j) ↔ neighboringIndices i j := by
  rw [ringIndex_iff, ringIndex_iff]
  have ha := a.isLt
  have hi := i.isLt
  have hj := j.isLt
  simp only [RingIndex, rotateIndex]
  split_ifs <;> omega

theorem reverseIndex_neighbors {m : ℕ} (i j : Fin m) :
    neighboringIndices i.rev j.rev ↔ neighboringIndices i j := by
  rw [ringIndex_iff, ringIndex_iff]
  have hi := i.isLt
  have hj := j.isLt
  simp only [RingIndex, Fin.val_rev]
  omega

theorem cycleCut_chordless {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j) :
    chordlessPath G (cycleCut g) := by
  refine ⟨fun _ _ h => Fin.succ_injective _ (hg h), ?_⟩
  intro i j
  rw [cycleCut,cycleCut,he,ringIndex_iff]
  simp only [RingIndex, Fin.val_succ]
  omega

theorem cycleCut_pair {V : Type*} {k : ℕ} {g : Fin (k+1) → V} {a b : V}
    (hp : throughPair g a b) (ha : g 0 ≠ a) (hb : g 0 ≠ b) :
    throughPair (cycleCut g) a b := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hp
  constructor
  · induction i using Fin.cases with
    | zero => exact False.elim (ha hi)
    | succ i => exact ⟨i, hi⟩
  · induction j using Fin.cases with
    | zero => exact False.elim (hb hj)
    | succ j => exact ⟨j, hj⟩

theorem cycle_replace_consecutive_attachment {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} {x a b : V}
    (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hp : throughPair g a b) (ha : g 0 ≠ a) (hb : g 0 ≠ b)
    (hx : x ∉ Set.range g)
    (hN : ∀ i, G.Adj x (g i) ↔ i.val = 0 ∨ i.val = 1) :
    ∃ u : Fin (k+1) → V, chordlessPath G u ∧ throughPair u a b := by
  have hx' : x ∉ Set.range (cycleCut g) := by
    rintro ⟨i,hi⟩
    exact hx ⟨i.succ,hi⟩
  have hN' (i : Fin k) : G.Adj x (cycleCut g i) ↔ i.val = 0 := by
    rw [cycleCut,hN]
    simp only [Fin.val_succ]
    omega
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := cycleCut_pair hp ha hb
  have hu : throughPair (Fin.cases x (cycleCut g)) a b := ⟨⟨i.succ,hi⟩,⟨j.succ,hj⟩⟩
  exact ⟨_, prepend_chordless (cycleCut_chordless hg he) hx' hN',hu⟩

theorem rotateIndex_transport_pair {V : Type*} {m : ℕ} {g : Fin m → V} {a b : V}
    (p : Fin m → Fin m) (h : Function.Injective p) (hp : throughPair g a b) :
    throughPair (fun i => g (p i)) a b := by
  have hs := Finite.surjective_of_injective h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hp
  obtain ⟨p₁,rfl⟩ := hs i
  obtain ⟨p₂,rfl⟩ := hs j
  exact ⟨⟨p₁,hi⟩,⟨p₂,hj⟩⟩

theorem ring_attach_through_reindex {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} {x : V} {u v : Fin (k+1)}
    (hN : ∀ i, G.Adj x (g i) ↔ i = u ∨ i = v)
    {p : Fin (k+1) → Fin (k+1)} (hp : Function.Injective p) (hk : 2 ≤ k)
    (hu : p 0 = u) (hv : p ⟨1,by omega⟩ = v) :
    ∀ i, G.Adj x (g (p i)) ↔ i.val = 0 ∨ i.val = 1 := by
  intro i
  rw [hN, ← hu, ← hv]
  constructor
  · rintro (hi | hi)
    · exact Or.inl (congrArg Fin.val (hp hi))
    · exact Or.inr (congrArg Fin.val (hp hi))
  · rintro (hi | hi)
    · exact Or.inl (congrArg p (Fin.ext hi))
    · exact Or.inr (congrArg p (Fin.ext hi))

theorem replace_ring_pair_anywhere {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} {x a b : V} (hk : 2 ≤ k)
    (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hp : throughPair g a b) (hD : 2 ≤ G.dist a b)
    (hx : x ∉ Set.range g)
    {u v : Fin (k+1)} (hedge : (u.val+1) % (k+1) = v.val)
    (hN : ∀ i, G.Adj x (g i) ↔ i = u ∨ i = v) :
    ∃ w : Fin (k+1) → V, chordlessPath G w ∧ throughPair w a b := by
  let p := rotateIndex u
  have hu : p 0 = u := rotateIndex_at_zero u
  have hv : p ⟨1,by omega⟩ = v := by
    apply Fin.ext
    have hu' := u.isLt
    have hv' := v.isLt
    have he' := (fin_mod_succ_cases u v).mp hedge
    change (if u.val + 1 < k+1 then u.val + 1 else u.val + 1 - (k+1)) = v.val
    split <;> omega
  have hAdj : G.Adj (g u) (g v) := (he u v).mpr (Or.inl hedge)
  have hSwap : ∃ (r s : Fin (k+1)) (t : Fin (k+1) → Fin (k+1)),
      Function.Injective t ∧
      (∀ i j, neighboringIndices (t i) (t j) ↔ neighboringIndices i j) ∧
      t 0 = r ∧ t ⟨1,by omega⟩ = s ∧ g r ≠ a ∧ g r ≠ b ∧
      (∀ i, G.Adj x (g i) ↔ i = r ∨ i = s) := by
    by_cases huA : g u = a ∨ g u = b
    · have hvA : g v ≠ a ∧ g v ≠ b := by
        constructor <;> intro h
        · rcases huA with ha|hb
          · exact G.ne_of_adj hAdj (ha.trans h.symm)
          · have h' := SimpleGraph.dist_eq_one_iff_adj.mpr hAdj.symm
            rw [h,hb] at h'
            omega
        · rcases huA with ha|hb
          · have h' := SimpleGraph.dist_eq_one_iff_adj.mpr hAdj
            rw [ha,h] at h'
            omega
          · exact G.ne_of_adj hAdj (hb.trans h.symm)
      let two : Fin (k+1) := ⟨2,by omega⟩
      let t : Fin (k+1) → Fin (k+1) := fun i => p (rotateIndex two i.rev)
      have h0 : rotateIndex two ((0 : Fin (k+1)).rev) = ⟨1,by omega⟩ := by
        apply Fin.ext
        simp only [rotateIndex, Fin.val_rev, Fin.val_zero, two, Fin.val_mk]
        split <;> omega
      have h1 : rotateIndex two ((⟨1,by omega⟩ : Fin (k+1)).rev) = 0 := by
        apply Fin.ext
        simp only [rotateIndex, Fin.val_rev, Fin.val_zero, two, Fin.val_mk]
        split <;> omega
      have ht : Function.Injective t := fun i j e => by
        have h := rotateIndex_injective two (rotateIndex_injective u e)
        simpa using congrArg Fin.rev h
      refine ⟨v,u,t,ht,?_,?_,?_,hvA.1,hvA.2,?_⟩
      · intro i j
        dsimp [t,p]
        simp only [rotateIndex_neighbors, reverseIndex_neighbors]
      · change p (rotateIndex two ((0 : Fin (k+1)).rev)) = v
        rw [h0]
        exact hv
      · change p (rotateIndex two ((⟨1,by omega⟩ : Fin (k+1)).rev)) = u
        rw [h1]
        exact hu
      · intro i
        rw [hN,or_comm]
    · push_neg at huA
      exact ⟨u,v,p,rotateIndex_injective u,rotateIndex_neighbors u,hu,hv,huA.1,huA.2,hN⟩
  obtain ⟨r,s,t,hti,htadj,htr,hts,hra,hrb,hN'⟩ := hSwap
  apply cycle_replace_consecutive_attachment (hg.comp hti)
    (fun i j => (he _ _).trans (htadj i j)) (rotateIndex_transport_pair t hti hp)
  · simpa only [Function.comp_apply,htr] using hra
  · simpa only [Function.comp_apply,htr] using hrb
  · rintro ⟨i,hi⟩
    exact hx ⟨t i,hi⟩
  · exact ring_attach_through_reindex hN' hti hk htr hts

theorem longest_cycle_no_exact_adjacent_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} {x a b : V} (hk : 2 ≤ k)
    (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hp : throughPair g a b) (hD : 2 ≤ G.dist a b)
    (hmax : ∀ l (w : Fin l → V), chordlessPath G w → throughPair w a b → l ≤ k)
    (hx : x ∉ Set.range g)
    {u v : Fin (k+1)} (hedge : neighboringIndices u v) :
    ¬ (∀ i, G.Adj x (g i) ↔ i = u ∨ i = v) := by
  intro hN
  have hLong : ∃ w : Fin (k+1) → V, chordlessPath G w ∧ throughPair w a b := by
    rcases hedge with huv | hvu
    · exact replace_ring_pair_anywhere hk hg he hp hD hx huv hN
    · apply replace_ring_pair_anywhere hk hg he hp hD hx hvu
      intro i
      rw [hN,or_comm]
  obtain ⟨w,hw,hwab⟩ := hLong
  have h := hmax (k+1) w hw hwab
  omega

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182 Foundation

def NoClaw {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃x a b c : V⦄, G.Adj x a → G.Adj x b → G.Adj x c →
    a ≠ b → a ≠ c → b ≠ c →
    ¬G.Adj a b → ¬G.Adj a c → ¬G.Adj b c → False

theorem equality_noClaw {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hEq : leafMax G + bipMax G = Fintype.card V + 1) : NoClaw G := by
  classical
  intro x a b c ha hb hc hab hac hbc hnab hnac hnbc
  let A : Finset V := {a,b,c}
  have hs : ∀ y ∈ A, G.Adj x y := by
    intro y hy
    simp [A] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  have hi : ∀ y ∈ A, ∀ z ∈ A, ¬G.Adj y z := by
    intro y hy z hz
    simp [A] at hy hz
    rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
    all_goals first | exact fun e => e.ne rfl | assumption |
      exact fun e => hnab e.symm | exact fun e => hnac e.symm | exact fun e => hnbc e.symm
  have hcard : A.card = 3 := by simp [A,hab,hac,hbc]
  have h := dw_star_bound hG hs hi
  rw [hcard,hEq] at h
  omega

theorem ring_neighbors_of_zero {k : ℕ} (i : Fin (k+1)) (hk : 3 ≤ k) :
    neighboringIndices 0 i ↔ i.val = 1 ∨ i.val = k := by
  rw [ringIndex_iff]
  have hi := i.isLt
  simp only [RingIndex, Fin.val_zero, zero_add, and_true]
  omega

theorem ring_triangle_free {k : ℕ} (hk : 3 ≤ k) (i j l : Fin (k+1))
    (hij : neighboringIndices i j) (hil : neighboringIndices i l) :
    ¬ neighboringIndices j l := by
  intro hjl
  let f := rotateIndex i
  have hf : Function.Injective f := rotateIndex_injective i
  have hs := Finite.surjective_of_injective hf
  obtain ⟨j',hj'⟩ := hs j
  obtain ⟨l',hl'⟩ := hs l
  have hi' : f 0 = i := rotateIndex_at_zero i
  have transport (a b : Fin (k+1)) (h : neighboringIndices (f a) (f b)) :
      neighboringIndices a b := (rotateIndex_neighbors i a b).mp h
  have ej : neighboringIndices 0 j' := transport _ _ (by rwa [hi',hj'])
  have el : neighboringIndices 0 l' := transport _ _ (by rwa [hi',hl'])
  have h' : RingIndex (k+1) j'.val l'.val :=
    (ringIndex_iff j' l').mp (transport _ _ (by rwa [hj',hl']))
  have hj := (ring_neighbors_of_zero j' hk).mp ej
  have hl := (ring_neighbors_of_zero l' hk).mp el
  unfold RingIndex at h'
  omega

theorem ring_has_nonadjacent_neighbors {k : ℕ} (hk : 3 ≤ k) (i : Fin (k+1)) :
    ∃ j l : Fin (k+1), j ≠ l ∧ i ≠ j ∧ i ≠ l ∧
      neighboringIndices i j ∧ neighboringIndices i l ∧ ¬ neighboringIndices j l := by
  let f := rotateIndex i
  let u : Fin (k+1) := ⟨1,by omega⟩
  let v : Fin (k+1) := ⟨k,by omega⟩
  have hf : Function.Injective f := rotateIndex_injective i
  have hi' : f 0 = i := rotateIndex_at_zero i
  have hu : neighboringIndices 0 u := (ring_neighbors_of_zero u hk).mpr (Or.inl rfl)
  have hv : neighboringIndices 0 v := (ring_neighbors_of_zero v hk).mpr (Or.inr rfl)
  have hj : neighboringIndices (f 0) (f u) := (rotateIndex_neighbors i _ _).mpr hu
  have hl : neighboringIndices (f 0) (f v) := (rotateIndex_neighbors i _ _).mpr hv
  rw [hi'] at hj hl
  have hne (a b : Fin (k+1)) (h : a.val ≠ b.val) : f a ≠ f b :=
    fun e => h (congrArg Fin.val (hf e))
  refine ⟨f u,f v,hne _ _ (by exact Nat.ne_of_lt (by change 1 < k; omega)),?_,?_,
    hj,hl,ring_triangle_free hk _ _ _ hj hl⟩
  · rw [← hi']
    exact hne _ _ (by change (0 : ℕ) ≠ 1; omega)
  · rw [← hi']
    apply hne
    change (0 : ℕ) ≠ k
    omega

theorem no_single_cycle_neighbor {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V}
    (hk : 3 ≤ k) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hc : NoClaw G) {x : V} (hx : x ∉ Set.range g) (i : Fin (k+1)) :
    ¬ (∀ j, G.Adj x (g j) ↔ j = i) := by
  intro h
  obtain ⟨j,l,hjl,hij,hil,hj,hl,hn⟩ := ring_has_nonadjacent_neighbors hk i
  exact hc ((he i j).mpr hj) ((he i l).mpr hl) ((h i).mpr rfl).symm
    (fun e => hjl (hg e)) (fun e => hx ⟨j,e⟩) (fun e => hx ⟨l,e⟩)
    (fun e => hn ((he j l).mp e))
    (fun e => hij.symm ((h j).mp e.symm)) (fun e => hil.symm ((h l).mp e.symm))

theorem outside_has_two_nonadjacent_cycle_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} {a b : V}
    (hk : 3 ≤ k) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hp : throughPair g a b) (hD : 2 ≤ G.dist a b) (hc : NoClaw G)
    (hmax : ∀ l (w : Fin l → V), chordlessPath G w → throughPair w a b → l ≤ k)
    {x : V} (hx : x ∉ Set.range g) (hN : ∃ i, G.Adj x (g i)) :
    ∃ i j, i ≠ j ∧ G.Adj x (g i) ∧ G.Adj x (g j) ∧ ¬G.Adj (g i) (g j) := by
  classical
  by_contra! hNo
  obtain ⟨i,hi⟩ := hN
  have hNext : ∃ j, j ≠ i ∧ G.Adj x (g j) := by
    by_contra! h
    apply no_single_cycle_neighbor hk hg he hc hx i
    intro j
    exact ⟨fun hj => by by_contra e; exact h j e hj, fun hj => hj.symm ▸ hi⟩
  obtain ⟨j,hji,hj⟩ := hNext
  have hij := (he i j).mp (hNo i j hji.symm hi hj)
  have hExact (l : Fin (k+1)) : G.Adj x (g l) ↔ l = i ∨ l = j := by
    constructor
    · intro hl
      by_contra! hn
      have ei := (he i l).mp (hNo i l hn.1.symm hi hl)
      have ej := (he j l).mp (hNo j l hn.2.symm hj hl)
      exact ring_triangle_free hk i j l hij ei ej
    · rintro (rfl|rfl) <;> assumption
  exact longest_cycle_no_exact_adjacent_pair (by omega) hg he hp hD hmax hx hij hExact

theorem cycle_dominates_of_two_nonadjacent {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (g : Fin (k+1) → V) (hG : G.Connected) (hc : NoClaw G)
    (hTwo : ∀ x ∉ Set.range g, (∃ i, G.Adj x (g i)) →
      ∃ i j, g i ≠ g j ∧ G.Adj x (g i) ∧ G.Adj x (g j) ∧ ¬G.Adj (g i) (g j)) :
    ∀ y, Covered G (pathRange g) y := by
  classical
  intro y
  by_contra hy
  have h0 : Covered G (pathRange g) (g 0) := Or.inl ((mem_pathRange g _).mpr ⟨0,rfl⟩)
  obtain ⟨x,z,hx,hz,hxz⟩ := crossing (hG.preconnected (g 0) y)
    (Covered G (pathRange g)) h0 hy
  have hx' : x ∉ Set.range g := by
    rintro ⟨i,hi⟩
    exact hz (Or.inr ⟨x,(mem_pathRange g _).mpr ⟨i,hi⟩,hxz⟩)
  have hN : ∃ i, G.Adj x (g i) := by
    rcases hx with hx | ⟨u,hu,he⟩
    · exact False.elim (hx' ((mem_pathRange g _).mp hx))
    · obtain ⟨i,rfl⟩ := (mem_pathRange g _).mp hu
      exact ⟨i,he.symm⟩
  obtain ⟨i,j,hij,hi,hj,hn⟩ := hTwo x hx' hN
  have noZ (l : Fin (k+1)) : ¬G.Adj (g l) z :=
    fun e => hz (Or.inr ⟨_,(mem_pathRange g _).mpr ⟨l,rfl⟩,e⟩)
  have disZ (l : Fin (k+1)) : g l ≠ z :=
    fun e => hz (Or.inl ((mem_pathRange g _).mpr ⟨l,e⟩))
  exact hc hi hj hxz hij (disZ i) (disZ j) hn (noZ i) (noZ j)

theorem equality_has_dominating_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (a b : V) (hD : 4 ≤ G.dist a b) :
    ∃ (k : ℕ) (g : Fin (k+1) → V), G.dist a b + 1 ≤ k ∧
      throughPair g a b ∧ Function.Injective g ∧
      (∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j) ∧
      (∀ y, Covered G (pathRange g) y) ∧
      ∀ x ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj x (g i) ∧
        G.Adj x (g j) ∧ ¬G.Adj (g i) (g j) := by
  obtain ⟨k,p,hp,hab,hk,hmax⟩ := longest_induced_path_through hG a b
  have hk' : 3 ≤ k := by omega
  obtain ⟨z,hz,he⟩ := equality_longest_path_closes hG hEq hp hab hk' hmax
  let g : Fin (k+1) → V := Fin.cases z p
  obtain ⟨hgi,hge⟩ := close_chordless_path hp hk' hz he
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hab
  have hgab : throughPair g a b := ⟨⟨i.succ,hi⟩,⟨j.succ,hj⟩⟩
  have hc := equality_noClaw hG hEq
  have hTwo x (hx : x ∉ Set.range g) (hN : ∃ i, G.Adj x (g i)) :
      ∃ i j, i ≠ j ∧ G.Adj x (g i) ∧ G.Adj x (g j) ∧ ¬G.Adj (g i) (g j) :=
    outside_has_two_nonadjacent_cycle_neighbors hk' hgi hge hgab (by omega) hc hmax hx hN
  have hDom := cycle_dominates_of_two_nonadjacent g hG hc (by
    intro x hx hN
    obtain ⟨i,j,hij,hi,hj,hn⟩ := hTwo x hx hN
    exact ⟨i,j,fun e => hij (hgi e),hi,hj,hn⟩)
  refine ⟨k,g,hk,hgab,hgi,hge,hDom,?_⟩
  intro x hx
  rcases hDom x with hx' | ⟨v,hv,he⟩
  · exact False.elim (hx ((mem_pathRange g _).mp hx'))
  · obtain ⟨i,rfl⟩ := (mem_pathRange g _).mp hv
    exact hTwo x hx ⟨i,he.symm⟩

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182 Foundation

def cycleTail {V : Type*} {k : ℕ} (g : Fin (k+1) → V) (i : Fin (k-1)) : V :=
  g ⟨i.val+2, by have := i.isLt; omega⟩

theorem pathRange_card {V : Type*} {k : ℕ} {f : Fin k → V} (hf : Function.Injective f) :
    (pathRange f).card = k := by
  classical
  rw [pathRange, Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]

theorem pathRange_connected {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : chordlessPath G f) (hk : 0 < k) : Conn G (pathRange f) := by
  classical
  let p (i : ℕ) (hi : i < k) : (↑(pathRange f) : Set V) :=
    ⟨f ⟨i, hi⟩, (mem_pathRange f _).mpr ⟨_,rfl⟩⟩
  have reach (i : ℕ) (hi : i < k) :
      (G.induce (↑(pathRange f) : Set V)).Reachable (p 0 hk) (p i hi) := by
    induction i with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i ih =>
      have h : i < k := by omega
      have e : (G.induce (↑(pathRange f) : Set V)).Adj (p i h) (p (i+1) hi) :=
        (hf.2 _ _).mpr (Or.inl rfl)
      exact (ih h).trans e.reachable
  refine (SimpleGraph.connected_iff _).mpr ⟨?_,⟨p 0 hk⟩⟩
  intro x y
  obtain ⟨i,hi⟩ := (mem_pathRange f x.val).mp x.property
  obtain ⟨j,hj⟩ := (mem_pathRange f y.val).mp y.property
  have ex : p i.val i.isLt = x := Subtype.ext hi
  have ey : p j.val j.isLt = y := Subtype.ext hj
  rw [← ex, ← ey]
  exact (reach i.val i.isLt).symm.trans (reach j.val j.isLt)

theorem cycleTail_chordless {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j) :
    chordlessPath G (cycleTail g) := by
  refine ⟨?_,?_⟩
  · intro i j h
    have h' := congrArg Fin.val (hg h)
    change i.val + 2 = j.val + 2 at h'
    exact Fin.ext (by omega)
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [cycleTail,cycleTail,he,ringIndex_iff]
    simp only [RingIndex]
    omega

theorem cycleTail_mem_of_index {V : Type*} {k : ℕ} {g : Fin (k+1) → V} (i) (hi : 2 ≤ i.val) :
    g i ∈ pathRange (cycleTail g) := by
  have hi' := i.isLt
  refine (mem_pathRange _ _).mpr ⟨⟨i.val-2,by omega⟩,?_⟩
  unfold cycleTail
  congr 1
  exact Fin.ext (by change i.val-2+2 = i.val; omega)

theorem cycleTail_dominates {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hk : 3 ≤ k)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hN : ∀ x ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj x (g i) ∧
      G.Adj x (g j) ∧ ¬G.Adj (g i) (g j)) :
    ∀ x, Covered G (pathRange (cycleTail g)) x := by
  classical
  intro x
  by_cases hx : x ∈ Set.range g
  · obtain ⟨i,rfl⟩ := hx
    by_cases hi : 2 ≤ i.val
    · exact Or.inl (cycleTail_mem_of_index i hi)
    · by_cases hz : i.val = 0
      · let j : Fin (k+1) := ⟨k,by omega⟩
        refine Or.inr ⟨g j,cycleTail_mem_of_index j (by change 2 ≤ k; omega), (he _ _).mpr ?_⟩
        exact (ringIndex_iff j i).mpr (Or.inr (Or.inl ⟨rfl,hz⟩))
      · let j : Fin (k+1) := ⟨2,by omega⟩
        refine Or.inr ⟨g j,cycleTail_mem_of_index j (by change (2 : ℕ) ≤ 2; omega), (he _ _).mpr ?_⟩
        apply (ringIndex_iff j i).mpr
        exact Or.inr (Or.inr (Or.inl (by change i.val + 1 = 2; omega)))
  · obtain ⟨i,j,hij,hi,hj,hn⟩ := hN x hx
    by_cases h : 2 ≤ i.val
    · exact Or.inr ⟨_,cycleTail_mem_of_index i h,hi.symm⟩
    by_cases h' : 2 ≤ j.val
    · exact Or.inr ⟨_,cycleTail_mem_of_index j h',hj.symm⟩
    have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    exact False.elim (hn ((he i j).mpr ((ringIndex_iff i j).mpr (by unfold RingIndex; omega))))

theorem even_cycle_twoColor {V : Type*} {G : SimpleGraph V} {k : ℕ} {g : Fin (k+1) → V}
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hp : (k+1)%2 = 0) : TwoColor G (pathRange g) := by
  classical
  refine ⟨fun x => if h : ∃ i, g i = x then decide (h.choose.val % 2 = 0) else false, ?_⟩
  intro x y hx hy he'
  have hx' := (mem_pathRange g x).mp hx
  have hy' := (mem_pathRange g y).mp hy
  have he₁ : G.Adj (g hx'.choose) (g hy'.choose) := by rwa [hx'.choose_spec,hy'.choose_spec]
  have hring := (ringIndex_iff hx'.choose hy'.choose).mp ((he _ _).mp he₁)
  dsimp only
  rw [dif_pos hx',dif_pos hy']
  unfold RingIndex at hring
  rcases hring with q | q | q | q <;>
    by_cases hi : hx'.choose.val % 2 = 0 <;>
    by_cases hj : hy'.choose.val % 2 = 0 <;>
    simp [hi, hj] <;> omega

theorem equality_cycle_odd_and_bipMax {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hk : 3 ≤ k) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hN : ∀ x ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj x (g i) ∧
      G.Adj x (g j) ∧ ¬G.Adj (g i) (g j))
    (hEq : leafMax G + bipMax G = Fintype.card V + 1) :
    (k+1)%2 = 1 ∧ bipMax G = k ∧ Fintype.card V = leafMax G + (k-1) := by
  classical
  have hc := cycleTail_chordless hg he
  have ht := domination_gives_leaves (pathRange_connected hc (by omega))
    (cycleTail_dominates hk he hN)
  rw [pathRange_card hc.1] at ht
  have hb := bipMax_lower (pathRange_twoColor (cycleCut_chordless hg he))
  rw [pathRange_card (cycleCut_chordless hg he).1] at hb
  constructor
  · by_contra hx
    have hev : (k+1)%2 = 0 := by omega
    have hb' := bipMax_lower (even_cycle_twoColor he hev)
    rw [pathRange_card hg] at hb'
    omega
  · omega

theorem cycle_dist_from_zero_forward {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hG : G.Connected)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j) (j : Fin (k+1)) :
    G.dist (g 0) (g j) ≤ j.val := by
  have main (i : ℕ) (hi : i < k+1) : G.dist (g 0) (g ⟨i,hi⟩) ≤ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < k+1 := by omega
      have ha : G.Adj (g ⟨i,hi'⟩) (g ⟨i+1,hi⟩) :=
        (he _ _).mpr ((ringIndex_iff _ _).mpr (Or.inl rfl))
      have h := hG.dist_triangle (u := g 0) (v := g ⟨i,hi'⟩) (w := g ⟨i+1,hi⟩)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at h
      exact h.trans (Nat.add_le_add_right (ih hi') 1)
  exact main j.val j.isLt

theorem cycle_dist_from_zero_backward {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hG : G.Connected)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j) (j : Fin (k+1)) :
    G.dist (g 0) (g j) ≤ k+1-j.val := by
  let g' : Fin (k+1) → V := fun i => g i.rev
  have he' (i j) : G.Adj (g' i) (g' j) ↔ neighboringIndices i j :=
    (he _ _).trans (reverseIndex_neighbors i j)
  have hb := cycle_dist_from_zero_forward hG he' j.rev
  have ha : G.Adj (g 0) (g ((0 : Fin (k+1)).rev)) := by
    apply (he _ _).mpr
    apply (ringIndex_iff _ _).mpr
    simp [RingIndex]
  have ht : G.dist (g 0) (g j) ≤
      G.dist (g 0) (g ((0 : Fin (k+1)).rev)) + G.dist (g ((0 : Fin (k+1)).rev)) (g j) :=
    hG.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at ht
  simp only [g',Fin.rev_rev,Fin.val_rev] at hb
  have hj := j.isLt
  omega

theorem cycle_dist_le_half {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hG : G.Connected)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j) (i j : Fin (k+1)) :
    G.dist (g i) (g j) ≤ (k+1)/2 := by
  let r := rotateIndex i
  have h0 : r 0 = i := rotateIndex_at_zero i
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective (rotateIndex_injective i) j
  change r z = j at hz
  let g' : Fin (k+1) → V := fun u => g (r u)
  have he' (u v) : G.Adj (g' u) (g' v) ↔ neighboringIndices u v :=
    (he _ _).trans (rotateIndex_neighbors i u v)
  have hf := cycle_dist_from_zero_forward hG he' z
  have hb := cycle_dist_from_zero_backward hG he' z
  simp only [g',h0,hz] at hf hb
  omega

theorem equality_has_long_odd_dominating_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (a b : V) (hD : 4 ≤ G.dist a b) :
    ∃ (k : ℕ) (g : Fin (k+1) → V), 9 ≤ k+1 ∧ (k+1)%2 = 1 ∧
      throughPair g a b ∧ Function.Injective g ∧
      (∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j) ∧
      bipMax G = k ∧ Fintype.card V = leafMax G + (k-1) ∧
      (∀ y, Covered G (pathRange g) y) ∧
      ∀ x ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj x (g i) ∧
        G.Adj x (g j) ∧ ¬G.Adj (g i) (g j) := by
  obtain ⟨k,g,hk,hp,hi,he,hdom,hN⟩ := equality_has_dominating_cycle hG hEq a b hD
  obtain ⟨hOdd,hB,hL⟩ := equality_cycle_odd_and_bipMax (by omega) hi he hN hEq
  obtain ⟨⟨i,hi'⟩,⟨j,hj'⟩⟩ := hp
  have hd := cycle_dist_le_half hG he i j
  rw [hi',hj'] at hd
  exact ⟨k,g,by omega,hOdd,⟨⟨i,hi'⟩,⟨j,hj'⟩⟩,hi,he,hB,hL,hdom,hN⟩

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182

def ThreeRuns (P : ℕ → Prop) : Prop :=
  (∃ a, ∀ i, P i ↔ i = a ∨ i = a+1 ∨ i = a+2) ∨
  (∃ a, ∀ i, P i ↔ i = a ∨ i = a+1 ∨ i = a+2 ∨ i = a+3) ∨
  (∃ a b, a+3 ≤ b ∧ ∀ i, P i ↔ i = a ∨ i = a+1 ∨ i = b ∨ i = b+1)

theorem linear_attachment_classify (P : ℕ → Prop)
    (hStep : ∀ i, P i → (0 < i ∧ P (i-1)) ∨ P (i+1))
    (hNoThree : ∀ u v w, u+2 ≤ v → v+2 ≤ w → P u → P v → P w → False)
    (hPair : ∃ i j, P i ∧ P j ∧ i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i) : ThreeRuns P := by
  classical
  obtain ⟨i,j,hi,hj,hij,hij',hji'⟩ := hPair
  have hn : ∃ i, P i := ⟨i,hi⟩
  let a := Nat.find hn
  have ha : P a := Nat.find_spec hn
  have hamin (w) : P w → a ≤ w := fun h => Nat.find_min' hn h
  have ha1 : P (a+1) := by
    rcases hStep a ha with ⟨ht,hm⟩ | e
    · have hm' := hamin _ hm
      omega
    · exact e
  have hn' : ∃ i, a+1 < i ∧ P i := by
    by_cases h : a+1 < i
    · exact ⟨i,h,hi⟩
    by_cases h' : a+1 < j
    · exact ⟨j,h',hj⟩
    have he := hamin i hi
    have he' := hamin j hj
    omega
  let b := Nat.find hn'
  have hb : a+1 < b ∧ P b := Nat.find_spec hn'
  have hbmin (w) (h1 : a+1 < w) (h2 : P w) : b ≤ w := Nat.find_min' hn' ⟨h1,h2⟩
  by_cases hba : b = a+2
  · have ha2 : P (a+2) := hba ▸ hb.2
    have hbound (w) (hw : P w) : a ≤ w ∧ w ≤ a+3 := by
      refine ⟨hamin w hw,?_⟩
      by_contra! hn
      exact hNoThree a (a+2) w (by omega) (by omega) ha ha2 hw
    by_cases ha3 : P (a+3)
    · refine Or.inr (Or.inl ⟨a,fun w => ⟨?_,?_⟩⟩)
      · intro hw
        have hw' := hbound w hw
        omega
      · rintro (rfl|rfl|rfl|rfl) <;> assumption
    · refine Or.inl ⟨a,fun w => ⟨?_,?_⟩⟩
      · intro hw
        have hw' := hbound w hw
        have hne : w ≠ a+3 := fun e => ha3 (e ▸ hw)
        omega
      · rintro (rfl|rfl|rfl) <;> assumption
  · have hab : a+3 ≤ b := by have := hb.1; omega
    have hb1 : P (b+1) := by
      rcases hStep b hb.2 with ⟨ht,hm⟩ | e
      · have hm' := hbmin (b-1) (by omega) hm
        omega
      · exact e
    refine Or.inr (Or.inr ⟨a,b,hab,fun w => ⟨?_,?_⟩⟩)
    · intro hw
      have hwmin := hamin w hw
      by_cases hw' : a+1 < w
      · have hwmin' := hbmin w hw' hw
        have hwmax : w ≤ b+1 := by
          by_contra! hwmax
          exact hNoThree a b w (by omega) (by omega) ha hb.2 hw
        omega
      · omega
    · have hb' := hb.2
      rintro (rfl|rfl|rfl|rfl) <;> assumption

theorem outside_attach_no_isolated {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hk : 3 ≤ k) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hc : NoClaw G) {x : V} (hx : x ∉ Set.range g) (i : Fin (k+1))
    (hi : G.Adj x (g i)) :
    ∃ j, neighboringIndices i j ∧ G.Adj x (g j) := by
  by_contra! h
  obtain ⟨j,l,hjl,_,_,hj,hl,hn⟩ := ring_has_nonadjacent_neighbors hk i
  exact hc ((he i j).mpr hj) ((he i l).mpr hl) hi.symm
    (fun e => hjl (hg e)) (fun e => hx ⟨j,e⟩) (fun e => hx ⟨l,e⟩)
    (fun e => hn ((he j l).mp e))
    (fun e => h j hj e.symm) (fun e => h l hl e.symm)

theorem outside_attach_missing_cycle_point {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hk : 8 ≤ k) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hc : NoClaw G) (x : V) : ∃ i, ¬G.Adj x (g i) := by
  by_contra! h
  let i : Fin (k+1) := 0
  let j : Fin (k+1) := ⟨2, by omega⟩
  let l : Fin (k+1) := ⟨4, by omega⟩
  have vi : i.val = 0 := rfl
  have vj : j.val = 2 := rfl
  have vl : l.val = 4 := rfl
  have hn (a b : Fin (k+1)) (hab : a.val + 2 ≤ b.val) (hba : b.val + 2 ≤ (k+1)+a.val) :
      ¬G.Adj (g a) (g b) := by
    intro hab'
    have e := (ringIndex_iff a b).mp ((he a b).mp hab')
    unfold RingIndex at e
    omega
  exact hc (h i) (h j) (h l)
    (fun e => by have e' := congrArg Fin.val (hg e); omega)
    (fun e => by have e' := congrArg Fin.val (hg e); omega)
    (fun e => by have e' := congrArg Fin.val (hg e); omega)
    (hn i j (by omega) (by omega)) (hn i l (by omega) (by omega))
    (hn j l (by omega) (by omega))

theorem nonzero_cycle_adjacency {k : ℕ} (i j : Fin (k+1)) (hi : 0 < i.val)
    (hj : 0 < j.val) :
    neighboringIndices i j ↔ i.val+1 = j.val ∨ j.val+1 = i.val := by
  rw [ringIndex_iff]
  unfold RingIndex
  omega

theorem outside_cycle_neighbor_shapes {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hk : 8 ≤ k) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hc : NoClaw G) {x : V} (hx : x ∉ Set.range g)
    (hPair : ∃ i j, i ≠ j ∧ G.Adj x (g i) ∧ G.Adj x (g j) ∧ ¬G.Adj (g i) (g j)) :
    ∃ o, ThreeRuns (fun s => ∃ i : Fin (k+1), i.val = s ∧ G.Adj x (g (rotateIndex o i))) := by
  obtain ⟨o,ho⟩ := outside_attach_missing_cycle_point hk hg he hc x
  let r := rotateIndex o
  let f : Fin (k+1) → V := fun i => g (r i)
  let P : ℕ → Prop := fun s => ∃ i : Fin (k+1), i.val = s ∧ G.Adj x (f i)
  have hri : Function.Injective r := rotateIndex_injective o
  have hfi : Function.Injective f := hg.comp hri
  have hsurj := Finite.surjective_of_injective hri
  have hfe (i j) : G.Adj (f i) (f j) ↔ neighboringIndices i j :=
    (he _ _).trans (rotateIndex_neighbors o i j)
  have h0 : ¬G.Adj x (f 0) := by
    change ¬G.Adj x (g (r 0))
    rw [show r 0 = o from rotateIndex_at_zero o]
    exact ho
  have hpos (i : Fin (k+1)) (hi : G.Adj x (f i)) : 0 < i.val := by
    by_contra! h
    have e : i = 0 := Fin.ext (by simpa using h)
    exact h0 (e ▸ hi)
  have hx' : x ∉ Set.range f := by
    rintro ⟨i,hi⟩
    exact hx ⟨r i,hi⟩
  refine ⟨o, linear_attachment_classify P ?_ ?_ ?_⟩
  · rintro s ⟨i,hi,hiA⟩
    obtain ⟨j,hj,hjA⟩ := outside_attach_no_isolated (by omega) hfi hfe hc hx' i hiA
    have ip := hpos i hiA
    have jp := hpos j hjA
    rcases (nonzero_cycle_adjacency i j ip jp).mp hj with hp|hp
    · exact Or.inr ⟨j,by omega,hjA⟩
    · exact Or.inl ⟨by omega,j,by omega,hjA⟩
  · rintro u v w huv hvw ⟨i,hi,hiA⟩ ⟨j,hj,hjA⟩ ⟨l,hl,hlA⟩
    have hn (a b : Fin (k+1)) (ha : G.Adj x (f a)) (hb : G.Adj x (f b))
        (hd : a.val+2 ≤ b.val) : ¬G.Adj (f a) (f b) := by
      intro e
      have he' := (nonzero_cycle_adjacency a b (hpos a ha) (hpos b hb)).mp ((hfe _ _).mp e)
      omega
    have hne (a b : Fin (k+1)) (hd : a.val+2 ≤ b.val) : f a ≠ f b := by
      intro e
      have e' := congrArg Fin.val (hfi e)
      omega
    exact hc hiA hjA hlA (hne i j (by omega)) (hne i l (by omega)) (hne j l (by omega))
      (hn i j hiA hjA (by omega)) (hn i l hiA hlA (by omega)) (hn j l hjA hlA (by omega))
  · obtain ⟨i,j,hij,hi,hj,hn⟩ := hPair
    obtain ⟨p,hp⟩ := hsurj i
    obtain ⟨q,hq⟩ := hsurj j
    have hi' : G.Adj x (f p) := by change G.Adj x (g (r p)); rwa [hp]
    have hj' : G.Adj x (f q) := by change G.Adj x (g (r q)); rwa [hq]
    have hn' : ¬G.Adj (f p) (f q) := by change ¬G.Adj (g (r p)) (g (r q)); rwa [hp,hq]
    refine ⟨p.val,q.val,⟨p,rfl,hi'⟩,⟨q,rfl,hj'⟩,?_,?_,?_⟩
    · intro e
      exact hij (hp.symm.trans ((congrArg r (Fin.ext e)).trans hq))
    · intro e
      exact hn' ((hfe _ _).mpr ((nonzero_cycle_adjacency p q (hpos _ hi') (hpos _ hj')).mpr (Or.inl e)))
    · intro e
      exact hn' ((hfe _ _).mpr ((nonzero_cycle_adjacency p q (hpos _ hi') (hpos _ hj')).mpr (Or.inr e)))

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182 Foundation

theorem cycleTail_covers_cycle_range {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hk : 3 ≤ k)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (i : Fin (k+1)) : Covered G (pathRange (cycleTail g)) (g i) := by
  by_cases hi : 2 ≤ i.val
  · exact Or.inl (cycleTail_mem_of_index i hi)
  · by_cases hz : i.val = 0
    · let j : Fin (k+1) := ⟨k,by omega⟩
      refine Or.inr ⟨g j,cycleTail_mem_of_index j (by change 2 ≤ k; omega), (he _ _).mpr ?_⟩
      exact (ringIndex_iff j i).mpr (Or.inr (Or.inl ⟨rfl,hz⟩))
    · let j : Fin (k+1) := ⟨2,by omega⟩
      refine Or.inr ⟨g j,cycleTail_mem_of_index j (by change (2:ℕ) ≤ 2; omega), (he _ _).mpr ?_⟩
      exact (ringIndex_iff j i).mpr (Or.inr (Or.inr (Or.inl (by change i.val + 1 = 2; omega))))

theorem equality_even_cycle_first_edge_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (hk : 3 ≤ k) (hEven : (k+1)%2 = 0) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j) :
    ∃ x ∉ Set.range g, ∀ i, G.Adj x (g i) ↔ i.val = 0 ∨ i.val = 1 := by
  classical
  have hc := cycleTail_chordless hg he
  have hsize : (pathRange (cycleTail g)).card + 2 ≤ (pathRange g).card := by
    rw [pathRange_card hc.1,pathRange_card hg]
    omega
  have hn : ¬ ∀ x, Covered G (pathRange g) x → Covered G (pathRange (cycleTail g)) x := by
    intro h
    have hext := seeded_extension_numbers hG
      (bipartite_iff_twoColor.mpr (even_cycle_twoColor he hEven))
      (pathRange_connected hc (by omega)) h hsize
    omega
  push_neg at hn
  obtain ⟨x,hx,hnot⟩ := hn
  have hx' : x ∉ Set.range g := by
    rintro ⟨i,rfl⟩
    exact hnot (cycleTail_covers_cycle_range hk he i)
  have hN : ∃ i, G.Adj x (g i) := by
    rcases hx with hi | ⟨v,hv,he'⟩
    · exact False.elim (hx' ((mem_pathRange g _).mp hi))
    · obtain ⟨i,rfl⟩ := (mem_pathRange g _).mp hv
      exact ⟨i,he'.symm⟩
  have hallowed (i : Fin (k+1)) (hi : G.Adj x (g i)) : i.val = 0 ∨ i.val = 1 := by
    by_contra! h
    exact hnot (Or.inr ⟨_,cycleTail_mem_of_index i (by omega),hi.symm⟩)
  have hclaw := equality_noClaw hG hEq
  have htarget (j : Fin (k+1)) (hj : j.val = 0 ∨ j.val = 1) : G.Adj x (g j) := by
    by_contra hj'
    obtain ⟨i,hi⟩ := hN
    have hv : j.val ≠ i.val := by
      intro e
      exact hj' ((Fin.ext e : j = i).symm ▸ hi)
    apply no_single_cycle_neighbor hk hg he hclaw hx' i
    intro l
    refine ⟨fun h => Fin.ext ?_,fun e => e.symm ▸ hi⟩
    have hl := hallowed l h
    have hi' := hallowed i hi
    have hl' : l.val ≠ j.val := by
      intro e
      exact hj' ((Fin.ext e : l = j) ▸ h)
    omega
  exact ⟨x,hx',fun j => ⟨hallowed j,htarget j⟩⟩

theorem equality_even_cycle_each_edge_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (hk : 3 ≤ k) (hEven : (k+1)%2 = 0) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (u v : Fin (k+1)) (hedge : (u.val+1) % (k+1) = v.val) :
    ∃ x ∉ Set.range g, ∀ i, G.Adj x (g i) ↔ i = u ∨ i = v := by
  let p := rotateIndex u
  have hpi : Function.Injective p := rotateIndex_injective u
  have hps := Finite.surjective_of_injective hpi
  have hu : p 0 = u := rotateIndex_at_zero u
  let one : Fin (k+1) := ⟨1,by omega⟩
  have hv : p one = v := by
    apply Fin.ext
    have hu' := u.isLt
    have hv' := v.isLt
    have he' := (fin_mod_succ_cases u v).mp hedge
    change (if u.val+1 < k+1 then u.val+1 else u.val+1-(k+1)) = v.val
    split <;> omega
  let f : Fin (k+1) → V := fun i => g (p i)
  have hfe (i j) : G.Adj (f i) (f j) ↔ neighboringIndices i j :=
    (he _ _).trans (rotateIndex_neighbors u i j)
  obtain ⟨x,hx,hN⟩ := equality_even_cycle_first_edge_witness hG hEq hk hEven (hg.comp hpi) hfe
  refine ⟨x,?_,?_⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hps i
    apply hx
    exact ⟨j,by change g (p j) = x; rwa [hj]⟩
  · intro i
    obtain ⟨j,hj⟩ := hps i
    subst i
    change G.Adj x ((g ∘ p) j) ↔ p j = u ∨ p j = v
    rw [hN, ← hu, ← hv]
    constructor
    · rintro (e|e)
      · exact Or.inl (congrArg p (Fin.ext e))
      · exact Or.inr (congrArg p (Fin.ext e))
    · rintro (e|e)
      · exact Or.inl (congrArg Fin.val (hpi e))
      · exact Or.inr (congrArg Fin.val (hpi e))

theorem four_attachment_splice_even_cycle {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hk : 8 ≤ k) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    {x : V} (hx : x ∉ Set.range g)
    (hN : ∀ i, G.Adj x (g i) ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = k) :
    Function.Injective (Fin.cases x (cycleTail g)) ∧
    ∀ i j, G.Adj (Fin.cases x (cycleTail g) i) (Fin.cases x (cycleTail g) j) ↔
      neighboringIndices i j := by
  have hr : x ∉ Set.range (cycleTail g) := by
    rintro ⟨i,hi⟩
    exact hx ⟨⟨i.val+2,by have := i.isLt; omega⟩,hi⟩
  have hends (i : Fin (k-1)) :
      G.Adj x (cycleTail g i) ↔ i.val = 0 ∨ i.val+1 = k-1 := by
    rw [cycleTail,hN]
    change (i.val+2 = 0 ∨ i.val+2 = 1 ∨ i.val+2 = 2 ∨ i.val+2 = k) ↔ _
    have hi := i.isLt
    omega
  exact close_chordless_path (cycleTail_chordless hg he) (by omega) hr hends

theorem four_attachment_remote_edge_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (hk : 8 ≤ k) (hParity : (k+1)%2 = 1) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    {x : V} (hx : x ∉ Set.range g)
    (hN : ∀ i, G.Adj x (g i) ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = k)
    (hTwo : ∀ z ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj z (g i) ∧
      G.Adj z (g j) ∧ ¬G.Adj (g i) (g j))
    (i : ℕ) (hi : 3 ≤ i) (hi' : i+2 ≤ k) :
    ∃ z ∉ Set.range g, ∀ l, G.Adj z (g l) ↔ l.val = 0 ∨ l.val = 1 ∨ l.val = i ∨ l.val = i+1 := by
  let f : Fin ((k-1)+1) → V := Fin.cases x (cycleTail g)
  obtain ⟨hfi,hfe⟩ := four_attachment_splice_even_cycle hk hg he hx hN
  have hParity' : ((k-1)+1)%2 = 0 := by omega
  let a : Fin ((k-1)+1) := ⟨i-1,by omega⟩
  let b : Fin ((k-1)+1) := ⟨i,by omega⟩
  have hab : (a.val+1)%((k-1)+1) = b.val := by
    change (i-1+1)%((k-1)+1) = i
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨z,hz,hzN⟩ := equality_even_cycle_each_edge_witness hG hEq (by omega) hParity'
    hfi hfe a b hab
  have hznotx : ¬G.Adj z x := by
    intro e
    rcases (hzN 0).mp e with h|h
    · have v := congrArg Fin.val h
      change 0 = i-1 at v
      omega
    · have v := congrArg Fin.val h
      change 0 = i at v
      omega
  have cover (l : Fin (k+1)) (hl : 2 ≤ l.val) :
      ∃ j : Fin (k-1), j.val = l.val-2 ∧ f j.succ = g l := by
    have hlb := l.isLt
    let j : Fin (k-1) := ⟨l.val-2,by omega⟩
    refine ⟨j,rfl,?_⟩
    change g ⟨j.val+2,_⟩ = g l
    congr 1
    apply Fin.ext
    change l.val-2+2 = l.val
    omega
  have hfar (l : Fin (k+1)) (hl : 2 ≤ l.val) :
      G.Adj z (g l) ↔ l.val = i ∨ l.val = i+1 := by
    obtain ⟨j,hj,hj'⟩ := cover l hl
    rw [← hj',hzN]
    constructor
    · rintro (h|h)
      · have v := congrArg Fin.val h
        change j.val+1 = i-1 at v
        omega
      · have v := congrArg Fin.val h
        change j.val+1 = i at v
        omega
    · rintro (h|h)
      · apply Or.inl
        apply Fin.ext
        change j.val+1 = i-1
        omega
      · apply Or.inr
        apply Fin.ext
        change j.val+1 = i
        omega
  have hout : z ∉ Set.range g := by
    rintro ⟨l,e⟩
    by_cases hl : 2 ≤ l.val
    · obtain ⟨j,_,hj⟩ := cover l hl
      exact hz ⟨j.succ,hj.trans e⟩
    · apply hznotx
      have hh : G.Adj x (g l) := (hN l).mpr (by omega)
      exact e ▸ hh.symm
  have hallow (l : Fin (k+1)) (hl : G.Adj z (g l)) :
      l.val = 0 ∨ l.val = 1 ∨ l.val = i ∨ l.val = i+1 := by
    by_cases ht : 2 ≤ l.val
    · exact Or.inr (Or.inr ((hfar l ht).mp hl))
    · omega
  let one : Fin (k+1) := ⟨1,by omega⟩
  have hs : G.Adj z (g 0) ∨ G.Adj z (g one) := by
    by_contra! h
    obtain ⟨u,v,huv,hu,hv,hn⟩ := hTwo z hout
    have hl (l : Fin (k+1)) (he' : G.Adj z (g l)) : 2 ≤ l.val := by
      by_contra! e
      by_cases h0 : l.val = 0
      · exact h.1 ((show l = 0 from Fin.ext h0) ▸ he')
      · have h1 : l = one := Fin.ext (by change l.val = 1; omega)
        exact h.2 (h1 ▸ he')
    have hu' := (hfar u (hl u hu)).mp hu
    have hv' := (hfar v (hl v hv)).mp hv
    have hne : u.val ≠ v.val := fun e => huv (Fin.ext e)
    exact hn ((he _ _).mpr ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega)))
  have hz0 : G.Adj z (g 0) := by
    rcases hs with h|h
    · exact h
    · obtain ⟨l,hl,hlA⟩ := outside_attach_no_isolated (by omega) hg he (equality_noClaw hG hEq)
        hout one h
      have hh := hallow l hlA
      have hv := (ringIndex_iff one l).mp hl
      change RingIndex (k+1) 1 l.val at hv
      unfold RingIndex at hv
      have h0 : l = 0 := Fin.ext (by change l.val = 0; omega)
      exact h0 ▸ hlA
  have hz1 : G.Adj z (g one) := by
    obtain ⟨l,hl,hlA⟩ := outside_attach_no_isolated (by omega) hg he (equality_noClaw hG hEq)
      hout 0 hz0
    have hh := hallow l hlA
    have hv := (ringIndex_iff (0 : Fin (k+1)) l).mp hl
    change RingIndex (k+1) 0 l.val at hv
    unfold RingIndex at hv
    have h1 : l = one := Fin.ext (by change l.val = 1; omega)
    exact h1 ▸ hlA
  refine ⟨z,hout,fun l => ⟨hallow l,?_⟩⟩
  rintro (h|h|h|h)
  · exact (show l = 0 from Fin.ext h).symm ▸ hz0
  · exact (show l = one from Fin.ext h).symm ▸ hz1
  · exact (hfar l (by omega)).mpr (Or.inl h)
  · exact (hfar l (by omega)).mpr (Or.inr h)

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182

theorem short_chain_bound {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {a b c d : V}
    (h1 : G.Adj a b) (h2 : b = c ∨ G.Adj b c) (h3 : G.Adj c d) :
    G.dist a d ≤ 3 := by
  have d1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1
  have d3 := SimpleGraph.dist_eq_one_iff_adj.mpr h3
  have d2 : G.dist b c ≤ 1 := by
    rcases h2 with rfl|e
    · rw [SimpleGraph.dist_self]; omega
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr e]
  have e1 : G.dist a d ≤ G.dist a b + G.dist b d := hG.dist_triangle
  have e2 : G.dist b d ≤ G.dist b c + G.dist c d := hG.dist_triangle
  omega

theorem four_attachment_collapse {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (hk : 8 ≤ k) (hParity : (k+1)%2 = 1) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    {x : V} (hx : x ∉ Set.range g)
    (hN : ∀ i, G.Adj x (g i) ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = k)
    (hTwo : ∀ z ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj z (g i) ∧
      G.Adj z (g j) ∧ ¬G.Adj (g i) (g j)) :
    ∀ i j, G.dist (g i) (g j) ≤ 3 := by
  let a : Fin (k+1) := 0
  let b : Fin (k+1) := ⟨1,by omega⟩
  let c : Fin (k+1) := ⟨2,by omega⟩
  let d : Fin (k+1) := ⟨k,by omega⟩
  have va : a.val = 0 := rfl
  have vb : b.val = 1 := rfl
  have vc : c.val = 2 := rfl
  have vd : d.val = k := rfl
  have hclaw := equality_noClaw hG hEq
  have anchor (j : Fin (k+1)) (hj : 3 ≤ j.val ∧ j.val < k) :
      ∃ z ∉ Set.range g, G.Adj (g j) z ∧ G.Adj z (g a) ∧
        G.Adj z (g b) ∧ ¬G.Adj z (g d) := by
    let i := if j.val+2 ≤ k then j.val else j.val-1
    have hi : 3 ≤ i := by dsimp [i]; split <;> omega
    have hi' : i+2 ≤ k := by dsimp [i]; split <;> omega
    have hij : j.val = i ∨ j.val = i+1 := by dsimp [i]; split <;> omega
    obtain ⟨z,hz,hw⟩ := four_attachment_remote_edge_witness hG hEq hk hParity hg he hx hN hTwo i hi hi'
    refine ⟨z,hz,((hw j).mpr (by omega)).symm,(hw a).mpr (by omega),(hw b).mpr (by omega),?_⟩
    intro h
    have hh := (hw d).mp h
    omega
  have small (j : Fin (k+1)) (hj : ¬(3 ≤ j.val ∧ j.val < k)) : G.Adj x (g j) := by
    have h := j.isLt
    exact (hN j).mpr (by omega)
  have far_near (i j : Fin (k+1)) (hi : 3 ≤ i.val ∧ i.val < k)
      (hj : ¬(3 ≤ j.val ∧ j.val < k)) : G.dist (g i) (g j) ≤ 3 := by
    obtain ⟨z,hz,hiz,hza,hzb,hzd⟩ := anchor i hi
    by_cases ea : j = a
    · subst j
      exact short_chain_bound hG hiz (Or.inl rfl) hza
    by_cases eb : j = b
    · subst j
      exact short_chain_bound hG hiz (Or.inl rfl) hzb
    by_cases ec : j = c
    · subst j
      have e : G.Adj (g b) (g c) := (he _ _).mpr ((ringIndex_iff _ _).mpr (Or.inl rfl))
      exact short_chain_bound hG hiz (Or.inr hzb) e
    · have hj' := j.isLt
      have ej : j = d := Fin.ext (by
        have ha : j.val ≠ a.val := fun h => ea (Fin.ext h)
        have hb : j.val ≠ b.val := fun h => eb (Fin.ext h)
        have hc : j.val ≠ c.val := fun h => ec (Fin.ext h)
        omega)
      subst j
      have e : G.Adj (g a) (g d) := (he _ _).mpr
        ((ringIndex_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
      exact short_chain_bound hG hiz (Or.inr hza) e
  intro i j
  by_cases hi : 3 ≤ i.val ∧ i.val < k
  · by_cases hj : 3 ≤ j.val ∧ j.val < k
    · obtain ⟨z,hz,hiz,hza,hzb,hzd⟩ := anchor i hi
      obtain ⟨w,hw,hjw,hwa,hwb,hwd⟩ := anchor j hj
      have hzw : z = w ∨ G.Adj z w := by
        by_contra! h
        have e : G.Adj (g a) (g d) := (he _ _).mpr
          ((ringIndex_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
        exact hclaw hza.symm hwa.symm e h.1
          (fun eq => hz ⟨d,eq.symm⟩) (fun eq => hw ⟨d,eq.symm⟩) h.2 hzd hwd
      exact short_chain_bound hG hiz hzw hjw.symm
    · exact far_near i j hi hj
  · by_cases hj : 3 ≤ j.val ∧ j.val < k
    · rw [G.dist_comm]
      exact far_near j i hj hi
    · exact short_chain_bound hG (small i hi).symm (Or.inl rfl) (small j hj)

theorem norm_four_attachment {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} {x : V} (_hk : 8 ≤ k)
    (a : ℕ) (hN : ∀ i, G.Adj x (g i) ↔ i.val = a ∨ i.val = a+1 ∨ i.val = a+2 ∨ i.val = a+3)
    (ha : a+3 ≤ k) :
    ∃ r : Fin (k+1) → Fin (k+1), Function.Injective r ∧
      (∀ i j, neighboringIndices (r i) (r j) ↔ neighboringIndices i j) ∧
      (∀ i, G.Adj x (g (r i)) ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = k) := by
  let t : Fin (k+1) := ⟨a+1,by omega⟩
  refine ⟨rotateIndex t,rotateIndex_injective t,rotateIndex_neighbors t,?_⟩
  intro i
  rw [hN]
  have hi := i.isLt
  simp only [rotateIndex, t, Fin.val_mk]
  split <;> omega

theorem outside_four_consecutive_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (hk : 8 ≤ k) (hParity : (k+1)%2 = 1) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hTwo : ∀ z ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj z (g i) ∧
      G.Adj z (g j) ∧ ¬G.Adj (g i) (g j))
    (i j : Fin (k+1)) (hd : 4 ≤ G.dist (g i) (g j))
    {x : V} (hx : x ∉ Set.range g) (o : Fin (k+1)) :
    ¬ ∃ a, ∀ s, (∃ l : Fin (k+1), l.val = s ∧ G.Adj x (g (rotateIndex o l))) ↔
      s = a ∨ s = a+1 ∨ s = a+2 ∨ s = a+3 := by
  intro h
  obtain ⟨a,ha⟩ := h
  obtain ⟨l,hl,_⟩ := (ha (a+3)).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hl' := l.isLt
  let r := rotateIndex o
  have hN (l : Fin (k+1)) : G.Adj x (g (r l)) ↔
      l.val = a ∨ l.val = a+1 ∨ l.val = a+2 ∨ l.val = a+3 := by
    rw [← ha]
    exact ⟨fun h => ⟨l,rfl,h⟩,by rintro ⟨u,hu,hA⟩; exact (Fin.ext hu : u = l) ▸ hA⟩
  obtain ⟨p,hpi,hpe,hN'⟩ := norm_four_attachment hk a hN (by omega)
  let t : Fin (k+1) → Fin (k+1) := r ∘ p
  have hti : Function.Injective t := (rotateIndex_injective o).comp hpi
  have hts := Finite.surjective_of_injective hti
  let f : Fin (k+1) → V := g ∘ t
  have hfe (i j) : G.Adj (f i) (f j) ↔ neighboringIndices i j :=
    ((he _ _).trans (rotateIndex_neighbors o (p i) (p j))).trans (hpe _ _)
  have hx' : x ∉ Set.range f := by
    rintro ⟨u,hu⟩
    exact hx ⟨t u,hu⟩
  have hTwo' z (hz : z ∉ Set.range f) :
      ∃ i j, i ≠ j ∧ G.Adj z (f i) ∧ G.Adj z (f j) ∧ ¬G.Adj (f i) (f j) := by
    have hz' : z ∉ Set.range g := by
      rintro ⟨s,hs⟩
      obtain ⟨u,hu⟩ := hts s
      exact hz ⟨u,by change g (t u) = z; rwa [hu]⟩
    obtain ⟨i,j,hij,hi,hj,hn⟩ := hTwo z hz'
    obtain ⟨u,hu⟩ := hts i
    obtain ⟨v,hv⟩ := hts j
    refine ⟨u,v,?_,?_,?_,?_⟩
    · intro e
      exact hij (hu.symm.trans ((congrArg t e).trans hv))
    · change G.Adj z (g (t u)); rwa [hu]
    · change G.Adj z (g (t v)); rwa [hv]
    · change ¬G.Adj (g (t u)) (g (t v)); rwa [hu,hv]
  obtain ⟨u,hu⟩ := hts i
  obtain ⟨v,hv⟩ := hts j
  have h := four_attachment_collapse hG hEq hk hParity (hg.comp hti) hfe hx' hN' hTwo' u v
  change G.dist (g (t u)) (g (t v)) ≤ 3 at h
  rw [hu,hv] at h
  omega

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182 Foundation

def cycleInterval {V : Type*} {k : ℕ} (g : Fin (k+1) → V) (a l : ℕ) (h : a+l ≤ k+1)
    (i : Fin l) : V := g ⟨a+i.val,by have := i.isLt; omega⟩

theorem cycleInterval_chordless {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (a l : ℕ) (h : a+l ≤ k+1) (hproper : 0 < a ∨ a+l ≤ k) :
    chordlessPath G (cycleInterval g a l h) := by
  refine ⟨?_,?_⟩
  · intro i j e
    have heq := congrArg Fin.val (hg e)
    change a+i.val = a+j.val at heq
    exact Fin.ext (by omega)
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [cycleInterval,cycleInterval,he,ringIndex_iff]
    simp only [RingIndex]
    omega

theorem cycleInterval_mem {V : Type*} {k : ℕ} {g : Fin (k+1) → V}
    (a l : ℕ) (h : a+l ≤ k+1) (j : Fin (k+1)) (hj : a ≤ j.val ∧ j.val < a+l) :
    g j ∈ pathRange (cycleInterval g a l h) := by
  refine (mem_pathRange _ _).mpr ⟨⟨j.val-a,by omega⟩,?_⟩
  unfold cycleInterval
  congr 1
  exact Fin.ext (by change a+(j.val-a) = j.val; omega)

theorem near_attachment_end_forces_middle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hk : 8 ≤ k)
    (hg : Function.Injective g) (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hc : NoClaw G) {y : V} (hy : y ∉ Set.range g)
    (hNear : ∀ i, G.Adj y (g i) → i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = k)
    (i j : Fin (k+1)) (hp : (i.val = k ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1))
    (hi : G.Adj y (g i)) : G.Adj y (g j) := by
  obtain ⟨l,hl,hlA⟩ := outside_attach_no_isolated (by omega) hg he hc hy i hi
  have hz := hNear l hlA
  have hn := (ringIndex_iff i l).mp hl
  unfold RingIndex at hn
  have h : l = j := Fin.ext (by omega)
  exact h ▸ hlA

theorem near_attachment_pair_forces_both_middle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hk : 8 ≤ k)
    (hg : Function.Injective g) (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hc : NoClaw G) {y : V} (hy : y ∉ Set.range g)
    (hNear : ∀ i, G.Adj y (g i) → i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = k)
    (hTwo : ∃ i j, i ≠ j ∧ G.Adj y (g i) ∧ G.Adj y (g j) ∧ ¬G.Adj (g i) (g j))
    (a b c d : Fin (k+1)) (va : a.val = 0) (vb : b.val = 1) (vc : c.val = 2) (vd : d.val = k) :
    G.Adj y (g a) ∧ G.Adj y (g b) ∧ (G.Adj y (g c) ∨ G.Adj y (g d)) := by
  obtain ⟨i,j,hij,hi,hj,hn⟩ := hTwo
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hbad (H : ∀ l, G.Adj y (g l) → l.val = 0 ∨ l.val = 1) : False := by
    have h1 := H i hi
    have h2 := H j hj
    exact hn ((he _ _).mpr ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega)))
  have hc' : G.Adj y (g c) → G.Adj y (g b) :=
    near_attachment_end_forces_middle hk hg he hc hy hNear c b (Or.inr ⟨vc,vb⟩)
  have hd' : G.Adj y (g d) → G.Adj y (g a) :=
    near_attachment_end_forces_middle hk hg he hc hy hNear d a (Or.inl ⟨vd,va⟩)
  have trans_eq (l t : Fin (k+1)) (h : G.Adj y (g l)) (e : l.val = t.val) :
      G.Adj y (g t) := (Fin.ext e : l = t) ▸ h
  refine ⟨?_,?_,?_⟩
  · by_contra h
    have hv (l) (hl : G.Adj y (g l)) : l.val = 1 ∨ l.val = 2 := by
      have hl' := hNear l hl
      have ha' : l.val ≠ 0 := fun e => h (trans_eq l a hl (e.trans va.symm))
      have hx' : l.val ≠ k := fun e => h (hd' (trans_eq l d hl (e.trans vd.symm)))
      omega
    have hi' := hv i hi
    have hj' := hv j hj
    exact hn ((he _ _).mpr ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega)))
  · by_contra h
    have hv (l) (hl : G.Adj y (g l)) : l.val = 0 ∨ l.val = k := by
      have hl' := hNear l hl
      have hb' : l.val ≠ 1 := fun e => h (trans_eq l b hl (e.trans vb.symm))
      have hx' : l.val ≠ 2 := fun e => h (hc' (trans_eq l c hl (e.trans vc.symm)))
      omega
    have hi' := hv i hi
    have hj' := hv j hj
    exact hn ((he _ _).mpr ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega)))
  · by_contra! h
    apply hbad
    intro l hl
    have hl' := hNear l hl
    have hb' : l.val ≠ 2 := fun e => h.1 (trans_eq l c hl (e.trans vc.symm))
    have hx' : l.val ≠ k := fun e => h.2 (trans_eq l d hl (e.trans vd.symm))
    omega

theorem normalized_paired_attachment_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (hk : 8 ≤ k) (hParity : (k+1)%2 = 1) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hTwo : ∀ z ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj z (g i) ∧
      G.Adj z (g j) ∧ ¬G.Adj (g i) (g j))
    (hLeaf : Fintype.card V = leafMax G + (k-1))
    (i j : Fin (k+1)) (hd : 4 ≤ G.dist (g i) (g j))
    {x : V} (hx : x ∉ Set.range g) (p : ℕ) (hp : 3 ≤ p ∧ p+2 ≤ k) :
    ¬ (∀ l, G.Adj x (g l) ↔ l.val = 0 ∨ l.val = 1 ∨ l.val = p ∨ l.val = p+1) := by
  classical
  intro hN
  let a : Fin (k+1) := 0
  let b : Fin (k+1) := ⟨1,by omega⟩
  let c : Fin (k+1) := ⟨2,by omega⟩
  let d : Fin (k+1) := ⟨k,by omega⟩
  have va : a.val = 0 := rfl
  have vb : b.val = 1 := rfl
  have vc : c.val = 2 := rfl
  have vd : d.val = k := rfl
  let u : Fin (k+1) := ⟨p,by omega⟩
  have vu : u.val = p := rfl
  let f := cycleInterval g 3 (k-3) (by omega)
  let R := pathRange f
  have Rmem (l : Fin (k+1)) (hl : 3 ≤ l.val ∧ l.val < k) : g l ∈ R :=
    cycleInterval_mem 3 (k-3) _ l (by omega)
  have hPath : chordlessPath G f := cycleInterval_chordless hg he _ _ _ (Or.inl (by omega))
  let S := insert x R
  have hsConn : Conn G S := by
    have hConn : Conn G R := pathRange_connected hPath (by omega)
    have hCov : Covered G R x := Or.inr ⟨g u, Rmem u (by omega), ((hN u).mpr (by omega)).symm⟩
    exact conn_insert hConn hCov
  have hClaw := equality_noClaw hG hEq
  have Rsub : R ⊆ S := Finset.subset_insert _ _
  have hxS : x ∈ S := Finset.mem_insert_self _ _
  have aX : G.Adj x (g a) := (hN _).mpr (Or.inl va)
  have bX : G.Adj x (g b) := (hN _).mpr (Or.inr (Or.inl vb))
  have cX : ¬G.Adj x (g c) := fun h => by have hh := (hN _).mp h; omega
  have dX : ¬G.Adj x (g d) := fun h => by have hh := (hN _).mp h; omega
  have cover (y : V) : Covered G S y := by
    by_cases hy : y ∈ Set.range g
    · obtain ⟨l,rfl⟩ := hy
      by_cases hl : 3 ≤ l.val ∧ l.val < k
      · exact Or.inl (Rsub (Rmem l hl))
      have hlt := l.isLt
      have hclose : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = k := by omega
      rcases hclose with hl|hl|hl|hl
      · exact Or.inr ⟨x,hxS,(hN _).mpr (Or.inl hl)⟩
      · exact Or.inr ⟨x,hxS,(hN _).mpr (Or.inr (Or.inl hl))⟩
      · let n : Fin (k+1) := ⟨3,by omega⟩
        have vn : n.val = 3 := rfl
        exact Or.inr ⟨g n,Rsub (Rmem n (by omega)),(he _ _).mpr
          ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega))⟩
      · let n : Fin (k+1) := ⟨k-1,by omega⟩
        have vn : n.val = k-1 := rfl
        exact Or.inr ⟨g n,Rsub (Rmem n (by omega)),(he _ _).mpr
          ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega))⟩
    · by_cases h : Covered G S y
      · exact h
      exfalso
      have hNear (l : Fin (k+1)) (e : G.Adj y (g l)) :
          l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = k := by
        have hl := l.isLt
        by_contra! hn
        exact h (Or.inr ⟨g l,Rsub (Rmem l (by omega)),e.symm⟩)
      obtain ⟨ya,yb,ye⟩ := near_attachment_pair_forces_both_middle hk hg he hClaw hy hNear
        (hTwo y hy) a b c d va vb vc vd
      have hxy : x ≠ y := fun e => h (Or.inl (e ▸ hxS))
      have hnxy : ¬G.Adj x y := fun e => h (Or.inr ⟨x,hxS,e⟩)
      by_cases yc : G.Adj y (g c)
      · by_cases yd : G.Adj y (g d)
        · have hAll (i : Fin (k+1)) :
              G.Adj y (g i) ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = k := by
            refine ⟨hNear i,?_⟩
            rintro (u|u|u|u)
            · exact (show i = a from Fin.ext (u.trans va.symm)).symm ▸ ya
            · exact (show i = b from Fin.ext (u.trans vb.symm)).symm ▸ yb
            · exact (show i = c from Fin.ext (u.trans vc.symm)).symm ▸ yc
            · exact (show i = d from Fin.ext (u.trans vd.symm)).symm ▸ yd
          have hSmall := four_attachment_collapse hG hEq hk hParity hg he hy hAll hTwo i j
          omega
        · have e : G.Adj (g a) (g d) := (he _ _).mpr ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega))
          exact hClaw aX.symm ya.symm e hxy (fun eq => hx ⟨d,eq.symm⟩)
            (fun eq => hy ⟨d,eq.symm⟩) hnxy dX yd
      · have e : G.Adj (g b) (g c) := (he _ _).mpr ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega))
        exact hClaw bX.symm yb.symm e hxy (fun eq => hx ⟨c,eq.symm⟩)
          (fun eq => hy ⟨c,eq.symm⟩) hnxy cX yc
  have hcR : R.card = k-3 := pathRange_card hPath.1
  have hcS : S.card ≤ R.card+1 := Finset.card_insert_le _ _
  have hfin := domination_gives_leaves hsConn cover
  omega

theorem outside_separated_pairs_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (hk : 8 ≤ k) (hParity : (k+1)%2 = 1) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hTwo : ∀ z ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj z (g i) ∧
      G.Adj z (g j) ∧ ¬G.Adj (g i) (g j))
    (hLeaf : Fintype.card V = leafMax G + (k-1))
    (i j : Fin (k+1)) (hd : 4 ≤ G.dist (g i) (g j))
    {x : V} (hx : x ∉ Set.range g) (o : Fin (k+1)) :
    ¬ ∃ a b, a+3 ≤ b ∧ ∀ s, (∃ l : Fin (k+1), l.val = s ∧ G.Adj x (g (rotateIndex o l))) ↔
      s = a ∨ s = a+1 ∨ s = b ∨ s = b+1 := by
  rintro ⟨a,b,hab,hN⟩
  obtain ⟨l,hl,_⟩ := (hN (b+1)).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hl' := l.isLt
  have helper (r : Fin (k+1) → Fin (k+1)) (hri : Function.Injective r) :
      ∃ u v, 4 ≤ G.dist (g (r u)) (g (r v)) := by
    have hs := Finite.surjective_of_injective hri
    obtain ⟨u,hu⟩ := hs i
    obtain ⟨v,hv⟩ := hs j
    exact ⟨u,v,by rwa [hu,hv]⟩
  let e : Fin (k+1) := ⟨a,by omega⟩
  let r := rotateIndex o
  have hOld (l : Fin (k+1)) : G.Adj x (g (r l)) ↔
      l.val = a ∨ l.val = a+1 ∨ l.val = b ∨ l.val = b+1 := by
    rw [← hN]
    exact ⟨fun h => ⟨l,rfl,h⟩,by rintro ⟨u,hu,hA⟩; exact (Fin.ext hu : u = l) ▸ hA⟩
  have transfer (s : Fin (k+1)) (P : Fin (k+1) → Prop)
      (hP : ∀ l, G.Adj x (g (r (rotateIndex s l))) ↔ P l)
      (Q : Prop)
      (hQ : ∀ (f : Fin (k+1) → V), Function.Injective f →
        (∀ i j, G.Adj (f i) (f j) ↔ neighboringIndices i j) →
        (∀ z ∉ Set.range f, ∃ i j, i ≠ j ∧ G.Adj z (f i) ∧ G.Adj z (f j) ∧ ¬G.Adj (f i) (f j)) →
        (∃ i j, 4 ≤ G.dist (f i) (f j)) → x ∉ Set.range f →
        (∀ l, G.Adj x (f l) ↔ P l) → Q) : Q := by
    let t : Fin (k+1) → Fin (k+1) := r ∘ rotateIndex s
    have hti : Function.Injective t := (rotateIndex_injective o).comp (rotateIndex_injective s)
    have hts := Finite.surjective_of_injective hti
    let f : Fin (k+1) → V := g ∘ t
    have ha (i j) : neighboringIndices (t i) (t j) ↔ neighboringIndices i j :=
      (rotateIndex_neighbors o _ _).trans (rotateIndex_neighbors s i j)
    apply hQ f (hg.comp hti) (fun i j => (he _ _).trans (ha i j)) ?_ (helper t hti) ?_ hP
    · intro z hz
      have hz' : z ∉ Set.range g := by
        rintro ⟨s,hs⟩
        obtain ⟨u,hu⟩ := hts s
        exact hz ⟨u,by change g (t u) = z; rwa [hu]⟩
      obtain ⟨i,j,hij,hi,hj,hn⟩ := hTwo z hz'
      obtain ⟨u,hu⟩ := hts i
      obtain ⟨v,hv⟩ := hts j
      refine ⟨u,v,?_,?_,?_,?_⟩
      · intro e
        exact hij (hu.symm.trans ((congrArg t e).trans hv))
      · change G.Adj z (g (t u)); rwa [hu]
      · change G.Adj z (g (t v)); rwa [hv]
      · change ¬G.Adj (g (t u)) (g (t v)); rwa [hu,hv]
    · rintro ⟨u,hu⟩
      exact hx ⟨t u,hu⟩
  by_cases hp : b-a+2 ≤ k
  · refine transfer e (fun l => l.val = 0 ∨ l.val = 1 ∨ l.val = b-a ∨ l.val = b-a+1) ?_ False ?_
    · intro l
      rw [hOld]
      have h := l.isLt
      simp only [rotateIndex,e,Fin.val_mk]
      split <;> omega
    · intro f hfi hfe hTwo hDis hxf hN
      obtain ⟨u,v,huv⟩ := hDis
      exact normalized_paired_attachment_impossible hG hEq hk hParity hfi hfe hTwo hLeaf
        u v huv hxf (b-a) (by omega) hN
  · let s : Fin (k+1) := ⟨k,by omega⟩
    refine transfer s (fun l => l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = k) ?_ False ?_
    · intro l
      rw [hOld]
      have h := l.isLt
      simp only [rotateIndex,s,Fin.val_mk]
      split <;> omega
    · intro f hfi hfe hTwo hDis hxf hN
      obtain ⟨u,v,huv⟩ := hDis
      have hf := four_attachment_collapse hG hEq hk hParity hfi hfe hxf hN hTwo u v
      omega

theorem all_outside_attachments_have_center {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hG : G.Connected)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1)
    (hk : 8 ≤ k) (hParity : (k+1)%2 = 1) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hTwo : ∀ z ∉ Set.range g, ∃ i j, i ≠ j ∧ G.Adj z (g i) ∧
      G.Adj z (g j) ∧ ¬G.Adj (g i) (g j))
    (hLeaf : Fintype.card V = leafMax G + (k-1))
    (i j : Fin (k+1)) (hd : 4 ≤ G.dist (g i) (g j)) :
    ∀ x ∉ Set.range g, ∃ c, ∀ l, G.Adj x (g l) ↔ l = c ∨ neighboringIndices l c := by
  intro x hx
  obtain ⟨o,hshape⟩ := outside_cycle_neighbor_shapes hk hg he (equality_noClaw hG hEq) hx (hTwo x hx)
  rcases hshape with h | h | h
  · obtain ⟨a,ha⟩ := h
    obtain ⟨n,hn,_⟩ := (ha (a+2)).mpr (Or.inr (Or.inr rfl))
    have hn' := n.isLt
    let c : Fin (k+1) := ⟨a+1,by omega⟩
    let r := rotateIndex o
    have hri : Function.Injective r := rotateIndex_injective o
    have hs := Finite.surjective_of_injective hri
    refine ⟨r c,?_⟩
    intro l
    obtain ⟨u,hu⟩ := hs l
    rw [←hu, rotateIndex_neighbors o]
    have hC : r u = r c ↔ u.val = c.val :=
      ⟨fun h => congrArg Fin.val (hri h),fun h => congrArg r (Fin.ext h)⟩
    rw [hC,ringIndex_iff]
    have hU : G.Adj x (g (r u)) ↔ u.val = a ∨ u.val = a+1 ∨ u.val = a+2 := by
      rw [←ha]
      exact ⟨fun h => ⟨u,rfl,h⟩,by rintro ⟨w,hw,hh⟩; exact (Fin.ext hw : w = u) ▸ hh⟩
    rw [hU]
    have hu' := u.isLt
    change (u.val = a ∨ u.val = a+1 ∨ u.val = a+2) ↔
      u.val = a+1 ∨ RingIndex (k+1) u.val (a+1)
    unfold RingIndex
    omega
  · exact False.elim (outside_four_consecutive_impossible hG hEq hk hParity hg he hTwo i j hd hx o h)
  · exact False.elim (outside_separated_pairs_impossible hG hEq hk hParity hg he hTwo hLeaf i j hd hx o h)

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182 Foundation

def HasCycleCenter {V : Type*} (G : SimpleGraph V) {k : ℕ} (g : Fin (k+1) → V)
    (x : V) (c : Fin (k+1)) : Prop :=
  ∀ l, G.Adj x (g l) ↔ x ≠ g l ∧ (l = c ∨ neighboringIndices l c)

theorem twoColor_insert_at_most_one {V : Type*} [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    (hR : TwoColor G R) {x : V} (hx : x ∉ R)
    (hUnique : ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → y = z) :
    TwoColor G (insert x R) := by
  classical
  obtain ⟨c,hc⟩ := hR
  by_cases he : ∃ y ∈ R, G.Adj x y
  · obtain ⟨y,hy,hxy⟩ := he
    have hn : ∀ z ∈ R, G.Adj x z → Bool.not (c y) ≠ c z := by
      intro z hz e
      rw [hUnique z hz y hy e hxy]
      cases c y <;> decide
    exact ⟨_,colorOK_insert hc hx hn⟩
  · have hn : ∀ z ∈ R, G.Adj x z → false ≠ c z :=
      fun z hz e => False.elim (he ⟨z,hz,e⟩)
    exact ⟨_,colorOK_insert hc hx hn⟩

theorem restricted_center_tail_unique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} (hk : 8 ≤ k) {x : V} {t : Fin (k+1)}
    (h : HasCycleCenter G g x t) (ht : t.val = 0 ∨ t.val = 1) :
    ∀ y ∈ pathRange (cycleTail g), ∀ z ∈ pathRange (cycleTail g),
      G.Adj x y → G.Adj x z → y = z := by
  rintro y hy z hz hyA hzA
  obtain ⟨i,rfl⟩ := (mem_pathRange _ _).mp hy
  obtain ⟨j,rfl⟩ := (mem_pathRange _ _).mp hz
  unfold cycleTail at *
  have hi := i.isLt
  have hj := j.isLt
  have hc (w : Fin (k+1)) (hge : 2 ≤ w.val) (ha : G.Adj x (g w)) :
      (t.val = 0 ∧ w.val = k) ∨ (t.val = 1 ∧ w.val = 2) := by
    rcases ((h w).mp ha).2 with e|e
    · have e' := congrArg Fin.val e
      omega
    · have hr := (ringIndex_iff w t).mp e
      unfold RingIndex at hr
      omega
  have h₁ := hc ⟨i.val+2,by omega⟩ (by change 2 ≤ i.val+2; omega) hyA
  have h₂ := hc ⟨j.val+2,by omega⟩ (by change 2 ≤ j.val+2; omega) hzA
  congr 1
  apply Fin.ext
  change i.val+2 = j.val+2
  change (t.val = 0 ∧ i.val+2 = k) ∨ (t.val = 1 ∧ i.val+2 = 2) at h₁
  change (t.val = 0 ∧ j.val+2 = k) ∨ (t.val = 1 ∧ j.val+2 = 2) at h₂
  omega

theorem adjacent_normalized_fibers_complete {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hk : 8 ≤ k)
    (hg : Function.Injective g) (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hB : bipMax G = k) {x y : V} (hx : x ∉ Set.range g) (hy : y ∉ Set.range g)
    {c d : Fin (k+1)} (hc : HasCycleCenter G g x c) (hd : HasCycleCenter G g y d)
    (hc0 : c.val = 0 ∨ c.val = 1) (hd0 : d.val = 0 ∨ d.val = 1) (hxy : x ≠ y) :
    G.Adj x y := by
  classical
  by_contra h
  let R := pathRange (cycleTail g)
  have hxR : x ∉ R := by
    intro hm
    obtain ⟨i,hi⟩ := (mem_pathRange _ _).mp hm
    exact hx ⟨⟨i.val+2,by have := i.isLt; omega⟩,hi⟩
  have hyR : y ∉ R := by
    intro hm
    obtain ⟨i,hi⟩ := (mem_pathRange _ _).mp hm
    exact hy ⟨⟨i.val+2,by have := i.isLt; omega⟩,hi⟩
  have hx' : x ∉ insert y R := by simp [hxy,hxR]
  have hq := cycleTail_chordless hg he
  have hb := pathRange_twoColor hq
  have hb' := twoColor_insert_at_most_one hb hyR (restricted_center_tail_unique hk hd hd0)
  have hb'' := twoColor_insert_at_most_one hb' hx' (by
    intro u hu v hv hxu hxv
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact False.elim (h hxu)
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact False.elim (h hxv)
    exact restricted_center_tail_unique hk hc hc0 u hu v hv hxu hxv)
  have hcard := bipMax_lower hb''
  rw [Finset.card_insert_of_notMem hx',Finset.card_insert_of_notMem hyR,pathRange_card hq.1,hB] at hcard
  omega

theorem ring_symm_index {m : ℕ} {a b : Fin m} (h : neighboringIndices a b) :
    neighboringIndices b a := h.elim Or.inr Or.inl

theorem center_reindex {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} {x : V} {v : Fin (k+1)} (h : HasCycleCenter G g x v)
    {r : Fin (k+1) → Fin (k+1)} (hri : Function.Injective r)
    (hre : ∀ i j, neighboringIndices (r i) (r j) ↔ neighboringIndices i j)
    (c : Fin (k+1)) (hc : r c = v) :
    HasCycleCenter G (g ∘ r) x c := by
  intro l
  simp only [Function.comp_apply]
  rw [h,← hc,hre]
  constructor
  · rintro ⟨hne,e|e⟩
    · exact ⟨hne,Or.inl (hri e)⟩
    · exact ⟨hne,Or.inr e⟩
  · rintro ⟨hne,e|e⟩
    · exact ⟨hne,Or.inl (congrArg r e)⟩
    · exact ⟨hne,Or.inr e⟩

theorem adjacent_fibers_complete {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hk : 8 ≤ k)
    (hg : Function.Injective g) (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hB : bipMax G = k) {x y : V} {c d : Fin (k+1)}
    (hc : HasCycleCenter G g x c) (hd : HasCycleCenter G g y d)
    (hxy : x ≠ y) (hNear : c = d ∨ neighboringIndices c d) :
    G.Adj x y := by
  classical
  by_cases hx : x ∈ Set.range g
  · obtain ⟨i,hi⟩ := hx
    have hci : c = i := by
      -- A cycle representative cannot be assigned a different center: that center would be adjacent
      -- to it, but the opposite neighbor would then also have to be adjacent.
      by_contra hc'
      have H : i ≠ c := Ne.symm hc'
      have hne : x ≠ g c := by intro e; exact H (hg (hi.trans e))
      have hA := (hc c).mpr ⟨hne,Or.inl rfl⟩
      have hIC : neighboringIndices i c := (he _ _).mp (hi.symm ▸ hA)
      obtain ⟨u,v,huv,hcu,hcv,hu,hv,_⟩ := ring_has_nonadjacent_neighbors (by omega) c
      have witness : ∃ w, w ≠ i ∧ neighboringIndices w c := by
        by_cases h : u = i
        · exact ⟨v,by intro e; exact huv (h.trans e.symm),ring_symm_index hv⟩
        · exact ⟨u,h,ring_symm_index hu⟩
      obtain ⟨w,hw,hwN⟩ := witness
      have hwne : x ≠ g w := fun e => hw (hg (e.symm.trans hi.symm))
      have hAw := (hc w).mpr ⟨hwne,Or.inr hwN⟩
      exact ring_triangle_free (by omega) c i w (ring_symm_index hIC) (ring_symm_index hwN)
        ((he _ _).mp (hi.symm ▸ hAw))
    have h' : i = d ∨ neighboringIndices i d := by simpa [hci] using hNear
    have e := (hd i).mpr ⟨fun e => hxy (hi.symm.trans e.symm),h'⟩
    exact hi ▸ e.symm
  · by_cases hy : y ∈ Set.range g
    · obtain ⟨i,hi⟩ := hy
      have hdi : d = i := by
        by_contra hd'
        have H : i ≠ d := Ne.symm hd'
        have hne : y ≠ g d := by intro e; exact H (hg (hi.trans e))
        have hA := (hd d).mpr ⟨hne,Or.inl rfl⟩
        have hIC : neighboringIndices i d := (he _ _).mp (hi.symm ▸ hA)
        obtain ⟨u,v,huv,_,_,hu,hv,_⟩ := ring_has_nonadjacent_neighbors (by omega) d
        have witness : ∃ w, w ≠ i ∧ neighboringIndices w d := by
          by_cases h : u = i
          · exact ⟨v,by intro e; exact huv (h.trans e.symm),ring_symm_index hv⟩
          · exact ⟨u,h,ring_symm_index hu⟩
        obtain ⟨w,hw,hwN⟩ := witness
        have hwne : y ≠ g w := fun e => hw (hg (e.symm.trans hi.symm))
        have hAw := (hd w).mpr ⟨hwne,Or.inr hwN⟩
        exact ring_triangle_free (by omega) d i w (ring_symm_index hIC) (ring_symm_index hwN)
          ((he _ _).mp (hi.symm ▸ hAw))
      have h' : i = c ∨ neighboringIndices i c := by
        rcases hNear with e|e
        · exact Or.inl (hdi.symm.trans e.symm)
        · exact Or.inr (hdi ▸ ring_symm_index e)
      exact hi ▸ (hc i).mpr ⟨fun e => hxy (e.trans hi),h'⟩
    · have directed (x y : V) (c d : Fin (k+1)) (hx : x ∉ Set.range g) (hy : y ∉ Set.range g)
          (hc : HasCycleCenter G g x c) (hd : HasCycleCenter G g y d) (hxy : x ≠ y)
          (hD : c = d ∨ (c.val+1) % (k+1) = d.val) : G.Adj x y := by
        let r := rotateIndex c
        have hri : Function.Injective r := rotateIndex_injective c
        have hrAdj := rotateIndex_neighbors c
        have h0 : r 0 = c := rotateIndex_at_zero c
        obtain ⟨s,hs⟩ := Finite.surjective_of_injective hri d
        have hS : s.val = 0 ∨ s.val = 1 := by
          rcases hD with e|e
          · exact Or.inl (congrArg Fin.val (hri (hs.trans (h0.trans e).symm)))
          · let one : Fin (k+1) := ⟨1,by omega⟩
            have h1 : r one = d := by
              apply Fin.ext
              have hce := c.isLt
              have hde := d.isLt
              have ee := (fin_mod_succ_cases c d).mp e
              change (if c.val+1 < k+1 then c.val+1 else c.val+1-(k+1)) = d.val
              split <;> omega
            exact Or.inr (congrArg Fin.val (hri (hs.trans h1.symm)))
        exact adjacent_normalized_fibers_complete hk (hg.comp hri)
          (fun a b => (he _ _).trans (hrAdj _ _)) hB
          (by rintro ⟨u,hu⟩; exact hx ⟨r u,hu⟩)
          (by rintro ⟨u,hu⟩; exact hy ⟨r u,hu⟩)
          (center_reindex hc hri hrAdj 0 h0) (center_reindex hd hri hrAdj s hs)
          (Or.inl rfl) hS hxy
      rcases hNear with h | h | h
      · exact directed x y c d hx hy hc hd hxy (Or.inl h)
      · exact directed x y c d hx hy hc hd hxy (Or.inr h)
      · exact (directed y x d c hy hx hd hc hxy.symm (Or.inr h)).symm

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182 Foundation

def CenterSystem {V : Type*} (G : SimpleGraph V) {k : ℕ} (g : Fin (k+1) → V)
    (f : V → Fin (k+1)) : Prop :=
  (∀ i, f (g i) = i) ∧ ∀ x, HasCycleCenter G g x (f x)

theorem center_system_equiv {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : Fin (k+1) → V} {f : V → Fin (k+1)} (h : CenterSystem G g f)
    (r : Fin (k+1) ≃ Fin (k+1))
    (hr : ∀ i j, neighboringIndices (r i) (r j) ↔ neighboringIndices i j) :
    CenterSystem G (g ∘ r) (r.symm ∘ f) := by
  refine ⟨?_,?_⟩
  · intro i
    simp only [Function.comp_apply,h.1,Equiv.symm_apply_apply]
  · intro x
    exact center_reindex (h.2 x) r.injective hr _ (r.apply_symm_apply _)

theorem centers_two_and_four_nonadjacent {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} {f : V → Fin (k+1)} (hk : 8 ≤ k)
    (h : CenterSystem G g f) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hB : bipMax G = k) (hL : Fintype.card V = leafMax G + (k-1))
    {x y : V} (hx : (f x).val = 2) (hy : (f y).val = 4) : ¬G.Adj x y := by
  classical
  intro hxy
  let p := cycleInterval g 5 (k-4) (by omega)
  let R := pathRange p
  have pR (i : Fin (k+1)) (hi : 5 ≤ i.val) : g i ∈ R := by
    have hh := i.isLt
    exact cycleInterval_mem 5 (k-4) _ i (by omega)
  let S := insert x (insert y R)
  have hpath : chordlessPath G p := cycleInterval_chordless hg he _ _ _ (Or.inl (by omega))
  have hr : Conn G R := pathRange_connected hpath (by omega)
  let j₅ : Fin (k+1) := ⟨5,by omega⟩
  have v₅ : j₅.val = 5 := rfl
  have hY5 : G.Adj y (g j₅) := (h.2 y j₅).mpr
    ⟨(fun e => by have ev := congrArg (fun v => (f v).val) e; dsimp only at ev; rw [h.1] at ev; omega),
      Or.inr ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega))⟩
  have hRy : Conn G (insert y R) := conn_insert hr (Or.inr ⟨_,pR j₅ (by omega),hY5.symm⟩)
  have hS : Conn G S := conn_insert hRy (Or.inr ⟨y,Finset.mem_insert_self _ _,hxy.symm⟩)
  have Rsub : R ⊆ S := (Finset.subset_insert y R).trans (Finset.subset_insert x _)
  have xS : x ∈ S := Finset.mem_insert_self _ _
  have hCov z : Covered G S z := by
    by_cases hzx : z = x
    · exact Or.inl (hzx.symm ▸ xS)
    by_cases hz : 5 ≤ (f z).val
    · let l := f z
      by_cases e : z = g l
      · exact Or.inl (e.symm ▸ Rsub (pR l hz))
      · exact Or.inr ⟨g l,Rsub (pR l hz),((h.2 z l).mpr ⟨e,Or.inl rfl⟩).symm⟩
    by_cases hz0 : (f z).val = 0
    · let l : Fin (k+1) := ⟨k,by omega⟩
      have vl : l.val = k := rfl
      have hne : z ≠ g l := by
        intro e
        have hv := congrArg (fun z => (f z).val) e
        dsimp only at hv
        rw [h.1] at hv
        omega
      have he : neighboringIndices l (f z) := (ringIndex_iff _ _).mpr (by unfold RingIndex; omega)
      exact Or.inr ⟨g l,Rsub (pR l (by omega)),((h.2 z l).mpr ⟨hne,Or.inr he⟩).symm⟩
    by_cases hz4 : (f z).val = 4
    · have hne : z ≠ g j₅ := by
        intro e
        have hv := congrArg (fun z => (f z).val) e
        dsimp only at hv
        rw [h.1] at hv
        omega
      have he : neighboringIndices j₅ (f z) := (ringIndex_iff _ _).mpr (by unfold RingIndex; omega)
      exact Or.inr ⟨g j₅,Rsub (pR j₅ (by omega)),((h.2 z j₅).mpr ⟨hne,Or.inr he⟩).symm⟩
    have hnear : f x = f z ∨ neighboringIndices (f x) (f z) := by
      by_cases e : (f z).val = 2
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr ((ringIndex_iff _ _).mpr (by unfold RingIndex; omega))
    exact Or.inr ⟨x,xS,adjacent_fibers_complete hk hg he hB (h.2 x) (h.2 z) (fun e => hzx e.symm) hnear⟩
  have hrC : R.card = k-4 := pathRange_card hpath.1
  have hyC : (insert y R).card ≤ R.card+1 := Finset.card_insert_le _ _
  have hsC : S.card ≤ (insert y R).card+1 := Finset.card_insert_le _ _
  have hh := domination_gives_leaves hS hCov
  omega

theorem cycle_centers_nonadjacent_eliminate {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} {f : V → Fin (k+1)} (hk : 8 ≤ k)
    (h : CenterSystem G g f) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hc : NoClaw G) (hB : bipMax G = k)
    (hL : Fintype.card V = leafMax G + (k-1))
    {x y : V} (hxy : G.Adj x y) :
    f x = f y ∨ neighboringIndices (f x) (f y) := by
  classical
  let r : Fin (k+1) ≃ Fin (k+1) := Equiv.ofBijective (rotateIndex (f x))
    ⟨rotateIndex_injective _, Finite.surjective_of_injective (rotateIndex_injective _)⟩
  have hRE (i j) : neighboringIndices (r i) (r j) ↔ neighboringIndices i j := rotateIndex_neighbors _ _ _
  let g' := g ∘ r
  let f' := r.symm ∘ f
  have h' : CenterSystem G g' f' := center_system_equiv h r hRE
  have hg' : Function.Injective g' := hg.comp r.injective
  have he' (i j) : G.Adj (g' i) (g' j) ↔ neighboringIndices i j := (he _ _).trans (hRE _ _)
  have hx0 : f' x = 0 := by
    apply r.injective
    change r (r.symm (f x)) = r 0
    rw [Equiv.apply_symm_apply]
    exact (rotateIndex_at_zero (f x)).symm
  let u : Fin (k+1) := ⟨1,by omega⟩
  let v : Fin (k+1) := ⟨k,by omega⟩
  have vu : u.val = 1 := rfl
  have vv : v.val = k := rfl
  have yu : (f' y).val = 0 ∨ (f' y).val = 1 ∨ (f' y).val = k ∨
      (f' y).val = 2 ∨ (f' y).val = k-1 := by
    by_contra! hn
    have hne (l : Fin (k+1)) (hl : l.val = 1 ∨ l.val = k) : g' l ≠ y := by
      intro e
      have e' := congrArg f' e
      rw [h'.1] at e'
      have vv' := congrArg Fin.val e'
      omega
    have heN (l : Fin (k+1)) (hl : l.val = 1 ∨ l.val = k) : ¬G.Adj y (g' l) := by
      intro e
      have he2 := ((h'.2 y l).mp e).2
      rcases he2 with h | h
      · have hh := congrArg Fin.val h
        omega
      · have hRing := (ringIndex_iff _ _).mp h
        unfold RingIndex at hRing
        omega
    have centerX (l : Fin (k+1)) (hl : l.val = 1 ∨ l.val = k) : G.Adj x (g' l) := by
      apply (h'.2 x l).mpr
      refine ⟨?_,Or.inr ?_⟩
      · intro e
        have e' := congrArg f' e
        rw [hx0,h'.1] at e'
        have hh := congrArg Fin.val e'
        change 0 = l.val at hh
        omega
      · rw [hx0]
        exact ring_symm_index ((ring_neighbors_of_zero l (by omega)).mpr hl)
    have hu := (ring_neighbors_of_zero u (by omega)).mpr (Or.inl vu)
    have hv := (ring_neighbors_of_zero v (by omega)).mpr (Or.inr vv)
    have hneUV : g' u ≠ g' v := by
      intro e
      have hh := congrArg Fin.val (hg' e)
      omega
    exact hc (centerX u (Or.inl vu)) (centerX v (Or.inr vv)) hxy hneUV
      (hne u (Or.inl vu)) (hne v (Or.inr vv))
      (fun e => ring_triangle_free (by omega) _ _ _ hu hv ((he' _ _).mp e))
      (fun e => heN u (Or.inl vu) e.symm) (fun e => heN v (Or.inr vv) e.symm)
  have forbid (x y : V) (s : Fin (k+1)) (hX : rotateIndex s ⟨2,by omega⟩ = f' x)
      (hY : rotateIndex s ⟨4,by omega⟩ = f' y) : ¬G.Adj x y := by
    let t : Fin (k+1) ≃ Fin (k+1) := Equiv.ofBijective (rotateIndex s)
      ⟨rotateIndex_injective _, Finite.surjective_of_injective (rotateIndex_injective _)⟩
    have htAdj (i j) : neighboringIndices (t i) (t j) ↔ neighboringIndices i j := rotateIndex_neighbors _ _ _
    have ht := center_system_equiv h' t htAdj
    have h2 : (t.symm (f' x)).val = 2 := by
      change (t.symm _).val = _
      rw [← hX]
      exact congrArg Fin.val (t.symm_apply_apply ⟨2,by omega⟩)
    have h4 : (t.symm (f' y)).val = 4 := by
      rw [← hY]
      exact congrArg Fin.val (t.symm_apply_apply ⟨4,by omega⟩)
    exact centers_two_and_four_nonadjacent hk ht (hg'.comp t.injective)
      (fun i j => (he' _ _).trans (htAdj i j)) hB hL h2 h4
  have hnear : f' x = f' y ∨ neighboringIndices (f' x) (f' y) := by
    rw [hx0]
    rcases yu with h0|h1|hk'|h2|hl
    · exact Or.inl (Fin.ext h0.symm)
    · exact Or.inr ((ring_neighbors_of_zero _ (by omega)).mpr (Or.inl h1))
    · exact Or.inr ((ring_neighbors_of_zero _ (by omega)).mpr (Or.inr hk'))
    · exfalso
      let s : Fin (k+1) := ⟨k-1,by omega⟩
      apply forbid x y s ?_ ?_ hxy
      · apply Fin.ext
        simp only [rotateIndex,s,Fin.val_mk,hx0,Fin.val_zero]
        split <;> omega
      · apply Fin.ext
        simp only [rotateIndex,s,Fin.val_mk]
        split <;> omega
    · exfalso
      let s : Fin (k+1) := ⟨k-3,by omega⟩
      apply forbid y x s ?_ ?_ hxy.symm
      · apply Fin.ext
        simp only [rotateIndex,s,Fin.val_mk]
        split <;> omega
      · apply Fin.ext
        simp only [rotateIndex,s,Fin.val_mk,hx0,Fin.val_zero]
        split <;> omega
  rcases hnear with ee|ee
  · exact Or.inl (r.symm.injective ee)
  · exact Or.inr (by simpa only [f',Function.comp_apply,Equiv.apply_symm_apply] using (hRE _ _).mpr ee)

theorem centers_realize_blowup {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} {f : V → Fin (k+1)} (hk : 8 ≤ k)
    (hOdd : (k+1)%2 = 1) (h : CenterSystem G g f) (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hc : NoClaw G) (hB : bipMax G = k) (hL : Fintype.card V = leafMax G + (k-1)) :
    isLongOddCliqueBlowup G := by
  refine ⟨k+1,by omega,hOdd,f,fun i => ⟨g i,h.1 i⟩,?_⟩
  intro x y
  exact ⟨fun e => ⟨e.ne,cycle_centers_nonadjacent_eliminate hk h hg he hc hB hL e⟩,
    fun e => adjacent_fibers_complete hk hg he hB (h.2 x) (h.2 y) e.1 e.2⟩

theorem center_system_exists {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {g : Fin (k+1) → V} (hg : Function.Injective g)
    (he : ∀ i j, G.Adj (g i) (g j) ↔ neighboringIndices i j)
    (hC : ∀ x ∉ Set.range g, ∃ c, ∀ l, G.Adj x (g l) ↔ l = c ∨ neighboringIndices l c) :
    ∃ f, CenterSystem G g f := by
  classical
  let f : V → Fin (k+1) := fun x =>
    if h : x ∈ Set.range g then h.choose else (hC x h).choose
  have hf (i : Fin (k+1)) : f (g i) = i := by
    have h : g i ∈ Set.range g := ⟨i,rfl⟩
    unfold f
    rw [dif_pos h]
    exact hg h.choose_spec
  refine ⟨f,hf,?_⟩
  intro x i
  by_cases h : x ∈ Set.range g
  · obtain ⟨j,rfl⟩ := h
    rw [hf,he]
    constructor
    · intro e
      exact ⟨(he _ _).mpr e |>.ne,Or.inr (ring_symm_index e)⟩
    · rintro ⟨hne,e|e⟩
      · exact False.elim (hne (congrArg g e.symm))
      · exact ring_symm_index e
  · have hne : x ≠ g i := fun e => h ⟨i,e.symm⟩
    unfold f
    rw [dif_neg h, (hC x h).choose_spec i]
    exact ⟨fun e => ⟨hne,e⟩, fun e => e.2⟩

theorem forward_equality_clique_blowup {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hD : 4 ≤ diameter G)
    (hEq : leafMax G + bipMax G = Fintype.card V + 1) :
    isLongOddCliqueBlowup G := by
  classical
  letI : Nonempty V := hG.nonempty
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ hne (ecc G)
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup Finset.univ hne (G.dist a)
  have hFar : 4 ≤ G.dist a b := (ha.trans hb) ▸ hD
  obtain ⟨k,g,hk,hOdd,hab,hg,he,hB,hL,_,hTwo⟩ := equality_has_long_odd_dominating_cycle hG hEq a b hFar
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hab
  have hFar' : 4 ≤ G.dist (g i) (g j) := by rwa [hi,hj]
  have hC := all_outside_attachments_have_center hG hEq (by omega) hOdd hg he hTwo hL i j hFar'
  obtain ⟨f,h⟩ := center_system_exists hg he hC
  exact centers_realize_blowup (by omega) hOdd h hg he (equality_noClaw hG hEq) hB hL

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182

open Function Wowii.Spec.C182

theorem reverse_odd_shift_cover {m : ℕ} (hm : 3 ≤ m) (ho : m % 2 = 1)
    (A Z : Finset (Fin m))
    (hna : A.Nonempty) (hdis : Disjoint A Z)
    (hforw : ∀ a ∈ A, ∀ b : Fin m, (a.val + 1) % m = b.val → b ∈ Z)
    (hback : ∀ a ∈ A, ∀ b : Fin m, (b.val + 1) % m = a.val → b ∈ Z) :
    A.card + 1 ≤ Z.card := by
  classical
  letI : NeZero m := ⟨by omega⟩
  let e : Fin m ≃ Fin m := Equiv.addRight (1 : Fin m)
  have ev (a : Fin m) : (e a).val = (a.val + 1) % m := by
    change (a + 1 : Fin m).val = _
    rw [Fin.val_add]
    have h1 : (1 : Fin m).val = 1 := by
      change 1 % m = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
  have hAZ : A.map e.toEmbedding ⊆ Z := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact hforw a ha (e a) (ev a).symm
  have hZA : A ⊆ Z.map e.toEmbedding := by
    intro a ha
    let b := e.symm a
    have hb : e b = a := e.apply_symm_apply a
    refine Finset.mem_map.mpr ⟨b, hback a ha b ?_, hb⟩
    rw [← ev b, hb]
  by_contra hn
  have hZAeq : A = Z.map e.toEmbedding := by
    apply Finset.eq_of_subset_of_card_le hZA
    simpa using (show Z.card ≤ A.card by omega)
  have hstep2 : ∀ a ∈ A, e (e a) ∈ A := by
    intro a ha
    have hz : e a ∈ Z := hforw a ha (e a) (ev a).symm
    rw [hZAeq]
    exact Finset.mem_map.mpr ⟨e a, hz, rfl⟩
  have hstep_mod (a : Fin m) : (e (e a)).val = (a.val + 2) % m := by
    rw [ev, ev]
    simp [Nat.mod_add_mod, Nat.add_assoc]
  have hiter : ∀ (k : ℕ) (a : Fin m), a ∈ A →
        (⟨(a.val + 2 * k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ A := by
    intro k
    induction k with
    | zero =>
      intro a ha
      simpa [Nat.mod_eq_of_lt a.isLt] using ha
    | succ k ih =>
      intro a ha
      let b : Fin m := ⟨(a.val + 2 * k) % m, Nat.mod_lt _ (by omega)⟩
      have hb : b ∈ A := ih a ha
      convert hstep2 b hb using 1
      apply Fin.ext
      rw [hstep_mod]
      change (a.val + 2 * (k + 1)) % m = ((a.val + 2 * k) % m + 2) % m
      rw [Nat.mod_add_mod]
      congr 1
  obtain ⟨a, ha⟩ := hna
  have hea : e a ∈ A := by
    convert hiter (m / 2 + 1) a ha using 1
    apply Fin.ext
    rw [ev]
    change (a.val + 1) % m = (a.val + 2 * (m / 2 + 1)) % m
    have h : a.val + 2 * (m / 2 + 1) = a.val + 1 + m := by omega
    rw [h, Nat.add_mod_right]
  exact (Finset.disjoint_left.mp hdis hea) (hforw a ha (e a) (ev a).symm)




open scoped BigOperators

theorem reverse_fiber_card_upper {V : Type*} {m : ℕ} {f : V → Fin m}
    (hm : 3 ≤ m) (ho : m % 2 = 1) (S : Finset V)
    (hsmall : ∀ i, ({v ∈ S | f v = i} : Finset V).card ≤ 2)
    (hforbid : ∀ i j : Fin m, ({v ∈ S | f v = i} : Finset V).card = 2 →
      ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) →
      ({v ∈ S | f v = j} : Finset V).card = 0)
    (hmiss : (∀ i, ({v ∈ S | f v = i} : Finset V).card ≤ 1) →
      ∃ i, ({v ∈ S | f v = i} : Finset V).card = 0) :
    S.card ≤ m - 1 := by
  classical
  let c (i : Fin m) : ℕ := ({v ∈ S | f v = i} : Finset V).card
  let A : Finset (Fin m) := Finset.univ.filter fun i => c i = 2
  let Z : Finset (Fin m) := Finset.univ.filter fun i => c i = 0
  have hS : S.card = ∑ i : Fin m, c i :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hc : ∀ i, c i = (if i ∈ Zᶜ then 1 else 0) + (if i ∈ A then 1 else 0) := by
    intro i
    have hci : c i ≤ 2 := hsmall i
    simp only [Finset.mem_compl, A, Z, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hformula : S.card = m - Z.card + A.card := by
    calc
      S.card = ∑ i : Fin m, c i := hS
      _ = (∑ i : Fin m, if i ∈ Zᶜ then 1 else 0) +
          ∑ i : Fin m, if i ∈ A then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply hc
      _ = m - Z.card + A.card := by
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Nat.cast_id, Finset.card_compl, Fintype.card_fin]
  have hcardZ : Z.card ≤ m := by
    simpa using Finset.card_le_univ Z
  have hstrict : A.card + 1 ≤ Z.card := by
    by_cases ha : A.Nonempty
    · apply reverse_odd_shift_cover hm ho A Z ha
      · refine Finset.disjoint_left.mpr ?_
        intro i hi hz
        simp [A, Z] at hi hz
        omega
      · intro i hi j hij
        simp [A] at hi
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hforbid i j hi (Or.inl hij)
      · intro i hi j hij
        simp [A] at hi
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hforbid i j hi (Or.inr hij)
    · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
      obtain ⟨j, hj⟩ := hmiss (by
        intro i
        have hn : c i ≠ 2 := by
          intro hi
          have hm : i ∈ A := by simp [A, hi]
          simp [hempty] at hm
        have h := hsmall i
        change c i ≤ 2 at h
        change c i ≤ 1
        omega)
      have hz : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hZpos : 0 < Z.card := Finset.card_pos.mpr ⟨j, hz⟩
      simpa [hempty] using hZpos
  omega


theorem reverse_bipartite_subset_card_le {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 3 ≤ m) (ho : m % 2 = 1) (f : V → Fin m)
    (hF : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ neighboringIndices (f x) (f y)))
    (S : Finset V) (hB : (G.induce (↑S : Set V)).IsBipartite) :
    S.card ≤ m - 1 := by
  classical
  obtain ⟨C⟩ := hB
  let g (x : V) : Fin 2 := if hx : x ∈ S then C ⟨x, hx⟩ else 0
  have diff {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) : g x ≠ g y := by
    simpa only [g, dif_pos hx, dif_pos hy] using
      (C.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy)
  have diff2 {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
      (g x).val ≠ (g y).val :=
    fun he => diff hx hy hxy (Fin.ext he)
  apply reverse_fiber_card_upper hm ho S
  · intro i
    have h := Finset.card_le_card_of_injOn g
      (s := ({x ∈ S | f x = i} : Finset V)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      (by
        intro x hx y hy h
        change x ∈ ({x ∈ S | f x = i} : Finset V) at hx
        change y ∈ ({x ∈ S | f x = i} : Finset V) at hy
        obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy, hyi⟩ := Finset.mem_filter.mp hy
        by_contra hn
        exact (diff hx hy ((hF x y).mpr ⟨hn, Or.inl (hxi.trans hyi.symm)⟩)) h)
    simpa using h
  · intro i j hi hij
    by_contra hz
    have hij' : i ≠ j := by
      intro h
      subst j
      have he := hij.elim id id
      by_cases h : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt h] at he
        omega
      · have hM : i.val + 1 = m := by have hh := i.isLt; omega
        rw [hM, Nat.mod_self] at he
        omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega :
      1 < ({v ∈ S | f v = i} : Finset V).card)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyi⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz, hzj⟩ := Finset.mem_filter.mp hz
    have hax : G.Adj x y :=
      (hF x y).mpr ⟨hxy, Or.inl (hxi.trans hyi.symm)⟩
    have hbx : G.Adj x z := (hF x z).mpr ⟨by
      intro he
      exact hij' (hxi.symm.trans ((congrArg f he).trans hzj)),
      Or.inr (by simpa only [hxi, hzj] using hij)⟩
    have hcx : G.Adj y z := (hF y z).mpr ⟨by
      intro he
      exact hij' (hyi.symm.trans ((congrArg f he).trans hzj)),
      Or.inr (by simpa only [hyi, hzj] using hij)⟩
    have a := diff2 hx hy hax
    have b := diff2 hx hz hbx
    have c := diff2 hy hz hcx
    have ax := (g x).isLt
    have bx := (g y).isLt
    have cx := (g z).isLt
    omega
  · intro hsmall
    by_contra hz
    push_neg at hz
    have hex (i : Fin m) : ∃ x : V, x ∈ S ∧ f x = i := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hz i))
      exact ⟨x, Finset.mem_filter.mp hx⟩
    choose rep hs hrep using hex
    let q (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ (by omega)⟩
    let cc (k : ℕ) : Fin 2 := g (rep (q k))
    have hdiff (k : ℕ) : (cc k).val ≠ (cc (k + 1)).val := by
      have hadj : neighboringIndices (q k) (q (k + 1)) :=
        Or.inl (by simp [q, Nat.mod_add_mod])
      have hd : q k ≠ q (k + 1) := by
        intro he
        have he' := congrArg Fin.val he
        change k % m = (k + 1) % m at he'
        have hlt : k % m < m := Nat.mod_lt _ (by omega)
        have hmod : (k % m + 1) % m = (k + 1) % m := by simp only [Nat.mod_add_mod]
        rw [← hmod] at he'
        by_cases h : k % m + 1 < m
        · rw [Nat.mod_eq_of_lt h] at he'
          omega
        · have hM : k % m + 1 = m := by omega
          rw [hM, Nat.mod_self] at he'
          omega
      have he : G.Adj (rep (q k)) (rep (q (k + 1))) :=
        (hF _ _).mpr ⟨fun he => hd (by simpa only [hrep] using congrArg f he),
          Or.inr (by simpa only [hrep] using hadj)⟩
      exact diff2 (hs _) (hs _) he
    have htwo (k : ℕ) : (cc (k + 2)).val = (cc k).val := by
      have ha := hdiff k
      have hb := hdiff (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega] at hb
      have hka := (cc k).isLt
      have hkb := (cc (k + 1)).isLt
      have hkc := (cc (k + 2)).isLt
      omega
    have heven : ∀ t : ℕ, (cc (2 * t)).val = (cc 0).val := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [show 2 * (t + 1) = 2 * t + 2 by omega, htwo, iht]
    have h0m : cc m = cc 0 := by
      simp [cc, q]
    have hlast := heven (m / 2)
    have he : 2 * (m / 2) + 1 = m := by omega
    have hne := hdiff (2 * (m / 2))
    rw [he, h0m, hlast] at hne
    exact hne rfl

theorem reverse_exists_bipartite_subset_card {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 3 ≤ m) (f : V → Fin m) (hs : Function.Surjective f)
    (hF : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ neighboringIndices (f x) (f y))) :
    ∃ S : Finset V, S.card = m - 1 ∧ (G.induce (↑S : Set V)).IsBipartite := by
  classical
  letI : NeZero m := ⟨by omega⟩
  choose rep hrep using hs
  have hinj : Function.Injective rep := by
    intro i j h
    simpa only [hrep] using congrArg f h
  let I : Finset (Fin m) := Finset.univ.erase 0
  let S : Finset V := I.image rep
  refine ⟨S, ?_, ?_⟩
  · change (I.image rep).card = _
    rw [Finset.card_image_of_injOn hinj.injOn]
    simp [I]
  · let c (x : (↑S : Set V)) : Fin 2 :=
      ⟨(f x.val).val % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y ha hc
    have getrep (z : (↑S : Set V)) : ∃ i ∈ I, rep i = z.val := by
      apply Finset.mem_image.mp
      exact z.property
    obtain ⟨i, hi, hx⟩ := getrep x
    obtain ⟨j, hj, hy⟩ := getrep y
    have hfx : f x.val = i := hx ▸ hrep i
    have hfy : f y.val = j := hy ▸ hrep j
    have hne : i ≠ j := by
      intro he
      have hh : x.val = y.val := hx.symm.trans (he ▸ hy)
      exact ((hF x.val y.val).mp ha).1 hh
    have hn := (hF x.val y.val).mp ha
    rw [hfx, hfy] at hn
    have hp : i.val % 2 = j.val % 2 := by
      simpa only [c, hfx, hfy] using congrArg Fin.val hc
    have hzero : (0 : Fin m).val = 0 := by simp
    have hip : 0 < i.val := by
      have hine : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have him : i.val ≠ 0 := fun eq => hine (Fin.ext (eq.trans hzero.symm))
      omega
    have hjp : 0 < j.val := by
      have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hjm : j.val ≠ 0 := fun eq => hjne (Fin.ext (eq.trans hzero.symm))
      omega
    have hil := i.isLt
    have hjl := j.isLt
    rcases hn.2.resolve_left hne with he | he
    · by_cases h : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt h] at he
        omega
      · have hs : i.val + 1 = m := by omega
        rw [hs, Nat.mod_self] at he
        omega
    · by_cases h : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt h] at he
        omega
      · have hs : j.val + 1 = m := by omega
        rw [hs, Nat.mod_self] at he
        omega

theorem reverse_bipMax_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (hm : 3 ≤ m) (ho : m % 2 = 1) (f : V → Fin m) (hs : Function.Surjective f)
    (hF : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ neighboringIndices (f x) (f y))) :
    bipMax G = m - 1 := by
  classical
  unfold bipMax
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    exact reverse_bipartite_subset_card_le hm ho f hF S (Finset.mem_filter.mp hS).2
  · obtain ⟨S, hS, hB⟩ := reverse_exists_bipartite_subset_card hm f hs hF
    rw [← hS]
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hB⟩

end Wowii.Proofs.C182



namespace Wowii.Proofs.C182
open Wowii.Spec.C182
variable {V : Type*}

theorem reverse_exists_connected_dominating {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : V → Fin m) (hf : Function.Surjective f)
    (ha : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ neighboringIndices (f x) (f y))) :
    ∃ D : Finset V, D.card = m - 2 ∧ (G.induce (↑D : Set V)).Connected ∧
      (∀ v : V, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) := by
  classical
  let g : Fin m → V := fun i => Classical.choose (hf i)
  have hg (i : Fin m) : f (g i) = i := Classical.choose_spec (hf i)
  have hgi : Function.Injective g := fun i j h => by rw [← hg i, ← hg j, h]
  let I : Finset (Fin m) := Finset.univ.filter (fun i => 1 ≤ i.val ∧ i.val ≤ m - 2)
  let D := I.image g
  have hI (i : Fin m) : i ∈ I ↔ 1 ≤ i.val ∧ i.val ≤ m - 2 := by simp [I]
  let t : Fin (m-2) → Fin m := fun k => ⟨k.val+1, by have := k.isLt; omega⟩
  have ht : Function.Injective t := fun i j h => Fin.ext (by
    have hh := congrArg Fin.val h
    change i.val + 1 = j.val + 1 at hh
    omega)
  have hIt : (Finset.univ : Finset (Fin (m-2))).image t = I := by
    ext i
    constructor
    · intro h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact (hI _).mpr (by change 1 ≤ k.val + 1 ∧ k.val + 1 ≤ m - 2; have := k.isLt; omega)
    · intro h
      have hh := (hI i).mp h
      let k : Fin (m-2) := ⟨i.val-1, by omega⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext (by
        change i.val - 1 + 1 = i.val
        omega)⟩
  have hIc : I.card = m-2 := by
    rw [← hIt, Finset.card_image_of_injective _ ht]
    simp
  have hDc : D.card = m-2 := by
    change (I.image g).card = _
    rw [Finset.card_image_of_injective _ hgi, hIc]
  have hmD (i : Fin m) (hi : i ∈ I) : g i ∈ D :=
    Finset.mem_image.mpr ⟨i, hi, rfl⟩
  let w (k : ℕ) (hk : k < m-2) : ↑(↑D : Set V) :=
    ⟨g (t ⟨k,hk⟩), hmD _ ((hI _).mpr (by change 1 ≤ k+1 ∧ k+1 ≤ m-2; omega))⟩
  let Hd := G.induce (↑D : Set V)
  have hstep (k : ℕ) (hk : k+1 < m-2) : Hd.Adj (w k (by omega)) (w (k+1) hk) := by
    change G.Adj (g (t ⟨k,_⟩)) (g (t ⟨k+1,hk⟩))
    apply (ha _ _).mpr
    refine ⟨?_, Or.inr ?_⟩
    · intro he
      have h := congrArg Fin.val (ht (hgi he))
      change k = k + 1 at h
      omega
    · rw [hg, hg]
      left
      change (k+1+1)%m = k+1+1
      exact Nat.mod_eq_of_lt (by omega)
  have hreach (k : ℕ) (hk : k < m-2) : Hd.Reachable (w 0 (by omega)) (w k hk) := by
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      exact (ih (by omega)).trans (hstep k hk).reachable
  have hw (x : ↑(↑D : Set V)) : ∃ (k : ℕ) (hk : k < m-2), w k hk = x := by
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (show x.val ∈ I.image g from x.property)
    rw [← hIt] at hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨k.val, k.isLt, Subtype.ext he⟩
  refine ⟨D, hDc, ?_, ?_⟩
  · letI : Nonempty ↑(↑D : Set V) := ⟨w 0 (by omega)⟩
    refine ⟨?_⟩
    intro x y
    obtain ⟨i, hi, rfl⟩ := hw x
    obtain ⟨j, hj, rfl⟩ := hw y
    exact (hreach i hi).symm.trans (hreach j hj)
  · intro v
    by_cases hv : v ∈ D
    · exact Or.inl hv
    right
    let i := f v
    have hi := i.isLt
    have hdom (j : Fin m) (hj : j ∈ I)
        (hh : i = j ∨ neighboringIndices i j) : ∃ u ∈ D, G.Adj v u := by
      refine ⟨g j, hmD j hj, (ha _ _).mpr ⟨?_, ?_⟩⟩
      · intro h
        exact hv (h ▸ hmD j hj)
      · simpa [i, hg] using hh
    by_cases hmid : i ∈ I
    · exact hdom i hmid (Or.inl rfl)
    have hends : i.val = 0 ∨ i.val = m-1 := by rw [hI] at hmid; omega
    rcases hends with h0 | hlast
    · let j : Fin m := ⟨1, by omega⟩
      apply hdom j ((hI _).mpr (by change 1 ≤ 1 ∧ 1 ≤ m-2; omega))
      right; left
      change (i.val+1)%m = 1
      rw [h0]
      exact Nat.mod_eq_of_lt (by omega)
    · let j : Fin m := ⟨m-2, by omega⟩
      apply hdom j ((hI _).mpr (by change 1 ≤ m-2 ∧ m-2 ≤ m-2; omega))
      right; right
      change (m-2+1)%m = i.val
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182
variable {V : Type*}

theorem reverse_connected_dominating_card_lower {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (f : V → Fin m) (hf : Function.Surjective f)
    (ha : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ neighboringIndices (f x) (f y)))
    {D : Finset V} (hD : (G.induce (↑D : Set V)).Connected)
    (hcover : ∀ v : V, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) :
    m - 2 ≤ D.card := by
  classical
  by_cases hall : D.image f = Finset.univ
  · have hb := Finset.card_image_le (s := D) (f := f)
    rw [hall] at hb
    simp at hb
    omega
  have hz : ∃ z : Fin m, z ∉ D.image f := by
    by_contra! hc
    exact hall (Finset.eq_univ_of_forall hc)
  obtain ⟨z, hz⟩ := hz
  have hzlt := z.isLt
  let r (i : Fin m) : ℕ := if z.val ≤ i.val then i.val - z.val else i.val + m - z.val
  have hrlt (i : Fin m) : r i < m := by
    have := i.isLt
    dsimp [r]
    split <;> omega
  have hr0 (i : Fin m) : r i = 0 ↔ i = z := by
    have := i.isLt
    constructor
    · intro h
      apply Fin.ext
      dsimp [r] at h
      split at h <;> omega
    · rintro rfl
      simp [r]
  have hrsurj (k : ℕ) (hk : k < m) : ∃ i : Fin m, r i = k := by
    by_cases hh : k+z.val < m
    · refine ⟨⟨k+z.val,hh⟩, ?_⟩
      dsimp [r]; split <;> omega
    · refine ⟨⟨k+z.val-m, by omega⟩, ?_⟩
      dsimp [r]; split <;> omega
  have hrstep (i j : Fin m) (h : (i.val+1)%m = j.val) :
      r i + 1 = r j ∨ (r i + 1 = m ∧ r j = 0) := by
    have hi := i.isLt
    have hj := j.isLt
    by_cases hij : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hij] at h
      dsimp [r]
      split <;> split <;> omega
    · have hie : i.val+1=m := by omega
      rw [hie, Nat.mod_self] at h
      dsimp [r]
      split <;> split <;> omega
  let q (v : V) : ℕ := r (f v)
  have hqpos {v : V} (hv : v ∈ D) : 0 < q v := by
    by_contra! hh
    have h : q v = 0 := by omega
    exact hz (Finset.mem_image.mpr ⟨v,hv,(hr0 _).mp h⟩)
  have hstep {v w : V} (hh : G.Adj v w) :
      q v = q w ∨ (q v+1=q w ∨ (q v+1=m ∧ q w=0)) ∨
       (q w+1=q v ∨ (q w+1=m ∧ q v=0)) := by
    rcases (ha _ _).mp hh |>.2 with h | h | h
    · exact Or.inl (congrArg r h)
    · exact Or.inr (Or.inl (hrstep _ _ h))
    · exact Or.inr (Or.inr (hrstep _ _ h))
  let A := D.image q
  have hne : A.Nonempty := by
    obtain ⟨v⟩ := hD.nonempty
    exact ⟨q v.val, Finset.mem_image.mpr ⟨v.val,v.property,rfl⟩⟩
  let a := A.min' hne
  let b := A.max' hne
  have ham : a ∈ A := Finset.min'_mem _ _
  have hbm : b ∈ A := Finset.max'_mem _ _
  have hmin (k : ℕ) (h : k ∈ A) : a ≤ k := Finset.min'_le _ _ h
  have hmax (k : ℕ) (h : k ∈ A) : k ≤ b := Finset.le_max' _ _ h
  have hmem (v : V) (hv : v ∈ D) : q v ∈ A := Finset.mem_image.mpr ⟨v,hv,rfl⟩
  obtain ⟨x,hx,hax⟩ := Finset.mem_image.mp ham
  obtain ⟨y,hy,hby⟩ := Finset.mem_image.mp hbm
  have hapo : 0 < a := hax ▸ hqpos hx
  have hbpo : 0 < b := hby ▸ hqpos hy
  have halt : a < m := hax ▸ hrlt (f x)
  have hblt : b < m := hby ▸ hrlt (f y)
  have hlin (v w : ↑(↑D : Set V)) (h : (G.induce (↑D : Set V)).Adj v w) :
      q v.val ≤ q w.val + 1 ∧ q w.val ≤ q v.val + 1 := by
    have hv := hqpos v.property
    have hw := hqpos w.property
    rcases hstep (show G.Adj v.val w.val from h) with h' | (h' | ⟨_,h'⟩) | (h' | ⟨_,h'⟩) <;> omega
  have hfill (k : ℕ) (hak : a ≤ k) (hkb : k ≤ b) : k ∈ A := by
    by_contra hn
    have havoid (v : ↑(↑D : Set V)) : q v.val ≠ k := fun he => hn (he ▸ hmem v.val v.property)
    have hsame {v w : ↑(↑D : Set V)} (p : (G.induce (↑D : Set V)).Walk v w) :
        q v.val < k → q w.val < k := by
      induction p with
      | nil => exact id
      | cons h p ih =>
        rename_i u v w
        intro hu
        apply ih
        have hv := havoid v
        have hbw := (hlin u v h).2
        omega
    have hkx : q x < k := by
      have hnx := havoid ⟨x,hx⟩
      change q x ≠ k at hnx
      omega
    obtain ⟨p⟩ := hD.preconnected (⟨x,hx⟩ : ↑(↑D : Set V)) ⟨y,hy⟩
    have hky := hsame p hkx
    change q y < k at hky
    omega
  have hdom (k : ℕ) (hk : k < m) :
      ∃ j ∈ A, k = j ∨ (k+1=j ∨ (k+1=m ∧ j=0)) ∨
        (j+1=k ∨ (j+1=m ∧ k=0)) := by
    obtain ⟨i, hi⟩ := hrsurj k hk
    obtain ⟨v,hv⟩ := hf i
    have hq : q v = k := by dsimp [q]; rw [hv,hi]
    rcases hcover v with hvD | ⟨w,hw,ha'⟩
    · exact ⟨k, hq ▸ hmem v hvD,Or.inl rfl⟩
    · exact ⟨q w,hmem w hw,hq ▸ hstep ha'⟩
  have hApos (j : ℕ) (hj : j ∈ A) : 0 < j := by
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hj
    exact he ▸ hqpos hv
  obtain ⟨j1,hj1,hd1⟩ := hdom 1 (by omega)
  obtain ⟨jl,hjl,hdl⟩ := hdom (m-1) (by omega)
  obtain ⟨j0,hj0,hd0⟩ := hdom 0 (by omega)
  have ha2 : a ≤ 2 := by
    have h1 := hmin _ hj1
    have hp := hApos _ hj1
    rcases hd1 with h | (h | ⟨_,h⟩) | (h | ⟨_,h⟩) <;> omega
  have hb2 : m-2 ≤ b := by
    have hl := hmax _ hjl
    have hp := hApos _ hjl
    rcases hdl with h | (h | ⟨_,h⟩) | (h | ⟨_,h⟩) <;> omega
  have hend : a=1 ∨ b=m-1 := by
    have hmj := hmin _ hj0
    have hMj := hmax _ hj0
    have hp := hApos _ hj0
    rcases hd0 with h | (h | ⟨_,h⟩) | (h | ⟨h,_⟩) <;> omega
  have hsub : Finset.Icc a b ⊆ A := by
    intro k hk
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
    exact hfill k h1 h2
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcard' : A.card ≤ D.card := Finset.card_image_le
  omega
end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182
theorem equality_of_long_odd_clique_blowup {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h : isLongOddCliqueBlowup G) :
    leafMax G + bipMax G = Fintype.card V + 1 := by
  classical
  obtain ⟨m, hm, ho, f, hs, hF⟩ := h
  have hmn := Fintype.card_le_of_surjective f hs
  rw [Fintype.card_fin] at hmn
  have hn : 3 ≤ Fintype.card V := by omega
  have h3 : 3 ≤ m := by omega
  have hB := reverse_bipMax_eq h3 ho f hs hF
  obtain ⟨D, hd, hc, hcov⟩ := reverse_exists_connected_dominating h3 f hs hF
  have cov : ∀ v, Foundation.Covered G D v := by
    intro v
    rcases hcov v with hv | ⟨w,hw,ha⟩
    · exact Or.inl hv
    · exact Or.inr ⟨w, hw, ha.symm⟩
  have dlo := Foundation.domination_gives_leaves hc cov
  obtain ⟨T, ht, htcov, hopt⟩ := Foundation.optimal_leaf_tree_gives_domination hG hn
  have hhi := reverse_connected_dominating_card_lower h3 f hs hF ht (by
    intro v
    rcases htcov v with hv | ⟨w,hw,ha⟩
    · exact Or.inl hv
    · exact Or.inr ⟨w, hw, ha.symm⟩)
  omega

end Wowii.Proofs.C182

namespace Wowii.Proofs.C182
open Wowii.Spec.C182
universe u

theorem verified_ambient : ambientStatement.{u} :=
  ambient_from_baseline_and_classification
    (fun _ _ _ hn hc => Foundation.dw4 hc hn)
    (fun _ _ _ hc hd he => forward_equality_clique_blowup hc hd he)

theorem verified : statement.{u} :=
  induced_from_ambient verified_ambient

theorem verified_equality : equalityStatement.{u} := by
  intro V inst G hG hD
  exact ⟨forward_equality_clique_blowup hG hD, equality_of_long_odd_clique_blowup hG⟩

end Wowii.Proofs.C182
