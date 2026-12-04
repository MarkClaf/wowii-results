import Wowii.Spec.C324


namespace Wowii.Proofs.C324
open Wowii.Spec.C324

theorem insertDesc_length (d : ℕ) (xs : List ℕ) :
    (insertDesc d xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ≤ d <;> simp [insertDesc, h, ih]

theorem sortDesc_length (xs : List ℕ) : (sortDesc xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, insertDesc_length, ih]

theorem hhStep_length (xs : List ℕ) : (hhStep xs).length = xs.length - 1 := by
  cases xs with
  | nil => rfl
  | cons d ds =>
    have hc := congrArg List.length (List.take_append_drop d ds)
    simp only [List.length_append] at hc
    simp only [hhStep, sortDesc_length, List.length_append, List.length_map, List.length_cons]
    omega

theorem mem_insertDesc {d y : ℕ} {xs : List ℕ} :
    y ∈ insertDesc d xs ↔ y = d ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons x xs ih =>
    by_cases h : x ≤ d
    · simp only [insertDesc, if_pos h, List.mem_cons]
    · simp only [insertDesc, if_neg h, List.mem_cons, ih]
      tauto

theorem insertDesc_sorted {d : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (fun a b => b ≤ a)) :
    (insertDesc d xs).Pairwise (fun a b => b ≤ a) := by
  induction xs with
  | nil => simp [insertDesc]
  | cons x xs ih =>
    have hx := List.pairwise_cons.mp hs
    by_cases hxd : x ≤ d
    · simp only [insertDesc, if_pos hxd]
      refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro y hy
      rcases List.mem_cons.mp hy with he | hm
      · subst y; omega
      · exact (hx.1 y hm).trans hxd
    · simp only [insertDesc, if_neg hxd]
      refine List.pairwise_cons.mpr ⟨?_, ih hx.2⟩
      intro y hy
      rcases mem_insertDesc.mp hy with he | hm
      · subst y; omega
      · exact hx.1 y hm

theorem sortDesc_sorted (xs : List ℕ) :
    (sortDesc xs).Pairwise (fun a b => b ≤ a) := by
  induction xs with
  | nil => simp [sortDesc]
  | cons x xs ih => simpa only [sortDesc] using (insertDesc_sorted (d := x) ih)

theorem hhStep_sorted (xs : List ℕ) : (hhStep xs).Pairwise (fun a b => b ≤ a) := by
  cases xs with
  | nil => simp [hhStep]
  | cons d ds => exact sortDesc_sorted _

theorem all_zero_of_head_zero {xs : List ℕ}
    (hs : xs.Pairwise (fun a b => b ≤ a)) (hz : xs.headD 0 = 0) :
    ∀ y ∈ xs, y = 0 := by
  cases xs with
  | nil => simp
  | cons x tail =>
    change x = 0 at hz
    intro y hy
    rcases List.mem_cons.mp hy with he | hm
    · exact he.trans hz
    · have hle : y ≤ x := (List.pairwise_cons.mp hs).1 y hm
      omega

inductive HHTrace : List ℕ → List ℕ → Prop
  | stop (xs) : xs.headD 0 = 0 → HHTrace xs xs
  | step (xs ys) : xs.headD 0 ≠ 0 → HHTrace (hhStep xs) ys → HHTrace xs ys

theorem allZeroResidue_trace (fuel : ℕ) (xs : List ℕ) (hlen : xs.length ≤ fuel)
    (hs : xs.Pairwise (fun a b => b ≤ a)) :
    ∃ ys, HHTrace xs ys ∧ (∀ y ∈ ys, y = 0) ∧ allZeroResidue fuel xs = ys.length := by
  induction fuel generalizing xs with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨[], .stop [] rfl, by simp, rfl⟩
  | succ fuel ih =>
    by_cases hz : xs.headD 0 = 0
    · exact ⟨xs, .stop xs hz, all_zero_of_head_zero hs hz, by simp only [allZeroResidue, if_pos hz]⟩
    · have hnext : (hhStep xs).length ≤ fuel := by
        rw [hhStep_length]
        omega
      obtain ⟨ys, ht, hy, hEq⟩ := ih (hhStep xs) hnext (hhStep_sorted xs)
      exact ⟨ys, .step xs ys hz ht, hy, by simpa only [allZeroResidue, if_neg hz] using hEq⟩

end Wowii.Proofs.C324


namespace Wowii.Proofs.C324

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def nbr (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj v)

omit [DecidableEq V] in
theorem mem_nbr {G : SimpleGraph V} {u v : V} : u ∈ nbr G v ↔ G.Adj v u := by
  classical
  simp [nbr]

theorem switch_partner (G : SimpleGraph V) {v a b : V}
    (hva : v ≠ a) (_hab : a ≠ b) (hvb : G.Adj v b) (hvna : ¬ G.Adj v a)
    (hdeg : (nbr G b).card ≤ (nbr G a).card) :
    ∃ c, c ≠ v ∧ c ≠ a ∧ c ≠ b ∧ G.Adj a c ∧ ¬ G.Adj b c := by
  classical
  by_contra! h
  let A := (nbr G a).erase b
  let B := (nbr G b).erase a
  have hAB : A ⊆ B.erase v := by
    intro c hc
    have hc' := Finset.mem_erase.mp hc
    have hac := mem_nbr.mp hc'.2
    have hcv : c ≠ v := fun e => hvna (e ▸ hac).symm
    have hca : c ≠ a := hac.ne.symm
    have hbc := h c hcv hca hc'.1 hac
    exact Finset.mem_erase.mpr ⟨hcv,Finset.mem_erase.mpr ⟨hca,mem_nbr.mpr hbc⟩⟩
  have hvB : v ∈ B := Finset.mem_erase.mpr ⟨hva,mem_nbr.mpr hvb.symm⟩
  have hcard := Finset.card_le_card hAB
  rw [Finset.card_erase_of_mem hvB] at hcard
  have hpos : 0 < B.card := Finset.card_pos.mpr ⟨v,hvB⟩
  have hCA : B.card ≤ A.card := by
    by_cases hE : G.Adj a b
    · have htA : b ∈ nbr G a := mem_nbr.mpr hE
      have htB : a ∈ nbr G b := mem_nbr.mpr hE.symm
      dsimp only [A,B]
      rw [Finset.card_erase_of_mem htA, Finset.card_erase_of_mem htB]
      omega
    · have htA : b ∉ nbr G a := fun h => hE (mem_nbr.mp h)
      have htB : a ∉ nbr G b := fun h => hE (mem_nbr.mp h).symm
      dsimp only [A,B]
      rwa [Finset.erase_eq_of_notMem htA, Finset.erase_eq_of_notMem htB]
  omega

def isEdgePair (u v x y : V) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

omit [Fintype V] [DecidableEq V] in
theorem isEdgePair_symm {u v x y : V} : isEdgePair u v x y → isEdgePair u v y x := by
  rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
  · exact Or.inr ⟨h2,h1⟩
  · exact Or.inl ⟨h2,h1⟩

def switchedGraph (G : SimpleGraph V) (v a b c : V)
    (hva : v ≠ a) (hbc : b ≠ c) : SimpleGraph V where
  Adj x y :=
    (G.Adj x y ∧ ¬ isEdgePair v b x y ∧ ¬ isEdgePair a c x y) ∨
       isEdgePair v a x y ∨ isEdgePair b c x y
  symm := by
    intro x y h
    rcases h with h | h | h
    · exact Or.inl ⟨h.1.symm,fun he => h.2.1 (isEdgePair_symm he),fun he => h.2.2 (isEdgePair_symm he)⟩
    · exact Or.inr (Or.inl (isEdgePair_symm h))
    · exact Or.inr (Or.inr (isEdgePair_symm h))
  loopless := by
    intro x h
    rcases h with h | h | h
    · exact G.loopless x h.1
    · rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hva (h1.symm.trans h2)
      · exact hva (h2.symm.trans h1)
    · rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hbc (h1.symm.trans h2)
      · exact hbc (h2.symm.trans h1)


theorem card_switch_one {G : SimpleGraph V} {x old new : V}
    (ho : G.Adj x old) (hn : ¬ G.Adj x new) (_hne : new ≠ old) :
    (insert new ((nbr G x).erase old)).card = (nbr G x).card := by
  classical
  have hwnd : new ∉ (nbr G x).erase old := fun h => hn (mem_nbr.mp (Finset.mem_of_mem_erase h))
  rw [Finset.card_insert_of_notMem hwnd, Finset.card_erase_add_one (mem_nbr.mpr ho)]

theorem switched_nbrs (G : SimpleGraph V) {v a b c : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let H := switchedGraph G v a b c hva hbc
    nbr H v = insert a ((nbr G v).erase b) ∧
    nbr H a = insert v ((nbr G a).erase c) ∧
    nbr H b = insert c ((nbr G b).erase v) ∧
    nbr H c = insert b ((nbr G c).erase a) ∧
    ∀ x, x ≠ v → x ≠ a → x ≠ b → x ≠ c → nbr H x = nbr G x := by
  classical
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    try (ext x
         simp only [Finset.mem_insert, Finset.mem_erase, mem_nbr, switchedGraph, isEdgePair,
           hva, hva.symm, hvb, hvb.symm, hvc, hvc.symm, hab, hab.symm, hac, hac.symm,
           hbc, hbc.symm, true_and, false_and, or_false, false_or, not_false_eq_true, and_true]
         tauto)
  intro x hxv hxa hxb hxc
  ext y
  simp [mem_nbr,switchedGraph,isEdgePair,hxv,hxa,hxb,hxc]

theorem switch_preserves_degrees (G : SimpleGraph V) {v a b c : V}
    (hva : v ≠ a) (hvb : G.Adj v b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : G.Adj a c) (hbc : b ≠ c)
    (hvna : ¬G.Adj v a) (hbnc : ¬G.Adj b c) :
    let H := switchedGraph G v a b c hva hbc
    (∀ x, (nbr H x).card = (nbr G x).card) ∧ H.Adj v a ∧ ¬H.Adj v b := by
  classical
  dsimp only
  obtain ⟨hv,ha,hb,hhc,hother⟩ := switched_nbrs G hva hvb.ne hvc hab hac.ne hbc
  refine ⟨?_,?_⟩
  · intro x
    by_cases hxv : x = v
    · subst x
      rw [hv,card_switch_one hvb hvna hab]
    by_cases hxa : x = a
    · subst x
      rw [ha,card_switch_one hac (fun h => hvna h.symm) hvc]
    by_cases hxb : x = b
    · subst x
      rw [hb,card_switch_one hvb.symm ‹¬G.Adj b c› hvc.symm]
    by_cases hxc : x = c
    · subst x
      rw [hhc,card_switch_one hac.symm (fun h => ‹¬G.Adj b c› h.symm) hab.symm]
    · rw [hother x hxv hxa hxb hxc]
  · have h1 : a ∈ nbr (switchedGraph G v a b c hva hbc) v := by simp [hv]
    have h2 : b ∉ nbr (switchedGraph G v a b c hva hbc) v := by simp [hv,hab.symm]
    exact ⟨mem_nbr.mp h1,fun h => h2 (mem_nbr.mpr h)⟩


theorem realize_prescribed_largest_neighbors (G : SimpleGraph V) (v : V) (S : Finset V)
    (hvS : v ∉ S) (hs : S.card = (nbr G v).card)
    (hlargest : ∀ a ∈ S, ∀ b, b ≠ v → b ∉ S → (nbr G b).card ≤ (nbr G a).card) :
    ∃ H : SimpleGraph V, (∀ x, (nbr H x).card = (nbr G x).card) ∧ nbr H v = S := by
  classical
  letI : Fintype (SimpleGraph V) := Fintype.ofFinite _
  let allowed : Finset (SimpleGraph V) := Finset.univ.filter
    (fun H => ∀ x, (nbr H x).card = (nbr G x).card)
  let score (H : SimpleGraph V) := (S ∩ nbr H v).card
  have hGood : G ∈ allowed := by simp [allowed]
  obtain ⟨H,hH,hmax⟩ := Finset.exists_max_image allowed score ⟨G,hGood⟩
  have hd := (Finset.mem_filter.mp hH).2
  refine ⟨H,hd,?_⟩
  by_contra hne
  have he : (nbr H v).card = S.card := (hd v).trans hs.symm
  have hnot1 : ¬S ⊆ nbr H v := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  have hnot2 : ¬nbr H v ⊆ S := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨a,haS,haH⟩ := Finset.not_subset.mp hnot1
  obtain ⟨b,hbH,hbS⟩ := Finset.not_subset.mp hnot2
  have hvb : H.Adj v b := mem_nbr.mp hbH
  have hvna : ¬ H.Adj v a := fun h => haH (mem_nbr.mpr h)
  have hva : v ≠ a := fun h => hvS (h.symm ▸ haS)
  have hab : a ≠ b := fun h => hbS (h ▸ haS)
  have hba := hlargest a haS b hvb.ne.symm hbS
  rw [← hd b,← hd a] at hba
  obtain ⟨c,hcv,hca,hcb,hac,hbc⟩ := switch_partner H hva hab hvb hvna hba
  let H' := switchedGraph H v a b c hva hcb.symm
  have hHA : H' ∈ allowed := by
    have hstep := (switch_preserves_degrees H hva hvb hcv.symm hab hac hcb.symm hvna hbc).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x => (hstep x).trans (hd x)⟩
  have heq : S ∩ nbr H' v = insert a (S ∩ nbr H v) := by
    have hV := (switched_nbrs H hva hvb.ne hcv.symm hab hca.symm hcb.symm).1
    change S ∩ nbr (switchedGraph H v a b c hva hcb.symm) v = _
    rw [hV]
    ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro ⟨hx,h | ⟨_,hy⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hx,hy⟩
    · rintro (rfl | ⟨hx,hy⟩)
      · exact ⟨haS,Or.inl rfl⟩
      · exact ⟨hx,Or.inr ⟨fun h => hbS (h ▸ hx),hy⟩⟩
  have hnot : a ∉ S ∩ nbr H v := fun h => haH (Finset.mem_inter.mp h).2
  have hlt : score H' = score H + 1 := by
    unfold score
    rw [heq,Finset.card_insert_of_notMem hnot]
  have h := hmax H' hHA
  omega


theorem induced_delete_nbr {H : SimpleGraph V} (v : V)
    (x : (↑({v}ᶜ : Set V))) :
    (by
      classical
      exact (nbr (H.induce ({v}ᶜ : Set V)) x).card) =
      ((nbr H x.val).erase v).card := by
  classical
  let E : (↑({v}ᶜ : Set V)) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hEq : (nbr (H.induce ({v}ᶜ : Set V)) x).map E = (nbr H x.val).erase v := by
    ext y
    rw [Finset.mem_map, Finset.mem_erase, mem_nbr]
    constructor
    · rintro ⟨w,hw,rfl⟩
      change w.val ≠ v ∧ H.Adj x.val w.val
      have ha : (H.induce ({v}ᶜ : Set V)).Adj x w := mem_nbr.mp hw
      exact ⟨fun h => w.property (Set.mem_singleton_iff.mpr h),ha⟩
    · rintro ⟨hy,ha⟩
      let w : (↑({v}ᶜ : Set V)) := ⟨y,by simpa using hy⟩
      exact ⟨w,mem_nbr.mpr ha,rfl⟩
  rw [← hEq,Finset.card_map]

theorem realize_degree_reduction (G : SimpleGraph V) (v : V) (S : Finset V)
    (hvS : v ∉ S) (hs : S.card = (nbr G v).card)
    (hlargest : ∀ a ∈ S, ∀ b, b ≠ v → b ∉ S → (nbr G b).card ≤ (nbr G a).card) :
    ∃ K : SimpleGraph (↑({v}ᶜ : Set V)), ∀ x : (↑({v}ᶜ : Set V)),
      (by classical exact (nbr K x).card) = (nbr G x.val).card - (if x.val ∈ S then 1 else 0) := by
  classical
  obtain ⟨H,hd,hH⟩ := realize_prescribed_largest_neighbors G v S hvS hs hlargest
  refine ⟨H.induce ({v}ᶜ : Set V),?_⟩
  intro x
  rw [induced_delete_nbr]
  by_cases hx : x.val ∈ S
  · have hv : v ∈ nbr H x.val := by
      rw [← hH] at hx
      exact mem_nbr.mpr (mem_nbr.mp hx).symm
    rw [Finset.card_erase_of_mem hv,hd,if_pos hx]
  · have hv : v ∉ nbr H x.val := by
      intro h
      have hh : x.val ∈ nbr H v := mem_nbr.mpr (mem_nbr.mp h).symm
      exact hx (hH ▸ hh)
    rw [Finset.erase_eq_of_notMem hv,hd,if_neg hx,Nat.sub_zero]


theorem exists_largest_subset (G : SimpleGraph V) (v : V) :
    ∃ S : Finset V, v ∉ S ∧ S.card = (nbr G v).card ∧
      ∀ a ∈ S, ∀ b, b ≠ v → b ∉ S → (nbr G b).card ≤ (nbr G a).card := by
  classical
  let A := (Finset.univ : Finset V).erase v
  let F := A.powerset.filter fun S => S.card = (nbr G v).card
  let score (S : Finset V) := ∑ x ∈ S, (nbr G x).card
  have hsub : nbr G v ⊆ A := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_nbr.mp hx).ne.symm,Finset.mem_univ _⟩
  have hN : nbr G v ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,rfl⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F score ⟨_,hN⟩
  have hSA := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hC := (Finset.mem_filter.mp hS).2
  refine ⟨S,(fun h => Finset.notMem_erase v _ (hSA h)),hC,?_⟩
  intro a ha b hbv hbS
  let S' := insert b (S.erase a)
  have hbA : b ∈ A := Finset.mem_erase.mpr ⟨hbv,Finset.mem_univ _⟩
  have hf : b ∉ S.erase a := fun h => hbS (Finset.mem_of_mem_erase h)
  have hSf : S' ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbA (fun x h => hSA (Finset.mem_of_mem_erase h))),?_⟩
    dsimp [S']
    rw [Finset.card_insert_of_notMem hf,Finset.card_erase_add_one ha,hC]
  have h1 := hmax S' hSf
  have hstep : score S' + (nbr G a).card = score S + (nbr G b).card := by
    have hh := Finset.sum_erase_add (f := fun x => (nbr G x).card) S ha
    dsimp only at hh
    unfold S' score
    rw [Finset.sum_insert hf]
    omega
  omega

theorem one_Havel_Hakimi_graph_step (G : SimpleGraph V) (v : V) :
    ∃ (S : Finset V) (K : SimpleGraph (↑({v}ᶜ : Set V))),
      v ∉ S ∧ S.card = (nbr G v).card ∧
      (∀ a ∈ S, ∀ b, b ≠ v → b ∉ S → (nbr G b).card ≤ (nbr G a).card) ∧
      ∀ x : (↑({v}ᶜ : Set V)), (by classical exact (nbr K x).card) =
        (nbr G x.val).card - (if x.val ∈ S then 1 else 0) := by
  classical
  obtain ⟨S,hs,hcard,hmax⟩ := exists_largest_subset G v
  obtain ⟨K,hK⟩ := realize_degree_reduction G v S hs hcard hmax
  exact ⟨S,K,hs,hcard,hmax,hK⟩

end Wowii.Proofs.C324

namespace Wowii.Proofs.C324
open Wowii.Spec.C324

def insertRanked {V : Type*} (degree : V → ℕ) (v : V) : List V → List V
  | [] => [v]
  | x :: xs => if degree x ≤ degree v then v :: x :: xs else x :: insertRanked degree v xs

def sortRanked {V : Type*} (degree : V → ℕ) : List V → List V
  | [] => []
  | v :: vs => insertRanked degree v (sortRanked degree vs)

theorem map_insertRanked {V : Type*} (f : V → ℕ) (v : V) (xs : List V) :
    (insertRanked f v xs).map f = insertDesc (f v) (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x ≤ f v <;> simp [insertRanked,insertDesc,h,ih]

theorem map_sortRanked {V : Type*} (f : V → ℕ) (xs : List V) :
    (sortRanked f xs).map f = sortDesc (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sortRanked, List.map_cons, map_insertRanked, sortDesc, ih]

theorem insertRanked_perm {V : Type*} (f : V → ℕ) (v : V) (xs : List V) :
    (insertRanked f v xs).Perm (v::xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x ≤ f v
    · simp [insertRanked,h]
    · simpa only [insertRanked,if_neg h] using (ih.cons x).trans (List.Perm.swap v x xs)

theorem sortRanked_perm {V : Type*} (f : V → ℕ) (xs : List V) :
    (sortRanked f xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (insertRanked_perm f x _).trans (ih.cons x)

theorem sorted_representation {V : Type*} (f : V → ℕ) (xs : List V)
    (hn : xs.Nodup) :
    ∃ ys : List V, ys.Nodup ∧ ys.Perm xs ∧ ys.map f = sortDesc (xs.map f) := by
  have hp := sortRanked_perm f xs
  exact ⟨_,hp.nodup_iff.mpr hn,hp,map_sortRanked f xs⟩

theorem take_drop_degree_order {V : Type*} (f : V → ℕ) (xs : List V) (d : ℕ)
    (hs : (xs.map f).Pairwise (fun a b => b ≤ a)) :
    ∀ a ∈ xs.take d, ∀ b ∈ xs.drop d, f b ≤ f a := by
  have hm : (xs.take d).map f ++ (xs.drop d).map f = xs.map f := by
    rw [← List.map_append,List.take_append_drop]
  rw [← hm,List.pairwise_append] at hs
  intro a ha b hb
  exact hs.2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)

end Wowii.Proofs.C324

namespace Wowii.Proofs.C324
open Wowii.Spec.C324

noncomputable def degreeKey {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) : ℕ := (nbr G x).card

theorem map_keys_delete {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (vs : List V)
    (hd : (v :: vs).Nodup) (hv : ∀ w, w ∈ v :: vs)
    (hs : (vs.map (degreeKey G)).Pairwise (fun a b => b ≤ a)) :
    ∃ (K : SimpleGraph (↑({v}ᶜ : Set V))) (ys : List (↑({v}ᶜ : Set V))),
      ys.Nodup ∧ (∀ w, w ∈ ys) ∧
      ys.map (degreeKey K) =
        hhStep ((v :: vs).map (degreeKey G)) ∧
      (∀ a ∈ vs.take (degreeKey G v), 0 < degreeKey G a) := by
  classical
  let d := degreeKey G v
  have hvOut := (List.nodup_cons.mp hd).1
  have htail := (List.nodup_cons.mp hd).2
  have hall : ∀ w, w ≠ v → w ∈ vs := by
    intro w hw
    rcases List.mem_cons.mp (hv w) with h | h
    · exact (hw h).elim
    · exact h
  have hmax : d ≤ vs.length := by
    have hsub : nbr G v ⊆ vs.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (hall x (mem_nbr.mp hx).ne.symm)
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup htail] at hc
    exact hc
  let S := (vs.take d).toFinset
  have hsV : v ∉ S := by
    intro h
    exact hvOut (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have hc : S.card = d := by
    unfold S
    rw [List.toFinset_card_of_nodup (htail.take (i := d)),List.length_take,Nat.min_eq_left hmax]
  have hlarge : ∀ a ∈ S, ∀ b, b ≠ v → b ∉ S → (nbr G b).card ≤ (nbr G a).card := by
    intro a ha b hb hbn
    apply take_drop_degree_order (degreeKey G) vs d hs a (List.mem_toFinset.mp ha) b
    have hm : b ∈ vs.take d ++ vs.drop d := by rw [List.take_append_drop]; exact hall b hb
    rcases List.mem_append.mp hm with hm | hm
    · exact (hbn (List.mem_toFinset.mpr hm)).elim
    · exact hm
  obtain ⟨H,hDeg,hSet⟩ := realize_prescribed_largest_neighbors G v S hsV hc hlarge
  let K := H.induce ({v}ᶜ : Set V)
  let liftV (u : V) (hu : u ∈ vs) : (↑({v}ᶜ : Set V)) := ⟨u,by
    change u ∉ ({v} : Set V)
    intro hm
    have he : u = v := Set.mem_singleton_iff.mp hm
    exact hvOut (he ▸ hu)⟩
  let zs : List (↑({v}ᶜ : Set V)) := vs.pmap liftV (fun _ h => h)
  have hvzs : zs.map Subtype.val = vs := by
    have hAux : ∀ (xs : List V) (hs : ∀ x ∈ xs, x ∈ vs),
        (xs.pmap liftV hs).map Subtype.val = xs := by
      intro xs
      induction xs with
      | nil => intro hs; rfl
      | cons x xs ih =>
        intro hs
        simp only [List.pmap,List.map_cons]
        exact congrArg (List.cons x) (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))
    exact hAux vs (fun _ h => h)
  have proofNd : (zs.map Subtype.val).Nodup := hvzs.symm ▸ htail
  have hzNd : zs.Nodup := List.Nodup.of_map Subtype.val proofNd
  have hzAll (w : (↑({v}ᶜ : Set V))) : w ∈ zs := by
    have hw : w.val ≠ v := fun he => w.property (Set.mem_singleton_iff.mpr he)
    have hmw : w.val ∈ zs.map Subtype.val := by rw [hvzs]; exact hall _ hw
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hmw
    exact (Subtype.ext he : t = w) ▸ ht
  have hK (x : (↑({v}ᶜ : Set V))) :
      degreeKey K x = degreeKey G x.val - (if x.val ∈ S then 1 else 0) := by
    unfold degreeKey K
    rw [induced_delete_nbr]
    by_cases hx : x.val ∈ S
    · have hv : v ∈ nbr H x.val := by
        rw [← hSet] at hx
        exact mem_nbr.mpr (mem_nbr.mp hx).symm
      rw [Finset.card_erase_of_mem hv,hDeg,if_pos hx]
    · have hv : v ∉ nbr H x.val := by
        intro hh
        exact hx (hSet ▸ mem_nbr.mpr (mem_nbr.mp hh).symm)
      rw [Finset.erase_eq_of_notMem hv,hDeg,if_neg hx,Nat.sub_zero]
  have hL : zs.map (degreeKey K) =
      ((vs.take d).map (degreeKey G)).map Nat.pred ++ (vs.drop d).map (degreeKey G) := by
    have hbase : zs.map (degreeKey K) =
        vs.map (fun u => degreeKey G u - if u ∈ S then 1 else 0) := by
      rw [← hvzs,List.map_map]
      exact List.map_congr_left (fun x _ => hK x)
    rw [hbase,← List.take_append_drop d vs,List.map_append]
    -- Rewrite only the unsplit input; the right-hand side retains the original sublists.
    have ha : (vs.take d).map (fun u => degreeKey G u - if u ∈ S then 1 else 0) =
        ((vs.take d).map (degreeKey G)).map Nat.pred := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      rw [if_pos (List.mem_toFinset.mpr hx)]
      rfl
    have hb : (vs.drop d).map (fun u => degreeKey G u - if u ∈ S then 1 else 0) =
        (vs.drop d).map (degreeKey G) := by
      have hdis := (List.nodup_append.mp (show (vs.take d ++ vs.drop d).Nodup by
        simpa only [List.take_append_drop] using htail)).2.2
      apply List.map_congr_left
      intro x hx
      have hn : x ∉ S := fun hm => hdis x (List.mem_toFinset.mp hm) x hx rfl
      rw [if_neg hn,Nat.sub_zero]
    simpa only [List.take_append_drop] using congrArg₂ (· ++ ·) ha hb
  let ys := sortRanked (degreeKey K) zs
  have hy := sortRanked_perm (degreeKey K) zs
  refine ⟨K,ys,hy.nodup_iff.mpr hzNd,fun w => hy.mem_iff.mpr (hzAll w),?_,?_⟩
  · change (sortRanked (degreeKey K) zs).map (degreeKey K) =
      hhStep ((v :: vs).map (degreeKey G))
    rw [map_sortRanked,hL]
    simp only [List.map_cons,hhStep,← List.map_take,← List.map_drop]
    rfl
  · intro a ha
    have haS : a ∈ S := List.mem_toFinset.mpr ha
    have haV : a ∈ nbr H v := hSet.symm ▸ haS
    have hva : v ∈ nbr H a := mem_nbr.mpr (mem_nbr.mp haV).symm
    change 0 < (nbr G a).card
    rw [← hDeg a]
    exact Finset.card_pos.mpr ⟨v,hva⟩

end Wowii.Proofs.C324

namespace Wowii.Proofs.C324.Reverse
open List

/-- After a reverse step, the inserted minimum is d. The entries in a are
the increased entries in their new state; b consists of unchanged entries. -/
structure Move (r d : ℕ) (a b : List ℕ) : Prop where
  size : a.length = d
  pivot : d ≤ r
  inc_pos : ∀ x ∈ a, 0 < x
  inc_cap : ∀ x ∈ a, x ≤ r
  largest : ∀ x ∈ a, ∀ y ∈ b, y ≤ x
  smallest : ∀ x ∈ a ++ b, d ≤ x

theorem top_survives {r d : ℕ} {a b : List ℕ} (h : Move r d a b)
    (hr : r ∈ a.map Nat.pred ++ b) :
    r ∈ b ∧ ∀ x ∈ a, x = r := by
  have hb : r ∈ b := by
    rcases List.mem_append.mp hr with ha | hb
    · obtain ⟨x,hx,hxr⟩ := List.mem_map.mp ha
      have hc := h.inc_cap x hx
      have hp := h.inc_pos x hx
      rw [Nat.pred_eq_sub_one] at hxr
      omega
    · exact hb
  exact ⟨hb, fun x hx => le_antisymm (h.inc_cap x hx) (h.largest x hx r hb)⟩

theorem positive_after_top_has_no_old_zero {r d : ℕ} {a b : List ℕ} (h : Move r d a b)
    (hr : r ∈ a.map Nat.pred ++ b) (h3 : 3 ≤ r) (hd : 0 < d) :
    0 ∉ a.map Nat.pred ++ b := by
  obtain ⟨_,ha⟩ := top_survives h hr
  intro hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨x,hx,hx0⟩ := List.mem_map.mp hz
    have := ha x hx
    rw [Nat.pred_eq_sub_one] at hx0
    omega
  · have hb := h.smallest 0 (List.mem_append_right _ hz)
    omega

def tally (f : ℕ → Bool) (xs : List ℕ) : ℕ := (xs.filter f).length

theorem tally_of_const_on {f : ℕ → Bool} {xs : List ℕ} {flag : Bool}
    (hc : ∀ x ∈ xs, f x = flag) :
    tally f xs = if flag then xs.length else 0 := by
  induction xs with
  | nil => cases flag <;> rfl
  | cons x xs ih =>
    have he := hc x (by simp)
    have ht := ih (fun a ha => hc a (by simp [ha]))
    simp only [tally, List.filter_cons, he] at *
    cases flag <;> simp_all

theorem tally_cons (f : ℕ → Bool) (x : ℕ) (xs : List ℕ) :
    tally f (x::xs) = tally f xs + (if f x then 1 else 0) := by
  unfold tally
  rw [List.filter_cons]
  split <;> simp

theorem tally_append (f : ℕ → Bool) (a b : List ℕ) :
    tally f (a ++ b) = tally f a + tally f b := by
  simp [tally]

theorem high_count_monotone (r d : ℕ) (a b : List ℕ) :
    tally (fun x => decide (r-1 ≤ x)) (a.map Nat.pred ++ b) ≤
      tally (fun x => decide (r-1 ≤ x)) (d :: a ++ b) := by
  let f : ℕ → Bool := fun x => decide (r-1 ≤ x)
  have hp : ∀ xs : List ℕ, tally f (xs.map Nat.pred) ≤ tally f xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, tally_cons, tally_cons]
      have hf : f x.pred = true → f x = true := by
        change decide (r-1 ≤ x.pred) = true → decide (r-1 ≤ x) = true
        simp only [decide_eq_true_eq]
        rw [Nat.pred_eq_sub_one]
        omega
      cases ha : f x.pred <;> cases hb : f x <;> simp only [Bool.false_eq_true, if_false, if_true]
      any_goals omega
      exact False.elim (Bool.noConfusion (hb.symm.trans (hf ha)))
  change tally f (a.map Nat.pred ++ b) ≤ tally f (d :: a ++ b)
  change tally f (a.map Nat.pred ++ b) ≤ tally f (d :: (a ++ b))
  rw [tally_cons,tally_append,tally_append]
  have := hp a
  omega

theorem positive_after_many_high_has_no_old_zero {r d : ℕ} {a b : List ℕ}
    (h : Move r d a b) (h3 : 3 ≤ r) (hd : 0 < d)
    (hh : r ≤ tally (fun x => decide (r-1 ≤ x)) (a.map Nat.pred ++ b)) :
    0 ∉ a.map Nat.pred ++ b := by
  intro hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨x,hx,hx0⟩ := List.mem_map.mp hz
    have hx1 : x = 1 := by
      have := h.inc_pos x hx
      rw [Nat.pred_eq_sub_one] at hx0
      omega
    have hb (y) (hy : y ∈ b) : decide (r-1 ≤ y) = false := by
      have hh' := h.largest x hx y hy
      simp only [decide_eq_false_iff_not]
      omega
    have hz' : ¬ (r-1 ≤ (0:ℕ)) := by omega
    let f := fun y : ℕ => decide (r-1 ≤ y)
    have hbc : tally f b = 0 := by simpa [f] using tally_of_const_on hb
    have hf : ((a.map Nat.pred).filter f).length < a.length := by
      have hle := List.length_filter_le (p := f) (a.map Nat.pred)
      have hn : ¬ ∀ y ∈ a.map Nat.pred, f y = true := by
        intro hf
        exact hz' (of_decide_eq_true (hf 0 (List.mem_map.mpr ⟨x,hx,hx0⟩)))
      have hne : ((a.map Nat.pred).filter f).length ≠ (a.map Nat.pred).length := by
        intro hEq
        exact hn (List.length_filter_eq_length_iff.mp hEq)
      simpa using (lt_of_le_of_ne hle hne)
    change r ≤ tally f (a.map Nat.pred ++ b) at hh
    simp only [tally, List.filter_append, List.length_append] at hh hbc
    have ha := h.size
    have hcap := h.pivot
    omega
  · have := h.smallest 0 (List.mem_append_right _ hz)
    omega

theorem mid_count_update {r d : ℕ} {a b : List ℕ} (h : Move r d a b)
    (hr : r ∈ a.map Nat.pred ++ b) (h3 : 3 ≤ r) :
    tally (fun x => x == r-1) (d :: a ++ b) + d =
      tally (fun x => x == r-1) (a.map Nat.pred ++ b) +
        (if d = r-1 then 1 else 0) := by
  obtain ⟨_,ha⟩ := top_survives h hr
  have hnew (x) (hx : x ∈ a) : (x == r-1) = false := by
    simp [ha x hx, show r ≠ r-1 by omega]
  have hold (x) (hx : x ∈ a.map Nat.pred) : (x == r-1) = true := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    simp [ha y hy, Nat.pred_eq_sub_one]
  have hn : tally (fun x => x == r-1) a = 0 := by simpa using tally_of_const_on hnew
  have ho : tally (fun x => x == r-1) (a.map Nat.pred) = d := by
    simpa [h.size] using tally_of_const_on hold
  simp only [tally, List.filter_append, List.length_append] at hn ho ⊢
  by_cases hd : d = r-1 <;> simp [hd, hn, ho] <;> omega

end Wowii.Proofs.C324.Reverse

namespace Wowii.Proofs.C324.Reverse

def high (r : ℕ) (xs : List ℕ) : ℕ :=
  tally (fun x => decide (r-1 ≤ x)) xs

def mid (r : ℕ) (xs : List ℕ) : ℕ :=
  tally (fun x => x == r-1) xs

def positive (xs : List ℕ) : ℕ :=
  tally (fun x => decide (0 < x)) xs

theorem tally_perm {xs ys : List ℕ} (h : xs.Perm ys) (f : ℕ → Bool) :
    tally f xs = tally f ys :=
  (h.filter f).length_eq

inductive RevChain (r : ℕ) : List ℕ → List ℕ → Prop
  | nil (xs) : RevChain r xs xs
  | step {xs ys zs : List ℕ} {d : ℕ} {a b : List ℕ}
      (h : Move r d a b) (hx : xs.Perm (a.map Nat.pred ++ b))
      (hy : ys.Perm (d :: a ++ b)) (tail : RevChain r ys zs) : RevChain r xs zs

theorem high_one {r d : ℕ} {xs ys a b : List ℕ}
    (hx : xs.Perm (a.map Nat.pred ++ b)) (hy : ys.Perm (d :: a ++ b)) :
    high r xs ≤ high r ys := by
  unfold high
  rw [tally_perm hx, tally_perm hy]
  exact high_count_monotone r d a b

theorem positive_one {r d : ℕ} {xs ys a b : List ℕ} (h : Move r d a b)
    (hx : xs.Perm (a.map Nat.pred ++ b)) (hy : ys.Perm (d :: a ++ b))
    (h3 : 3 ≤ r) (hh : r ≤ high r xs) :
    positive ys = positive xs + (if d = 0 then 0 else 1) := by
  by_cases hd : d = 0
  · have he : a = [] := List.length_eq_zero_iff.mp (h.size.trans hd)
    subst a
    subst d
    unfold positive
    rw [tally_perm hx,tally_perm hy]
    change tally (fun x => decide (0 < x)) (0 :: b) = tally (fun x => decide (0 < x)) b + _
    rw [tally_cons]
    simp
  · have hz : 0 ∉ xs := by
      intro hzero
      apply positive_after_many_high_has_no_old_zero h h3 (by omega) _ (hx.mem_iff.mp hzero)
      unfold high at hh
      rwa [tally_perm hx] at hh
    have hza (x) (hm : x ∈ a.map Nat.pred) : decide (0 < x) = true := by
      have hnx : x ≠ 0 := by
        intro he
        exact hz (hx.mem_iff.mpr (List.mem_append_left _ (he ▸ hm)))
      simp [Nat.pos_of_ne_zero hnx]
    have hNA (x) (hm : x ∈ a) : decide (0 < x) = true := by simp [h.inc_pos x hm]
    have ho : positive (a.map Nat.pred) = a.length := by
      simpa [positive] using tally_of_const_on hza
    have hn : positive a = a.length := by
      simpa [positive] using tally_of_const_on hNA
    unfold positive at ho hn ⊢
    rw [tally_perm hx,tally_perm hy]
    change tally (fun x => decide (0 < x)) (d :: (a ++ b)) = _
    rw [tally_cons,tally_append,tally_append,ho,hn, if_neg hd]
    simp [Nat.pos_of_ne_zero hd]

theorem top_one {r d : ℕ} {xs ys a b : List ℕ} (h : Move r d a b)
    (hx : xs.Perm (a.map Nat.pred ++ b)) (hy : ys.Perm (d :: a ++ b))
    (hr : r ∈ xs) :
    r ∈ ys := by
  obtain ⟨hb,_⟩ := top_survives h (hx.mem_iff.mp hr)
  exact hy.mem_iff.mpr (List.mem_append_right _ hb)

theorem budget_after_top {r : ℕ} (h3 : 3 ≤ r) {xs ys : List ℕ}
    (h : RevChain r xs ys) (hh : r ≤ high r xs) (hr : r ∈ xs) :
    positive ys + mid r ys ≤ positive xs + mid r xs := by
  induction h with
  | nil => rfl
  | @step xs ys zs d a b hm hx hy hk ih =>
    have hh' := hh.trans (high_one (r := r) hx hy)
    have ht' := top_one hm hx hy hr
    have hend := ih hh' ht'
    have hp := positive_one hm hx hy h3 hh
    have hmid := mid_count_update hm (hx.mem_iff.mp hr) h3
    have he : mid r ys + d = mid r xs + (if d = r-1 then 1 else 0) := by
      unfold mid
      rw [tally_perm hx,tally_perm hy]
      exact hmid
    split at hp <;> split at he <;> omega

end Wowii.Proofs.C324.Reverse

namespace Wowii.Proofs.C324.Reverse

def top (r : ℕ) (xs : List ℕ) : ℕ := tally (fun x => x == r) xs

theorem cap_count_update {r d : ℕ} {a b : List ℕ} (h : Move r d a b)
    (hr : r ∈ a.map Nat.pred ++ b) (hd : d < r) :
    top r (d :: a ++ b) = top r (a.map Nat.pred ++ b) + d := by
  obtain ⟨_,ha⟩ := top_survives h hr
  have hnew (x) (hx : x ∈ a) : (x == r) = true := by simp [ha x hx]
  have hold (x) (hx : x ∈ a.map Nat.pred) : (x == r) = false := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hpos := h.inc_pos y hy
    rw [ha y hy] at hpos ⊢
    simp [show r - 1 ≠ r by omega]
  have hn : top r a = d := by simpa [top,h.size] using tally_of_const_on hnew
  have ho : top r (a.map Nat.pred) = 0 := by simpa [top] using tally_of_const_on hold
  unfold top at *
  change tally (fun x => x == r) (d :: (a ++ b)) = _
  rw [tally_cons,tally_append,tally_append,hn,ho]
  simp [Nat.ne_of_lt hd,Nat.add_comm]

theorem low_survives {r d u : ℕ} {a b : List ℕ} (h : Move r d a b)
    (hr : r ∈ a.map Nat.pred ++ b) (hu : u ∈ a.map Nat.pred ++ b)
    (hul : u < r-1) :
    u ∈ b ∧ d ≤ u := by
  obtain ⟨_,ha⟩ := top_survives h hr
  have hb : u ∈ b := by
    rcases List.mem_append.mp hu with hm | hb
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
      rw [ha x hx, Nat.pred_eq_sub_one] at he
      omega
    · exact hb
  exact ⟨hb,h.smallest u (List.mem_append_right _ hb)⟩

theorem high_constant_low {r d u : ℕ} {a b : List ℕ} (h : Move r d a b)
    (hr : r ∈ a.map Nat.pred ++ b) (hu : u ∈ a.map Nat.pred ++ b) (hul : u < r-1) :
    high r (d :: a ++ b) = high r (a.map Nat.pred ++ b) := by
  obtain ⟨_,hd⟩ := low_survives h hr hu hul
  obtain ⟨_,ha⟩ := top_survives h hr
  let f : ℕ → Bool := fun x => decide (r-1 ≤ x)
  have hnew (x) (hx : x ∈ a) : f x = true := by
    have hx' := ha x hx
    have hh : r-1 ≤ x := by omega
    exact decide_eq_true hh
  have hold (x) (hx : x ∈ a.map Nat.pred) : f x = true := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (by rw [ha y hy,Nat.pred_eq_sub_one])
  have hn : tally f a = a.length := by simpa using tally_of_const_on hnew
  have ho : tally f (a.map Nat.pred) = a.length := by simpa using tally_of_const_on hold
  have hf : f d = false := decide_eq_false (by omega)
  change tally f (d :: (a ++ b)) = tally f (a.map Nat.pred ++ b)
  rw [tally_cons,tally_append,tally_append,hn,ho,hf]
  simp

theorem low_shape_one {r d u : ℕ} {a b : List ℕ} (h : Move r d a b)
    (hr : r ∈ a.map Nat.pred ++ b) (hu : u ∈ a.map Nat.pred ++ b) (hul : u < r-1)
    (hs : ∀ x ∈ a.map Nat.pred ++ b, x ≤ u ∨ r-1 ≤ x) :
    ∀ x ∈ d :: a ++ b, x ≤ u ∨ r-1 ≤ x := by
  obtain ⟨_,hd⟩ := low_survives h hr hu hul
  obtain ⟨_,ha⟩ := top_survives h hr
  intro x hx
  change x ∈ d :: (a ++ b) at hx
  rcases List.mem_cons.mp hx with he | hm
  · exact Or.inl (he.symm ▸ hd)
  · rcases List.mem_append.mp hm with hxa | hxb
    · exact Or.inr (by have := ha x hxa; omega)
    · exact hs x (List.mem_append_right _ hxb)

theorem low_tail {r u : ℕ} (h3 : 3 ≤ r) {xs ys : List ℕ}
    (h : RevChain r xs ys) (hh : r ≤ high r xs) (hr : r ∈ xs)
    (hu : u ∈ xs) (hul : u < r-1)
    (hs : ∀ x ∈ xs, x ≤ u ∨ r-1 ≤ x) :
    high r ys = high r xs ∧ r ∈ ys ∧ u ∈ ys ∧
      (∀ x ∈ ys, x ≤ u ∨ r-1 ≤ x) ∧
      positive ys + top r xs ≤ positive xs + top r ys := by
  induction h with
  | nil => exact ⟨rfl,hr,hu,hs,le_rfl⟩
  | @step xs ys zs d a b hm hx hy hk ih =>
    have hhE : high r ys = high r xs := by
      unfold high
      rw [tally_perm hx,tally_perm hy]
      exact high_constant_low hm (hx.mem_iff.mp hr) (hx.mem_iff.mp hu) hul
    obtain ⟨hub,hd⟩ := low_survives hm (hx.mem_iff.mp hr) (hx.mem_iff.mp hu) hul
    have hu' := hy.mem_iff.mpr (List.mem_append_right _ hub)
    have hs' (x) (hx' : x ∈ ys) : x ≤ u ∨ r-1 ≤ x :=
      low_shape_one hm (hx.mem_iff.mp hr) (hx.mem_iff.mp hu) hul
        (fun x hx' => hs x (hx.mem_iff.mpr hx')) x (hy.mem_iff.mp hx')
    obtain ⟨hhigh,hrz,huz,hsz,hband⟩ :=
      ih (hhE ▸ hh) (top_one hm hx hy hr) hu' hs'
    have ht : top r ys = top r xs + d := by
      unfold top
      rw [tally_perm hx,tally_perm hy]
      exact cap_count_update hm (hx.mem_iff.mp hr) (by omega)
    have hp := positive_one hm hx hy h3 hh
    refine ⟨hhigh.trans hhE,hrz,huz,hsz,?_⟩
    split at hp <;> omega

end Wowii.Proofs.C324.Reverse

namespace Wowii.Proofs.C324.Reverse

theorem first_split {r d : ℕ} {a b : List ℕ} (h : Move r d a b)
    (hx : (List.replicate r (r-1)).Perm (a.map Nat.pred ++ b)) (h3 : 3 ≤ r) :
    (∀ x ∈ a, x = r) ∧ (∀ x ∈ b, x = r-1) ∧ b.length = r-d := by
  have hab (x) (hm : x ∈ a.map Nat.pred ++ b) : x = r-1 := by
    exact List.eq_of_mem_replicate (hx.mem_iff.mpr hm)
  refine ⟨?_,?_,?_⟩
  · intro x hm
    have he := hab (Nat.pred x) (List.mem_append_left _ (List.mem_map.mpr ⟨x,hm,rfl⟩))
    rw [Nat.pred_eq_sub_one] at he
    omega
  · exact fun x hm => hab x (List.mem_append_right _ hm)
  · have he := hx.length_eq
    simp only [List.length_replicate,List.length_append,List.length_map,h.size] at he
    omega

theorem first_positive_stats {r d : ℕ} {a b ys : List ℕ} (h : Move r d a b)
    (hx : (List.replicate r (r-1)).Perm (a.map Nat.pred ++ b))
    (hy : ys.Perm (d :: a ++ b)) (h3 : 3 ≤ r) (hd : 0 < d) (hd' : d < r) :
    positive ys = r+1 ∧ top r ys = d ∧ r ∈ ys ∧
      (∀ x ∈ ys, x ≤ d ∨ r-1 ≤ x) ∧ d ∈ ys ∧
      high r ys = r + (if d = r-1 then 1 else 0) ∧
      mid r ys = (r-d) + (if d = r-1 then 1 else 0) := by
  obtain ⟨ha,hb,hbl⟩ := first_split h hx h3
  have hp : positive (List.replicate r (r-1)) = r := by
    unfold positive
    have h := tally_of_const_on (xs := List.replicate r (r-1)) (f := fun x => decide (0<x))
      (flag := true) (fun x hm => by have := List.eq_of_mem_replicate hm; exact decide_eq_true (by omega))
    simpa using h
  have hhigh : high r (List.replicate r (r-1)) = r := by
    unfold high
    have h := tally_of_const_on (xs := List.replicate r (r-1)) (f := fun x => decide (r-1≤x))
      (flag := true) (fun x hm => by have := List.eq_of_mem_replicate hm; exact decide_eq_true (by omega))
    simpa using h
  have hpos := positive_one h hx hy h3 (show r ≤ high r (List.replicate r (r-1)) by rw [hhigh])
  have hP : positive ys = r+1 := by simpa [hp,Nat.ne_of_gt hd] using hpos
  have hcard : 0 < a.length := by rw [h.size]; exact hd
  have hinar : r ∈ a := by
    obtain ⟨x,hx'⟩ := List.exists_mem_of_length_pos hcard
    exact ha x hx' ▸ hx'
  have hIn : r ∈ ys := hy.mem_iff.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ hinar))
  have hUser : d ∈ ys := hy.mem_iff.mpr (List.mem_append_left _ (List.mem_cons_self))
  refine ⟨hP,?_,hIn,?_,hUser,?_,?_⟩
  · unfold top
    rw [tally_perm hy]
    change tally (fun x => x == r) (d :: (a ++ b)) = d
    rw [tally_cons,tally_append]
    have hca : tally (fun x => x == r) a = d := by
      simpa [h.size] using tally_of_const_on (f := fun x => x == r) (xs := a) (flag := true) (fun x hm => by simp [ha x hm])
    have hcb : tally (fun x => x == r) b = 0 := by
      simpa using tally_of_const_on (flag := false)
        (fun x hm => by simp [hb x hm,show r-1 ≠ r by omega])
    simp [hca,hcb,Nat.ne_of_lt hd']
  · intro x hxm
    have hm := hy.mem_iff.mp hxm
    change x ∈ d :: (a ++ b) at hm
    rcases List.mem_cons.mp hm with he | hm
    · exact Or.inl (he ▸ le_rfl)
    · rcases List.mem_append.mp hm with hm | hm
      · exact Or.inr (by have := ha x hm; omega)
      · exact Or.inr (by rw [hb x hm])
  · unfold high
    rw [tally_perm hy]
    change tally (fun x => decide (r-1≤x)) (d :: (a ++ b)) = _
    rw [tally_cons,tally_append]
    have hca : tally (fun x => decide (r-1 ≤ x)) a = d := by
      simpa [h.size] using tally_of_const_on (f := fun x => decide (r-1 ≤ x)) (xs := a) (flag := true) (fun x hm => decide_eq_true (by have := ha x hm; omega))
    have hcb : tally (fun x => decide (r-1 ≤ x)) b = r-d := by
      simpa [hbl] using tally_of_const_on (f := fun x => decide (r-1 ≤ x)) (xs := b) (flag := true) (fun x hm => decide_eq_true (by rw [hb x hm]))
    rw [hca,hcb]
    by_cases he : d = r-1
    · simp [he]
    · have hn : ¬ r-1≤d := by omega
      simp [he,hn]; omega
  · unfold mid
    rw [tally_perm hy]
    change tally (fun x => x == r-1) (d :: (a ++ b)) = _
    rw [tally_cons,tally_append]
    have hca : tally (fun x => x == r-1) a = 0 := by
      simpa using tally_of_const_on (flag := false)
        (fun x hm => by simp [ha x hm,show r ≠ r-1 by omega])
    have hcb : tally (fun x => x == r-1) b = r-d := by
      simpa [hbl] using tally_of_const_on (f := fun x => x == r-1) (xs := b) (flag := true) (fun x hm => by simp [hb x hm])
    simp [hca,hcb]

theorem large_first_count {r d : ℕ} {a b xs ys : List ℕ} (h : Move r d a b)
    (hx : (List.replicate r (r-1)).Perm (a.map Nat.pred ++ b))
    (hy : xs.Perm (d :: a ++ b)) (h3 : 3 ≤ r) (hd : d = r-1) (hc : RevChain r xs ys) :
    r ∈ ys ∧ positive ys ≤ r+3 := by
  obtain ⟨hp,_,hr,_,_,hh,hm⟩ := first_positive_stats h hx hy h3 (by omega) (by omega)
  have hb := budget_after_top h3 hc (by rw [hh]; omega) hr
  have aux {s t : List ℕ} (ht : RevChain r s t) (hr : r ∈ s) : r ∈ t := by
    induction ht with
    | nil => exact hr
    | step h hx hy _ ih => exact ih (top_one h hx hy hr)
  refine ⟨aux hc hr,?_⟩
  rw [hp,hm,if_pos hd] at hb
  omega

end Wowii.Proofs.C324.Reverse

namespace Wowii.Proofs.C324.Reverse

theorem top_le_high (r : ℕ) (xs : List ℕ) : top r xs ≤ high r xs := by
  unfold top high
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tally_cons,tally_cons]
    by_cases he : x = r
    · subst x
      have hD : decide (r-1 ≤ r) = true := decide_eq_true (by omega)
      simp only [beq_self_eq_true, hD, if_true]
      omega
    · have hB : (x == r) = false := beq_eq_false_iff_ne.mpr he
      rw [hB]
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      omega

theorem small_first_count {r d : ℕ} {a b xs ys : List ℕ} (h : Move r d a b)
    (hx : (List.replicate r (r-1)).Perm (a.map Nat.pred ++ b))
    (hy : xs.Perm (d :: a ++ b)) (h3 : 3 ≤ r) (hd : 0 < d) (hdl : d < r-1)
    (hc : RevChain r xs ys) :
    r ∈ ys ∧ high r ys = r ∧ positive ys ≤ 2*r ∧
      (∀ x ∈ ys, x ≤ d ∨ r-1 ≤ x) ∧
      (r+1 < positive ys → d < top r ys) := by
  obtain ⟨hp,ht,hr,hs,hu,hh,_⟩ := first_positive_stats h hx hy h3 hd (by omega)
  have hh' : high r xs = r := by simpa [show d ≠ r-1 by omega] using hh
  obtain ⟨hhe,hr',_,hs',hbl⟩ := low_tail h3 hc (by rw [hh']) hr hu hdl hs
  have hhy : high r ys = r := hhe.trans hh'
  have htop := top_le_high r ys
  rw [hhy] at htop
  rw [hp,ht] at hbl
  exact ⟨hr',hhy,by omega,hs',by omega⟩

end Wowii.Proofs.C324.Reverse

namespace Wowii.Proofs.C324.Reverse

inductive LiveChain (r : ℕ) : List ℕ → List ℕ → Prop
  | nil (xs) : LiveChain r xs xs
  | step {xs ys zs : List ℕ} {d : ℕ} {a b : List ℕ}
      (h : Move r d a b) (hx : xs.Perm (a.map Nat.pred ++ b))
      (hy : ys.Perm (d :: a ++ b))
      (live : ∃ u ∈ ys, u+1 < ys.length)
      (tail : LiveChain r ys zs) : LiveChain r xs zs

theorem LiveChain.weaken {r : ℕ} {xs ys : List ℕ} (h : LiveChain r xs ys) : RevChain r xs ys := by
  induction h with
  | nil => exact .nil _
  | step h hx hy _ _ ih => exact .step h hx hy ih

theorem zero_step_shape {r : ℕ} {xs ys a b : List ℕ}
    (h : Move r 0 a b)
    (hx : xs.Perm (a.map Nat.pred ++ b)) (hy : ys.Perm (0 :: a ++ b)) :
    ys.Perm (0 :: xs) := by
  have he : a = [] := List.length_eq_zero_iff.mp h.size
  subst a
  have hx' : xs.Perm b := by simpa using hx
  have hy' : ys.Perm (0 :: b) := by simpa using hy
  exact hy'.trans (hx'.symm.cons _)

theorem zeros_only {r : ℕ} {xs ys : List ℕ}
    (h : LiveChain r xs ys) (h3 : 3≤r) (haveZero : 0 ∈ xs) (hh : r ≤ high r xs) :
    positive ys = positive xs ∧
       (∀ x ∈ ys, x ≠ 0 → x ∈ xs) := by
  induction h with
  | nil => exact ⟨rfl,fun _ mem _ => mem⟩
  | @step xs ys zs d a b hm hx hy _ hk ih =>
    have hd : d = 0 := by
      by_contra hne
      exact positive_after_many_high_has_no_old_zero hm h3 (Nat.pos_of_ne_zero hne)
        (by unfold high at hh; rwa [tally_perm hx] at hh) (hx.mem_iff.mp haveZero)
    subst d
    have hY := zero_step_shape hm hx hy
    have hz : 0 ∈ ys := hY.mem_iff.mpr (by simp)
    have hp := positive_one hm hx hy h3 hh
    have hh' := hh.trans (high_one (r := r) hx hy)
    obtain ⟨hb,hnot⟩ := ih hz hh'
    refine ⟨by simpa [hp] using hb, ?_⟩
    intro x hx hne
    have hm := hY.mem_iff.mp (hnot x hx hne)
    exact (List.mem_cons.mp hm).resolve_left hne

theorem first_pivot_lt {r d : ℕ} {xs a b : List ℕ}
    (h : Move r d a b) (hx : (List.replicate r (r-1)).Perm (a.map Nat.pred ++ b))
    (hy : xs.Perm (d :: a ++ b)) (h3 : 3≤r)
    (live : ∃ v ∈ xs, v+1 < xs.length) :
    d < r := by
  obtain ⟨ha,hb,hc⟩ := first_split h hx h3
  by_contra hn
  have hr : d = r := by have := h.pivot; omega
  have hNil : b = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨v,hv,hl⟩ := live
  have hlen := hy.length_eq
  have hm := hy.mem_iff.mp hv
  simp only [hNil,List.append_nil,List.length_cons] at hlen hm
  rcases List.mem_cons.mp hm with he | hm
  · have := h.size
    omega
  · have := ha v hm
    have := h.size
    omega

theorem base_positive (r : ℕ) (h3 : 3≤r) :
    positive (List.replicate r (r-1)) = r := by
  unfold positive
  have h := tally_of_const_on (xs := List.replicate r (r-1)) (f := fun x => decide (0<x))
    (flag := true) (fun x hm => by have := List.eq_of_mem_replicate hm; exact decide_eq_true (by omega))
  simpa using h

theorem base_high (r : ℕ) :
    high r (List.replicate r (r-1)) = r := by
  unfold high
  have h := tally_of_const_on (xs := List.replicate r (r-1)) (f := fun x => decide (r-1≤x))
    (flag := true) (fun x hm => by have := List.eq_of_mem_replicate hm; exact decide_eq_true (by omega))
  simpa using h

theorem inverse_classification {r : ℕ} {ys : List ℕ} (h3 : 3 ≤ r)
    (h : LiveChain r (List.replicate r (r-1)) ys) :
    (positive ys = r ∧ ∀ x ∈ ys, 0 < x → x = r-1) ∨
    (r ∈ ys ∧ positive ys ≤ r+3) ∨
    (∃ d < r-1, r ∈ ys ∧ high r ys = r ∧ positive ys ≤ 2*r ∧
      (∀ x ∈ ys, x ≤ d ∨ r-1 ≤ x) ∧ (r+1 < positive ys → d < top r ys)) := by
  cases h with
  | nil =>
    exact Or.inl ⟨base_positive r h3, fun _ hm _ => List.eq_of_mem_replicate hm⟩
  | @step _ xs zs d a b hm hx hy hl ht =>
    by_cases hd : d = 0
    · subst d
      have hp := positive_one hm hx hy h3 (by rw [base_high])
      have hh' := (le_of_eq (base_high r).symm).trans (high_one (r := r) hx hy)
      have hY := zero_step_shape hm hx hy
      have hz : 0 ∈ xs := hY.mem_iff.mpr (by simp)
      obtain ⟨he,has⟩ := zeros_only ht h3 hz hh'
      refine Or.inl ⟨by rw [he,hp,base_positive r h3]; simp,?_⟩
      intro x hm hpos
      have hmem := hY.mem_iff.mp (has x hm (Nat.ne_of_gt hpos))
      exact List.eq_of_mem_replicate ((List.mem_cons.mp hmem).resolve_left (Nat.ne_of_gt hpos))
    · have hlt := first_pivot_lt hm hx hy h3 hl
      by_cases he : d = r-1
      · exact Or.inr (Or.inl (large_first_count hm hx hy h3 he ht.weaken))
      · exact Or.inr (Or.inr ⟨d,by omega,small_first_count hm hx hy h3 (by omega) (by omega) ht.weaken⟩)

end Wowii.Proofs.C324.Reverse

namespace Wowii.Proofs.C324
open Wowii.Spec.C324

theorem sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  have h := sortRanked_perm id l
  have hm := map_sortRanked id l
  simp only [List.map_id] at hm
  rw [← hm]
  exact h

namespace Reverse

def compList (xs : List ℕ) : List ℕ := xs.map (fun v => xs.length - 1 - v)

theorem step_arithmetic {r d : ℕ} {ds : List ℕ}
    (hn : d ≤ ds.length) (hd : 0<d)
    (hs : (d::ds).Pairwise (fun x y => y ≤ x))
    (ha : ∀ x ∈ ds.take d, 0 < x)
    (hb : ∀ x ∈ ds.drop d, x < ds.length)
    (hr : ∀ v ∈ compList (d::ds), v ≤ r) :
    ∃ (p : ℕ) (a b : List ℕ), Move r p a b ∧
      (compList (hhStep (d::ds))).Perm (a.map Nat.pred ++ b) ∧
      (compList (d::ds)).Perm (p :: a ++ b) ∧
      (∃ u ∈ compList (d::ds), u+1 < (compList (d::ds)).length) ∧
      (∀ v ∈ compList (hhStep (d::ds)), v ≤ r) := by
  let L := ds.length
  let f : ℕ → ℕ := fun x => L-x
  let a := (ds.drop d).map f
  let b := (ds.take d).map f
  let p := L-d
  have hsorted := List.pairwise_cons.mp hs
  have hcur : compList (d::ds) = p :: b ++ a := by
    change f d :: ds.map f = _
    change f d :: ds.map f = f d :: ((ds.take d).map f ++ (ds.drop d).map f)
    rw [← List.map_append,List.take_append_drop]
  have hsave : (compList (d::ds)).Perm (p :: a ++ b) := by
    rw [hcur]
    change (p :: (b++a)).Perm (p :: (a++b))
    exact (List.perm_append_comm : (b++a).Perm (a++b)).cons p
  have hP : p ≤ r := hr p (by rw [hcur]; exact List.mem_append_left _ List.mem_cons_self)
  have hinc (x) (hx : x ∈ a) : 0 < x := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_pos_of_lt (hb t ht)
  have hcap (x) (hx : x ∈ a) : x ≤ r :=
    hr x (hsave.mem_iff.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ hx)))
  have hA : a.length = p := by simp [a,p,L]
  have hBig : ∀ x ∈ a, ∀ y ∈ b, y ≤ x := by
    have h := take_drop_degree_order id ds d (by simpa using hsorted.2)
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have hh : u≤v := h v hv u hu
    exact Nat.sub_le_sub_left hh _
  have hS : ∀ x ∈ a++b, p ≤ x := by
    intro x hx
    have hx' := List.mem_append.mp hx
    have hu : x ∈ ds.map f := by
      rw [← List.take_append_drop d ds,List.map_append]
      exact List.mem_append.mpr hx'.symm
    obtain ⟨u,huMem,he⟩ := List.mem_map.mp hu
    rw [← he]
    exact Nat.sub_le_sub_left (hsorted.1 _ huMem) _
  let raw := (ds.take d).map Nat.pred ++ ds.drop d
  have hps := sortDesc_perm raw
  have hrL : raw.length = L := by
    unfold raw L
    simp [List.length_append,List.length_map,List.length_take,List.length_drop,Nat.min_eq_left hn]
    omega
  have hnext : (compList (hhStep (d::ds))).Perm (a.map Nat.pred ++ b) := by
    have hh : hhStep (d::ds) = sortDesc raw := rfl
    have hl : (hhStep (d::ds)).length = L := hh ▸ hps.length_eq.trans hrL
    unfold compList
    rw [hl,hh]
    have hR := hps.map (fun x => L-1-x)
    refine hR.trans ?_
    unfold raw
    rw [List.map_append]
    have ha' : ((ds.take d).map Nat.pred).map (fun x => L-1-x) = b := by
      unfold b
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      have hp := ha x hx
      have hxd := hsorted.1 x (List.mem_of_mem_take hx)
      change L-1-x.pred = L-x
      rw [Nat.pred_eq_sub_one]
      omega
    have hb' : (ds.drop d).map (fun x => L-1-x) = a.map Nat.pred := by
      unfold a
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      change L-1-x = (L-x).pred
      rw [Nat.pred_eq_sub_one]
      omega
    rw [ha',hb']
    exact List.perm_append_comm
  refine ⟨p,a,b,⟨hA,hP,hinc,hcap,hBig,hS⟩,hnext,hsave,?_,?_⟩
  · refine ⟨p,by rw [hcur]; exact List.mem_append_left _ List.mem_cons_self,?_⟩
    unfold compList p L
    simp only [List.length_map,List.length_cons]
    omega
  · intro v hv
    have hm := List.mem_append.mp (hnext.mem_iff.mp hv)
    rcases hm with hma | hmb
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hma
      exact (Nat.pred_le _).trans (hcap z hz)
    · exact hr v (by rw [hcur]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hmb))

end Reverse
end Wowii.Proofs.C324

namespace Wowii.Proofs.C324
open Wowii.Spec.C324 Reverse

theorem degree_lt_label_length {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (l : List V) (hu : ∀ v, v ∈ l) (v : V) :
    degreeKey G v < l.length := by
  classical
  have hne : v ∉ nbr G v := fun h => (mem_nbr.mp h).ne rfl
  have hsub : insert v (nbr G v) ⊆ l.toFinset := fun x _ => List.mem_toFinset.mpr (hu x)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hne] at hle
  have hl := List.toFinset_card_le l
  unfold degreeKey
  omega

theorem liveChain_appendStep {r : ℕ} {xs ys zs a b : List ℕ} {d : ℕ}
    (h : LiveChain r xs ys) (hm : Move r d a b) (hy : ys.Perm (a.map Nat.pred ++ b))
    (hz : zs.Perm (d :: a ++ b)) (hl : ∃ u ∈ zs, u+1 < zs.length) :
    LiveChain r xs zs := by
  induction h with
  | nil => exact .step hm hy hz hl (.nil _)
  | step m hx hy' hl' _ ih => exact .step m hx hy' hl' (ih hy)

theorem graph_trace_live {r : ℕ} {xs ys : List ℕ}
    (h : HHTrace xs ys) (hs : xs.Pairwise (fun a b => b ≤ a))
    (hcap : ∀ x ∈ compList xs, x≤r)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : List V)
    (hnd : l.Nodup) (hall : ∀ x, x ∈ l) (hL : l.map (degreeKey G) = xs) :
    LiveChain r (compList ys) (compList xs) := by
  induction h generalizing V with
  | stop => exact .nil _
  | step xs ys hz hrest ih =>
    cases l with
    | nil =>
      have he : xs=[] := hL.symm
      subst xs
      exact (hz rfl).elim
    | cons v vs =>
      subst xs
      let f := degreeKey G
      let d := f v
      let ds := vs.map f
      change (d::ds).Pairwise (fun a b => b≤a) at hs
      change (d::ds).headD 0 ≠ 0 at hz
      change ∀ x ∈ compList (d::ds), x≤r at hcap
      have hs' : (vs.map (degreeKey G)).Pairwise (fun a b => b ≤ a) :=
        (List.pairwise_cons.mp hs).2
      obtain ⟨K,ls,hnd',hall',he,hpos⟩ := map_keys_delete G v vs hnd hall hs'
      have hl : d ≤ ds.length := by
        have hh := degree_lt_label_length G (v::vs) hall v
        simp only [List.length_cons] at hh
        change d ≤ ds.length
        simp only [ds,List.length_map]
        change d < vs.length+1 at hh
        omega
      have hd : 0<d := by change d ≠ 0 at hz; omega
      have hPos : ∀ x ∈ ds.take d, 0 < x := by
        intro x hx
        change x ∈ (vs.map f).take d at hx
        rw [← List.map_take] at hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact hpos u hu
      have hdrops : ∀ x ∈ ds.drop d, x < ds.length := by
        intro x hx
        have hx' : x ∈ (ds.take d).map Nat.pred ++ ds.drop d := List.mem_append_right _ hx
        have hs' : x ∈ sortDesc ((ds.take d).map Nat.pred ++ ds.drop d) :=
          (sortDesc_perm _).mem_iff.mpr hx'
        change ls.map (degreeKey K) = sortDesc ((ds.take d).map Nat.pred ++ ds.drop d) at he
        rw [← he] at hs'
        obtain ⟨u,hu,heq⟩ := List.mem_map.mp hs'
        have hlt := degree_lt_label_length K ls hall' u
        have hlen := congrArg List.length he
        simp only [List.length_map,sortDesc_length,List.length_append,List.length_take,List.length_drop,
          Nat.min_eq_left hl] at hlen
        omega
      obtain ⟨p,a,b,hm,hnext,hcur,hlive,hcap'⟩ := step_arithmetic hl hd hs hPos hdrops hcap
      have ht := ih (hhStep_sorted _) hcap' _ K ls hnd' hall' he
      exact liveChain_appendStep ht hm hnext hcur hlive

end Wowii.Proofs.C324

namespace Wowii.Proofs.C324
open Classical Wowii.Spec.C324
noncomputable def satNbr {n : ℕ} (H : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (H.Adj x)

theorem mem_satNbr {n : ℕ} {H : SimpleGraph (Fin n)} {x z : Fin n} :
    z ∈ satNbr H x ↔ H.Adj x z := by
  classical
  simp [satNbr]

theorem mem_satEdgeOpen {n : ℕ} {H : SimpleGraph (Fin n)} {x y z : Fin n} :
    z ∈ edgeOpen H x y ↔ H.Adj x z ∨ H.Adj y z := by
  classical
  simp [edgeOpen]

theorem satClosed_eq_edgeOpen {n r : ℕ} {H : SimpleGraph (Fin n)} {x y : Fin n}
    (hxy : H.Adj x y) (hs : (satNbr H x).card = r)
    (hb : (edgeOpen H x y).card ≤ r+1) :
    insert x (satNbr H x) = edgeOpen H x y := by
  classical
  have hx : x ∉ satNbr H x := fun hm => (mem_satNbr.mp hm).ne rfl
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with he | hm
    · subst z
      exact mem_satEdgeOpen.mpr (Or.inr hxy.symm)
    · exact mem_satEdgeOpen.mpr (Or.inl (mem_satNbr.mp hm))
  · rw [Finset.card_insert_of_notMem hx, hs]
    exact hb

theorem satClosed_closed {n r : ℕ} {H : SimpleGraph (Fin n)} {x : Fin n}
    (hs : (satNbr H x).card = r)
    (hb : ∀ a b, H.Adj a b → (edgeOpen H a b).card ≤ r+1)
    {y z : Fin n} (hy : y ∈ insert x (satNbr H x)) (hyz : H.Adj y z) :
    z ∈ insert x (satNbr H x) := by
  rcases Finset.mem_insert.mp hy with he | hm
  · subst y
    exact Finset.mem_insert_of_mem (mem_satNbr.mpr hyz)
  · have hxy : H.Adj x y := mem_satNbr.mp hm
    rw [satClosed_eq_edgeOpen hxy hs (hb x y hxy)]
    exact mem_satEdgeOpen.mpr (Or.inr hyz)

theorem satClosed_reachable_iff {n r : ℕ} {H : SimpleGraph (Fin n)} {x z : Fin n}
    (hs : (satNbr H x).card = r)
    (hb : ∀ a b, H.Adj a b → (edgeOpen H a b).card ≤ r+1) :
    H.Reachable x z ↔ z ∈ insert x (satNbr H x) := by
  constructor
  · have stay : ∀ {a b : Fin n}, H.Walk a b → a ∈ insert x (satNbr H x) →
        b ∈ insert x (satNbr H x) := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun ha => ih (satClosed_closed hs hb ha h)
    rintro ⟨p⟩
    exact stay p (Finset.mem_insert_self x _)
  · intro hz
    rcases Finset.mem_insert.mp hz with he | hm
    · subst z
      exact SimpleGraph.Reachable.refl x
    · exact (mem_satNbr.mp hm).reachable

end Wowii.Proofs.C324
namespace Wowii.Proofs.C324
open Wowii.Spec.C324

theorem degree_le_edgeOpen_bound {n r : ℕ} {H : SimpleGraph (Fin n)}
    (hb : ∀ a b, H.Adj a b → (edgeOpen H a b).card ≤ r+1) :
    ∀ x, (satNbr H x).card ≤ r := by
  classical
  intro x
  by_cases hn : (satNbr H x).Nonempty
  · obtain ⟨y,hy⟩ := hn
    have hxy := mem_satNbr.mp hy
    have hsub : insert x (satNbr H x) ⊆ edgeOpen H x y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with h | h
      · subst z
        exact mem_satEdgeOpen.mpr (Or.inr hxy.symm)
      · exact mem_satEdgeOpen.mpr (Or.inl (mem_satNbr.mp h))
    have hn := Finset.card_le_card hsub
    have hx : x ∉ satNbr H x := fun h => (mem_satNbr.mp h).ne rfl
    rw [Finset.card_insert_of_notMem hx] at hn
    have hB := hb x y hxy
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
    exact Nat.zero_le r

theorem reachable_from_degree_one_component {n : ℕ} {H : SimpleGraph (Fin n)} (x : Fin n)
    (hd : ∀ z, H.Reachable x z → (satNbr H z).card ≤ 1) :
    ∀ y, H.Reachable x y → x = y ∨ H.Adj x y := by
  classical
  by_cases hx : (satNbr H x).Nonempty
  · obtain ⟨v,hv⟩ := hx
    have hxv : H.Adj x v := mem_satNbr.mp hv
    have h1 := hd x (SimpleGraph.Reachable.refl _)
    have h2 := hd v hxv.reachable
    have stay : ∀ {a b : Fin n}, H.Walk a b → (a = x ∨ a = v) → b = x ∨ b = v := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons u w z e p ih =>
        intro hu
        apply ih
        rcases hu with h | h
        · subst u
          exact Or.inr (Finset.card_le_one_iff.mp h1 (mem_satNbr.mpr e) hv)
        · subst u
          exact Or.inl (Finset.card_le_one_iff.mp h2 (mem_satNbr.mpr e) (mem_satNbr.mpr hxv.symm))
    intro y hy
    obtain ⟨p⟩ := hy
    rcases stay p (Or.inl rfl) with h | h
    · exact Or.inl h.symm
    · exact Or.inr (h.symm ▸ hxv)
  · intro y hy
    obtain ⟨p⟩ := hy
    by_cases h : x = y
    · exact Or.inl h
    · obtain ⟨z,hz,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne h p
      exact (hx ⟨z,mem_satNbr.mpr hz⟩).elim

theorem small_residue_universal_components {n r : ℕ} {H : SimpleGraph (Fin n)}
    (hr : r ≤ 2)
    (hb : ∀ a b, H.Adj a b → (edgeOpen H a b).card ≤ r+1) :
    ∀ x, ∃ z, H.Reachable x z ∧ ∀ y, H.Reachable x y → z=y ∨ H.Adj z y := by
  classical
  intro x
  by_cases he : ∃ z, H.Reachable x z ∧ (satNbr H z).card = r
  · obtain ⟨z,hxz,hzr⟩ := he
    refine ⟨z,hxz,?_⟩
    intro y hxy
    have hz := (satClosed_reachable_iff hzr hb).mp (hxz.symm.trans hxy)
    rcases Finset.mem_insert.mp hz with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mem_satNbr.mp h)
  · refine ⟨x,SimpleGraph.Reachable.refl x,reachable_from_degree_one_component x ?_⟩
    intro z hz
    have hh := degree_le_edgeOpen_bound hb z
    have hne : (satNbr H z).card ≠ r := fun h => he ⟨z,hz,h⟩
    omega

end Wowii.Proofs.C324

open Wowii.Spec.C324
theorem tdPair_of_components {n : ℕ} {G : SimpleGraph (Fin n)}
    (x0 : Fin n) (h : complementComponentsUniversal G) {D : Finset (Fin n)}
    (hD : totalDominating G D) :
    ∃ x ∈ D, ∃ y ∈ D, G.Adj x y ∧ totalDominating G {x,y} := by
  classical
  have adjOfNotReach : ∀ {a b : Fin n}, ¬ Gᶜ.Reachable a b → G.Adj a b := by
    intro a b hnr
    by_contra hab
    have hne : a ≠ b := by
      intro he
      subst b
      exact hnr (SimpleGraph.Reachable.refl a)
    have hadj : Gᶜ.Adj a b := ⟨hne, hab⟩
    exact hnr hadj.reachable
  obtain ⟨x, hx, _⟩ := hD x0
  obtain ⟨u, _, hu⟩ := h x
  obtain ⟨y, hy, huy⟩ := hD u
  have hxy : ¬ Gᶜ.Reachable x y := fun hr => hu y hr huy
  refine ⟨x, hx, y, hy, adjOfNotReach hxy, ?_⟩
  intro w
  by_cases hw : Gᶜ.Reachable w x
  · exact ⟨y, by simp, adjOfNotReach (fun hr => hxy (hw.symm.trans hr))⟩
  · exact ⟨x, by simp, adjOfNotReach hw⟩


namespace Wowii.Proofs.C324
open Wowii.Spec.C324

theorem open_bound_from_premise {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (h : premise G) :
    ∀ x y, Gᶜ.Adj x y → (edgeOpen Gᶜ x y).card ≤ residue G + 1 := by
  classical
  intro x y hxy
  have hh : (edgeOpen Gᶜ x y).card ≤ complementOpenMax G := by
    unfold complementOpenMax
    apply Finset.le_sup (f := fun p : Fin n × Fin n => (edgeOpen Gᶜ p.1 p.2).card) (b := (x,y))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact hxy
  unfold premise at h
  omega

theorem well_total_of_components {n : ℕ} {G : SimpleGraph (Fin n)} (x0 : Fin n)
    (hc : complementComponentsUniversal G) : wellTotalDominated G := by
  classical
  intro D hD hmin E hE
  obtain ⟨x,hx,y,hy,hxy,ht⟩ := tdPair_of_components x0 hc hD
  have hS : ({x,y} : Finset (Fin n)) ⊆ D := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hEq := hmin {x,y} hS ht
  obtain ⟨u,hu,_⟩ := hE x0
  obtain ⟨v,hv,huv⟩ := hE u
  have hSE : ({u,v} : Finset (Fin n)) ⊆ E := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have hlo := Finset.card_le_card hSE
  rw [Finset.card_pair huv.ne] at hlo
  rw [← hEq,Finset.card_pair hxy.ne]
  exact hlo

theorem verified_small_residue {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 1<n) (h : premise G) (hr : residue G ≤ 2) :
    complementComponentsUniversal G ∧ wellTotalDominated G := by
  have hh := small_residue_universal_components hr (open_bound_from_premise h)
  have hc : complementComponentsUniversal G := by
    intro x
    obtain ⟨z,hxz,hz⟩ := hh x
    refine ⟨z,hxz,?_⟩
    intro y hxy
    rcases hz y hxy with he | he
    · subst y
      exact G.loopless z
    · exact he.2
  exact ⟨hc,well_total_of_components ⟨0,by omega⟩ hc⟩

end Wowii.Proofs.C324

namespace Wowii.Proofs.C324
open Wowii.Spec.C324

noncomputable def degPositive {n : ℕ} (H : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => 0 < (satNbr H x).card)

noncomputable def degTop {n : ℕ} (H : SimpleGraph (Fin n)) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => (satNbr H x).card = r)

noncomputable def degHigh {n : ℕ} (H : SimpleGraph (Fin n)) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => r-1 ≤ (satNbr H x).card)

theorem reached_outside_closed {n r : ℕ} {H : SimpleGraph (Fin n)} {o x y : Fin n}
    (ho : (satNbr H o).card = r)
    (hb : ∀ a b, H.Adj a b → (edgeOpen H a b).card ≤ r+1)
    (hx : x ∉ insert o (satNbr H o)) (hxy : H.Reachable x y) :
    y ∉ insert o (satNbr H o) := by
  intro hy
  exact hx ((satClosed_reachable_iff ho hb).mp (((satClosed_reachable_iff ho hb).mpr hy).trans hxy.symm))

theorem pos_of_adj {n : ℕ} {H : SimpleGraph (Fin n)} {x y : Fin n} (h : H.Adj x y) :
    x ∈ degPositive H := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_pos.mpr ⟨y,mem_satNbr.mpr h⟩⟩

theorem sat_closed_pos {n r : ℕ} {H : SimpleGraph (Fin n)} {x : Fin n}
    (hx : (satNbr H x).card = r) (hr : 0<r) :
    insert x (satNbr H x) ⊆ degPositive H := by
  classical
  intro y hy
  rcases Finset.mem_insert.mp hy with he | hm
  · subst y
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.symm ▸ hr⟩
  · exact pos_of_adj (mem_satNbr.mp hm).symm

theorem sat_closed_card {n r : ℕ} {H : SimpleGraph (Fin n)} {o : Fin n}
    (ho : (satNbr H o).card = r) : (insert o (satNbr H o)).card = r+1 := by
  classical
  have hn : o ∉ satNbr H o := fun h => (mem_satNbr.mp h).ne rfl
  rw [Finset.card_insert_of_notMem hn,ho]

theorem near_sat_implies_universal {n r : ℕ} {H : SimpleGraph (Fin n)} {o : Fin n}
    (ho : (satNbr H o).card = r) (hr : 0<r)
    (hb : ∀ a b, H.Adj a b → (edgeOpen H a b).card ≤ r+1)
    (hpos : (degPositive H).card ≤ r+3) :
    ∀ x, ∃ z, H.Reachable x z ∧ ∀ y, H.Reachable x y → z = y ∨ H.Adj z y := by
  classical
  let Q := insert o (satNbr H o)
  let P := degPositive H
  have hQ : Q.card = r+1 := sat_closed_card ho
  have hsub : Q ⊆ P := sat_closed_pos ho hr
  have hR : (P\Q).card ≤ 2 := by
    have he := Finset.card_sdiff_add_card_eq_card hsub
    change P.card ≤ r+3 at hpos
    omega
  intro x
  by_cases hx : x ∈ Q
  · have hrx : H.Reachable o x := (satClosed_reachable_iff ho hb).mpr hx
    refine ⟨o,hrx.symm,?_⟩
    intro y hy
    exact (Finset.mem_insert.mp ((satClosed_reachable_iff ho hb).mp (hrx.trans hy))).imp Eq.symm mem_satNbr.mp
  · refine ⟨x,SimpleGraph.Reachable.refl x,reachable_from_degree_one_component x ?_⟩
    intro y hy
    have hyout : y ∉ Q := reached_outside_closed ho hb hx hy
    by_cases hne : (satNbr H y).Nonempty
    · obtain ⟨v,hv⟩ := hne
      have hmem : insert y (satNbr H y) ⊆ P\Q := by
        intro z hz
        rcases Finset.mem_insert.mp hz with he | hzm
        · subst z
          exact Finset.mem_sdiff.mpr ⟨pos_of_adj (mem_satNbr.mp hv),hyout⟩
        · have hadj := mem_satNbr.mp hzm
          exact Finset.mem_sdiff.mpr ⟨pos_of_adj hadj.symm,reached_outside_closed ho hb hyout hadj.reachable⟩
      have hh := Finset.card_le_card hmem
      rw [sat_closed_card (r := (satNbr H y).card) rfl] at hh
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty]
      omega

theorem low_start_implies_universal {n r d : ℕ} {H : SimpleGraph (Fin n)} {o : Fin n}
    (ho : (satNbr H o).card = r) (h3 : 3≤r)
    (hb : ∀ a b, H.Adj a b → (edgeOpen H a b).card ≤ r+1)
    (hh : (degHigh H r).card = r) (hpos : (degPositive H).card ≤ 2*r)
    (hs : ∀ x, (satNbr H x).card ≤ d ∨ r-1 ≤ (satNbr H x).card)
    (ht : r+1 < (degPositive H).card → d < (degTop H r).card) :
    ∀ x, ∃ z, H.Reachable x z ∧ ∀ y, H.Reachable x y → z = y ∨ H.Adj z y := by
  classical
  let Q := insert o (satNbr H o)
  let P := degPositive H
  let T := degTop H r
  have hQ : Q.card = r+1 := sat_closed_card ho
  have hQP : Q ⊆ P := sat_closed_pos ho (by omega)
  have hTQ : T ⊆ Q := by
    intro z hz
    have hzr : (satNbr H z).card = r := (Finset.mem_filter.mp hz).2
    by_contra hn
    let R := insert z (satNbr H z)
    have hrp : R ⊆ P := sat_closed_pos hzr (by omega)
    have hrc : R.card = r+1 := sat_closed_card hzr
    have hdis : Disjoint Q R := by
      rw [Finset.disjoint_left]
      intro y hyq hyr
      have haz : H.Reachable o z :=
        ((satClosed_reachable_iff ho hb).mpr hyq).trans (((satClosed_reachable_iff hzr hb).mpr hyr).symm)
      exact hn ((satClosed_reachable_iff ho hb).mp haz)
    have hu := Finset.card_le_card (Finset.union_subset hQP hrp)
    rw [Finset.card_union_of_disjoint hdis,hQ,hrc] at hu
    change P.card ≤ 2*r at hpos
    omega
  have hTH : T ⊆ degHigh H r := by
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have hTc := Finset.card_le_card hTH
  rw [hh] at hTc
  have hSmall : P.card ≤ r+1 := by
    change (degPositive H).card ≤ r+1
    by_contra hbad
    have hlarge := ht (by omega)
    change d < T.card at hlarge
    have hAll : Q ⊆ degHigh H r := by
      intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      by_cases hxT : x ∈ T
      · have he := (Finset.mem_filter.mp hxT).2
        omega
      · have hTN : T ⊆ satNbr H x := by
          intro z hz
          have hZ : (satNbr H z).card = r := (Finset.mem_filter.mp hz).2
          have hzon : H.Reachable o z := (satClosed_reachable_iff ho hb).mpr (hTQ hz)
          have hzx : H.Reachable z x := hzon.symm.trans ((satClosed_reachable_iff ho hb).mpr hx)
          rcases Finset.mem_insert.mp ((satClosed_reachable_iff hZ hb).mp hzx) with he | ha
          · exact (hxT (he.symm ▸ hz)).elim
          · exact mem_satNbr.mpr (mem_satNbr.mp ha).symm
        have hz := Finset.card_le_card hTN
        rcases hs x with he | he
        · omega
        · exact he
    have hn := Finset.card_le_card hAll
    rw [hQ,hh] at hn
    omega
  exact near_sat_implies_universal ho (by omega) hb (by change P.card ≤ _; omega)

end Wowii.Proofs.C324

namespace Wowii.Proofs.C324

theorem flat_positive_universal {n r : ℕ} {H : SimpleGraph (Fin n)}
    (hpc : (degPositive H).card = r)
    (hf : ∀ x ∈ degPositive H, (satNbr H x).card = r-1) :
    ∀ x, ∃ z, H.Reachable x z ∧ ∀ y, H.Reachable x y → z = y ∨ H.Adj z y := by
  classical
  intro x
  refine ⟨x,SimpleGraph.Reachable.refl x,?_⟩
  by_cases hx : x ∈ degPositive H
  · have hsub : insert x (satNbr H x) ⊆ degPositive H := by
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hm
      · exact he.symm ▸ hx
      · exact pos_of_adj (mem_satNbr.mp hm).symm
    have hcard := sat_closed_card (hf x hx)
    have hn : 0 < r := by
      have hh := Finset.card_pos.mpr ⟨x,hx⟩
      omega
    have he : insert x (satNbr H x) = degPositive H := by
      apply Finset.eq_of_subset_of_card_le hsub
      omega
    intro y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · obtain ⟨p⟩ := hy.symm
      obtain ⟨w,hw,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (Ne.symm hxy) p
      exact (Finset.mem_insert.mp (he ▸ pos_of_adj hw)).imp Eq.symm mem_satNbr.mp
  · refine reachable_from_degree_one_component x ?_
    intro z hz
    by_cases he : x = z
    · subst z
      by_contra hn
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    · obtain ⟨p⟩ := hz
      obtain ⟨w,hw,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne he p
      exact (hx (pos_of_adj hw)).elim

end Wowii.Proofs.C324

namespace Wowii.Proofs.C324
open Wowii.Spec.C324 Reverse

theorem degreeKey_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degreeKey G v = degree G v := by
  classical
  unfold degreeKey degree
  congr 1
  ext x
  exact mem_nbr.trans (by simp)

theorem comp_degreeKey {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (satNbr Gᶜ v).card = n-1-degreeKey G v := by
  classical
  have hun : nbr G v ∪ satNbr Gᶜ v = (Finset.univ : Finset (Fin n)).erase v := by
    ext x
    simp only [Finset.mem_union,mem_nbr,mem_satNbr,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro h
      rcases h with ha | hc
      · exact ha.ne.symm
      · exact hc.ne.symm
    · intro h
      by_cases ha : G.Adj v x
      · exact Or.inl ha
      · exact Or.inr ⟨h.symm,ha⟩
  have hd : Disjoint (nbr G v) (satNbr Gᶜ v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_satNbr.mp hy : Gᶜ.Adj v x).2 (mem_nbr.mp hx)
  have he := congrArg Finset.card hun
  rw [Finset.card_union_of_disjoint hd,Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin] at he
  unfold degreeKey
  omega

noncomputable def compDegrees {n : ℕ} (G : SimpleGraph (Fin n)) : List ℕ :=
  (List.finRange n).map (fun v => (satNbr Gᶜ v).card)

theorem original_comp_perm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (compList (sortDesc (degreeList G))).Perm (compDegrees G) := by
  unfold compList compDegrees
  have hp := sortDesc_perm (degreeList G)
  have hlen : (sortDesc (degreeList G)).length = n := by
    rw [sortDesc_length]
    simp [degreeList]
  rw [hlen]
  refine (hp.map _).trans ?_
  unfold degreeList
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply, comp_degreeKey,degreeKey_eq_degree]

theorem tally_degrees {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → Bool) :
    tally f (compDegrees G) =
      (Finset.univ.filter (fun v => f (satNbr Gᶜ v).card = true)).card := by
  classical
  unfold tally compDegrees
  rw [List.filter_map,List.length_map]
  let xs := (List.finRange n).filter (fun v => f (satNbr Gᶜ v).card)
  change xs.length = _
  have hn : xs.Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext v
  simp [xs]

theorem zero_list_to_comp (xs : List ℕ) (h : ∀ x ∈ xs, x = 0) :
    compList xs = List.replicate xs.length (xs.length-1) := by
  unfold compList
  have he (m : ℕ) : xs.map (fun x => m-x) = List.replicate xs.length m := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons,List.length_cons,List.replicate_succ, h a List.mem_cons_self,Nat.sub_zero]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  exact he _

theorem big_residue_universal {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hp : premise G) (hr : 3 ≤ residue G) :
    complementComponentsUniversal G := by
  classical
  let r := residue G
  let xs := sortDesc (degreeList G)
  let l := sortRanked (degreeKey G) (List.finRange n)
  have he (v : Fin n) : degreeKey G v = degree G v := degreeKey_eq_degree G v
  have hl : l.map (degreeKey G) = xs := by
    rw [map_sortRanked]
    rw [show degreeKey G = degree G from funext he]
    rfl
  have hlist := sortRanked_perm (degreeKey G) (List.finRange n)
  have hnd : l.Nodup := hlist.nodup_iff.mpr (List.nodup_finRange _)
  have hall : ∀ v, v ∈ l := fun v => hlist.mem_iff.mpr (by simp)
  have hs : xs.Pairwise (fun a b => b≤a) := sortDesc_sorted (degreeList G)
  have hb : ∀ a b, Gᶜ.Adj a b → (edgeOpen Gᶜ a b).card ≤ r+1 :=
    open_bound_from_premise hp
  have hcap : ∀ x ∈ compList xs, x≤r := by
    intro x hx
    have hm := (original_comp_perm G).mem_iff.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
    exact degree_le_edgeOpen_bound hb v
  have hlen : xs.length ≤ n := by simp [xs,sortDesc_length,degreeList]
  obtain ⟨ys,ht,hzero,hres⟩ := allZeroResidue_trace n xs hlen hs
  have hR : ys.length = r := hres.symm
  have hC := graph_trace_live ht hs hcap (Fin n) G l hnd hall hl
  rw [zero_list_to_comp ys hzero,hR] at hC
  have hClass := inverse_classification hr hC
  let P := degPositive Gᶜ
  let T := degTop Gᶜ r
  let U := degHigh Gᶜ r
  have cP : positive (compList xs) = P.card := by
    unfold positive
    rw [tally_perm (original_comp_perm G),tally_degrees]
    simp [P,degPositive]
  have cT : top r (compList xs) = T.card := by
    unfold top
    rw [tally_perm (original_comp_perm G),tally_degrees]
    simp [T,degTop]
  have cU : high r (compList xs) = U.card := by
    unfold high
    rw [tally_perm (original_comp_perm G),tally_degrees]
    simp [U,degHigh]
  change positive (compList xs) = (degPositive Gᶜ).card at cP
  change top r (compList xs) = (degTop Gᶜ r).card at cT
  change high r (compList xs) = (degHigh Gᶜ r).card at cU
  have hm (x : Fin n) : (satNbr Gᶜ x).card ∈ compList xs :=
    (original_comp_perm G).mem_iff.mpr (List.mem_map_of_mem (by simp))
  have hSat (hMem : r ∈ compList xs) : ∃ o, (satNbr Gᶜ o).card = r := by
    obtain ⟨o,_,heq⟩ := List.mem_map.mp ((original_comp_perm G).mem_iff.mp hMem)
    exact ⟨o,heq⟩
  have hFinal : ∀ x : Fin n, ∃ z, Gᶜ.Reachable x z ∧
      ∀ y, Gᶜ.Reachable x y → z=y ∨ Gᶜ.Adj z y := by
    rcases hClass with ⟨hP,hshape⟩ | ⟨hTop,hP⟩ | ⟨d,hd,hTop,hH,hP,hshape,htop⟩
    · apply flat_positive_universal (r := r) (cP.symm.trans hP)
      intro x hx
      exact hshape _ (hm x) (Finset.mem_filter.mp hx).2
    · obtain ⟨o,ho⟩ := hSat hTop
      exact near_sat_implies_universal ho (by omega) hb (by omega)
    · obtain ⟨o,ho⟩ := hSat hTop
      apply low_start_implies_universal (d := d) ho hr hb (cU.symm.trans hH) (by omega)
      · exact fun x => hshape _ (hm x)
      · intro hp
        exact cT ▸ htop (by omega)
  intro x
  obtain ⟨z,hz,hz'⟩ := hFinal x
  refine ⟨z,hz,?_⟩
  intro y hy
  rcases hz' y hy with heq | hadj
  · subst y
    exact G.loopless _
  · exact hadj.2

theorem verified_structure : structuralStatement := by
  intro n G _ hn hConn hp
  by_cases h : residue G ≤ 2
  · intro x
    obtain ⟨z,hz,hz'⟩ := small_residue_universal_components h (open_bound_from_premise hp) x
    refine ⟨z,hz,?_⟩
    intro y hy
    rcases hz' y hy with he | ha
    · subst y
      exact G.loopless _
    · exact ha.2
  · exact big_residue_universal hp (by omega)

theorem verified : statement := by
  intro n G _ hn hConn hp
  exact well_total_of_components ⟨0,by omega⟩ (verified_structure n G hn hConn hp)

end Wowii.Proofs.C324
