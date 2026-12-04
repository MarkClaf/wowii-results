import Wowii.Spec.C434d


open Classical Wowii.Spec.C434d
theorem ordered_count {n k : ℕ} {ι : Type*}
    (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (v : Fin n)
    (rank : Fin n → ℕ) (good : Finset ι) (f : ι → Fin n)
    (hD : independentDominating G D) (hv : v ∈ D)
    (hfirst : ∀ x ∈ D, x ≠ v → rank v < rank x)
    (hf : ∀ j ∈ good, f j ∉ D ∧ rank v < rank (f j) ∧ ¬ G.Adj v (f j))
    (hinj : Set.InjOn f (↑good : Set ι))
    (hbound : ((Finset.univ : Finset (Fin n)).filter
      (fun x => rank v < rank x ∧ Gᶜ.Adj v x)).card ≤ k) :
    D.card + good.card ≤ k + 1 := by
  classical
  let F := (Finset.univ : Finset (Fin n)).filter
    (fun x => rank v < rank x ∧ Gᶜ.Adj v x)
  have hdisj : Disjoint (D.erase v) (good.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, hj, hfx⟩ := Finset.mem_image.mp hy
    exact (hf j hj).1 (hfx.symm ▸ (Finset.mem_erase.mp hx).2)
  have hsubset : D.erase v ∪ good.image f ⊆ F := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hne, hxD⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst x hxD hne,
        hne.symm, hD.1 v hv x hxD⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hnD, hlt, hn⟩ := hf j hj
      have hne : v ≠ f j := fun he => hnD (he ▸ hv)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne, hn⟩
  have hsum := (Finset.card_le_card hsubset).trans hbound
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at hsum
  have he := Finset.card_erase_add_one hv
  omega


open Classical Wowii.Spec.C434d

theorem count_from_packed_edges {n k : ℕ} {ι : Type*} (G : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) (rank : Fin n → ℕ)
    (P : Finset ι) (bad : ι) (a b : ι → Fin n)
    (hD : independentDominating G D) (hv : v ∈ D)
    (hfirst : ∀ x ∈ D, x ≠ v → rank v < rank x)
    (hab : ∀ j ∈ P, G.Adj (a j) (b j))
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin n)) {a j, b j})
    (hgood : ∀ j ∈ P, j ≠ bad →
      (rank v < rank (a j) ∧ ¬G.Adj v (a j)) ∧
      (rank v < rank (b j) ∧ ¬G.Adj v (b j)))
    (hbound : ((Finset.univ : Finset (Fin n)).filter
      (fun x => rank v < rank x ∧ Gᶜ.Adj v x)).card ≤ k) :
    D.card + P.card ≤ k + 2 := by
  classical
  let f := fun j => if a j ∈ D then b j else a j
  have hfmem (j : ι) : f j ∈ ({a j, b j} : Finset (Fin n)) := by
    by_cases h : a j ∈ D <;> simp [f,h]
  have hf : ∀ j ∈ P.erase bad, f j ∉ D ∧ rank v < rank (f j) ∧ ¬G.Adj v (f j) := by
    intro j hj
    obtain ⟨hjbad, hjP⟩ := Finset.mem_erase.mp hj
    obtain ⟨ha, hb⟩ := hgood j hjP hjbad
    by_cases h : a j ∈ D
    · have hout : b j ∉ D := fun hbD => hD.1 _ h _ hbD (hab j hjP)
      simpa only [f, if_pos h] using (And.intro hout hb)
    · simpa only [f, if_neg h] using (And.intro h ha)
  have hi : Set.InjOn f (↑(P.erase bad) : Set ι) := by
    intro i hi j hj heq
    by_contra hne
    have h := hdis i (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2 hne
    exact (Finset.disjoint_left.mp h) (hfmem i) (heq.symm ▸ hfmem j)
  have hcount := ordered_count G D v rank (P.erase bad) f hD hv hfirst hf hi hbound
  by_cases h : bad ∈ P
  · have hh := Finset.card_erase_add_one h
    omega
  · rw [Finset.erase_eq_of_notMem h] at hcount
    omega


theorem count_with_rank_minima {n k : ℕ} {ι : Type*} (G : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v t : Fin n) (rank : Fin n → ℕ)
    (P : Finset ι) (j₀ : ι) (a b : ι → Fin n)
    (hD : independentDominating G D) (hv : v ∈ D) (ht : t ∈ D)
    (hfirst : ∀ x ∈ D, x ≠ v → rank v < rank x)
    (hab : ∀ j ∈ P, G.Adj (a j) (b j))
    (haD : ∀ j ∈ P, a j ∈ D)
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin n)) {a j, b j})
    (htMin : ∀ j ∈ P, rank t ≤ rank (a j) ∧ rank t ≤ rank (b j))
    (htOther : ∀ j ∈ P, j ≠ j₀ →
      (rank t < rank (a j) ∧ ¬G.Adj t (a j)) ∧
      (rank t < rank (b j) ∧ ¬G.Adj t (b j)))
    (huniq : ∀ w i, i ∈ P → G.Adj w (b i) →
      ∀ j ∈ P, G.Adj w (b j) → i = j)
    (hbound : ((Finset.univ : Finset (Fin n)).filter
      (fun x => rank v < rank x ∧ Gᶜ.Adj v x)).card ≤ k) :
    D.card + P.card ≤ k + 2 := by
  classical
  by_cases he : v = t
  · subst v
    exact count_from_packed_edges G D t rank P j₀ a b hD hv hfirst hab hdis htOther hbound
  · have hr : rank v < rank t := hfirst t ht (Ne.symm he)
    have hFor (j : ι) (hj : j ∈ P) (hn : ¬G.Adj v (b j)) :
        (rank v < rank (a j) ∧ ¬G.Adj v (a j)) ∧
        (rank v < rank (b j) ∧ ¬G.Adj v (b j)) :=
      ⟨⟨hr.trans_le (htMin j hj).1, hD.1 _ hv _ (haD j hj)⟩,
       ⟨hr.trans_le (htMin j hj).2, hn⟩⟩
    by_cases hex : ∃ j ∈ P, G.Adj v (b j)
    · obtain ⟨j, hj, hAdj⟩ := hex
      refine count_from_packed_edges G D v rank P j a b hD hv hfirst hab hdis ?_ hbound
      intro i hi hne
      exact hFor i hi (fun h => hne ((huniq v j hj hAdj i hi h).symm))
    · refine count_from_packed_edges G D v rank P j₀ a b hD hv hfirst hab hdis ?_ hbound
      intro i hi _
      exact hFor i hi (fun h => hex ⟨i,hi,h⟩)



namespace Wowii.Proofs.C434d
open Classical Wowii.Spec.C434d

theorem rank_of_SW {n : ℕ} (H : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    ∃ rank : Fin n → ℕ, Set.InjOn rank (↑W : Set (Fin n)) ∧
      ∀ v ∈ W, (W.filter (fun x => rank v < rank x ∧ H.Adj v x)).card ≤ szekeresWilf H := by
  classical
  refine Finset.strongInductionOn W ?_
  intro U ih
  by_cases hne : U.Nonempty
  · have hm : minLocalDegree H U ∈ U.image (localDegree H U) := by
      simpa only [minLocalDegree, dif_pos hne] using
        Finset.min'_mem (U.image (localDegree H U)) (hne.image (localDegree H U))
    obtain ⟨e, he, hde⟩ := Finset.mem_image.mp hm
    have hdeg : localDegree H U e ≤ szekeresWilf H := by
      rw [hde]
      exact Finset.le_sup (f := minLocalDegree H) (Finset.mem_powerset.mpr (Finset.subset_univ U))
    have hproper : U.erase e ⊂ U := ⟨Finset.erase_subset _ _, fun hs =>
      (Finset.mem_erase.mp (hs he)).1 rfl⟩
    obtain ⟨prev, hpInj, hp⟩ := ih (U.erase e) hproper
    let rank (v : Fin n) : ℕ := if v = e then 0 else prev v + 1
    refine ⟨rank, ?_, ?_⟩
    · intro a ha b hb hab
      change a ∈ U at ha
      change b ∈ U at hb
      by_cases hae : a = e <;> by_cases hbe : b = e
      · exact hae.trans hbe.symm
      · simp [rank, hae, hbe] at hab
      · simp [rank, hae, hbe] at hab
      · have hh : prev a = prev b := by
          simp only [rank, if_neg hae, if_neg hbe] at hab
          omega
        exact hpInj (Finset.mem_erase.mpr ⟨hae, ha⟩) (Finset.mem_erase.mpr ⟨hbe, hb⟩) hh
    · intro v hv
      by_cases hve : v = e
      · subst v
        have hs : U.filter (fun x => rank e < rank x ∧ H.Adj e x) ⊆ localNeighbors H U e := by
          intro x hx
          obtain ⟨hxU, _, hax⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxU, hax⟩
        exact (Finset.card_le_card hs).trans hdeg
      · have hv' := Finset.mem_erase.mpr ⟨hve, hv⟩
        have hs : U.filter (fun x => rank v < rank x ∧ H.Adj v x) ⊆
            (U.erase e).filter (fun x => prev v < prev x ∧ H.Adj v x) := by
          intro x hx
          obtain ⟨hxU, hxRank, hax⟩ := Finset.mem_filter.mp hx
          have hxe : x ≠ e := by
            intro heq
            subst x
            simp [rank, hve] at hxRank
          have hpx : prev v < prev x := by
            simp only [rank, if_neg hve, if_neg hxe] at hxRank
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxe,hxU⟩, hpx,hax⟩
        exact (Finset.card_le_card hs).trans (hp v hv')
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro a ha; exact (hne ⟨a, ha⟩).elim
    · intro a ha; exact (hne ⟨a, ha⟩).elim

end Wowii.Proofs.C434d

theorem separated_closed_neighborhoods {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) {a b x y : V}
    (hab : 4 ≤ G.dist a b) (hax : G.dist a x ≤ 1) (hyb : G.dist y b ≤ 1) :
    x ≠ y ∧ ¬ G.Adj x y := by
  have h₁ : G.dist a b ≤ G.dist a x + G.dist x b := hG.dist_triangle
  have h₂ : G.dist x b ≤ G.dist x y + G.dist y b := hG.dist_triangle
  have hxy : 2 ≤ G.dist x y := by omega
  refine ⟨?_, ?_⟩
  · intro h
    subst y
    rw [SimpleGraph.dist_self] at hxy
    omega
  · intro h
    have h₃ := (G.dist_eq_one_iff_adj).2 h
    omega




namespace Wowii.Proofs.C434d
open Classical Wowii.Spec.C434d
theorem short_closed_walk {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    {a b : Fin n} (ha : a ∈ X) (hb : b ∈ X)
    (p : G.Walk a b) (hp : p.length ≤ 3) :
    (G.induce (closedNbr G X)).connectedComponentMk ⟨a, Or.inl ha⟩ =
      (G.induce (closedNbr G X)).connectedComponentMk ⟨b, Or.inl hb⟩ := by
  let J := G.induce (closedNbr G X)
  have adjacent {u v : Fin n} (hu : u ∈ X) (h : G.Adj u v) : v ∈ closedNbr G X :=
    Or.inr ⟨u, hu, h.symm⟩
  have edge {u v : Fin n} (hu : u ∈ closedNbr G X) (hv : v ∈ closedNbr G X)
      (h : G.Adj u v) : J.connectedComponentMk ⟨u, hu⟩ = J.connectedComponentMk ⟨v, hv⟩ :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := J) h
  cases p with
  | nil => rfl
  | cons h p =>
    cases p with
    | nil => exact edge (Or.inl ha) (Or.inl hb) h
    | cons h' p =>
      cases p with
      | nil =>
        have hm := adjacent ha h
        exact (edge (Or.inl ha) hm h).trans (edge hm (Or.inl hb) h')
      | cons h'' p =>
        cases p with
        | nil =>
          have hm := adjacent ha h
          have hm' := adjacent hb h''.symm
          exact (edge (Or.inl ha) hm h).trans ((edge hm hm' h').trans (edge hm' (Or.inl hb) h''))
        | cons h''' p =>
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega

theorem component_le_rho4 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (X : Finset (Fin n)) : componentCount G X ≤ rho4 G := by
  classical
  let J := G.induce (closedNbr G X)
  let liftX (x : {x : Fin n // x ∈ X}) : ↥(closedNbr G X) := ⟨x.1, Or.inl x.2⟩
  have hchoose : ∀ c : J.ConnectedComponent,
      ∃ x : {x : Fin n // x ∈ X}, J.connectedComponentMk (liftX x) = c := by
    intro c
    refine SimpleGraph.ConnectedComponent.ind (G := J) ?_ c
    intro v
    have hv : v.val ∈ X ∨ ∃ x ∈ X, G.Adj v.val x := v.prop
    rcases hv with hx | ⟨x, hx, ha⟩
    · refine ⟨⟨v.val, hx⟩, ?_⟩
      exact congrArg J.connectedComponentMk (Subtype.ext rfl)
    · refine ⟨⟨x, hx⟩, ?_⟩
      apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      exact ha.symm
  choose rep hrep using hchoose
  have hsurj : Function.Surjective J.connectedComponentMk := by
    intro c
    exact ⟨liftX (rep c), hrep c⟩
  letI : Finite J.ConnectedComponent := Finite.of_surjective _ hsurj
  letI : Fintype J.ConnectedComponent := Fintype.ofFinite _
  let f (c : J.ConnectedComponent) : Fin n := (rep c).val
  have hinj : Function.Injective f := by
    intro c d hcd
    have he : liftX (rep c) = liftX (rep d) := Subtype.ext hcd
    exact (hrep c).symm.trans ((congrArg J.connectedComponentMk he).trans (hrep d))
  let P : Finset (Fin n) := Finset.univ.image f
  have hcard : P.card = componentCount G X := by
    change (Finset.univ.image f).card = Nat.card J.ConnectedComponent
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  have hpack : pack4 G P := by
    intro a ha b hb hab
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb
    by_contra! hlt
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist (f c) (f d)
    have hlen : p.length ≤ 3 := by omega
    have he := short_closed_walk G X (rep c).prop (rep d).prop p hlen
    have he' : J.connectedComponentMk (liftX (rep c)) =
        J.connectedComponentMk (liftX (rep d)) := he
    exact hab (congrArg f ((hrep c).symm.trans (he'.trans (hrep d))))
  rw [← hcard]
  unfold rho4
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hpack⟩)

end Wowii.Proofs.C434d

namespace Wowii.Proofs.C434d
open Classical Wowii.Spec.C434d

theorem extend_indep {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    ∃ D, independentDominating G D ∧ S ⊆ D := by
  classical
  let F := Finset.univ.powerset.filter
    (fun D : Finset (Fin n) => S ⊆ D ∧ ∀ x ∈ D, ∀ y ∈ D, ¬G.Adj x y)
  have hFS : S ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.Subset.rfl, hS⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image F Finset.card ⟨S,hFS⟩
  obtain ⟨hsub, hind⟩ := (Finset.mem_filter.mp hD).2
  refine ⟨D, ⟨hind, ?_⟩, hsub⟩
  intro x
  by_contra! hx
  have hE : insert x D ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hsub.trans (Finset.subset_insert _ _), ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with haEq | haD
    · subst a
      rcases Finset.mem_insert.mp hb with hbEq | hbD
      · subst b; exact hab.ne rfl
      · exact hx.2 b hbD hab
    · rcases Finset.mem_insert.mp hb with hbEq | hbD
      · subst b; exact hx.2 a haD hab.symm
      · exact hind a haD b hbD hab
  have h := hmax _ hE
  rw [Finset.card_insert_of_notMem hx.1] at h
  omega

theorem choose_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hG : G.Connected) : ∀ x, ∃ y, G.Adj x y := by
  intro x
  have h : 1 < (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp h
  have hex : ∃ y : Fin n, x ≠ y := by
    by_cases hx : x = a
    · exact ⟨b,hx.trans_ne hab⟩
    · exact ⟨a,hx⟩
  obtain ⟨y, hxy⟩ := hex
  obtain ⟨p⟩ := hG.preconnected x y
  cases p with
  | nil => exact (hxy rfl).elim
  | cons ha _ => exact ⟨_,ha⟩

theorem packing_bound_exists {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hG : G.Connected) (P : Finset (Fin n)) (hP : P.Nonempty) (hpack : pack4 G P) :
    ∃ D, independentDominating G D ∧ D.card + P.card ≤ szekeresWilf Gᶜ + 2 := by
  classical
  obtain ⟨rank, hinj, hbound⟩ := rank_of_SW Gᶜ Finset.univ
  choose m hm using choose_neighbors G hn hG
  let E := P.biUnion (fun j => ({j, m j} : Finset (Fin n)))
  have hE : E.Nonempty := by
    obtain ⟨j,hj⟩ := hP
    exact ⟨j,Finset.mem_biUnion.mpr ⟨j,hj,by simp⟩⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image E rank hE
  obtain ⟨j₀, hj₀, ht₀⟩ := Finset.mem_biUnion.mp ht
  have htor : t = j₀ ∨ t = m j₀ := by simpa using ht₀
  let a := fun j => if j = j₀ then t else m j
  let b := fun j => if j = j₀ ∧ t = j₀ then m j else j
  have hEnd (j : Fin n) : ({a j, b j} : Finset (Fin n)) = {j,m j} := by
    by_cases hj : j = j₀
    · subst j
      rcases htor with htj | htm
      · simp [a,b,htj]
      · have hne : m j₀ ≠ j₀ := (hm j₀).ne.symm
        simp [a,b,htm,hne,Finset.pair_comm]
    · simp [a,b,hj,Finset.pair_comm]
  have hab (j : Fin n) : G.Adj (a j) (b j) := by
    by_cases hj : j = j₀
    · subst j
      rcases htor with htj | htm
      · simpa [a,b,htj] using hm j₀
      · have hne : m j₀ ≠ j₀ := (hm j₀).ne.symm
        simpa [a,b,htm,hne] using (hm j₀).symm
    · simpa [a,b,hj] using (hm j).symm
  have near {j z : Fin n} (h : z ∈ ({a j,b j} : Finset (Fin n))) : G.dist j z ≤ 1 := by
    rw [hEnd] at h
    rcases Finset.mem_insert.mp h with rfl | h
    · rw [SimpleGraph.dist_self]
      decide
    · rw [Finset.mem_singleton.mp h, (G.dist_eq_one_iff_adj).2 (hm j)]
  have sep {i j x y : Fin n} (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j)
      (hx : x ∈ ({a i,b i} : Finset (Fin n))) (hy : y ∈ ({a j,b j} : Finset (Fin n))) :
      x ≠ y ∧ ¬G.Adj x y := by
    apply separated_closed_neighborhoods G hG (hpack i hi j hj hij) (near hx)
    rw [G.dist_comm]
    exact near hy
  have hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      Disjoint ({a i,b i} : Finset (Fin n)) {a j,b j} := by
    intro i hi j hj hne
    exact Finset.disjoint_left.mpr (fun x hx hy => (sep hi hj hne hx hy).1 rfl)
  let S := P.image a
  have hS : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    by_cases heq : i = j
    · subst j; exact hxy.ne rfl
    · exact (sep hi hj heq (by simp) (by simp)).2 hxy
  obtain ⟨D, hD, hSD⟩ := extend_indep G S hS
  have haD (j : Fin n) (hj : j ∈ P) : a j ∈ D := hSD (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  have htEq : a j₀ = t := by simp [a]
  have htD : t ∈ D := htEq ▸ haD j₀ hj₀
  obtain ⟨v,hv,hvMin⟩ := Finset.exists_min_image D rank ⟨t,htD⟩
  have hvStrict : ∀ x ∈ D, x ≠ v → rank v < rank x := by
    intro x hx hne
    have hh := hvMin x hx
    have hd : rank v ≠ rank x := fun h => hne ((hinj (Finset.mem_univ v) (Finset.mem_univ x) h).symm)
    omega
  have memE {j x : Fin n} (hj : j ∈ P) (hx : x ∈ ({a j,b j} : Finset (Fin n))) : x ∈ E :=
    Finset.mem_biUnion.mpr ⟨j,hj,hEnd j ▸ hx⟩
  have htOther : ∀ j ∈ P, j ≠ j₀ →
      (rank t < rank (a j) ∧ ¬G.Adj t (a j)) ∧ (rank t < rank (b j) ∧ ¬G.Adj t (b j)) := by
    intro j hj hne
    have hT : t ∈ ({a j₀,b j₀} : Finset (Fin n)) := by simp [htEq]
    have one (x : Fin n) (hx : x ∈ ({a j,b j} : Finset (Fin n))) :
        rank t < rank x ∧ ¬G.Adj t x := by
      obtain ⟨hnx,ha⟩ := sep hj₀ hj hne.symm hT hx
      have hh := hmin x (memE hj hx)
      have hd : rank t ≠ rank x := fun heq => hnx (hinj (Finset.mem_univ t) (Finset.mem_univ x) heq)
      exact ⟨by omega,ha⟩
    exact ⟨one _ (by simp),one _ (by simp)⟩
  have huniq : ∀ w i, i ∈ P → G.Adj w (b i) →
      ∀ j ∈ P, G.Adj w (b j) → i = j := by
    intro w i hi hwi j hj hwj
    by_contra hij
    have h₀ := hpack i hi j hj hij
    have ht₁ : G.dist i j ≤ G.dist i (b i) + G.dist (b i) j := hG.dist_triangle
    have ht₂ : G.dist (b i) j ≤ G.dist (b i) (b j) + G.dist (b j) j := hG.dist_triangle
    have ht₃ : G.dist (b i) (b j) ≤ G.dist (b i) w + G.dist w (b j) := hG.dist_triangle
    rw [(G.dist_eq_one_iff_adj).2 hwi.symm, (G.dist_eq_one_iff_adj).2 hwj] at ht₃
    have di : G.dist i (b i) ≤ 1 := near (by simp)
    have dj : G.dist (b j) j ≤ 1 := by
      rw [G.dist_comm]; exact near (by simp)
    by_cases hi' : i = j₀
    · have hj' : j ≠ j₀ := fun h => hij (hi'.trans h.symm)
      have hd : G.dist (b j) j = 0 := by simp only [b, hj', false_and, if_false, SimpleGraph.dist_self]
      omega
    · have hd : G.dist i (b i) = 0 := by simp only [b, hi', false_and, if_false, SimpleGraph.dist_self]
      omega
  refine ⟨D,hD,count_with_rank_minima G D v t rank P j₀ a b hD hv htD hvStrict (fun j _ => hab j) haD hdis
    (fun j hj => ⟨hmin _ (memE hj (by simp)), hmin _ (memE hj (by simp))⟩)
    htOther huniq ?_⟩
  convert hbound v (Finset.mem_univ v) using 2
  ext w
  simp

end Wowii.Proofs.C434d

namespace Wowii.Proofs.C434d
open Classical Wowii.Spec.C434d

theorem verified_packing : packingStatement := by
  classical
  intro n G hn hG
  let F := (Finset.univ : Finset (Fin n)).powerset.filter (pack4 G)
  let v : Fin n := ⟨0, by omega⟩
  have hsingle : ({v} : Finset (Fin n)) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro a ha b hb hab
    exact (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image F Finset.card ⟨{v}, hsingle⟩
  have hpos : 0 < P.card := by
    have h := hmax {v} hsingle
    rw [Finset.card_singleton] at h
    omega
  have hRho : rho4 G ≤ P.card := by
    unfold rho4
    exact Finset.sup_le hmax
  obtain ⟨D, hD, hcount⟩ := packing_bound_exists G hn hG P
    (Finset.card_pos.mp hpos) (Finset.mem_filter.mp hP).2
  exact ⟨D,hD,(Nat.add_le_add_left hRho D.card).trans hcount⟩

theorem verified_closedNbr : closedNbrStatement := by
  intro n G hn hG X _
  obtain ⟨D, hD, hbound⟩ := verified_packing n G hn hG
  exact ⟨D,hD,(Nat.add_le_add_left (component_le_rho4 G hG X) D.card).trans hbound⟩

theorem verified : statement := by
  intro n G hn hG
  obtain ⟨D, hD, hbound⟩ := verified_packing n G (by omega) hG
  exact ⟨D,hD,(Nat.add_le_add_left (component_le_rho4 G hG (periphery G)) D.card).trans hbound⟩

end Wowii.Proofs.C434d
