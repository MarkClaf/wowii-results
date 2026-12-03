import Wowii.Spec.C434a
open Wowii.Spec.C434a
namespace Wowii.Proofs.C434a

@[simp] theorem mem_localNeighbors {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)} {v w : Fin n} :
    w ∈ localNeighbors G W v ↔ w ∈ W ∧ G.Adj v w := by
  classical
  simp [localNeighbors]

theorem degenerate_from_SW {n : ℕ} (G : SimpleGraph (Fin n)) :
    degeneracyBound G Finset.univ (szekeresWilf G) := by
  classical
  intro U hU hne
  have hm : minLocalDegree G U ∈ U.image (localDegree G U) := by
    simpa only [minLocalDegree,dif_pos hne] using Finset.min'_mem (U.image (localDegree G U))
      (hne.image (localDegree G U))
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hm
  refine ⟨u,hu,?_⟩
  rw [he]
  exact Finset.le_sup (f := minLocalDegree G) (Finset.mem_powerset.mpr hU)

theorem clique_mono {n : ℕ} {G : SimpleGraph (Fin n)} {C U : Finset (Fin n)}
    (hU : U ⊆ C) (hc : clique G C) : clique G U :=
  fun x hx y hy h => hc x (hU hx) y (hU hy) h

theorem extend_clique {n : ℕ} {G : SimpleGraph (Fin n)} {C W : Finset (Fin n)}
    (hCW : C ⊆ W) (hC : clique G C) :
    ∃ M, maximalClique G W M ∧ C ⊆ M := by
  classical
  let F := W.powerset.filter (fun M => C ⊆ M ∧ clique G M)
  have hF : F.Nonempty :=
    ⟨C,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCW,Finset.Subset.rfl,hC⟩⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hm := Finset.mem_filter.mp hM
  refine ⟨M,⟨Finset.mem_powerset.mp hm.1,hm.2.2,?_⟩,hm.2.1⟩
  intro E hEW hE hME
  have he : E ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEW,hm.2.1.trans hME,hE⟩
  exact (Finset.eq_of_subset_of_card_le hME (hmax E he)).symm

theorem singleton_clique {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    clique G {v} := by
  intro x hx y hy hne
  have h1 := Finset.mem_singleton.mp hx
  have h2 := Finset.mem_singleton.mp hy
  exact (hne (h1.trans h2.symm)).elim

theorem pair_clique {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} (h : G.Adj v w) :
    clique G {v,w} := by
  classical
  intro x hx y hy hne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · exact h
  · exact h.symm
  · exact (hne rfl).elim

theorem degree_inside_clique {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hc : clique G C) {v : Fin n} (hv : v ∈ C) : localDegree G C v + 1 = C.card := by
  classical
  have he : localNeighbors G C v = C.erase v := by
    ext x
    simp only [mem_localNeighbors,Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.ne.symm,h.1⟩,fun h => ⟨h.2,hc v hv x h.2 h.1.symm⟩⟩
  unfold localDegree
  rw [he]
  exact Finset.card_erase_add_one hv

theorem clique_card_le {n r : ℕ} {G : SimpleGraph (Fin n)} {W C : Finset (Fin n)}
    (hd : degeneracyBound G W r) (hCW : C ⊆ W) (hC : clique G C) :
    C.card ≤ r + 1 := by
  classical
  by_cases he : C.Nonempty
  · obtain ⟨v,hv,hle⟩ := hd C hCW he
    have hcard := degree_inside_clique hC hv
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    omega

noncomputable def closedLocal {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  insert v (localNeighbors G W v)

@[simp] theorem mem_closedLocal {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {x v : Fin n} :
    x ∈ closedLocal G W v ↔ x = v ∨ (x ∈ W ∧ G.Adj v x) := by
  classical
  simp [closedLocal]

theorem closed_card {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (v : Fin n) :
    (closedLocal G W v).card = localDegree G W v + 1 := by
  classical
  exact Finset.card_insert_of_notMem (fun h => G.loopless v (mem_localNeighbors.mp h).2)

theorem clique_subset_closed {n : ℕ} {G : SimpleGraph (Fin n)} {C W : Finset (Fin n)}
    (hC : C ⊆ W) (hc : clique G C) {v : Fin n} (hv : v ∈ C) :
    C ⊆ closedLocal G W v := by
  classical
  intro x hx
  by_cases he : x = v
  · exact mem_closedLocal.mpr (Or.inl he)
  · exact mem_closedLocal.mpr (Or.inr ⟨hC hx,hc v hv x hx (Ne.symm he)⟩)

theorem minimum_pure_degree {n r : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    (hp : pureCliques G W r) {v : Fin n} (hv : v ∈ W) : r ≤ localDegree G W v := by
  obtain ⟨Q,hQ,hvQ⟩ := extend_clique (Finset.singleton_subset_iff.mpr hv) (singleton_clique G v)
  have hsub := clique_subset_closed hQ.1 hQ.2.1 (hvQ (Finset.mem_singleton_self v))
  have hb := Finset.card_le_card hsub
  rw [hp Q hQ, closed_card] at hb
  omega

theorem closedLow_pure {n r : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    (hp : pureCliques G W r) {v : Fin n} (hv : v ∈ W)
    (hlo : localDegree G W v = r) : maximalClique G W (closedLocal G W v) := by
  obtain ⟨Q,hQ,hvQ⟩ := extend_clique (Finset.singleton_subset_iff.mpr hv) (singleton_clique G v)
  have hb := clique_subset_closed hQ.1 hQ.2.1 (hvQ (Finset.mem_singleton_self v))
  have he : closedLocal G W v = Q := by
    apply (Finset.eq_of_subset_of_card_le hb _).symm
    rw [closed_card,hlo,hp Q hQ]
  rwa [he]

end Wowii.Proofs.C434a
open Wowii.Spec.C434a
namespace Wowii.Proofs.C434a

theorem two_low_aux {n r : ℕ} {G : SimpleGraph (Fin n)} (W : Finset (Fin n)) :
    ¬clique G W → degeneracyBound G W r → pureCliques G W r →
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬G.Adj x y ∧
      localDegree G W x = r ∧ localDegree G W y = r := by
  classical
  refine Finset.strongInductionOn W ?_
  intro W ih hnot hdec hpure
  by_contra hbad
  have hWne : W.Nonempty := by
    by_contra he
    exact hnot (fun x hx _ _ _ => (he ⟨x,hx⟩).elim)
  obtain ⟨v,hv,hvR⟩ := hdec W Finset.Subset.rfl hWne
  let S := W.filter (fun x => localDegree G W x ≤ r)
  have hSmem (x : Fin n) : x ∈ S ↔ x ∈ W ∧ localDegree G W x ≤ r := Finset.mem_filter
  have hvS : v ∈ S := (hSmem v).mpr ⟨hv,hvR⟩
  have vLow : localDegree G W v = r := le_antisymm hvR (minimum_pure_degree hpure hv)
  have hScl : clique G S := by
    intro x hx y hy hne
    by_contra had
    obtain ⟨hxW,hxR⟩ := (hSmem x).mp hx
    obtain ⟨hyW,hyR⟩ := (hSmem y).mp hy
    exact hbad ⟨x,hxW,y,hyW,hne,had,le_antisymm hxR (minimum_pure_degree hpure hxW),
      le_antisymm hyR (minimum_pure_degree hpure hyW)⟩
  let Q := closedLocal G W v
  have hQ := closedLow_pure hpure hv vLow
  have hQCard : Q.card = r + 1 := hpure Q hQ
  have hSsub : S ⊆ Q := by
    intro x hx
    by_cases he : x = v
    · exact mem_closedLocal.mpr (Or.inl he)
    · exact mem_closedLocal.mpr (Or.inr ⟨((hSmem x).mp hx).1,hScl v hvS x hx (Ne.symm he)⟩)
  have hClosed (x : Fin n) (hx : x ∈ S) : closedLocal G W x = Q := by
    have he := (hSmem x).mp hx
    have hxe : localDegree G W x = r :=
      le_antisymm he.2 (minimum_pure_degree hpure he.1)
    have hsub := clique_subset_closed hQ.1 hQ.2.1 (hSsub hx)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [closed_card,hxe,hQCard])).symm
  let U := W \ S
  have hUsub : U ⊆ W := fun _ h => (Finset.mem_sdiff.mp h).1
  have hUS : U ⊂ W :=
    ⟨hUsub,fun hRev => (Finset.mem_sdiff.mp (hRev hv)).2 hvS⟩
  have hOut (x : Fin n) (hxW : x ∈ W) (hxQ : x ∉ Q) :
      x ∈ U ∧ r < localDegree G U x := by
    have hxN : x ∉ S := fun h => hxQ (hSsub h)
    have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hxW,hxN⟩
    have hX : localNeighbors G U x = localNeighbors G W x := by
      ext z
      simp only [mem_localNeighbors]
      constructor
      · exact fun h => ⟨hUsub h.1,h.2⟩
      · rintro ⟨hz,ha⟩
        have hnS : z ∉ S := by
          intro hs
          have hh : x ∈ closedLocal G W z := mem_closedLocal.mpr (Or.inr ⟨hxW,ha.symm⟩)
          exact hxQ (hClosed z hs ▸ hh)
        exact ⟨Finset.mem_sdiff.mpr ⟨hz,hnS⟩,ha⟩
    have hdW : r < localDegree G W x :=
      lt_of_not_ge (fun he => hxN ((hSmem x).mpr ⟨hxW,he⟩))
    refine ⟨hxU,?_⟩
    simpa only [localDegree,hX] using hdW
  have hQoutside : ∃ w ∈ W, w ∉ Q := by
    by_contra! hh
    exact hnot (clique_mono hh hQ.2.1)
  obtain ⟨z,hzW,hzQ⟩ := hQoutside
  obtain ⟨hzU,hzHi⟩ := hOut z hzW hzQ
  obtain ⟨u,huU,huLow⟩ := hdec U hUsub ⟨z,hzU⟩
  have huQ : u ∈ Q := by
    by_contra he
    exact (not_lt_of_ge huLow) (hOut u (hUsub huU) he).2
  have huW := hUsub huU
  have huHigh : r < localDegree G W u := lt_of_not_ge
    (fun he => (Finset.mem_sdiff.mp huU).2 ((hSmem u).mpr ⟨huW,he⟩))
  have hNoutside : ∃ w ∈ localNeighbors G W u, w ∉ Q := by
    by_contra! hh
    have hx : localNeighbors G W u ⊆ Q.erase u := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(mem_localNeighbors.mp hx).2.ne.symm,hh x hx⟩
    have hle := Finset.card_le_card hx
    have hEr := Finset.card_erase_add_one huQ
    rw [hQCard] at hEr
    change localDegree G W u ≤ (Q.erase u).card at hle
    omega
  obtain ⟨w,hw,hwQ⟩ := hNoutside
  obtain ⟨hwW,huw⟩ := mem_localNeighbors.mp hw
  have hPair : ({u,w} : Finset (Fin n)) ⊆ W := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact huW
    · exact hwW
  obtain ⟨K,hK,hPairK⟩ := extend_clique hPair (pair_clique huw)
  have huK : u ∈ K := hPairK (by simp)
  have hwK : w ∈ K := hPairK (by simp)
  have hKU : K ⊆ U := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hK.1 hx,?_⟩
    intro hxs
    have hhk := clique_subset_closed hK.1 hK.2.1 hx hwK
    exact hwQ (hClosed x hxs ▸ hhk)
  have hKClosed : closedLocal G U u = K := by
    have hsub := clique_subset_closed hKU hK.2.1 huK
    have hcard : (closedLocal G U u).card ≤ K.card := by
      rw [closed_card,hpure K hK]
      omega
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hQremain : Q \ S ⊆ K := by
    intro x hx
    obtain ⟨hxQ,hxS⟩ := Finset.mem_sdiff.mp hx
    rw [← hKClosed]
    by_cases he : x = u
    · exact mem_closedLocal.mpr (Or.inl he)
    · exact mem_closedLocal.mpr (Or.inr
        ⟨Finset.mem_sdiff.mpr ⟨hQ.1 hxQ,hxS⟩,hQ.2.1 u huQ x hxQ (Ne.symm he)⟩)
  have hPureU : pureCliques G U r := by
    intro C hC
    obtain ⟨P,hP,hCP⟩ := extend_clique (hC.1.trans hUsub) hC.2.1
    have hPU : P ⊆ U := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hP.1 hx,?_⟩
      intro hxS
      have hPQ := clique_subset_closed hP.1 hP.2.1 hx
      have hCQ : C ⊆ Q \ S := by
        intro a ha
        exact Finset.mem_sdiff.mpr
          ⟨hClosed x hxS ▸ hPQ (hCP ha),(Finset.mem_sdiff.mp (hC.1 ha)).2⟩
      have hEq := hC.2.2 K hKU hK.2.1 (hCQ.trans hQremain)
      exact hwQ ((Finset.mem_sdiff.mp (hCQ (hEq ▸ hwK))).1)
    have hEq := hC.2.2 P hPU hP.2.1 hCP
    exact hEq ▸ hpure P hP
  have hNotU : ¬clique G U := by
    intro hcl
    have hMax : maximalClique G U U :=
      ⟨Finset.Subset.rfl,hcl,fun E hEU _ hUE => Finset.Subset.antisymm hEU hUE⟩
    have hc := hPureU U hMax
    have hz := degree_inside_clique hcl hzU
    omega
  have hDecU : degeneracyBound G U r := fun F hf hn => hdec F (hf.trans hUsub) hn
  obtain ⟨x,hx,y,hy,hne,hnadj,hxR,hyR⟩ := ih U hUS hNotU hDecU hPureU
  have hxQ : x ∈ Q := by
    by_contra he
    have hL := (hOut x (hUsub hx) he).2
    omega
  have hyQ : y ∈ Q := by
    by_contra he
    have hL := (hOut y (hUsub hy) he).2
    omega
  exact hnadj (hQ.2.1 x hxQ y hyQ hne)

theorem verified_pure_two_low : pureTwoLowStatement := by
  intro n r G W
  exact two_low_aux W

end Wowii.Proofs.C434a
open Wowii.Spec.C434a
namespace Wowii.Proofs.C434a

theorem maximal_complement_is_independent_dom {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (hC : maximalClique Gᶜ Finset.univ C) :
    independentDominating G C := by
  classical
  constructor
  · intro x hx y hy hadj
    exact (hC.2.1 x hx y hy hadj.ne).2 hadj
  · intro x
    by_cases hx : x ∈ C
    · exact Or.inl hx
    · right
      by_contra! hh
      have hnew : clique Gᶜ (insert x C) := by
        intro a ha b hb hab
        by_cases haX : a = x
        · subst a
          have hbC : b ∈ C := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
          exact ⟨hab,hh b hbC⟩
        · have haC : a ∈ C := (Finset.mem_insert.mp ha).resolve_left haX
          by_cases hbX : b = x
          · subst b
            exact ⟨hab,fun he => hh a haC he.symm⟩
          · have hbC : b ∈ C := (Finset.mem_insert.mp hb).resolve_left hbX
            exact hC.2.1 a haC b hbC hab
      have he := hC.2.2 _ (Finset.subset_univ _) hnew (Finset.subset_insert _ _)
      exact hx (he ▸ Finset.mem_insert_self _ _)

theorem compl_degree_sum {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    localDegree Gᶜ Finset.univ v + localDegree G Finset.univ v + 1 = n := by
  classical
  have hN : localNeighbors Gᶜ Finset.univ v = Finset.univ \ closedLocal G Finset.univ v := by
    ext x
    simp only [mem_localNeighbors,Finset.mem_sdiff,Finset.mem_univ,true_and,mem_closedLocal,not_or]
    change (v ≠ x ∧ ¬G.Adj v x) ↔ (x ≠ v ∧ ¬G.Adj v x)
    exact and_congr_left (fun _ => ne_comm)
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (closedLocal G Finset.univ v))
  rw [← hN,closed_card] at h
  change localDegree Gᶜ Finset.univ v + (localDegree G Finset.univ v + 1) = _ at h
  simp only [Finset.card_univ,Fintype.card_fin] at h
  omega

theorem max_degree_nonempty {n : ℕ} (G : SimpleGraph (Fin n))
    (hu : (Finset.univ : Finset (Fin n)).Nonempty) :
    (maxDegreeVertices G).Nonempty := by
  classical
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
    (localDegree G Finset.univ) hu
  exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun w => hv w (Finset.mem_univ _)⟩⟩

theorem max_of_min_compl {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (hv : ∀ w, localDegree Gᶜ Finset.univ v ≤ localDegree Gᶜ Finset.univ w) :
    v ∈ maxDegreeVertices G := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro w
  have h1 := compl_degree_sum G v
  have h2 := compl_degree_sum G w
  have hh := hv w
  omega

theorem verified_all_graphs : allGraphsStatement := by
  classical
  intro n G
  let H := Gᶜ
  let R := szekeresWilf H
  let M := maxDegreeVertices G
  let W : Finset (Fin n) := Finset.univ
  by_cases hNot : clique H W
  · have hMax : maximalClique H W W :=
      ⟨Finset.Subset.rfl,hNot,fun E hEW _ hWE => Finset.Subset.antisymm hEW hWE⟩
    have hDegree (v : Fin n) : localDegree G W v = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨u,hu⟩
      have ha := (mem_localNeighbors.mp hu).2
      exact (hNot v (Finset.mem_univ _) u (Finset.mem_univ _) ha.ne).2 ha
    have hsub : W ⊆ M := by
      intro v hv
      apply Finset.mem_filter.mpr
      refine ⟨hv,?_⟩
      intro w
      change localDegree G W w ≤ localDegree G W v
      rw [hDegree w,hDegree v]
    refine ⟨W,maximal_complement_is_independent_dom hMax,?_⟩
    have hs := Finset.card_le_card hsub
    change W.card ≤ M.card + 2 * (R / 2)
    omega
  have hWne : W.Nonempty := by
    by_contra he
    exact hNot (fun x hx _ _ _ => (he ⟨x,hx⟩).elim)
  have hdec : degeneracyBound H W R := degenerate_from_SW H
  have hM : 0 < M.card := Finset.card_pos.mpr (max_degree_nonempty G hWne)
  have hR : R ≤ M.card + 2 * (R / 2) := by omega
  have hsmallOrLarge : (∃ C, maximalClique H W C ∧ C.card ≤ R) ∨
      R + 1 ≤ M.card + 2 * (R / 2) := by
    by_cases hb : R + 1 ≤ M.card + 2 * (R / 2)
    · exact Or.inr hb
    · left
      by_contra hl
      have hp : pureCliques H W R := by
        intro C hC
        have hle := clique_card_le hdec hC.1 hC.2.1
        have hnle : ¬ C.card ≤ R := fun he => hl ⟨C,hC,he⟩
        omega
      obtain ⟨x,hx,y,hy,hne,_,hxR,hyR⟩ := two_low_aux W hNot hdec hp
      have hxM : x ∈ M := max_of_min_compl (fun w => by
        change localDegree H W x ≤ localDegree H W w
        rw [hxR]
        exact minimum_pure_degree hp (Finset.mem_univ w))
      have hyM : y ∈ M := max_of_min_compl (fun w => by
        change localDegree H W y ≤ localDegree H W w
        rw [hyR]
        exact minimum_pure_degree hp (Finset.mem_univ w))
      have hsub : ({x,y} : Finset (Fin n)) ⊆ M := by
        intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hxM
        · exact hyM
      have h2 : 2 ≤ M.card := by
        simpa only [Finset.card_pair hne] using Finset.card_le_card hsub
      omega
  rcases hsmallOrLarge with ⟨C,hC,hSmall⟩ | hLarge
  · exact ⟨C,maximal_complement_is_independent_dom hC,hSmall.trans hR⟩
  · have hEmpty : clique H (∅ : Finset (Fin n)) := by
      intro x hx _ _ _
      simp at hx
    obtain ⟨C,hC,_⟩ := extend_clique (Finset.empty_subset W) hEmpty
    have hle := clique_card_le hdec hC.1 hC.2.1
    exact ⟨C,maximal_complement_is_independent_dom hC,hle.trans hLarge⟩

theorem verified : statement := by
  intro n G _ _
  exact verified_all_graphs n G

theorem verified_independent_max : independentMaxStatement := by
  classical
  intro n G hEdge hInd
  let H := Gᶜ
  let W : Finset (Fin n) := Finset.univ
  let R := szekeresWilf H
  have hdec : degeneracyBound H W R := degenerate_from_SW H
  by_contra hbad
  have hp : pureCliques H W R := by
    intro C hC
    have hle := clique_card_le hdec hC.1 hC.2.1
    have hnle : ¬ C.card ≤ R :=
      fun hl => hbad ⟨C,maximal_complement_is_independent_dom hC,hl⟩
    omega
  have hNot : ¬clique H W := by
    intro hcl
    obtain ⟨x,y,hxy⟩ := hEdge
    exact (hcl x (Finset.mem_univ _) y (Finset.mem_univ _) hxy.ne).2 hxy
  obtain ⟨x,_,y,_,hne,hnadj,hxr,hyr⟩ := two_low_aux W hNot hdec hp
  have hm (v : Fin n) (hr : localDegree H W v = R) : v ∈ maxDegreeVertices G :=
    max_of_min_compl (fun w => by
      change localDegree H W v ≤ localDegree H W w
      rw [hr]
      exact minimum_pure_degree hp (Finset.mem_univ w))
  have hxy : G.Adj x y := by
    by_contra h
    exact hnadj ⟨hne,h⟩
  exact hInd x (hm x hxr) y (hm y hyr) hxy

end Wowii.Proofs.C434a
