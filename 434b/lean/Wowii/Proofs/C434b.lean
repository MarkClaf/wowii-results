import Wowii.Spec.C434b
import Wowii.Proofs.C434a

open Wowii.Spec.C434a Wowii.Proofs.C434a
open Wowii.Spec.C434b
namespace Wowii.Proofs.C434b

theorem minimum_attained {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
    (hW : W.Nonempty) : ∃ x ∈ W, localDegree G W x = minLocalDegree G W := by
  classical
  have hm : minLocalDegree G W ∈ W.image (localDegree G W) := by
    simpa only [minLocalDegree,dif_pos hW] using
      Finset.min'_mem (W.image (localDegree G W)) (hW.image (localDegree G W))
  exact Finset.mem_image.mp hm

theorem no_adj_of_local_degree_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)} {v w : Fin n} (hv : localDegree G W v = 0) (hw : w ∈ W) :
    ¬G.Adj v w := by
  intro ha
  have hd : 0 < localDegree G W v := Finset.card_pos.mpr
    ⟨w,mem_localNeighbors.mpr ⟨hw,ha⟩⟩
  omega

theorem min_zero_strong {n : ℕ} (G : SimpleGraph (Fin n))
    (hEdge : ∃ x y, G.Adj x y) (hzero : maxDegreeInducedMinDegree G = 0) :
    ∃ D, independentDominating G D ∧ D.card ≤ szekeresWilf Gᶜ := by
  classical
  let H := Gᶜ
  let W : Finset (Fin n) := Finset.univ
  let r := szekeresWilf H
  let M := maxDegreeVertices G
  have hdec : degeneracyBound H W r := degenerate_from_SW H
  have hW : W.Nonempty := by
    obtain ⟨x,_,_⟩ := hEdge
    exact ⟨x,Finset.mem_univ _⟩
  have hM : M.Nonempty := max_degree_nonempty G hW
  obtain ⟨v,hv,hvMin⟩ := minimum_attained (G := G) hM
  have hvZero : localDegree G M v = 0 := hvMin.trans hzero
  by_contra hbad
  have hPure : pureCliques H W r := by
    intro C hC
    have hC' := clique_card_le hdec hC.1 hC.2.1
    have hno : ¬ C.card ≤ r :=
      fun h => hbad ⟨C,maximal_complement_is_independent_dom hC,h⟩
    omega
  have hNot : ¬clique H W := by
    intro h
    obtain ⟨x,y,hxy⟩ := hEdge
    exact (h x (Finset.mem_univ _) y (Finset.mem_univ _) hxy.ne).2 hxy
  obtain ⟨x,hx,y,hy,hxy,hnAdj,hxR,hyR⟩ := two_low_aux W hNot hdec hPure
  have lowIsMax (u : Fin n) (hu : localDegree H W u = r) : u ∈ M :=
    max_of_min_compl (fun w => by
      change localDegree H W u ≤ localDegree H W w
      rw [hu]
      exact minimum_pure_degree hPure (Finset.mem_univ _))
  have hvr : localDegree H W v = r := by
    have hlo := minimum_pure_degree hPure (Finset.mem_univ v)
    have hVM : ∀ w, localDegree G W w ≤ localDegree G W v := (Finset.mem_filter.mp hv).2
    have h1 := compl_degree_sum G v
    have h2 := compl_degree_sum G x
    change localDegree H W v + localDegree G W v + 1 = n at h1
    change localDegree H W x + localDegree G W x + 1 = n at h2
    have hle := hVM x
    omega
  have mainIn (u : Fin n) (hu : u ∈ M) : u ∈ closedLocal H W v := by
    by_cases he : u = v
    · exact mem_closedLocal.mpr (Or.inl he)
    · have ha : H.Adj v u := ⟨Ne.symm he,no_adj_of_local_degree_zero hvZero hu⟩
      exact mem_closedLocal.mpr (Or.inr ⟨Finset.mem_univ _,ha⟩)
  have hcl := closedLow_pure hPure (Finset.mem_univ v) hvr
  exact hnAdj (hcl.2.1 x (mainIn x (lowIsMax x hxR)) y (mainIn y (lowIsMax y hyR)) hxy)

theorem verified_strong : strongStatement := by
  classical
  intro n G hEdge
  let r := szekeresWilf Gᶜ
  let d := maxDegreeInducedMinDegree G
  by_cases hzero : d = 0
  · obtain ⟨D,hD,hbound⟩ := min_zero_strong G hEdge hzero
    exact ⟨D,hD,by simpa [d,hzero] using hbound⟩
  · have hdec := degenerate_from_SW Gᶜ
    have hEmpty : clique Gᶜ (∅ : Finset (Fin n)) := by
      intro x hx _ _ _
      simp at hx
    obtain ⟨C,hC,_⟩ := extend_clique (Finset.empty_subset (Finset.univ : Finset (Fin n))) hEmpty
    have hle := clique_card_le hdec hC.1 hC.2.1
    have hone : min 1 d = 1 := min_eq_left (by omega)
    refine ⟨C,maximal_complement_is_independent_dom hC,?_⟩
    change C.card ≤ r + min 1 d
    rwa [hone]

theorem pred_dist {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {u r : Fin n} (hne : u ≠ r) : ∃ v, G.Adj u v ∧ G.dist v r + 1 = G.dist u r := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u r
  cases p with
  | nil => exact (hne rfl).elim
  | cons hu q =>
    rename_i w
    have hupper : G.dist w r ≤ q.length := G.dist_le q
    have htri : G.dist u r ≤ G.dist u w + G.dist w r := hc.dist_triangle
    rw [G.dist_eq_one_iff_adj.mpr hu] at htri
    simp only [SimpleGraph.Walk.length_cons] at hp
    exact ⟨w,hu,by omega⟩


theorem connected_edge {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 < n) (hc : G.Connected) : ∃ x y, G.Adj x y := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hne : a ≠ b := by
    intro he
    have hh := congrArg Fin.val he
    change 0 = 1 at hh
    omega
  obtain ⟨v,hv,_⟩ := pred_dist hc hne
  exact ⟨a,v,hv⟩

theorem verified : Wowii.Spec.C434b.statement := by
  intro n G hn hc
  obtain ⟨D,hD,hbound⟩ := verified_strong n G (connected_edge hn hc)
  have hm : min 1 (maxDegreeInducedMinDegree G) ≤ maxDegreeInducedMinDegree G :=
    min_le_right _ _
  exact ⟨⟨D,hD,by omega⟩,fun _ => ⟨D,hD,by omega⟩⟩

end Wowii.Proofs.C434b
