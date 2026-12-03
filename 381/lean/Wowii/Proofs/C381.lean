import Wowii.Spec.C381

open scoped BigOperators
open Wowii.Spec.C381

namespace Wowii.Proofs.C381

private theorem mem_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    u ∈ neighbors G v ↔ G.Adj v u := by
  classical
  simp [neighbors]

private theorem mem_supports {n : ℕ} {G : SimpleGraph (Fin n)} {s : Fin n} :
    s ∈ supports G ↔ ∃ l ∈ neighbors G s, (neighbors G l).card = 1 := by
  classical
  simp [supports]

private theorem support_forced {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hd : IsTotalDominating G D) : supports G ⊆ D := by
  classical
  intro s hs
  obtain ⟨l, hl, hcard⟩ := mem_supports.mp hs
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hsN : s ∈ neighbors G l := mem_neighbors.mpr (mem_neighbors.mp hl).symm
  have hyS : y = s := (show s = y by simpa [hy] using hsN).symm
  obtain ⟨d, hdD, hld⟩ := hd l
  have hdN : d ∈ neighbors G l := mem_neighbors.mpr hld
  have hdy : d = y := by simpa [hy] using hdN
  exact (hdy.trans hyS) ▸ hdD

private theorem support_degree_ge_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 < n) (hc : G.Connected) {s : Fin n} (hs : s ∈ supports G) :
    2 ≤ (neighbors G s).card := by
  classical
  obtain ⟨l, hl, hlcard⟩ := mem_supports.mp hs
  have hsl : G.Adj s l := mem_neighbors.mp hl
  by_contra h
  have hpos : 0 < (neighbors G s).card := Finset.card_pos.mpr ⟨l, hl⟩
  have hcs : (neighbors G s).card = 1 := by omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcs
  have hlx : l = x := by simpa [hx] using hl
  have hns : neighbors G s = {l} := by simpa [← hlx] using hx
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hlcard
  have hsN : s ∈ neighbors G l := mem_neighbors.mpr hsl.symm
  have hsy : s = y := by simpa [hy] using hsN
  have hnl : neighbors G l = {s} := by simpa [← hsy] using hy
  let pair : Finset (Fin n) := {s, l}
  have houtside : ∃ w : Fin n, w ∉ pair := by
    by_contra! hall
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ pair := fun w _ => hall w
    have cl := Finset.card_le_card hsub
    have hpair : pair.card ≤ 2 := by simp [pair, Finset.card_pair hsl.ne]
    simp at cl
    omega
  obtain ⟨w, hw⟩ := houtside
  have hstep : ∀ {u v}, G.Adj u v → u ∈ pair → v ∈ pair := by
    intro u v huv hu
    have hu' : u = s ∨ u = l := by simpa [pair] using hu
    rcases hu' with hus | hul
    · rw [hus] at huv
      have hv : v ∈ neighbors G s := mem_neighbors.mpr huv
      have he : v = l := by simpa [hns] using hv
      simp [pair, he]
    · rw [hul] at huv
      have hv : v ∈ neighbors G l := mem_neighbors.mpr huv
      have he : v = s := by simpa [hnl] using hv
      simp [pair, he]
  have hlift : ∀ {u v}, G.Walk u v → u ∈ pair → v ∈ pair := by
    intro u v p
    induction p with
    | nil => exact id
    | cons edge _ ih => intro hu; exact ih (hstep edge hu)
  obtain ⟨p⟩ := hc.preconnected s w
  exact hw (hlift p (by simp [pair]))

private theorem count_for_dominating_set {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 < n) (hc : G.Connected) {D : Finset (Fin n)} (hd : IsTotalDominating G D) :
    (isolatedSupportNeighbors G).card ≤ (maxSupportDegree G - 1) * D.card := by
  classical
  let S₀ := (supports G).filter (fun s => s ∉ supportNeighborhood G)
  let pick (s : Fin n) := Classical.choose (hd s)
  have hp (s : Fin n) : pick s ∈ D ∧ G.Adj s (pick s) := Classical.choose_spec (hd s)
  let A := S₀.image pick
  let U := S₀.biUnion (fun s => (neighbors G s).erase (pick s))
  have hcover : isolatedSupportNeighbors G ⊆ A ∪ U := by
    intro v hv
    change v ∈ (supportNeighborhood G).filter
      (fun v => ∀ u ∈ supportNeighborhood G, ¬ G.Adj v u) at hv
    obtain ⟨hvN, hvI⟩ := Finset.mem_filter.mp hv
    change v ∈ (supports G).biUnion (neighbors G) at hvN
    obtain ⟨s, hs, hsv⟩ := Finset.mem_biUnion.mp hvN
    have hs0 : s ∈ S₀ := Finset.mem_filter.mpr
      ⟨hs, fun hnS => hvI s hnS (mem_neighbors.mp hsv).symm⟩
    by_cases he : v = pick s
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨s, hs0, he.symm⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_biUnion.mpr ⟨s, hs0, Finset.mem_erase.mpr ⟨he, hsv⟩⟩))
  have hA : A ⊆ D \ supports G := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨(hp s).1, fun hpS => (Finset.mem_filter.mp hs).2 ?_⟩
    exact Finset.mem_biUnion.mpr ⟨pick s, hpS, mem_neighbors.mpr (hp s).2.symm⟩
  have hS0 : S₀ ⊆ supports G := fun _ hs => (Finset.mem_filter.mp hs).1
  have hS : supports G ⊆ D := support_forced hd
  have hdeg {s : Fin n} (hs : s ∈ supports G) :
      (neighbors G s).card ≤ maxSupportDegree G :=
    Finset.le_sup (f := fun v => (neighbors G v).card) hs
  by_cases hex : S₀.Nonempty
  · obtain ⟨s, hs⟩ := hex
    have h2 := support_degree_ge_two hn hc (hS0 hs)
    have hd2 := hdeg (hS0 hs)
    have hm : 1 ≤ maxSupportDegree G - 1 := by omega
    have hu : U.card ≤ S₀.card * (maxSupportDegree G - 1) := calc
      U.card ≤ ∑ s ∈ S₀, ((neighbors G s).erase (pick s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S₀, (maxSupportDegree G - 1) := by
        apply Finset.sum_le_sum
        intro v hv
        rw [Finset.card_erase_of_mem (mem_neighbors.mpr (hp v).2)]
        exact Nat.sub_le_sub_right (hdeg (hS0 hv)) 1
      _ = S₀.card * (maxSupportDegree G - 1) := Finset.sum_const_nat (by intro v hv; rfl)
    have hsd : (D \ supports G).card + (supports G).card = D.card :=
      Finset.card_sdiff_add_card_eq_card hS
    have hmul : (D \ supports G).card ≤ (maxSupportDegree G - 1) * (D \ supports G).card := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (D \ supports G).card hm
    calc
      (isolatedSupportNeighbors G).card ≤ A.card + U.card :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le A U)
      _ ≤ (D \ supports G).card + S₀.card * (maxSupportDegree G - 1) :=
        Nat.add_le_add (Finset.card_le_card hA) hu
      _ ≤ (maxSupportDegree G - 1) * ((D \ supports G).card + (supports G).card) := by
        rw [Nat.mul_add, Nat.mul_comm (maxSupportDegree G - 1) (supports G).card]
        exact Nat.add_le_add hmul (Nat.mul_le_mul_right _ (Finset.card_le_card hS0))
      _ = (maxSupportDegree G - 1) * D.card := by rw [hsd]
  · have hz : S₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hex
    have hz' : (isolatedSupportNeighbors G).card ≤ 0 := by
      simpa [A, U, hz] using Finset.card_le_card hcover
    exact hz'.trans (Nat.zero_le _)

theorem verified : statement := by
  classical
  intro n T hn htree
  haveI : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by
      have he := congrArg Fin.val h
      simp at he⟩⟩
  have huv : IsTotalDominating T Finset.univ := by
    intro v
    have hpos := htree.isConnected.preconnected.degree_pos_of_nontrivial v
    obtain ⟨u, hu⟩ := (T.degree_pos_iff_exists_adj v).mp hpos
    exact ⟨u, Finset.mem_univ _, hu⟩
  have hw : ∃ k : ℕ, ∃ D : Finset (Fin n), IsTotalDominating T D ∧ D.card = k :=
    ⟨_, _, huv, rfl⟩
  obtain ⟨D, hD, heq⟩ := Nat.find_spec hw
  have hcount := count_for_dominating_set hn htree.isConnected hD
  rw [heq] at hcount
  have hcount' : (isolatedSupportNeighbors T).card ≤
      (maxSupportDegree T - 1) * totalDominationNumber T := by
    simpa [totalDominationNumber, dif_pos hw] using hcount
  obtain ⟨l, hl⟩ := htree.exists_vert_degree_one_of_nontrivial
  have hlcard : (neighbors T l).card = 1 := by simpa [neighbors] using hl
  obtain ⟨s, hs⟩ := (T.degree_pos_iff_exists_adj l).mp (by omega)
  have hsS : s ∈ supports T := mem_supports.mpr ⟨l, mem_neighbors.mpr hs.symm, hlcard⟩
  have hs2 := support_degree_ge_two hn htree.isConnected hsS
  have hsMax : (neighbors T s).card ≤ maxSupportDegree T :=
    Finset.le_sup (f := fun v => (neighbors T v).card) hsS
  have hpd : 0 < maxSupportDegree T - 1 := by omega
  refine ⟨hpd, (div_le_iff₀ (show (0 : ℚ) < ((maxSupportDegree T - 1 : ℕ) : ℚ) by
    exact_mod_cast hpd)).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hcount'

end Wowii.Proofs.C381
