import Wowii.Spec.C157

open scoped BigOperators
open Wowii.Spec.C157
namespace Wowii.Proofs.C157

theorem mem_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ nbr G v ↔ G.Adj v w := by
  classical
  simp [nbr]

theorem mem_leaves {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} :
    v ∈ leaves G ↔ (nbr G v).card = 1 := by
  classical
  simp [leaves]

theorem bounded_dist {n : ℕ} (G : SimpleGraph (Fin n)) (v r : Fin n) :
    G.dist v r ≤ ecc G r :=
  Finset.le_sup (f := fun w => G.dist w r) (Finset.mem_univ v)

theorem pred_exists {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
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

theorem leaf_mono {n : ℕ} {T G : SimpleGraph (Fin n)} (hTG : T ≤ G)
    (hc : T.Connected) : leaves G ⊆ leaves T := by
  classical
  intro v hv
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (mem_leaves.mp hv)
  have hg : G.Adj v w := mem_nbr.mp (by simp [hw])
  have hne : v ≠ w := hg.ne
  obtain ⟨z, hz, _⟩ := pred_exists hc hne
  have hzg : z ∈ nbr G v := mem_nbr.mpr (hTG hz)
  have he : z = w := by simpa [hw] using hzg
  apply mem_leaves.mpr
  apply Finset.card_eq_one.mpr
  refine ⟨w, ?_⟩
  ext t
  rw [Finset.mem_singleton, mem_nbr]
  constructor
  · intro ht
    have h := mem_nbr.mpr (hTG ht)
    simpa [hw] using h
  · intro ht
    rw [ht, ← he]
    exact hz

theorem tree_with_outer_leaves {n : ℕ} {G : SimpleGraph (Fin n)}
    (pruned : Bool) (hc : G.Connected) (r : Fin n) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v, v ≠ r → G.dist v r = ecc G r → v ∈ leaves T := by
  classical
  let pred (v : Fin n) := if h : v ≠ r then Classical.choose (pred_exists hc h) else r
  have hp {v : Fin n} (h : v ≠ r) :
      G.Adj v (pred v) ∧ G.dist (pred v) r + 1 = G.dist v r := by
    simpa [pred,h] using Classical.choose_spec (pred_exists hc h)
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => ((u ≠ r ∧ pred u = v) ∨ (v ≠ r ∧ pred v = u)) ∨
      (pruned = true ∧ G.dist u r < ecc G r ∧ G.dist v r < ecc G r ∧ G.Adj u v)
    symm := fun _ _ h => by
      rcases h with h | ⟨hm,hu,hv,ha⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hm,hv,hu,ha.symm⟩
    loopless := fun u h => by
      rcases h with (⟨hn,he⟩ | ⟨hn,he⟩) | ⟨_,_,_,ha⟩
      · exact (hp hn).1.ne he.symm
      · exact (hp hn).1.ne he.symm
      · exact ha.ne rfl }
  have hHG : H ≤ G := by
    intro u v h
    rcases h with (⟨hn,he⟩ | ⟨hn,he⟩) | ⟨_,_,_,ha⟩
    · exact he ▸ (hp hn).1
    · exact he ▸ (hp hn).1.symm
    · exact ha
  have reach (v : Fin n) : H.Reachable v r := by
    generalize hd : G.dist v r = d
    induction d using Nat.strong_induction_on generalizing v with
    | h d ih =>
      by_cases hv : v = r
      · subst v
        exact ⟨SimpleGraph.Walk.nil⟩
      · have had : H.Adj v (pred v) := Or.inl (Or.inl ⟨hv,rfl⟩)
        have he := (hp hv).2
        obtain ⟨p⟩ := ih (G.dist (pred v) r) (by omega) (pred v) rfl
        exact ⟨SimpleGraph.Walk.cons had p⟩
  have hconn : H.Connected := by
    letI : Nonempty (Fin n) := ⟨r⟩
    exact ⟨fun u v => (reach u).trans (reach v).symm⟩
  obtain ⟨T, hTH, hT⟩ := hconn.exists_isTree_le
  refine ⟨T, hTH.trans hHG, hT, ?_⟩
  intro v hn hd
  have hparent : ∀ w, H.Adj v w → w = pred v := by
    intro w ha
    rcases ha with (⟨_,h⟩ | ⟨hw,h⟩) | ⟨_,hh,_,_⟩
    · exact h.symm
    · have hh := (hp hw).2
      rw [h,hd] at hh
      have hl := bounded_dist G w r
      omega
    · omega
  have hpos : v ≠ pred v := (hp hn).1.ne
  obtain ⟨w,hw,_⟩ := pred_exists hT.1 hpos
  have he : w = pred v := hparent w (hTH hw)
  apply mem_leaves.mpr
  apply Finset.card_eq_one.mpr
  refine ⟨pred v, ?_⟩
  ext x
  rw [Finset.mem_singleton, mem_nbr]
  exact ⟨fun hx => hparent x (hTH hx), fun hx => (he.trans hx.symm) ▸ hw⟩


noncomputable def extra {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => u ≠ r ∧ G.dist u r = ecc G r ∧ u ∉ leaves G

theorem mem_extra {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {u v r : Fin n} (huv : G.Adj u v)
    (hu : G.dist u r = ecc G r) (hv : G.dist v r = ecc G r) :
    u ∈ extra G r := by
  classical
  have hn : u ≠ r := by
    intro he
    have h0 : G.dist u r = 0 := by simp [he,G.dist_self]
    have hn' : v = r := hc.dist_eq_zero_iff.mp (by omega)
    exact huv.ne (he.trans hn'.symm)
  obtain ⟨w, huw, hw⟩ := pred_exists hc hn
  have hwv : w ≠ v := by
    intro he
    rw [he] at hw
    omega
  have hsub : ({w,v} : Finset (Fin n)) ⊆ nbr G u := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact mem_nbr.mpr huw
    · exact mem_nbr.mpr huv
  have hdeg := Finset.card_le_card hsub
  rw [Finset.card_pair hwv] at hdeg
  have hlf : u ∉ leaves G := fun hl => by
    have hh := mem_leaves.mp hl
    omega
  simp [extra,hn,hu,hlf]

theorem outer_card_le_choose {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (r : Fin n) :
    (outerEdges G r).card ≤ (extra G r).card.choose 2 := by
  classical
  let f (e : Fin n × Fin n) : Finset (Fin n) := {e.1,e.2}
  have props (e : Fin n × Fin n) (he : e ∈ outerEdges G r) :
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ G.dist e.1 r = ecc G r ∧ G.dist e.2 r = ecc G r := by
    simpa [outerEdges] using he
  have hi : Set.InjOn f ↑(outerEdges G r) := by
    intro a ha b hb hab
    have ha' := (props a ha).1
    have hb' := (props b hb).1
    have h1 : a.1 = b.1 ∨ a.1 = b.2 := by
      have hh : a.1 ∈ f a := by simp [f]
      rw [hab] at hh
      simpa [f] using hh
    have h2 : a.2 = b.1 ∨ a.2 = b.2 := by
      have hh : a.2 ∈ f a := by simp [f]
      rw [hab] at hh
      simpa [f] using hh
    apply Prod.ext <;> omega
  have hz : (outerEdges G r).image f ⊆ (extra G r).powersetCard 2 := by
    intro S hS
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨h,ha,hu,hv⟩ := props e he
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, Finset.card_pair (ne_of_lt h)⟩
    intro x hx
    have hh : x = e.1 ∨ x = e.2 := by simpa [f] using hx
    rcases hh with rfl | rfl
    · exact mem_extra hc ha hu hv
    · exact mem_extra hc ha.symm hv hu
  simpa [Finset.card_image_of_injOn hi] using Finset.card_le_card hz

theorem tree_le_max {n : ℕ} {T G : SimpleGraph (Fin n)} (hTG : T ≤ G) (ht : T.IsTree) :
    (leaves T).card ≤ leafMaximum G := by
  classical
  have hb : (leaves T).card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ (leaves T))
  unfold leafMaximum
  apply Finset.le_sup (f := id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb), ⟨T,hTG,ht,rfl⟩⟩

theorem leaf_gap (pruned : Bool) {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) (r : Fin n) :
    (leaves G).card + (extra G r).card ≤ leafMaximum G := by
  classical
  obtain ⟨T, hTG, hT, hOut⟩ := tree_with_outer_leaves pruned hc r
  have hmono := leaf_mono hTG hT.1
  have hr : extra G r ⊆ leaves T := by
    intro x hx
    have hh : x ≠ r ∧ G.dist x r = ecc G r ∧ x ∉ leaves G := by simpa [extra] using hx
    exact hOut x hh.1 hh.2.1
  have hdis : Disjoint (leaves G) (extra G r) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hz
    have hh : x ≠ r ∧ G.dist x r = ecc G r ∧ x ∉ leaves G := by simpa [extra] using hz
    exact hh.2.2 hx
  have hle := Finset.card_le_card (Finset.union_subset hmono hr)
  rw [Finset.card_union_of_disjoint hdis] at hle
  exact hle.trans (tree_le_max hTG hT)

theorem sharp_binomial (pruned : Bool) {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) :
    maximumOuterEdges G ≤ (leafMaximum G - (leaves G).card).choose 2 := by
  classical
  unfold maximumOuterEdges
  apply Finset.sup_le
  intro r _
  have hh := leaf_gap pruned hc r
  exact (outer_card_le_choose hc r).trans (Nat.choose_le_choose 2 (by omega))

theorem prove_with (pruned : Bool) : statement := by
  intro n G hc
  obtain ⟨T,hTG,hT⟩ := hc.exists_isTree_le
  have hl := (Finset.card_le_card (leaf_mono hTG hT.1)).trans (tree_le_max hTG hT)
  have hm := sharp_binomial pruned hc
  let k := leafMaximum G - (leaves G).card
  have hk : k + (leaves G).card = leafMaximum G := by
    dsimp [k]
    omega
  have hchoose : 2 * k.choose 2 ≤ k * k := by
    rw [Nat.choose_two_right]
    calc
      2 * (k * (k - 1) / 2) = (k * (k - 1) / 2) * 2 := Nat.mul_comm _ _
      _ ≤ k * (k - 1) := Nat.div_mul_le_self _ _
      _ ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le _ _)
  have hbound : 2 * maximumOuterEdges G ≤ k * k :=
    (Nat.mul_le_mul_left 2 hm).trans hchoose
  have hreal : (2 : ℝ) * (maximumOuterEdges G : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hbound
  have hroot : Real.sqrt (2 * (maximumOuterEdges G : ℝ)) ≤ (k : ℝ) := by
    have hn : 0 ≤ (k : ℝ) := by positivity
    simpa [Real.sqrt_mul_self hn] using Real.sqrt_le_sqrt hreal
  have hk' : (k : ℝ) + ((leaves G).card : ℝ) = (leafMaximum G : ℝ) := by exact_mod_cast hk
  linarith

theorem verified : statement := prove_with false

theorem verified_pruned : statement := prove_with true

end Wowii.Proofs.C157
