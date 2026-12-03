import Wowii.Spec.C446

open Wowii.Spec.C446
namespace Wowii.Proofs.C446

@[simp] theorem mem_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    u ∈ nbr G v ↔ G.Adj v u := by
  classical
  simp [nbr, neighborsIn]

@[simp] theorem mem_leaves {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} :
    u ∈ leaves G ↔ degree G u = 1 := by
  classical
  simp [leaves]

@[simp] theorem mem_support {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} :
    u ∈ support G ↔ ∃ l ∈ leaves G, G.Adj u l := by
  classical
  simp [support]

theorem leaf_unique {n : ℕ} {G : SimpleGraph (Fin n)} {v x y : Fin n}
    (hl : v ∈ leaves G) (hx : G.Adj v x) (hy : G.Adj v y) : x = y := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (mem_leaves.mp hl)
  have h1 : x = w := by
    have h := mem_nbr.mpr hx
    rwa [hw, Finset.mem_singleton] at h
  have h2 : y = w := by
    have h := mem_nbr.mpr hy
    rwa [hw, Finset.mem_singleton] at h
  exact h1.trans h2.symm

theorem outside_pair {n : ℕ} (hn : 3 < n) (x y : Fin n) : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
  classical
  have hs : ({x,y} : Finset (Fin n)).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  by_contra! hz
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {x,y} := by
    intro z _
    by_cases he : z = x
    · simp [he]
    · simp [hz z he]
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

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

theorem no_leaf_leaf {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) (hn : 3 < n)
    {x y : Fin n} (hx : x ∈ leaves G) (hy : y ∈ leaves G) : ¬ G.Adj x y := by
  intro h
  obtain ⟨z,hzx,hzy⟩ := outside_pair hn x y
  obtain ⟨u,hxu,hu⟩ := pred_dist hc hzx.symm
  obtain ⟨v,hyv,hv⟩ := pred_dist hc hzy.symm
  have he1 := leaf_unique hx hxu h
  have he2 := leaf_unique hy hyv h.symm
  rw [he1] at hu
  rw [he2] at hv
  omega

theorem support_leaf_disjoint {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (hn : 3 < n) : Disjoint (support G) (leaves G) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hs hl
  obtain ⟨y,hy,hxy⟩ := mem_support.mp hs
  exact no_leaf_leaf hc hn hl hy hxy

theorem connected_neighbor {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : 3 < n) (x : Fin n) : ∃ y, G.Adj x y := by
  obtain ⟨z,hz,_⟩ := outside_pair hn x x
  obtain ⟨y,hy,_⟩ := pred_dist hc hz.symm
  exact ⟨y,hy⟩

@[simp] theorem mem_neighborsIn {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {u v : Fin n} :
    u ∈ neighborsIn G S v ↔ u ∈ S ∧ G.Adj v u := by
  classical
  simp [neighborsIn]

@[simp] theorem mem_supportAtLeast {n : ℕ} {G : SimpleGraph (Fin n)}
    {k : ℕ} {v : Fin n} :
    v ∈ supportAtLeast G k ↔ k ≤ (neighborsIn G (leaves G) v).card := by
  classical
  simp [supportAtLeast]

@[simp] theorem mem_minDegreeVertices {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n} : v ∈ minDegreeVertices G ↔ ∀ w, degree G v ≤ degree G w := by
  classical
  simp [minDegreeVertices]

theorem degree_pos {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : 3 < n) (v : Fin n) : 0 < degree G v := by
  obtain ⟨w,hw⟩ := connected_neighbor hc hn v
  exact Finset.card_pos.mpr ⟨w,mem_nbr.mpr hw⟩

theorem minDegreeVertices_eq_leaves {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : 3 < n) (hL : (leaves G).Nonempty) : minDegreeVertices G = leaves G := by
  obtain ⟨l,hl⟩ := hL
  have hl' : degree G l = 1 := mem_leaves.mp hl
  ext v
  constructor
  · intro h
    apply mem_leaves.mpr
    have hv := mem_minDegreeVertices.mp h l
    have hp := degree_pos hc hn v
    omega
  · intro h
    apply mem_minDegreeVertices.mpr
    intro w
    have hw := degree_pos hc hn w
    have hv : degree G v = 1 := mem_leaves.mp h
    omega

end Wowii.Proofs.C446

open Wowii.Spec.C446
namespace Wowii.Proofs.C446

theorem mem_support_iff_pos {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} :
    v ∈ support G ↔ 0 < (neighborsIn G (leaves G) v).card := by
  rw [Finset.card_pos]
  constructor
  · intro h
    obtain ⟨l,hl,ha⟩ := mem_support.mp h
    exact ⟨l,mem_neighborsIn.mpr ⟨hl,ha⟩⟩
  · rintro ⟨l,hl⟩
    exact mem_support.mpr ⟨l,(mem_neighborsIn.mp hl).1,(mem_neighborsIn.mp hl).2⟩

theorem supportAtLeast_subset_support {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 0 < k) : supportAtLeast G k ⊆ support G := by
  intro x hx
  have h := mem_supportAtLeast.mp hx
  exact mem_support_iff_pos.mpr (by omega)

theorem omitted_leaf {n k : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)}
    (hk : 0 < k) (hi : kIndependent G k I) {s : Fin n}
    (hs : s ∈ supportAtLeast G k) (hsi : s ∈ I) :
    ∃ l ∈ neighborsIn G (leaves G) s, l ∉ I := by
  by_contra! h
  have hsub : neighborsIn G (leaves G) s ⊆ neighborsIn G I s := by
    intro l hl
    exact mem_neighborsIn.mpr ⟨h l hl,(mem_neighborsIn.mp hl).2⟩
  have hlow := mem_supportAtLeast.mp hs
  have hle := Finset.card_le_card hsub
  have hhigh := hi s hsi
  omega

theorem omitted_support_injection {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hdj : Disjoint (supportAtLeast G k) (leaves G))
    (hk : 0 < k) {I : Finset (Fin n)} (hi : kIndependent G k I) :
    (supportAtLeast G k).card ≤ ((Finset.univ : Finset (Fin n)) \ I).card := by
  classical
  let f (s : Fin n) := if h : s ∈ supportAtLeast G k ∧ s ∈ I
    then Classical.choose (omitted_leaf hk hi h.1 h.2) else s
  have hf {s : Fin n} (hs : s ∈ supportAtLeast G k) (hsi : s ∈ I) :
      f s ∈ leaves G ∧ G.Adj s (f s) ∧ f s ∉ I := by
    have hp := Classical.choose_spec (omitted_leaf hk hi hs hsi)
    simpa only [f,dif_pos (And.intro hs hsi)] using
      And.intro (mem_neighborsIn.mp hp.1).1 (And.intro (mem_neighborsIn.mp hp.1).2 hp.2)
  have hid {s : Fin n} (hs : s ∉ I) : f s = s := by
    have h : ¬(s ∈ supportAtLeast G k ∧ s ∈ I) := fun h => hs h.2
    exact dif_neg h
  have hd := Finset.disjoint_left.mp hdj
  apply Finset.card_le_card_of_injOn f
  · intro s hs
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases hsi : s ∈ I
    · exact (hf hs hsi).2.2
    · rwa [hid hsi]
  · intro s hs t ht he
    by_cases hsi : s ∈ I <;> by_cases hti : t ∈ I
    · have hS := hf hs hsi
      have hT := hf ht hti
      have hts : G.Adj t (f s) := he ▸ hT.2.1
      exact leaf_unique hS.1 hS.2.1.symm hts.symm
    · rw [hid hti] at he
      exact (hd ht (he ▸ (hf hs hsi).1)).elim
    · rw [hid hsi] at he
      exact (hd hs (he ▸ (hf ht hti).1)).elim
    · rwa [hid hsi, hid hti] at he

theorem strong_of_disjoint {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hdj : Disjoint (supportAtLeast G k) (leaves G))
    (hk : 0 < k) {I : Finset (Fin n)} (hi : kIndependent G k I) :
    I.card ≤ n - (supportAtLeast G k).card := by
  have h := omitted_support_injection hdj hk hi
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  simp only [Finset.card_univ,Fintype.card_fin] at hsum
  omega

theorem verified_strong : strongStatement := by
  intro n k G hn hk hc I hi
  exact strong_of_disjoint
    ((support_leaf_disjoint hc hn).mono_left (supportAtLeast_subset_support hk)) hk hi

theorem supportAtLeast_disjoint_leaves {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 2 ≤ k) : Disjoint (supportAtLeast G k) (leaves G) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hL
  have hsub : neighborsIn G (leaves G) v ⊆ nbr G v := by
    intro u hu
    exact mem_nbr.mpr (mem_neighborsIn.mp hu).2
  have hdeg : degree G v = 1 := mem_leaves.mp hL
  have hcard : (neighborsIn G (leaves G) v).card ≤ degree G v :=
    Finset.card_le_card hsub
  have hbig := mem_supportAtLeast.mp hv
  omega

theorem verified_unrestricted : unrestrictedStatement := by
  intro n k G hk I hi
  exact strong_of_disjoint (supportAtLeast_disjoint_leaves hk) (by omega) hi

end Wowii.Proofs.C446

open Wowii.Spec.C446
namespace Wowii.Proofs.C446

theorem support_split {n : ℕ} (G : SimpleGraph (Fin n)) :
    privateNeighborCount G (leaves G) + (supportAtLeast G 2).card = (support G).card := by
  classical
  have hs : supportAtLeast G 2 ⊆ support G := supportAtLeast_subset_support (by decide)
  have hc := Finset.card_sdiff_add_card_eq_card hs
  have he : support G \ supportAtLeast G 2 =
      Finset.univ.filter (fun v => (neighborsIn G (leaves G) v).card = 1) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_support_iff_pos, mem_supportAtLeast]
    omega
  rw [he] at hc
  exact hc

theorem verified : statement := by
  classical
  intro n G hn hc I hi
  by_cases hL : (leaves G).Nonempty
  · rw [minDegreeVertices_eq_leaves hc hn hL]
    have h := verified_strong n 2 G hn (by decide) hc I hi
    have hs := support_split G
    have hRes := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (support G))
    simp only [Finset.card_univ,Fintype.card_fin] at hRes
    omega
  · have hSupport : support G = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨v,hv⟩
      obtain ⟨l,hl,_⟩ := mem_support.mp hv
      exact hL ⟨l,hl⟩
    have hcard : I.card ≤ n := by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ I)
    simpa only [hSupport, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin] using
      hcard.trans (Nat.le_add_left _ _)

end Wowii.Proofs.C446
