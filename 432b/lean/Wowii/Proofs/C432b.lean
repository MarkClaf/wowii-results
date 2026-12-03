import Wowii.Spec.C432b

open Wowii.Spec.C432b
namespace Wowii.Proofs.C432b

@[simp] theorem mem_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    u ∈ nbr G v ↔ G.Adj v u := by
  classical
  simp [nbr]

@[simp] theorem mem_leaves {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} :
    u ∈ leaves G ↔ (nbr G u).card = 1 := by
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

theorem exists_independent_dom_residual {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (hn : 3 < n) :
    ∃ D, independentDominating G D ∧ D ⊆ residual G := by
  classical
  let F := (Finset.univ.powerset : Finset (Finset (Fin n))).filter
    (fun D => leaves G ⊆ D ∧ independent G D)
  have hLF : leaves G ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.Subset.rfl, fun _ hx _ hy => no_leaf_leaf hc hn hx hy⟩
  obtain ⟨D,hD,hmax⟩ := Finset.exists_max_image F Finset.card ⟨_,hLF⟩
  have hLD : leaves G ⊆ D := (Finset.mem_filter.mp hD).2.1
  have hID : independent G D := (Finset.mem_filter.mp hD).2.2
  refine ⟨D,⟨hID,?_⟩,?_⟩
  · intro x
    by_contra! hnD
    have hnew : independent G (insert x D) := by
      intro u hu v hv
      rcases Finset.mem_insert.mp hu with h | hu <;>
        rcases Finset.mem_insert.mp hv with k | hv
      · subst u
        subst v
        exact G.loopless x
      · subst u
        exact hnD.2 v hv
      · subst v
        exact fun ha => hnD.2 u hu ha.symm
      · exact hID u hu v hv
    have hmem : insert x D ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hLD.trans (Finset.subset_insert _ _),hnew⟩
    have h := hmax _ hmem
    rw [Finset.card_insert_of_notMem hnD.1] at h
    omega
  · intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hs
    obtain ⟨l,hl,ha⟩ := mem_support.mp hs
    exact hID x hx l (hLD hl) ha

end Wowii.Proofs.C432b

open Wowii.Spec.C432b
namespace Wowii.Proofs.C432b

theorem color_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> decide

theorem other_color {a b c : Fin 2} (h : a ≠ b) : a = c ↔ b ≠ c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

noncomputable def colorSide {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : G.Coloring (Fin 2)) (j : Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun x => C x = j)

@[simp] theorem mem_colorSide {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : G.Coloring (Fin 2)} {j : Fin 2} {x : Fin n} : x ∈ colorSide C j ↔ C x = j := by
  simp [colorSide]

theorem side_sizes {n : ℕ} {G : SimpleGraph (Fin n)} (C : G.Coloring (Fin 2)) :
    (colorSide C 0).card + (colorSide C 1).card = n := by
  classical
  have h : (Finset.univ : Finset (Fin n)) \ colorSide C 0 = colorSide C 1 := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_colorSide, true_and]
    rcases color_cases (C x) with hx | hx <;> simp [hx]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (colorSide C 0))
  rw [h, Finset.card_univ, Fintype.card_fin, Nat.add_comm] at hc
  exact hc

theorem sides_dominate {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : 3 < n) (C : G.Coloring (Fin 2)) (j : Fin 2) :
    independentDominating G (colorSide C j) := by
  constructor
  · intro x hx y hy hadj
    exact C.valid hadj ((mem_colorSide.mp hx).trans (mem_colorSide.mp hy).symm)
  · intro x
    classical
    by_cases hx : C x = j
    · exact Or.inl (mem_colorSide.mpr hx)
    · obtain ⟨y,hy⟩ := connected_neighbor hc hn x
      exact Or.inr ⟨y,mem_colorSide.mpr ((other_color (C.valid hy).symm).2 hx),hy⟩

theorem supports_le_side {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : 3 < n) (C : G.Coloring (Fin 2)) (j : Fin 2) :
    (support G).card ≤ (colorSide C j).card := by
  classical
  let l (x : Fin n) := if hx : x ∈ support G then Classical.choose (mem_support.mp hx) else x
  let f (x : Fin n) := if C x = j then x else l x
  have hl (x : Fin n) (hx : x ∈ support G) : l x ∈ leaves G ∧ G.Adj x (l x) := by
    simp only [l, dif_pos hx]
    exact Classical.choose_spec (mem_support.mp hx)
  have hd := Finset.disjoint_left.mp (support_leaf_disjoint hc hn)
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    apply mem_colorSide.mpr
    by_cases h : C x = j
    · simp [f,h]
    · have hne := C.valid (hl x hx).2
      simpa [f,h] using (other_color hne.symm).2 h
  · intro x hx y hy he
    by_cases h1 : C x = j <;> by_cases h2 : C y = j <;> simp only [f,h1,h2,ite_true,ite_false] at he
    · exact he
    · exact (hd hx (he ▸ (hl y hy).1)).elim
    · exact (hd hy (he ▸ (hl x hx).1)).elim
    · exact leaf_unique (hl x hx).1 (hl x hx).2.symm (he ▸ (hl y hy).2.symm)

theorem walk_parity {n : ℕ} {G : SimpleGraph (Fin n)} (C : G.Coloring (Fin 2))
    {x y : Fin n} (w : G.Walk x y) : C x = C y ↔ w.length % 2 = 0 := by
  induction w with
  | nil => simp
  | @cons x u y h q ih =>
    rw [other_color (C.valid h), ne_eq, ih, SimpleGraph.Walk.length_cons]
    omega

theorem distance_parity {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (C : G.Coloring (Fin 2)) (x y : Fin n) : C x = C y ↔ G.dist x y % 2 = 0 := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist x y
  simpa only [hw] using walk_parity C w

theorem parity_delta_of_colors {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (C : G.Coloring (Fin 2)) {r : Fin n} {j k : Fin 2}
    (hr : C r = j) (hk : j ≠ k) :
    parityDelta G r = ((colorSide C j).card : ℤ) - (colorSide C k).card := by
  have eh : (Finset.univ.filter (fun x => G.dist r x % 2 = 0)) = colorSide C j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_colorSide]
    rw [← distance_parity hc C, hr, eq_comm]
  have oh : (Finset.univ.filter (fun x => G.dist r x % 2 = 1)) = colorSide C k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_colorSide]
    have h : (G.dist r x % 2 = 1) ↔ ¬G.dist r x % 2 = 0 := by omega
    rw [h, ← distance_parity hc C, hr]
    constructor
    · intro hx
      exact ((other_color hk.symm).2 hx).symm
    · intro hx
      exact (other_color hk.symm).1 hx.symm
  simp only [parityDelta,eh,oh]

theorem min_parity_lower {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hn : 3 < n) (C : G.Coloring (Fin 2)) (a : ℕ)
    (h0 : a ≤ (colorSide C 0).card) (h1 : a ≤ (colorSide C 1).card) :
    (2 : ℤ) * a - n ≤ minParityDelta G hn := by
  have hm : minParityDelta G hn ∈ Finset.univ.image (parityDelta G) := Finset.min'_mem _ _
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hm
  rw [← hr]
  have hcard := side_sizes C
  rcases color_cases (C r) with h | h
  · rw [parity_delta_of_colors hc C h (by decide : (0 : Fin 2) ≠ 1)]
    omega
  · rw [parity_delta_of_colors hc C h (by decide : (1 : Fin 2) ≠ 0)]
    omega

end Wowii.Proofs.C432b

open Wowii.Spec.C432b
namespace Wowii.Proofs.C432b

theorem residual_sum {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Spec.C432b.residual G).card + (support G).card = n := by
  classical
  simpa only [Spec.C432b.residual, Finset.card_univ, Fintype.card_fin] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (support G))

theorem verified : statement := by
  classical
  intro n G hn hc
  by_cases hb : G.IsBipartite
  · obtain ⟨C⟩ := hb
    have hflag : bipartiteFlag G = 1 := by
      simp [bipartiteFlag, show G.IsBipartite from ⟨C⟩]
    have hs0 := supports_le_side hc hn C 0
    have hs1 := supports_le_side hc hn C 1
    have hRes := residual_sum G
    by_cases h : (colorSide C 0).card ≤ (colorSide C 1).card
    · refine ⟨colorSide C 0,sides_dominate hc hn C 0,?_⟩
      have hl := min_parity_lower hc hn C _ (le_refl _) h
      rw [hflag, mul_one]
      omega
    · refine ⟨colorSide C 1,sides_dominate hc hn C 1,?_⟩
      have hl := min_parity_lower hc hn C _ (by omega) (le_refl _)
      rw [hflag, mul_one]
      omega
  · obtain ⟨D,hD,hd⟩ := exists_independent_dom_residual hc hn
    have hflag : bipartiteFlag G = 0 := by simp [bipartiteFlag,hb]
    refine ⟨D,hD,?_⟩
    rw [hflag, mul_zero, add_zero]
    exact_mod_cast Finset.card_le_card hd

end Wowii.Proofs.C432b

open scoped BigOperators
namespace Wowii.Proofs.C432b

open Wowii.Spec.C432b

theorem matching_hits_complement {n : ℕ} {G : SimpleGraph (Fin n)}
    {U I : Finset (Fin n)} (hI : I ⊆ U)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card + matchingNumber G U ≤ U.card := by
  classical
  have hn : matchingNumber G U ≤ (U \ I).card := by
    unfold matchingNumber
    apply Finset.sup_le
    intro M hM
    obtain ⟨hends,hsep⟩ := (Finset.mem_filter.mp hM).2
    let f (e : Fin n × Fin n) : Fin n := if e.1 ∈ I then e.2 else e.1
    have hf : Set.InjOn f ↑M := by
      intro u hu v hv huv
      by_contra he
      obtain ⟨ha,hb,hc,hd⟩ := hsep u hu v hv he
      by_cases huI : u.1 ∈ I <;> by_cases hvI : v.1 ∈ I <;>
        simp [f,huI,hvI,ha,hb,hc,hd] at huv
    have hsub : M.image f ⊆ U \ I := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1,h2,hA⟩ := hends e he
      by_cases h : e.1 ∈ I
      · have hn : e.2 ∉ I := fun hn => hind e.1 h e.2 hn hA
        exact Finset.mem_sdiff.mpr ⟨by simpa [f,h] using h2,by simpa [f,h] using hn⟩
      · exact Finset.mem_sdiff.mpr ⟨by simpa [f,h] using h1,by simp [f,h]⟩
    have hh := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hf] at hh
  rw [Finset.card_sdiff_of_subset hI] at hn
  have hh := Finset.card_le_card hI
  omega

end Wowii.Proofs.C432b

open scoped BigOperators
open Wowii.Spec.C432b
namespace Wowii.Proofs.C432b

theorem verified_matching : matchingStatement := by
  intro n G hn hc
  classical
  obtain ⟨D,hD,hsub⟩ := exists_independent_dom_residual hc hn
  have hh := matching_hits_complement hsub hD.1
  have hc' : (Spec.C432b.residual G).card = n - (support G).card := by
    simp [Spec.C432b.residual, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  rw [hc'] at hh
  exact ⟨D,hD,by omega⟩

end Wowii.Proofs.C432b
