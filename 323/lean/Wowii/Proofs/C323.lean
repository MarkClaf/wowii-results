import Wowii.Spec.C323
open Wowii.Spec.C323
namespace Wowii.Proofs.C323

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


noncomputable def common {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)

noncomputable def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Adj v)

noncomputable def outer {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ \ (insert v (neighbors G v))

@[simp] theorem mem_common {n : ℕ} {G : SimpleGraph (Fin n)} {x y z : Fin n} :
    z ∈ common G x y ↔ G.Adj x z ∧ G.Adj y z := by
  classical
  simp [common]

@[simp] theorem mem_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} {v z : Fin n} :
    z ∈ neighbors G v ↔ G.Adj v z := by
  classical
  simp [neighbors]

@[simp] theorem mem_outer {n : ℕ} {G : SimpleGraph (Fin n)} {v z : Fin n} :
    z ∈ outer G v ↔ z ≠ v ∧ ¬G.Adj v z := by
  classical
  simp [outer,not_or]

theorem edge_complement_identity {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (hxy : x ≠ y) (ha : ¬ G.Adj x y) : edgeOpen Gᶜ x y = Finset.univ \ common G x y := by
  classical
  ext z
  simp only [edgeOpen,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,mem_common]
  by_cases hzx : z = x
  · subst z
    have hyx : Gᶜ.Adj y x := ⟨hxy.symm,fun h => ha h.symm⟩
    simp [hyx]
  · by_cases hzy : z = y
    · subst z
      have hxy' : Gᶜ.Adj x y := ⟨hxy,ha⟩
      simp [hxy']
    · change (x ≠ z ∧ ¬G.Adj x z ∨ y ≠ z ∧ ¬G.Adj y z) ↔
        ¬(G.Adj x z ∧ G.Adj y z)
      simp [Ne.symm hzx,Ne.symm hzy]
      tauto

theorem nonedge_card {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (hxy : x ≠ y) (ha : ¬G.Adj x y) :
    n ≤ complementOpenMax G + (common G x y).card := by
  classical
  have hc : Gᶜ.Adj x y := ⟨hxy,ha⟩
  have hle : (edgeOpen Gᶜ x y).card ≤ complementOpenMax G :=
    Finset.le_sup (b := (x,y)) (f := fun p : Fin n × Fin n => (edgeOpen Gᶜ p.1 p.2).card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
  rw [edge_complement_identity hxy ha] at hle
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (common G x y))
  simp only [Finset.card_univ,Fintype.card_fin] at h
  omega

theorem maxScore_attained {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 < n) :
    ∃ v, maxScore G hn = oddScore G v := by
  have h : maxScore G hn ∈ Finset.univ.image (oddScore G) := Finset.max'_mem _ _
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
  exact ⟨v,hv.symm⟩

theorem all_nonedge_common {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 1 < n)
    (hc : G.Connected) (hp : premise G hn) {x y : Fin n} (hne : x ≠ y)
    (hxy : ¬G.Adj x y) : (common G x y).Nonempty := by
  classical
  by_contra! he
  have hzero : (common G x y).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
  obtain ⟨v,hv⟩ := maxScore_attained G hn
  have hbd := nonedge_card hne hxy
  have hUpper : (complementOpenMax G : ℤ) ≤ 1 + oddScore G v := by
    change (complementOpenMax G : ℤ) ≤ 1 + maxScore G hn at hp
    rwa [hv] at hp
  have hsub : oddLayer G v ⊆ (Finset.univ : Finset (Fin n)).erase v := by
    intro z hz
    simp only [oddLayer,Finset.mem_filter,Finset.mem_univ,true_and] at hz
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    rw [G.dist_self] at hz
    omega
  have hcount : ((Finset.univ : Finset (Fin n)).erase v).card = n - 1 := by
    simp [Finset.card_erase_of_mem]
  have ht₁ := Finset.card_le_card hsub
  rw [hcount] at ht₁
  dsimp [oddScore] at hUpper
  have hcard : (oddLayer G v).card = ((Finset.univ : Finset (Fin n)).erase v).card := by
    rw [hcount]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hodd (u : Fin n) (hu : u ≠ v) : G.dist u v % 2 = 1 := by
    have hh : u ∈ oddLayer G v := heq ▸ (Finset.mem_erase.mpr ⟨hu,Finset.mem_univ _⟩)
    simpa only [oddLayer,Finset.mem_filter,Finset.mem_univ,true_and,G.dist_comm (u := v) (v := u)] using hh
  have huniv (u : Fin n) (hu : u ≠ v) : G.Adj v u := by
    by_contra hh
    have hp₀ := hc.pos_dist_of_ne hu
    have hp₁ : G.dist u v ≠ 1 := fun he => hh (G.dist_eq_one_iff_adj.mp he).symm
    obtain ⟨p,_,hpr⟩ := pred_dist hc hu
    have hnpr : p ≠ v := by
      intro h
      rw [h,G.dist_self] at hpr
      omega
    have hu' := hodd u hu
    have hp' := hodd p hnpr
    omega
  have hxv : x ≠ v := by
    intro hu
    subst x
    exact hxy (huniv y hne.symm)
  have hyv : y ≠ v := by
    intro hu
    subst y
    exact hxy (huniv x hne).symm
  exact he ⟨v,mem_common.mpr ⟨(huniv x hxv).symm,(huniv y hyv).symm⟩⟩

theorem distances_le_two {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 1 < n)
    (hc : G.Connected) (hp : premise G hn) (x y : Fin n) : G.dist x y ≤ 2 := by
  classical
  by_cases he : x = y
  · rw [he,G.dist_self]; omega
  · by_cases ha : G.Adj x y
    · rw [G.dist_eq_one_iff_adj.mpr ha]; omega
    · obtain ⟨z,hz⟩ := all_nonedge_common hn hc hp he ha
      obtain ⟨hxz,hyz⟩ := mem_common.mp hz
      have h : G.dist x y ≤ G.dist x z + G.dist z y := hc.dist_triangle
      rw [G.dist_eq_one_iff_adj.mpr hxz,G.dist_eq_one_iff_adj.mpr hyz.symm] at h
      exact h

end Wowii.Proofs.C323
open Wowii.Spec.C323
namespace Wowii.Proofs.C323

noncomputable def edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A)

def sortedEdge {n : ℕ} (x y : Fin n) : Fin n × Fin n := (min x y,max x y)

theorem sorted_eq {n : ℕ} {x y u v : Fin n} :
    sortedEdge x y = sortedEdge u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases le_total x y with hxy | hyx <;> rcases le_total u v with huv | hvu
  · simp only [sortedEdge,min_eq_left hxy,max_eq_right hxy,min_eq_left huv,max_eq_right huv,
      Prod.mk.injEq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨rfl,rfl⟩)
      · exact h
      · exact ⟨le_antisymm hxy huv,le_antisymm huv hxy⟩
  · simp only [sortedEdge,min_eq_left hxy,max_eq_right hxy,min_eq_right hvu,max_eq_left hvu,
      Prod.mk.injEq]
    constructor
    · exact Or.inr
    · rintro (⟨rfl,rfl⟩ | h)
      · exact ⟨le_antisymm hxy hvu,le_antisymm hvu hxy⟩
      · exact h
  · simp only [sortedEdge,min_eq_right hyx,max_eq_left hyx,min_eq_left huv,max_eq_right huv,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hyu,hxv⟩
      exact Or.inr ⟨hxv,hyu⟩
    · rintro (⟨rfl,rfl⟩ | ⟨hxv,hyu⟩)
      · exact ⟨le_antisymm hyx huv,le_antisymm huv hyx⟩
      · exact ⟨hyu,hxv⟩
  · simp only [sortedEdge,min_eq_right hyx,max_eq_left hyx,min_eq_right hvu,max_eq_left hvu,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hyv,hxu⟩
      exact Or.inl ⟨hxu,hyv⟩
    · rintro (⟨hxu,hyv⟩ | ⟨rfl,rfl⟩)
      · exact ⟨hyv,hxu⟩
      · exact ⟨le_antisymm hyx hvu,le_antisymm hvu hyx⟩

theorem sorted_injective {n : ℕ} (x : Fin n) : Function.Injective (sortedEdge x) := by
  intro y z h
  rcases sorted_eq.mp h with ⟨_,he⟩ | ⟨he,hy⟩
  · exact he
  · exact hy.trans he

theorem sorted_mem_edges {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A) (h : G.Adj x y) :
    sortedEdge x y ∈ edgesIn G A := by
  classical
  rcases lt_or_gt_of_ne h.ne with hxy | hyx
  · simp only [sortedEdge,min_eq_left hxy.le,max_eq_right hxy.le,edgesIn,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact ⟨hxy,h,hx,hy⟩
  · simp only [sortedEdge,min_eq_right hyx.le,max_eq_left hyx.le,edgesIn,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact ⟨hyx,h.symm,hy,hx⟩

theorem count_parts {n : ℕ} (C A : Finset (Fin n)) :
    (C ∩ A).card + (C \ A).card = C.card := by
  classical
  have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : C ∩ A ⊆ C)
  have he : C \ (C ∩ A) = C \ A := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [he,Nat.add_comm] at h
  exact h

theorem common_inside_le_edges {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    {x y : Fin n} (hx : x ∈ A) : (common G x y ∩ A).card ≤ (edgesIn G A).card := by
  classical
  apply Finset.card_le_card_of_injOn (sortedEdge x)
  · intro z hz
    obtain ⟨hz,hza⟩ := Finset.mem_inter.mp hz
    exact sorted_mem_edges hx hza (mem_common.mp hz).1
  · exact (sorted_injective x).injOn

theorem two_extra_edges {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    {x y w z : Fin n} (hx : x ∈ A) (hy : y ∈ A) (hw : w ∈ A) (hz : z ∈ A)
    (hxy : G.Adj x y) (hwz : G.Adj w z)
    (hnwx : ¬G.Adj w x) (hnwy : ¬G.Adj w y) :
    (common G x w ∩ A).card + 2 ≤ (edgesIn G A).card := by
  classical
  let C := common G x w ∩ A
  let I := C.image (sortedEdge w)
  have hi : I.card = C.card := Finset.card_image_of_injective C (sorted_injective w)
  have hsub : I ⊆ edgesIn G A := by
    rintro e he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hqc,hqa⟩ := Finset.mem_inter.mp hq
    exact sorted_mem_edges hw hqa (mem_common.mp hqc).2
  have hwx : w ≠ x := by
    intro h
    subst w
    exact hnwy hxy
  have hwy : w ≠ y := by
    intro h
    subst w
    exact hnwx hxy.symm
  have hI (a b : Fin n) (haw : a ≠ w) (hbw : b ≠ w) : sortedEdge a b ∉ I := by
    intro he
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp he
    rcases sorted_eq.mp hu with ⟨h,_⟩ | ⟨h,_⟩
    · exact haw h.symm
    · exact hbw h.symm
  have h1 := hI x y hwx.symm hwy.symm
  have he1 := sorted_mem_edges hx hy hxy
  have finish (e : Fin n × Fin n) (hee : e ∈ edgesIn G A) (hni : e ∉ I)
      (hne : sortedEdge x y ≠ e) :
      C.card + 2 ≤ (edgesIn G A).card := by
    have hsub' : insert (sortedEdge x y) (insert e I) ⊆ edgesIn G A := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact he1
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hee
        · exact hsub ha
    have hc := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem (by simp [hne,h1]),
      Finset.card_insert_of_notMem hni,hi] at hc
    omega
  by_cases hcz : z ∈ C
  · have hxz := (mem_common.mp (Finset.mem_inter.mp hcz).1).1
    refine finish _ (sorted_mem_edges hx hz hxz) (hI x z hwx.symm hwz.ne.symm) ?_
    intro he
    rcases sorted_eq.mp he with ⟨_,hyz⟩ | ⟨_,hyx⟩
    · exact hnwy (hyz ▸ hwz)
    · exact hxy.ne hyx.symm
  · refine finish _ (sorted_mem_edges hw hz hwz) ?_ ?_
    · intro he
      obtain ⟨q,hq,hqz⟩ := Finset.mem_image.mp he
      exact hcz ((sorted_injective w hqz) ▸ hq)
    · intro he
      rcases sorted_eq.mp he with ⟨hxw,_⟩ | ⟨_,hyw⟩
      · exact hwx hxw.symm
      · exact hwy hyw.symm

end Wowii.Proofs.C323
open Wowii.Spec.C323
namespace Wowii.Proofs.C323

theorem odd_eq_neighbors_of_short {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (h : ∀ x, G.dist v x ≤ 2) : oddLayer G v = neighbors G v := by
  classical
  ext x
  simp only [oddLayer,Finset.mem_filter,Finset.mem_univ,true_and,mem_neighbors]
  rw [← G.dist_eq_one_iff_adj]
  have hh := h x
  omega

theorem horizontal_eq_edges_of_short {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (h : ∀ x, G.dist v x ≤ 2) : horizontalEdges G v = edgesIn G (neighbors G v) := by
  classical
  ext z
  simp only [horizontalEdges,edgesIn,Finset.mem_filter,Finset.mem_univ,true_and,
    mem_neighbors,← G.dist_eq_one_iff_adj]
  have h₁ := h z.1
  have h₂ := h z.2
  constructor
  · rintro ⟨hord,had,ho,he⟩
    exact ⟨hord,had,by omega,by omega⟩
  · rintro ⟨hord,had,hx,hy⟩
    exact ⟨hord,had,by omega,by omega⟩

theorem neighborhood_count {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (outer G v).card + (neighbors G v).card + 1 = n := by
  classical
  have hv : v ∉ neighbors G v := fun hv => G.loopless v (mem_neighbors.mp hv)
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v (neighbors G v)))
  change (outer G v).card + (insert v (neighbors G v)).card = _ at h
  simp only [Finset.card_insert_of_notMem hv,Finset.card_univ,Fintype.card_fin] at h
  omega

theorem good_vertex {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 1 < n) (hc : G.Connected)
    (hp : premise G hn) :
    ∃ v, ∀ x y, x ≠ y → ¬G.Adj x y →
      (outer G v).card + (edgesIn G (neighbors G v)).card ≤ (common G x y).card := by
  obtain ⟨v,hv⟩ := maxScore_attained G hn
  have hd := distances_le_two hn hc hp v
  have hs := neighborhood_count G v
  refine ⟨v,?_⟩
  intro x y hne hna
  have hbound := nonedge_card hne hna
  change (complementOpenMax G : ℤ) ≤ 1 + maxScore G hn at hp
  rw [hv,oddScore,odd_eq_neighbors_of_short hd,horizontal_eq_edges_of_short hd] at hp
  omega

theorem cross_adjacency {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (h : ∀ x y, x ≠ y → ¬G.Adj x y →
      (outer G v).card + (edgesIn G (neighbors G v)).card ≤ (common G x y).card)
    {x y : Fin n} (hx : x ∈ neighbors G v) (hy : y ∈ outer G v) : G.Adj x y := by
  classical
  by_contra ha
  have hy' := mem_outer.mp hy
  have hxy : x ≠ y := by
    intro he
    exact hy'.2 (he ▸ (mem_neighbors.mp hx))
  have hlo := h x y hxy ha
  have hin := common_inside_le_edges (G := G) (y := y) hx
  have hsplit := count_parts (common G x y) (neighbors G v)
  have houtsub : common G x y \ neighbors G v ⊆ (outer G v).erase y := by
    intro z hz
    obtain ⟨hz',hna⟩ := Finset.mem_sdiff.mp hz
    have haza := (mem_common.mp hz').2
    have hzn : z ≠ y := haza.ne.symm
    have hnv : z ≠ v := by
      intro he
      exact hy'.2 (he ▸ haza).symm
    refine Finset.mem_erase.mpr ⟨hzn,mem_outer.mpr ⟨hnv,?_⟩⟩
    exact fun he => hna (mem_neighbors.mpr he)
  have hout := Finset.card_le_card houtsub
  have hycard : ((outer G v).erase y).card + 1 = (outer G v).card :=
    Finset.card_erase_add_one hy
  omega

theorem outside_sees_inside {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (h : ∀ x y, x ≠ y → ¬G.Adj x y →
      (outer G v).card + (edgesIn G (neighbors G v)).card ≤ (common G x y).card)
    {z x : Fin n} (hz : z ∉ neighbors G v) (hx : x ∈ neighbors G v) : G.Adj z x := by
  classical
  by_cases h0 : z = v
  · exact h0.symm ▸ (mem_neighbors.mp hx)
  · have hB : z ∈ outer G v := mem_outer.mpr ⟨h0,fun h => hz (mem_neighbors.mpr h)⟩
    exact (cross_adjacency h hx hB).symm

theorem verified_strong : strongStatement := by
  classical
  intro n G hn hc hp D hd
  obtain ⟨v,hv⟩ := good_vertex hn hc hp
  obtain ⟨x,hx,hvx⟩ := hd v
  have hxa : x ∈ neighbors G v := mem_neighbors.mpr hvx
  by_cases hD : D ⊆ neighbors G v
  · obtain ⟨y,hy,hxy⟩ := hd x
    refine ⟨x,hx,y,hy,hxy,?_⟩
    intro w
    by_cases hwx : G.Adj w x
    · exact ⟨x,by simp,hwx⟩
    · by_cases hwy : G.Adj w y
      · exact ⟨y,by simp,hwy⟩
      · exfalso
        have hwa : w ∈ neighbors G v := by
          by_contra hnwa
          exact hwx (outside_sees_inside hv hnwa hxa)
        have hxw : x ≠ w := by
          intro h
          exact hwy (h ▸ hxy)
        obtain ⟨z,hz,hwz⟩ := hd w
        have he := two_extra_edges hxa (hD hy) hwa (hD hz) hxy hwz hwx hwy
        have hlo := hv x w hxw (fun h => hwx h.symm)
        have hparts := count_parts (common G x w) (neighbors G v)
        have hsub : common G x w \ neighbors G v ⊆ Finset.univ \ neighbors G v := by
          intro p hp
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hp).2⟩
        have hc' := Finset.card_le_card hsub
        have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (neighbors G v))
        simp only [Finset.card_univ,Fintype.card_fin] at hsum
        have hnode := neighborhood_count G v
        omega
  · have hD' : ∃ y ∈ D, y ∉ neighbors G v := by
      by_contra! hnD
      exact hD (fun a ha => hnD a ha)
    obtain ⟨y,hy,hya⟩ := hD'
    have hxy := (outside_sees_inside hv hya hxa).symm
    refine ⟨x,hx,y,hy,hxy,?_⟩
    intro w
    by_cases hw : w ∈ neighbors G v
    · exact ⟨y,by simp,(outside_sees_inside hv hya hw).symm⟩
    · exact ⟨x,by simp,outside_sees_inside hv hw hxa⟩

theorem verified : statement := by
  classical
  intro n G hn hc hp D hd hmin E he
  obtain ⟨x,hx,y,hy,hxy,hpair⟩ := verified_strong n G hn hc hp D hd
  have hsub : ({x,y} : Finset (Fin n)) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  rw [← hmin _ hsub hpair,Finset.card_pair hxy.ne]
  let v : Fin n := ⟨0,by omega⟩
  obtain ⟨a,ha,_⟩ := he v
  obtain ⟨b,hb,hab⟩ := he a
  have hh : ({a,b} : Finset (Fin n)) ⊆ E := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  simpa only [Finset.card_pair hab.ne] using Finset.card_le_card hh

end Wowii.Proofs.C323
