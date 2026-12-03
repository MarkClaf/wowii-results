import Wowii.Spec.C305
open Wowii.Spec.C305
namespace Wowii.Proofs.C305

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


end Wowii.Proofs.C305
open Wowii.Spec.C305
namespace Wowii.Proofs.C305

theorem max_le_order {n : ℕ} (G : SimpleGraph (Fin n)) : complementOpenMax G ≤ n := by
  classical
  apply Finset.sup_le
  intro p _
  simpa only [Finset.card_univ,Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ (edgeOpen Gᶜ p.1 p.2))

theorem max_lt_of_common {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 < n) (hh : commonCondition G) : complementOpenMax G < n := by
  classical
  suffices h : complementOpenMax G ≤ n - 1 by omega
  apply Finset.sup_le
  intro p hp
  have hadj : p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
  obtain ⟨z,hz⟩ := hh p.1 p.2 hadj.1 hadj.2
  have hp₁ : 0 < (common G p.1 p.2).card := Finset.card_pos.mpr ⟨z,mem_common.mpr hz⟩
  rw [edge_complement_identity hadj.1 hadj.2]
  have hC := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (common G p.1 p.2))
  simp only [Finset.card_univ,Fintype.card_fin] at hC
  omega

@[simp] theorem mem_edgeOpen {n : ℕ} {G : SimpleGraph (Fin n)} {x y z : Fin n} :
    z ∈ edgeOpen G x y ↔ G.Adj x z ∨ G.Adj y z := by
  classical
  simp [edgeOpen]

theorem max_ge_two {n : ℕ} {G : SimpleGraph (Fin n)} (hx : hasNonedge G) :
    2 ≤ complementOpenMax G := by
  classical
  obtain ⟨x,y,hn,ha⟩ := hx
  have had : Gᶜ.Adj x y := ⟨hn,ha⟩
  have hsub : ({x,y} : Finset (Fin n)) ⊆ edgeOpen Gᶜ x y := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_edgeOpen.mpr (Or.inr had.symm)
    · exact mem_edgeOpen.mpr (Or.inl had)
  have h₁ : 2 ≤ (edgeOpen Gᶜ x y).card := by
    simpa only [Finset.card_pair hn] using Finset.card_le_card hsub
  have h₂ : (edgeOpen Gᶜ x y).card ≤ complementOpenMax G :=
    Finset.le_sup (b := (x,y)) (f := fun p : Fin n × Fin n => (edgeOpen Gᶜ p.1 p.2).card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,had⟩)
  exact h₁.trans h₂

theorem neighbor_partition {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (outer G v).card + (neighbors G v).card + 1 = n := by
  classical
  have hv : v ∉ neighbors G v := fun hv => G.loopless v (mem_neighbors.mp hv)
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v (neighbors G v)))
  change (outer G v).card + (insert v (neighbors G v)).card = _ at h
  simp only [Finset.card_insert_of_notMem hv,Finset.card_univ,Fintype.card_fin] at h
  omega

theorem verified_strong : strongStatement := by
  classical
  intro n G hn _ hnc hcom
  obtain ⟨v,w,hvw,hnow⟩ := hnc
  let N := neighbors G v
  let B := outer G v
  let M := complementOpenMax G
  let c := n - M
  have hM : M < n := max_lt_of_common hn hcom
  have hc : 0 < c := by dsimp [c]; omega
  have hpart : B.card + N.card + 1 = n := neighbor_partition G v
  have hwB : w ∈ B := mem_outer.mpr ⟨hvw.symm,hnow⟩
  have hcb (u : Fin n) (hu : u ∈ B) : c ≤ (common G v u).card := by
    have hu' := mem_outer.mp hu
    have h := nonedge_card hu'.1.symm hu'.2
    dsimp [c,M]
    omega
  have hcommon (u : Fin n) : common G v u ⊆ N :=
    fun z hz => mem_neighbors.mpr (mem_common.mp hz).1
  have kr := (hcb w hwB).trans (Finset.card_le_card (hcommon w))
  obtain ⟨Z,hZN,hZ⟩ := Finset.exists_subset_card_eq (s := N) (n := c-1) (by omega)
  let R := N \ Z
  have hR : R.card + Z.card = N.card := Finset.card_sdiff_add_card_eq_card hZN
  have hpick (u : ↥B) : ∃ z ∈ R, G.Adj (u : Fin n) z := by
    by_contra! he
    have hh : common G v u ⊆ Z := by
      intro z hz
      have hNN := hcommon u hz
      by_contra hnot
      exact he z (Finset.mem_sdiff.mpr ⟨hNN,hnot⟩) (mem_common.mp hz).2
    have hle := Finset.card_le_card hh
    have hlow := hcb u u.property
    omega
  let f (u : ↥B) : Fin n := Classical.choose (hpick u)
  let A := B.attach.image f
  have hf (u : ↥B) : f u ∈ R ∧ G.Adj (u : Fin n) (f u) :=
    Classical.choose_spec (hpick u)
  have hAsub : A ⊆ R := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hf u).1
  have hfA (u : ↥B) : f u ∈ A := Finset.mem_image.mpr ⟨u,by simp,rfl⟩
  have hAR := Finset.card_le_card hAsub
  have hAB : A.card ≤ B.card := by simpa [A] using (Finset.card_image_le (s := B.attach) (f := f))
  have hbudget : A.card ≤ M / 2 := by
    dsimp [c] at hc hZ
    omega
  refine ⟨insert v A,?_,(Finset.card_insert_le _ _).trans ?_⟩
  · intro u
    by_cases huv : u = v
    · subst u
      let w' : ↥B := ⟨w,hwB⟩
      have hwN : f w' ∈ N := (Finset.mem_sdiff.mp (hf w').1).1
      exact ⟨f w',Finset.mem_insert_of_mem (hfA w'),mem_neighbors.mp hwN⟩
    · by_cases had : G.Adj v u
      · exact ⟨v,Finset.mem_insert_self _ _,had.symm⟩
      · let u' : ↥B := ⟨u,mem_outer.mpr ⟨huv,had⟩⟩
        exact ⟨f u',Finset.mem_insert_of_mem (hfA u'),(hf u').2⟩
  · change A.card + 1 ≤ M / 2 + 1
    omega

theorem verified_diameter_two : diameterTwoStatement := by
  intro n G hn hc hnc hcom
  obtain ⟨D,hD,hs⟩ := verified_strong n G hn hc hnc hcom
  have hm := max_ge_two hnc
  exact ⟨D,hD,by omega⟩

theorem verified_zero_refutation : zeroConventionRefutation := by
  classical
  intro h
  let G : SimpleGraph (Fin 3) := ⊤
  have hc : G.Connected := by
    refine ⟨fun x y => ?_⟩
    by_cases he : x = y
    · rw [he]
    · have hh : G.Adj x y := by simpa [G] using he
      exact hh.reachable
  have hm : complementOpenMax G = 0 := by
    simp [G,complementOpenMax]
  obtain ⟨D,hD,hs⟩ := h 3 G (by decide) hc
  rw [hm] at hs
  have hE : D = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨d,hd,_⟩ := hD 0
  simp [hE] at hd

end Wowii.Proofs.C305
open scoped BigOperators
open Wowii.Spec.C305
namespace Wowii.Proofs.C305

theorem isPath_len {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {u v : Fin n} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q,hq,hq'⟩ := ht.1.exists_path_of_dist u v
  exact ((ht.existsUnique_path u v).unique hp hq ▸ hq')

theorem dist_split {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {u v w : Fin n} {p : G.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support) :
    G.dist u w + G.dist w v = G.dist u v := by
  obtain ⟨a,b,ha,hb,he⟩ := hp.mem_support_iff_exists_append.mp hw
  rw [← isPath_len ht ha, ← isPath_len ht hb, ← isPath_len ht hp, he,
    SimpleGraph.Walk.length_append]

theorem path_coords {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b u v : Fin n} {p : G.Walk a b} (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    G.dist u v + G.dist a u = G.dist a v ∨
      G.dist u v + G.dist a v = G.dist a u := by
  obtain ⟨q,r,hq,hr,hqr⟩ := hp.mem_support_iff_exists_append.mp hu
  have hmem : v ∈ q.support ∨ v ∈ r.support := by
    rw [hqr, SimpleGraph.Walk.support_append, List.mem_append] at hv
    exact hv.imp id (List.mem_of_mem_tail)
  rcases hmem with hl | hr'
  · right
    have hh := dist_split ht hq hl
    rw [G.dist_comm (u := v) (v := u)] at hh
    omega
  · left
    have ha := dist_split ht hp hu
    have hb := dist_split ht hp hv
    have hc := dist_split ht hr hr'
    omega

theorem path_restrict {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b u v : Fin n} {p : G.Walk a b} (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support ⊆ p.support := by
  classical
  obtain ⟨q,r,hq,hr,hqr⟩ := hp.mem_support_iff_exists_append.mp hu
  have hqsub : q.support ⊆ p.support := by
    intro x hx
    rw [hqr, SimpleGraph.Walk.support_append]
    exact List.mem_append.mpr (Or.inl hx)
  have hrsub : r.support ⊆ p.support := by
    intro x hx
    rw [hqr, SimpleGraph.Walk.support_append]
    by_cases he : x = u
    · exact List.mem_append.mpr (Or.inl (he.symm ▸ q.end_mem_support))
    · exact List.mem_append.mpr (Or.inr (((r.mem_support_iff).mp hx).resolve_left he))
  have hmem : v ∈ q.support ∨ v ∈ r.support := by
    rw [hqr, SimpleGraph.Walk.support_append, List.mem_append] at hv
    exact hv.imp id (List.mem_of_mem_tail)
  rcases hmem with hl | hr'
  · have hv' : v ∈ q.reverse.support := by simpa using hl
    exact ⟨q.reverse.takeUntil v hv', hq.reverse.takeUntil hv',
      fun x hx => hqsub (by
        have hm := SimpleGraph.Walk.support_takeUntil_subset _ _ hx
        rw [SimpleGraph.Walk.support_reverse] at hm
        exact List.mem_reverse.mp hm)⟩
  · exact ⟨r.takeUntil v hr', hr.takeUntil hr',
      fun x hx => hrsub (SimpleGraph.Walk.support_takeUntil_subset _ _ hx)⟩

theorem point_proj {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath) (x : Fin n) :
    ∃ w ∈ p.support, ∀ y ∈ p.support, G.dist x y = G.dist x w + G.dist w y := by
  classical
  have hn : p.support.toFinset.Nonempty := ⟨a, by simp⟩
  obtain ⟨w,hw,hm⟩ := Finset.exists_min_image p.support.toFinset (G.dist x) hn
  have hw' : w ∈ p.support := by simpa using hw
  obtain ⟨q,hq,hqx⟩ := ht.1.exists_path_of_dist x w
  have hinter (y : Fin n) (hy : y ∈ p.support) (hyq : y ∈ q.support) : y = w := by
    by_contra hh
    have hmin := hm y (by simpa using hy)
    have ht' := dist_split ht hq hyq
    have hpos := ht.1.pos_dist_of_ne hh
    omega
  refine ⟨w,hw',?_⟩
  intro y hy
  obtain ⟨r,hr,hrsub⟩ := path_restrict hp hw' hy
  have hdis : q.support.Disjoint r.support.tail := by
    intro z hzq hzr
    have hwz : z = w := hinter z (hrsub (List.mem_of_mem_tail hzr)) hzq
    subst z
    have hnodup := hr.support_nodup
    have hcons : r.support = w :: r.support.tail := by
      cases r <;> rfl
    rw [hcons, List.nodup_cons] at hnodup
    exact hnodup.1 hzr
  have hpath : (q.append r).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    exact ⟨hq.support_nodup,hr.support_nodup.tail,fun a ha b hb he => hdis ha (he.symm ▸ hb)⟩
  rw [← isPath_len ht hpath, SimpleGraph.Walk.length_append, hqx, isPath_len ht hr]

end Wowii.Proofs.C305
open scoped BigOperators
open Wowii.Spec.C305
namespace Wowii.Proofs.C305

theorem edge_change {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} (hab : G.Adj a b) (x : Fin n) :
    G.dist x a + 1 = G.dist x b ∨ G.dist x b + 1 = G.dist x a := by
  let p : G.Walk a b := hab.toWalk
  obtain ⟨w,hw,hw'⟩ := point_proj ht (SimpleGraph.Walk.IsPath.of_adj hab) x
  have hp : w = a ∨ w = b := by simpa [SimpleGraph.Adj.toWalk] using hw
  rcases hp with ha | hb
  · left
    have hh := hw' b p.end_mem_support
    rw [ha, G.dist_eq_one_iff_adj.mpr hab] at hh
    omega
  · right
    have hh := hw' a p.start_mem_support
    rw [hb, G.dist_eq_one_iff_adj.mpr hab.symm] at hh
    omega

theorem pred_dist {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {u r : Fin n} (hne : u ≠ r) : ∃ v, G.Adj u v ∧ G.dist v r + 1 = G.dist u r := by
  obtain ⟨p, hp⟩ := ht.1.exists_walk_length_eq_dist u r
  cases p with
  | nil => exact (hne rfl).elim
  | cons hu q =>
    rename_i w
    have hupper : G.dist w r ≤ q.length := G.dist_le q
    have htri : G.dist u r ≤ G.dist u w + G.dist w r := ht.1.dist_triangle
    rw [G.dist_eq_one_iff_adj.mpr hu] at htri
    simp only [SimpleGraph.Walk.length_cons] at hp
    exact ⟨w,hu,by omega⟩

theorem pred_unique {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {x u v a : Fin n} (hu : G.Adj x u) (hv : G.Adj x v)
    (hdu : G.dist u a + 1 = G.dist x a) (hdv : G.dist v a + 1 = G.dist x a) : u = v := by
  obtain ⟨p,hp⟩ := ht.1.exists_walk_length_eq_dist u a
  obtain ⟨q,hq⟩ := ht.1.exists_walk_length_eq_dist v a
  have ha : (SimpleGraph.Walk.cons hu p).length = G.dist x a := by simp [hp,hdu]
  have hb : (SimpleGraph.Walk.cons hv q).length = G.dist x a := by simp [hq,hdv]
  have he := (ht.existsUnique_path x a).unique
    (SimpleGraph.Walk.isPath_of_length_eq_dist _ ha) (SimpleGraph.Walk.isPath_of_length_eq_dist _ hb)
  have hh := congrArg (fun z : G.Walk x a => z.getVert 1) he
  simpa using hh

end Wowii.Proofs.C305
open Wowii.Spec.C305
namespace Wowii.Proofs.C305

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (neighbors G v).card

noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => degree G v = 1)

@[simp] theorem mem_leaves {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} :
    u ∈ leaves G ↔ degree G u = 1 := by
  classical
  simp [leaves]

theorem leaf_unique {n : ℕ} {G : SimpleGraph (Fin n)} {v x y : Fin n}
    (hl : v ∈ leaves G) (hx : G.Adj v x) (hy : G.Adj v y) : x = y := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (mem_leaves.mp hl)
  have h1 : x = w := by
    have h := mem_neighbors.mpr hx
    rwa [hw, Finset.mem_singleton] at h
  have h2 : y = w := by
    have h := mem_neighbors.mpr hy
    rwa [hw, Finset.mem_singleton] at h
  exact h1.trans h2.symm

theorem different_vertex {n : ℕ} (hn : 2 < n) (x : Fin n) : ∃ y : Fin n, x ≠ y := by
  by_cases h : x.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro he
    have hz := congrArg Fin.val he
    simp at hz
    omega
  · exact ⟨⟨0, by omega⟩, fun he => h (congrArg Fin.val he)⟩

theorem outside_pair {n : ℕ} (hn : 2 < n) (x y : Fin n) : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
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

theorem nbr_nonempty {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    (hn : 2 < n) (x : Fin n) : (neighbors G x).Nonempty := by
  obtain ⟨z, hz⟩ := different_vertex hn x
  obtain ⟨p, hp, _⟩ := pred_dist ht hz
  exact ⟨p, mem_neighbors.mpr hp⟩

theorem unique_nbr_is_leaf {n : ℕ} {G : SimpleGraph (Fin n)} {x p : Fin n}
    (hp : G.Adj x p) (hu : ∀ u, G.Adj x u → u = p) : x ∈ leaves G := by
  classical
  apply mem_leaves.mpr
  apply Finset.card_eq_one.mpr
  refine ⟨p, ?_⟩
  ext u
  simp only [mem_neighbors, Finset.mem_singleton]
  exact ⟨hu u, fun he => he.symm ▸ hp⟩

theorem exists_leaf {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    (hn : 2 < n) : (leaves G).Nonempty := by
  classical
  let r : Fin n := ⟨0, by omega⟩
  have hun : (Finset.univ : Finset (Fin n)).Nonempty := ⟨r, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hun (fun v => G.dist v r)
  have bound (v : Fin n) : G.dist v r ≤ G.dist x r := by
    rw [← hx]
    exact Finset.le_sup (f := fun x => G.dist x r) (Finset.mem_univ v)
  obtain ⟨p,hp⟩ := nbr_nonempty ht hn x
  have below (w : Fin n) (hw : G.Adj x w) : G.dist w r + 1 = G.dist x r := by
    have hh := edge_change ht hw r
    rw [G.dist_comm (u := r) (v := x), G.dist_comm (u := r) (v := w)] at hh
    have hb := bound w
    omega
  have ha := mem_neighbors.mp hp
  exact ⟨x, unique_nbr_is_leaf ha (fun u hu => pred_unique ht hu ha (below u hu) (below p ha))⟩

theorem no_leaf_leaf {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) (hn : 2 < n)
    {x y : Fin n} (hx : x ∈ leaves G) (hy : y ∈ leaves G) : ¬ G.Adj x y := by
  intro h
  obtain ⟨z,hzx,hzy⟩ := outside_pair hn x y
  obtain ⟨u,hxu,hu⟩ := pred_dist ht hzx.symm
  obtain ⟨v,hyv,hv⟩ := pred_dist ht hzy.symm
  have he1 := leaf_unique hx hxu h
  have he2 := leaf_unique hy hyv h.symm
  rw [he1] at hu
  rw [he2] at hv
  omega


end Wowii.Proofs.C305
open scoped BigOperators
open Wowii.Spec.C305
namespace Wowii.Proofs.C305

noncomputable def depthColor {n : ℕ} (G : SimpleGraph (Fin n)) (r v : Fin n) : Fin 3 :=
  ⟨G.dist v r % 3, by omega⟩

theorem proper_depth_color {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    (r : Fin n) {u v : Fin n} (h : G.Adj u v) :
    depthColor G r u ≠ depthColor G r v := by
  intro he
  have ee := congrArg Fin.val he
  change G.dist u r % 3 = G.dist v r % 3 at ee
  have hh := edge_change ht h r
  rw [G.dist_comm (u := r) (v := u),G.dist_comm (u := r) (v := v)] at hh
  omega

theorem nonleaf_has_two_colors {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {r v : Fin n} (hr : r ∈ leaves G) (hv : v ∉ leaves G) :
    ∃ p q, G.Adj v p ∧ G.Adj v q ∧ depthColor G r p ≠ depthColor G r q := by
  have hn : v ≠ r := fun he => hv (he.symm ▸ hr)
  obtain ⟨p,hp,hpd⟩ := pred_dist ht hn
  have hq' : ∃ q, G.Adj v q ∧ q ≠ p := by
    by_contra! h
    exact hv (unique_nbr_is_leaf hp h)
  obtain ⟨q,hq,hqp⟩ := hq'
  have hqD := edge_change ht hq r
  rw [G.dist_comm (u := r) (v := v),G.dist_comm (u := r) (v := q)] at hqD
  have hqD' : G.dist v r + 1 = G.dist q r := hqD.resolve_right
    (fun hh => hqp (pred_unique ht hq hp hh hpd))
  refine ⟨p,q,hp,hq,?_⟩
  intro he
  have he' := congrArg Fin.val he
  change G.dist p r % 3 = G.dist q r % 3 at he'
  omega

theorem universal_of_leaf_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {v : Fin n} (hl : ∀ z, G.Adj v z → z ∈ leaves G) :
    ∀ u, u ≠ v → G.Adj v u := by
  intro u hu
  obtain ⟨p,hvp,hp⟩ := pred_dist ht hu.symm
  by_cases hep : p = u
  · exact hep ▸ hvp
  · obtain ⟨q,hpq,hq⟩ := pred_dist ht hep
    have he := leaf_unique (hl p hvp) hpq hvp.symm
    rw [he] at hq
    omega

theorem two_residues_budget {n : ℕ} {G : SimpleGraph (Fin n)} (r : Fin n) :
    ∃ j : Fin 3, 3 * (Finset.univ.filter (fun v => depthColor G r v ≠ j)).card ≤ 2 * n := by
  classical
  let C (j : Fin 3) := (Finset.univ.filter (fun v => depthColor G r v = j)).card
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  have hN : n = ∑ k : Fin 3, C k := by
    simpa only [C,Finset.card_univ,Fintype.card_fin] using
      Finset.card_eq_sum_card_fiberwise (f := depthColor G r) (s := Finset.univ)
        (t := Finset.univ) (by intro _ _; exact Finset.mem_univ _)
  have hsum : (∑ k : Fin 3, C k) ≤ ∑ _ : Fin 3, C j :=
    Finset.sum_le_sum (fun k hk => hj k hk)
  have hsum' : (∑ k : Fin 3, C k) ≤ 3 * C j := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hsum
  have hP : (Finset.univ : Finset (Fin n)) \ (Finset.univ.filter (fun v => depthColor G r v = j))
      = Finset.univ.filter (fun v => depthColor G r v ≠ j) := by
    ext v
    simp
  have hsplit :=
    Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (Finset.univ.filter (fun v => depthColor G r v = j)))
  rw [hP] at hsplit
  simp only [Finset.card_univ,Fintype.card_fin] at hsplit
  change (Finset.univ.filter (fun v => depthColor G r v ≠ j)).card + C j = n at hsplit
  exact ⟨j,by omega⟩

theorem tree_classic {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    (hn : 2 < n) : ∃ D, totalDominating G D ∧ 3 * D.card ≤ 2 * n := by
  classical
  by_cases hstar : ∃ v : Fin n, ∀ u, u ≠ v → G.Adj v u
  · obtain ⟨v,hv⟩ := hstar
    obtain ⟨u,hu⟩ := different_vertex hn v
    refine ⟨{v,u},?_,?_⟩
    · intro x
      by_cases he : x = v
      · subst x
        exact ⟨u,by simp,hv u hu.symm⟩
      · exact ⟨v,by simp,(hv x he).symm⟩
    · rw [Finset.card_pair hu]
      omega
  have hInternal (v : Fin n) : ∃ w, G.Adj v w ∧ w ∉ leaves G := by
    by_contra! he
    exact hstar ⟨v,universal_of_leaf_neighbors ht he⟩
  obtain ⟨r,hr⟩ := exists_leaf ht hn
  obtain ⟨j,hbudget⟩ := two_residues_budget (G := G) r
  let S : Finset (Fin n) := Finset.univ.filter (fun v => depthColor G r v ≠ j)
  let Move (v : Fin n) : Prop := v ∈ leaves G ∧ ∃ w, G.Adj v w ∧ w ∉ S
  let f (v : Fin n) := if hh : Move v then Classical.choose hh.2 else v
  let D := S.image f
  have memS (v : Fin n) : v ∈ S ↔ depthColor G r v ≠ j := by simp [S]
  have present (v : Fin n) (hv : v ∈ S) : f v ∈ D :=
    Finset.mem_image.mpr ⟨v,hv,rfl⟩
  have stay (v : Fin n) (hv : v ∈ S) (hnm : ¬ Move v) : v ∈ D := by
    simpa only [f,dif_neg hnm] using present v hv
  have internal_stays (v : Fin n) (hv : v ∈ S) (hL : v ∉ leaves G) : v ∈ D :=
    stay v hv (fun h => hL h.1)
  have next_included {x y : Fin n} (h : G.Adj x y) (hx : x ∉ S) : y ∈ S := by
    apply (memS y).mpr
    intro he
    have he' : depthColor G r x = j := by
      by_contra hh
      exact hx ((memS x).mpr hh)
    exact proper_depth_color ht r h (he'.trans he.symm)
  refine ⟨D,?_,?_⟩
  · intro v
    by_cases hl : v ∈ leaves G
    · obtain ⟨p,hp⟩ := nbr_nonempty ht hn v
      have had : G.Adj v p := mem_neighbors.mp hp
      by_cases hpS : p ∈ S
      · exact ⟨p,internal_stays p hpS (fun hpL => no_leaf_leaf ht hn hl hpL had),had⟩
      · have hvS : v ∈ S := next_included had.symm hpS
        have hh : Move v := ⟨hl,p,had,hpS⟩
        have hche := Classical.choose_spec hh.2
        have hEq : f v = p := by
          simp only [f,dif_pos hh]
          exact leaf_unique hl hche.1 had
        exact ⟨p,hEq ▸ present v hvS,had⟩
    · by_cases hvS : v ∈ S
      · obtain ⟨p,q,hp,hq,hneq⟩ := nonleaf_has_two_colors ht hr hl
        have hW : ∃ w ∈ S, G.Adj v w := by
          by_cases hpS : p ∈ S
          · exact ⟨p,hpS,hp⟩
          · have hP : depthColor G r p = j := by
              by_contra hh
              exact hpS ((memS p).mpr hh)
            exact ⟨q,(memS q).mpr (fun he => hneq (hP.trans he.symm)),hq⟩
        obtain ⟨w,hwS,hw⟩ := hW
        have hnm : ¬ Move w := by
          rintro ⟨hwL,z,hz,hzS⟩
          have he := leaf_unique hwL hz hw.symm
          exact hzS (he.symm ▸ hvS)
        exact ⟨w,stay w hwS hnm,hw⟩
      · obtain ⟨w,hw,hwL⟩ := hInternal v
        exact ⟨w,internal_stays w (next_included hw hvS) hwL,hw⟩
  · have hi : D.card ≤ S.card := Finset.card_image_le
    change 3 * S.card ≤ 2 * n at hbudget
    omega

theorem verified_classic : classicStatement := by
  intro n G hn hc
  obtain ⟨T,hTG,ht⟩ := hc.exists_isTree_le
  obtain ⟨D,hD,hs⟩ := tree_classic ht hn
  refine ⟨D,?_,hs⟩
  intro v
  obtain ⟨w,hw,ha⟩ := hD v
  exact ⟨w,hw,hTG ha⟩

theorem verified : meaningfulStatement := by
  classical
  intro n G hn hc hnc
  by_cases he : commonCondition G
  · exact verified_diameter_two n G hn hc hnc he
  · unfold commonCondition at he
    push_neg at he
    obtain ⟨x,y,hxy,hnxy,he⟩ := he
    have hC : common G x y = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨z,hz⟩
      obtain ⟨hx,hy⟩ := mem_common.mp hz
      exact he z hx hy
    have hlo := nonedge_card hxy hnxy
    rw [hC,Finset.card_empty,Nat.add_zero] at hlo
    have hM : complementOpenMax G = n := (max_le_order G).antisymm hlo
    obtain ⟨D,hD,hs⟩ := verified_classic n G hn hc
    exact ⟨D,hD,by rw [hM]; omega⟩

end Wowii.Proofs.C305
