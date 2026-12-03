import Wowii.Spec.C342344

open scoped BigOperators
open Wowii.Spec.C342344
namespace Wowii.Proofs.C342344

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

end Wowii.Proofs.C342344

open scoped BigOperators
open Wowii.Spec.C342344
namespace Wowii.Proofs.C342344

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

end Wowii.Proofs.C342344

open scoped BigOperators
open Wowii.Spec.C342344
namespace Wowii.Proofs.C342344

@[simp] theorem mem_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    u ∈ nbr G v ↔ G.Adj v u := by
  classical
  simp [nbr]

@[simp] theorem mem_leaves {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} :
    u ∈ leaves G ↔ degree G u = 1 := by
  classical
  simp [leaves]

@[simp] theorem mem_support {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} :
    u ∈ support G ↔ ∃ l ∈ leaves G, G.Adj u l := by
  classical
  simp [support]

@[simp] theorem mem_iso {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n} :
    u ∈ isolatedSupport G ↔ u ∈ support G ∧ ∀ w ∈ support G, ¬ G.Adj u w := by
  classical
  simp only [isolatedSupport, Finset.mem_filter]

theorem no_adj_of_iso {n : ℕ} {G : SimpleGraph (Fin n)} {s t : Fin n}
    (hs : s ∈ isolatedSupport G) (ht : t ∈ support G) : ¬ G.Adj s t :=
  (mem_iso.mp hs).2 t ht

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
    (hn : 2 < n) (x : Fin n) : (nbr G x).Nonempty := by
  obtain ⟨z, hz⟩ := different_vertex hn x
  obtain ⟨p, hp, _⟩ := pred_dist ht hz
  exact ⟨p, mem_nbr.mpr hp⟩

theorem unique_nbr_is_leaf {n : ℕ} {G : SimpleGraph (Fin n)} {x p : Fin n}
    (hp : G.Adj x p) (hu : ∀ u, G.Adj x u → u = p) : x ∈ leaves G := by
  classical
  apply mem_leaves.mpr
  apply Finset.card_eq_one.mpr
  refine ⟨p, ?_⟩
  ext u
  simp only [mem_nbr, Finset.mem_singleton]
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
  have ha := mem_nbr.mp hp
  exact ⟨x, unique_nbr_is_leaf ha (fun u hu => pred_unique ht hu ha (below u hu) (below p ha))⟩

theorem support_nonempty {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    (hn : 2 < n) : (support G).Nonempty := by
  obtain ⟨l, hl⟩ := exists_leaf ht hn
  obtain ⟨p, hp⟩ := nbr_nonempty ht hn l
  exact ⟨p, mem_support.mpr ⟨l,hl,(mem_nbr.mp hp).symm⟩⟩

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

theorem support_leaf_disjoint {n : ℕ} {G : SimpleGraph (Fin n)}
    (ht : G.IsTree) (hn : 2 < n) : Disjoint (support G) (leaves G) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hs hl
  obtain ⟨y, hy, hxy⟩ := mem_support.mp hs
  exact no_leaf_leaf ht hn hl hy hxy

end Wowii.Proofs.C342344

open scoped BigOperators
open Wowii.Spec.C342344
namespace Wowii.Proofs.C342344

noncomputable def markedLeaves {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact (leaves G).filter (fun l => ∃ s ∈ support G \ isolatedSupport G, G.Adj l s)

noncomputable def usable {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (support G ∪ markedLeaves G)

theorem marked_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    (support G).card ≤ (isolatedSupport G).card + (markedLeaves G).card := by
  classical
  let T := support G \ isolatedSupport G
  have hp (x : Fin n) (hx : x ∈ T) : ∃ l ∈ leaves G, G.Adj x l :=
    mem_support.mp (Finset.mem_sdiff.mp hx).1
  let f := fun x : Fin n => if hx : x ∈ T then Classical.choose (hp x hx) else x
  have hf (x : Fin n) (hx : x ∈ T) : f x ∈ leaves G ∧ G.Adj x (f x) := by
    simpa [f,hx] using Classical.choose_spec (hp x hx)
  have hle : T.card ≤ (markedLeaves G).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(hf x hx).1, x, hx, (hf x hx).2.symm⟩
    · intro x hx y hy hxy
      have hy' : G.Adj y (f x) := hxy ▸ (hf y hy).2
      exact leaf_unique (hf x hx).1 (hf x hx).2.symm hy'.symm
  have hsub : isolatedSupport G ⊆ support G := fun _ hx => (mem_iso.mp hx).1
  have hdiff := Finset.card_sdiff_add_card_eq_card hsub
  change T.card + (isolatedSupport G).card = (support G).card at hdiff
  omega

theorem usable_card {n : ℕ} {G : SimpleGraph (Fin n)}
    (ht : G.IsTree) (hn : 2 < n) :
    (usable G).card + (support G).card + (markedLeaves G).card = n := by
  classical
  have hsub : markedLeaves G ⊆ leaves G := fun _ hx => (Finset.mem_filter.mp hx).1
  have hd := (support_leaf_disjoint ht hn).mono_right hsub
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (support G ∪ markedLeaves G))
  change (usable G).card + (support G ∪ markedLeaves G).card = Finset.univ.card at h
  rw [Finset.card_union_of_disjoint hd] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

theorem undom_neighbor_usable {n : ℕ} {G : SimpleGraph (Fin n)} {x u : Fin n}
    (hu : G.Adj x u) (h : ∀ s ∈ support G, ¬ G.Adj x s) :
    u ∈ usable G := by
  classical
  have hns : u ∉ support G := fun hs => h u hs hu
  have hnm : u ∉ markedLeaves G := by
    intro hm
    obtain ⟨hl, s, hs, hus⟩ := Finset.mem_filter.mp hm
    have he : x = s := leaf_unique hl hu.symm hus
    have hs' := Finset.mem_sdiff.mp hs
    have hni : s ∉ isolatedSupport G := hs'.2
    apply hni
    exact mem_iso.mpr ⟨hs'.1, he ▸ h⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using And.intro hns hnm⟩

theorem depth_pair {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) {r x : Fin n}
    (hr : r ∈ leaves G) (h : ∀ s ∈ support G, ¬ G.Adj x s) :
    ∃ p ∈ usable G, ∃ q ∈ usable G,
      G.Adj x p ∧ G.Adj x q ∧ G.dist q r = G.dist p r + 2 := by
  have hx_ne : x ≠ r := by
    intro he
    subst x
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (mem_leaves.mp hr)
    have ha : G.Adj r w := mem_nbr.mp (by simp [hw])
    exact h w (mem_support.mpr ⟨r,hr,ha.symm⟩) ha
  obtain ⟨p,hp,hdown⟩ := pred_dist ht hx_ne
  have hx_leaf : x ∉ leaves G := by
    intro hl
    exact h p (mem_support.mpr ⟨x,hl,hp.symm⟩) hp
  have hex : ∃ q, G.Adj x q ∧ q ≠ p := by
    by_contra! hh
    exact hx_leaf (unique_nbr_is_leaf hp hh)
  obtain ⟨q,hq,hne⟩ := hex
  have hdepth := edge_change ht hq r
  rw [G.dist_comm (u := r) (v := x), G.dist_comm (u := r) (v := q)] at hdepth
  have hu : G.dist x r + 1 = G.dist q r := by
    rcases hdepth with ha | hb
    · exact ha
    · exact (hne (pred_unique ht hq hp hb hdown)).elim
  exact ⟨p,undom_neighbor_usable hp h,q,undom_neighbor_usable hq h,hp,hq,by omega⟩

theorem bound_strong {n : ℕ} {G : SimpleGraph (Fin n)}
    (ht : G.IsTree) (hn : 2 < n) :
    ∃ D, totalDominating G D ∧ 2 * D.card ≤ n + (isolatedSupport G).card := by
  classical
  obtain ⟨r,hr⟩ := exists_leaf ht hn
  let k (x : Fin n) := (G.dist x r / 2) % 2
  let X := (usable G).filter (fun x => k x = 0)
  let Y := (usable G).filter (fun x => k x ≠ 0)
  have hc : X.card + Y.card = (usable G).card := by
    have hh : usable G \ X = Y := by
      ext x
      simp [X, Y]
      tauto
    have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => k x = 0) (usable G))
    change (usable G \ X).card + X.card = (usable G).card at h
    rw [hh, Nat.add_comm] at h
    exact h
  have mm (A : Finset (Fin n)) (hsmall : 2 * A.card ≤ (usable G).card)
      (hd : totalDominating G (support G ∪ A)) :
      ∃ D, totalDominating G D ∧ 2 * D.card ≤ n + (isolatedSupport G).card := by
    refine ⟨support G ∪ A,hd,?_⟩
    have hcard := Finset.card_union_le (support G) A
    have hu := usable_card ht hn
    have hl := marked_card G
    omega
  have bycol (v : Fin n) (hv : ∀ w ∈ support G, ¬ G.Adj v w) :
      (∃ x ∈ X, G.Adj v x) ∧ (∃ y ∈ Y, G.Adj v y) := by
    obtain ⟨p,hp,q,hq,hvp,hvq,he⟩ := depth_pair ht hr hv
    have hh : k p = 0 ∧ k q ≠ 0 ∨ k p ≠ 0 ∧ k q = 0 := by
      dsimp [k]
      omega
    rcases hh with h | h
    · exact ⟨⟨p,Finset.mem_filter.mpr ⟨hp,h.1⟩,hvp⟩,
        ⟨q,Finset.mem_filter.mpr ⟨hq,h.2⟩,hvq⟩⟩
    · exact ⟨⟨q,Finset.mem_filter.mpr ⟨hq,h.2⟩,hvq⟩,
        ⟨p,Finset.mem_filter.mpr ⟨hp,h.1⟩,hvp⟩⟩
  by_cases hh : X.card ≤ Y.card
  · refine mm X (by omega) ?_
    intro v
    by_cases hv : ∃ w ∈ support G, G.Adj v w
    · obtain ⟨w,hw,ha⟩ := hv
      exact ⟨w,Finset.mem_union_left _ hw,ha⟩
    · have hv' : ∀ w ∈ support G, ¬ G.Adj v w := by simpa using hv
      obtain ⟨w,hw,ha⟩ := (bycol v hv').1
      exact ⟨w,Finset.mem_union_right _ hw,ha⟩
  · refine mm Y (by omega) ?_
    intro v
    by_cases hv : ∃ w ∈ support G, G.Adj v w
    · obtain ⟨w,hw,ha⟩ := hv
      exact ⟨w,Finset.mem_union_left _ hw,ha⟩
    · have hv' : ∀ w ∈ support G, ¬ G.Adj v w := by simpa using hv
      obtain ⟨w,hw,ha⟩ := (bycol v hv').2
      exact ⟨w,Finset.mem_union_right _ hw,ha⟩

end Wowii.Proofs.C342344

open scoped BigOperators
open Wowii.Spec.C342344
namespace Wowii.Proofs.C342344

theorem ann_mem {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : 2 * (∑ v ∈ S, degree G v) ≤ ∑ v : Fin n, degree G v) :
    S.card ≤ annihilation G := by
  classical
  unfold annihilation
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),h⟩)

theorem annihilation_floor {n : ℕ} (G : SimpleGraph (Fin n)) :
    n / 2 ≤ annihilation G := by
  classical
  let k := n/2
  have hk : 2*k ≤ n := by dsimp [k]; omega
  let f (i : Fin k) : Fin n := ⟨i.val, by have hi := i.isLt; omega⟩
  let g (i : Fin k) : Fin n := ⟨k+i.val, by have hi := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
  have hg : Function.Injective g := by
    intro a b h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change k+a.val = k+b.val at hh
    omega
  let A := Finset.univ.image f
  let B := Finset.univ.image g
  have hA : A.card = k := by simp [A,Finset.card_image_of_injective _ hf]
  have hB : B.card = k := by simp [B,Finset.card_image_of_injective _ hg]
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hy
    have hh := congrArg Fin.val (ha.trans hb.symm)
    change a.val = k+b.val at hh
    have ha' := a.isLt
    omega
  have ht : (∑ v ∈ A, degree G v) + (∑ v ∈ B, degree G v) ≤
      ∑ v : Fin n, degree G v := by
    rw [← Finset.sum_union hAB]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  by_cases ha : 2 * (∑ v ∈ A, degree G v) ≤ ∑ v : Fin n, degree G v
  · change k ≤ annihilation G
    rw [← hA]
    exact ann_mem G A ha
  · have hb : 2 * (∑ v ∈ B, degree G v) ≤ ∑ v : Fin n, degree G v := by omega
    change k ≤ annihilation G
    rw [← hB]
    exact ann_mem G B hb

theorem annihilation_two_of_isolated {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 < n)
    {r : Fin n} (hr : degree G r = 0) : 2 ≤ annihilation G := by
  classical
  have hne : ∃ v : Fin n, r ≠ v := by
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have hab : a ≠ b := by
      intro he
      have hh := congrArg Fin.val he
      contradiction
    by_cases he : r = a
    · exact ⟨b, he.trans_ne hab⟩
    · exact ⟨a,he⟩
  obtain ⟨v,hrv⟩ := hne
  have hnbr {x y : Fin n} : y ∈ nbr G x ↔ G.Adj x y := by simp [nbr]
  have hpos (u : Fin n) (hu : u ∈ nbr G v) : 1 ≤ degree G u :=
    Finset.card_pos.mpr ⟨v,hnbr.mpr (hnbr.mp hu).symm⟩
  have hle : degree G v ≤ ∑ u ∈ (Finset.univ : Finset (Fin n)).erase v, degree G u := by
    have h1 := Finset.sum_le_sum (s := nbr G v) (f := fun _ => (1 : ℕ)) fun u hu => hpos u hu
    have h2 : nbr G v ⊆ (Finset.univ : Finset (Fin n)).erase v := by
      intro u hu
      simp [(hnbr.mp hu).ne.symm]
    exact (by simpa [degree] using h1 : degree G v ≤ ∑ u ∈ nbr G v, degree G u).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h2 (by intros; positivity))
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (degree G) (Finset.mem_univ v)
  have hh : 2 * (∑ u ∈ ({r,v} : Finset (Fin n)), degree G u) ≤ ∑ u : Fin n, degree G u := by
    simp [hrv,hr]
    omega
  simpa [Finset.card_pair hrv] using ann_mem G {r,v} hh

end Wowii.Proofs.C342344

open scoped BigOperators
open Wowii.Spec.C342344
namespace Wowii.Proofs.C342344

abbrev FragmentVertices {n : ℕ} (G : SimpleGraph (Fin n)) :=
  ↥(↑(fragment G) : Set (Fin n))

abbrev fragmentGraph {n : ℕ} (G : SimpleGraph (Fin n)) :=
  G.induce (↑(fragment G) : Set (Fin n))

def supportVertex {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (hv : v ∈ support G) : FragmentVertices G :=
  ⟨v, Finset.mem_union_left _ hv⟩

def inBranch {n : ℕ} (G : SimpleGraph (Fin n)) (s v : Fin n) : Prop :=
  v = s ∨ (v ∈ leaves G ∧ G.Adj v s)

theorem fragment_step {n : ℕ} {G : SimpleGraph (Fin n)} {s : Fin n}
    (hs : s ∈ isolatedSupport G) {v w : FragmentVertices G}
    (ha : (fragmentGraph G).Adj v w) (hv : inBranch G s v) : inBranch G s w := by
  change G.Adj (v : Fin n) (w : Fin n) at ha
  rcases hv with hv | ⟨hl,hadj⟩
  · have he : (v : Fin n) = s := hv
    rw [he] at ha
    have hw : (w : Fin n) ∈ support G ∪ leaves G := w.property
    rcases Finset.mem_union.mp hw with hw | hw
    · exact (no_adj_of_iso hs hw ha).elim
    · exact Or.inr ⟨hw, ha.symm⟩
  · exact Or.inl (leaf_unique hl ha hadj)

theorem isolated_component_support_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (ht : G.IsTree) (hn : 2 < n) {s v : Fin n} (hs : s ∈ isolatedSupport G)
    (hv : v ∈ support G)
    (he : (fragmentGraph G).connectedComponentMk (supportVertex (mem_iso.mp hs).1) =
          (fragmentGraph G).connectedComponentMk (supportVertex hv)) : v = s := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact he
  have lift {u w : FragmentVertices G} (q : (fragmentGraph G).Walk u w) :
      inBranch G s u → inBranch G s w := by
    induction q with
    | nil => exact id
    | cons ha _ ih => exact fun h => ih (fragment_step hs ha h)
  rcases lift p (Or.inl rfl) with h | ⟨hl,_⟩
  · exact h
  · exact (Finset.disjoint_left.mp (support_leaf_disjoint ht hn) hv hl).elim

instance fragmentCompsFinite {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finite (fragmentGraph G).ConnectedComponent := by
  unfold SimpleGraph.ConnectedComponent
  infer_instance

theorem isolated_count_le_components {n : ℕ} {G : SimpleGraph (Fin n)}
    (ht : G.IsTree) (hn : 2 < n) : (isolatedSupport G).card ≤ componentCount G := by
  classical
  let phi (s : ↥(isolatedSupport G)) : (fragmentGraph G).ConnectedComponent :=
    (fragmentGraph G).connectedComponentMk (supportVertex (mem_iso.mp s.property).1)
  have hi : Function.Injective phi := by
    intro s t h
    apply Subtype.ext
    exact (isolated_component_support_eq ht hn s.property (mem_iso.mp t.property).1 h).symm
  have hcard := Nat.card_le_card_of_injective phi hi
  change Nat.card ↥(isolatedSupport G) ≤ componentCount G at hcard
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard

theorem component_count_pos {n : ℕ} {G : SimpleGraph (Fin n)}
    (ht : G.IsTree) (hn : 2 < n) : 0 < componentCount G := by
  obtain ⟨v,hv⟩ := support_nonempty ht hn
  letI : Nonempty (fragmentGraph G).ConnectedComponent :=
    ⟨(fragmentGraph G).connectedComponentMk (supportVertex hv)⟩
  exact Nat.card_pos

theorem single_support_of_one_component {n : ℕ} {G : SimpleGraph (Fin n)}
    (ht : G.IsTree) (hn : 2 < n) {s : Fin n} (hs : s ∈ isolatedSupport G)
    (hc : componentCount G = 1) (v : Fin n) (hv : v ∈ support G) : v = s := by
  have hc' : Nat.card (fragmentGraph G).ConnectedComponent = 1 := hc
  haveI : Subsingleton (fragmentGraph G).ConnectedComponent :=
    (Nat.card_eq_one_iff_unique.mp hc').1
  exact isolated_component_support_eq ht hn hs hv (Subsingleton.elim _ _)

theorem universal_of_single_support {n : ℕ} {G : SimpleGraph (Fin n)}
    {s : Fin n} (ht : G.IsTree) (hn : 2 < n)
    (hs : ∀ v ∈ support G, v = s) (v : Fin n) (hv : v ≠ s) : G.Adj s v := by
  classical
  have hun : (Finset.univ : Finset (Fin n)).Nonempty := ⟨s, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hun (fun v => G.dist v s)
  have bound (w : Fin n) : G.dist w s ≤ G.dist x s := by
    rw [← hx]
    exact Finset.le_sup (f := fun w => G.dist w s) (Finset.mem_univ w)
  obtain ⟨p,hp⟩ := nbr_nonempty ht hn x
  have below (w : Fin n) (hw : G.Adj x w) : G.dist w s + 1 = G.dist x s := by
    have hh := edge_change ht hw s
    rw [G.dist_comm (u := s) (v := x), G.dist_comm (u := s) (v := w)] at hh
    have hb := bound w
    omega
  have ha := mem_nbr.mp hp
  have hl : x ∈ leaves G := unique_nbr_is_leaf ha
    (fun u hu => pred_unique ht hu ha (below u hu) (below p ha))
  have he : p = s := hs p (mem_support.mpr ⟨x,hl,ha.symm⟩)
  have hd : G.dist x s = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (he ▸ ha)
  obtain ⟨u,_,hu⟩ := pred_dist ht hv
  have hb := bound v
  exact (SimpleGraph.dist_eq_one_iff_adj.mp (by omega : G.dist v s = 1)).symm

end Wowii.Proofs.C342344

open scoped BigOperators
open Wowii.Spec.C342344
namespace Wowii.Proofs.C342344

theorem star_total_domination {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 < n)
    {s : Fin n} (hs : ∀ v : Fin n, v ≠ s → G.Adj s v) :
    (∃ D, totalDominating G D ∧ D.card ≤ 2) ∧ 2 ≤ annihilation Gᶜ := by
  classical
  obtain ⟨v,hsv⟩ := different_vertex hn s
  constructor
  · refine ⟨{s,v},?_,by simp [Finset.card_pair hsv]⟩
    intro w
    by_cases h : w = s
    · subst w
      exact ⟨v,by simp,hs v hsv.symm⟩
    · exact ⟨s,by simp,(hs w h).symm⟩
  · apply annihilation_two_of_isolated Gᶜ hn (r := s)
    change (nbr Gᶜ s).card = 0
    rw [Finset.card_eq_zero]
    ext w
    simp only [mem_nbr, Finset.notMem_empty, iff_false]
    intro hw
    exact hw.2 (hs w hw.1.symm)

theorem verified342 : statement342 := by
  intro n G hn ht
  obtain ⟨D,hd,hbound⟩ := bound_strong ht hn
  refine ⟨D,hd,?_⟩
  have ha := annihilation_floor Gᶜ
  omega

theorem verified344 : statement344 := by
  classical
  intro n G hn ht
  have hle := isolated_count_le_components ht hn
  have hpos := component_count_pos ht hn
  by_cases hc : componentCount G = 1
  · by_cases h : (isolatedSupport G).Nonempty
    · obtain ⟨s,hs⟩ := h
      have hall := universal_of_single_support ht hn (single_support_of_one_component ht hn hs hc)
      obtain ⟨⟨D,hd,hD⟩,ha⟩ := star_total_domination hn hall
      exact ⟨D,hd,by omega⟩
    · obtain ⟨D,hd,hD⟩ := verified342 n G hn ht
      have h0 : (isolatedSupport G).card = 0 := Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp h)
      exact ⟨D,hd,by omega⟩
  · obtain ⟨D,hd,hD⟩ := verified342 n G hn ht
    exact ⟨D,hd,by omega⟩

end Wowii.Proofs.C342344
