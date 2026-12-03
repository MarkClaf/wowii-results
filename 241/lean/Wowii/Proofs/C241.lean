import Wowii.Spec.C241
open scoped BigOperators
open Wowii.Spec.C241
namespace Wowii.Proofs.C241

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

end Wowii.Proofs.C241
open scoped BigOperators
open Wowii.Spec.C241
namespace Wowii.Proofs.C241

theorem path_at {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath) (i : ℕ)
    (hi : i ≤ G.dist a b) :
    p.getVert i ∈ p.support ∧ G.dist a (p.getVert i) = i := by
  refine ⟨p.getVert_mem_support i, ?_⟩
  have hlen := isPath_len ht hp
  have htake : (p.take i).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.take_support_eq_support_take_succ]
    exact hp.support_nodup.take
  have ht' := isPath_len ht htake
  simpa [SimpleGraph.Walk.take_length, inf_eq_left.mpr (hlen ▸ hi)] using ht'.symm

theorem ecc_biggest {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath)
    (hab : ∀ u v, G.dist u v ≤ G.dist a b) (x : Fin n) :
    ecc G x = max (G.dist x a) (G.dist x b) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro y _
    obtain ⟨u,hu,hproj⟩ := point_proj ht hp x
    obtain ⟨v,hv,hy⟩ := point_proj ht hp y
    have hx1 := hproj a p.start_mem_support
    have hx2 := hproj b p.end_mem_support
    have hy1 := hy a p.start_mem_support
    have hy2 := hy b p.end_mem_support
    have hTa := hab y a
    have hTb := hab y b
    have hSu := dist_split ht hp hu
    have hSv := dist_split ht hp hv
    have h1 : G.dist x y ≤ G.dist x v + G.dist v y := ht.1.dist_triangle
    rw [hproj v hv, G.dist_comm (u := v) (v := y)] at h1
    rw [G.dist_comm (u := u) (v := a)] at hx1
    rw [G.dist_comm (u := v) (v := a)] at hy1
    rcases path_coords ht hp hu hv with hc | hc
    · exact (show G.dist x y ≤ G.dist x b by omega).trans (le_max_right _ _)
    · exact (show G.dist x y ≤ G.dist x a by omega).trans (le_max_left _ _)
  · apply max_le
    · exact Finset.le_sup (f := G.dist x) (Finset.mem_univ a)
    · exact Finset.le_sup (f := G.dist x) (Finset.mem_univ b)

theorem mid_structure {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath)
    (hab : ∀ u v, G.dist u v ≤ G.dist a b) :
    let h := G.dist a b / 2
    let l := p.getVert h
    let r := p.getVert (G.dist a b - h)
    (l = r ∨ G.Adj l r) ∧
    centers G = {l,r} ∧ ∀ u, min (G.dist u l) (G.dist u r) ≤ h := by
  classical
  dsimp only
  let D := G.dist a b
  let h := D / 2
  let l := p.getVert h
  let r := p.getVert (D - h)
  have hD : D = 2*h ∨ D = 2*h + 1 := by dsimp [h]; omega
  have hle : h ≤ D := by dsimp [h]; omega
  have hl : l ∈ p.support ∧ G.dist a l = h := path_at ht hp h (by exact hle)
  have hr : r ∈ p.support ∧ G.dist a r = D-h := path_at ht hp _ (Nat.sub_le _ _)
  have hbL : G.dist l b = D-h := by
    have hs := dist_split ht hp hl.1
    have hl' := hl.2
    change G.dist a l + G.dist l b = D at hs
    omega
  have hbR : G.dist r b = h := by
    have hs := dist_split ht hp hr.1
    have hr' := hr.2
    change G.dist a r + G.dist r b = D at hs
    omega
  have hlef : ecc G l = D-h := by
    rw [ecc_biggest ht hp hab, hbL, G.dist_comm (u := l) (v := a),hl.2]
    omega
  have hrig : ecc G r = D-h := by
    rw [ecc_biggest ht hp hab, hbR, G.dist_comm (u := r) (v := a),hr.2]
    omega
  have hassoc : l = r ∨ G.Adj l r := by
    rcases path_coords ht hp hl.1 hr.1 with hc | hc <;>
      rw [hl.2,hr.2] at hc <;>
      have heq : G.dist l r = 0 ∨ G.dist l r = 1 := by omega
    all_goals
      exact heq.imp ht.1.dist_eq_zero_iff.mp G.dist_eq_one_iff_adj.mp
  have hcent : centers G = {l,r} := by
    ext x
    simp only [centers, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hrad (u : Fin n) : D-h ≤ ecc G u := by
      have ht' : D ≤ G.dist a u + G.dist u b := ht.1.dist_triangle
      have he := ecc_biggest ht hp hab u
      rw [G.dist_comm (u := u) (v := a)] at he
      omega
    constructor
    · intro hx
      have hex := hx l
      rw [hlef] at hex
      obtain ⟨w,hw,hxw⟩ := point_proj ht hp x
      have hxa := hxw a p.start_mem_support
      have hxb := hxw b p.end_mem_support
      have hs := dist_split ht hp hw
      have hh := ecc_biggest ht hp hab x
      rw [G.dist_comm (u := w) (v := a)] at hxa
      have h0 : G.dist x w = 0 := by
        change G.dist a w + G.dist w b = D at hs
        omega
      have hxy := ht.1.dist_eq_zero_iff.mp h0
      subst w
      have haxis : G.dist a x = h ∨ G.dist a x = D-h := by
        change G.dist a x + G.dist x b = D at hs
        omega
      rcases haxis with ha | ha
      · left
        have hop := path_coords ht hp hw hl.1
        have hzero : G.dist x l = 0 := by rw [ha,hl.2] at hop; omega
        exact ht.1.dist_eq_zero_iff.mp hzero
      · right
        have hop := path_coords ht hp hw hr.1
        have hzero : G.dist x r = 0 := by rw [ha,hr.2] at hop; omega
        exact ht.1.dist_eq_zero_iff.mp hzero
    · rintro (rfl | rfl) w
      · rw [hlef]; exact hrad w
      · rw [hrig]; exact hrad w
  refine ⟨hassoc,hcent,?_⟩
  intro x
  obtain ⟨w,hw,hxw⟩ := point_proj ht hp x
  have hxa := hxw a p.start_mem_support
  have hxb := hxw b p.end_mem_support
  have hxl := hxw l hl.1
  have hxr := hxw r hr.1
  have hs := dist_split ht hp hw
  have hmaxa := hab x a
  have hmaxb := hab x b
  rw [G.dist_comm (u := w) (v := a)] at hxa
  change G.dist a w + G.dist w b = D at hs
  change G.dist x a ≤ D at hmaxa
  change G.dist x b ≤ D at hmaxb
  have hcoL := path_coords ht hp hw hl.1
  have hcoR := path_coords ht hp hw hr.1
  rw [hl.2] at hcoL
  rw [hr.2] at hcoR
  change min (G.dist x l) (G.dist x r) ≤ h
  omega

end Wowii.Proofs.C241

open Wowii.Spec.C241
namespace Wowii.Proofs.C241

theorem diameter_exists {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) :
    ∃ a b : Fin n, ∀ u v, G.dist u v ≤ G.dist a b := by
  haveI := ht.1.nonempty
  have hN : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup _ hN (ecc G)
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup _ hN (G.dist a)
  refine ⟨a,b,fun u v => ?_⟩
  have he1 : G.dist u v ≤ ecc G u := Finset.le_sup (f := G.dist u) (Finset.mem_univ v)
  have he2 : ecc G u ≤ Finset.univ.sup (ecc G) := Finset.le_sup (Finset.mem_univ u)
  exact he1.trans (he2.trans_eq (ha.trans hb))

end Wowii.Proofs.C241
open Wowii.Spec.C241
namespace Wowii.Proofs.C241

abbrev Near {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ↥(↑(closedNeighborhood G A) : Set (Fin n))

abbrev nearGraph {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  G.induce (↑(closedNeighborhood G A) : Set (Fin n))

@[simp] theorem mem_closed {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    {v : Fin n} :
    v ∈ closedNeighborhood G A ↔ v ∈ A ∨ ∃ s ∈ A, G.Adj v s := by
  classical
  simp [closedNeighborhood]

theorem comp_has_D {n : ℕ} {G : SimpleGraph (Fin n)} {A D : Finset (Fin n)}
    (hd : totalDominating G D) (C : (nearGraph G A).ConnectedComponent) :
    ∃ d : Near G A, d.val ∈ D ∧ (nearGraph G A).connectedComponentMk d = C := by
  obtain ⟨v,hv⟩ := C.exists_rep
  obtain ⟨s,hs,hvs⟩ : ∃ s : Near G A, s.val ∈ A ∧
      (nearGraph G A).connectedComponentMk s = C := by
    rcases mem_closed.mp v.property with h | ⟨x,hx,hvx⟩
    · exact ⟨v,h,hv⟩
    · let w : Near G A := ⟨x, mem_closed.mpr (.inl hx)⟩
      have h : (nearGraph G A).Adj w v := hvx.symm
      exact ⟨w,hx,(SimpleGraph.ConnectedComponent.sound h.reachable).trans hv⟩
  obtain ⟨d,hdD,hcd⟩ := hd s
  let z : Near G A := ⟨d,mem_closed.mpr (.inr ⟨s,hs,hcd.symm⟩)⟩
  have hz : (nearGraph G A).Adj z s := hcd.symm
  exact ⟨z,hdD,(SimpleGraph.ConnectedComponent.sound hz.reachable).trans hvs⟩

instance nearFinite {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Finite (nearGraph G A).ConnectedComponent := by
  unfold SimpleGraph.ConnectedComponent
  infer_instance

theorem verified_strong : strongStatement := by
  classical
  intro n G hn A D hd
  let H := nearGraph G A
  let f (C : H.ConnectedComponent) : ↥D :=
    ⟨(Classical.choose (comp_has_D hd C)).val,(Classical.choose_spec (comp_has_D hd C)).1⟩
  have hf (C : H.ConnectedComponent) :
      ∃ d : Near G A, d.val = (f C : Fin n) ∧ H.connectedComponentMk d = C := by
    exact ⟨Classical.choose (comp_has_D hd C),rfl,(Classical.choose_spec (comp_has_D hd C)).2⟩
  have hi : Function.Injective f := by
    intro C E h
    obtain ⟨x,hx,hCx⟩ := hf C
    obtain ⟨y,hy,hEy⟩ := hf E
    have he : x = y := Subtype.ext (hx.trans ((congrArg Subtype.val h).trans hy.symm))
    exact hCx.symm.trans (he ▸ hEy)
  have hns : ¬ Function.Surjective f := by
    intro hsur
    let v : Fin n := ⟨0,by omega⟩
    obtain ⟨x,hx,_⟩ := hd v
    obtain ⟨y,hy,hxy⟩ := hd x
    obtain ⟨C,hC⟩ := hsur ⟨x,hx⟩
    obtain ⟨E,hE⟩ := hsur ⟨y,hy⟩
    obtain ⟨u,hu,hCu⟩ := hf C
    obtain ⟨w,hw,hEw⟩ := hf E
    have huu : u.val = x := hu.trans (congrArg Subtype.val hC)
    have hww : w.val = y := hw.trans (congrArg Subtype.val hE)
    have hAdj : H.Adj u w := by
      change G.Adj u.val w.val
      simpa only [huu,hww] using hxy
    have he : C = E := hCu.symm.trans
      ((SimpleGraph.ConnectedComponent.sound hAdj.reachable).trans hEw)
    have he' : f C = f E := congrArg f he
    rw [hC,hE] at he'
    exact hxy.ne (congrArg Subtype.val he')
  letI := Fintype.ofFinite H.ConnectedComponent
  have hcard := Fintype.card_lt_of_injective_not_surjective f hi hns
  have hcard' : Nat.card H.ConnectedComponent < Nat.card ↥D := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  simpa only [componentCount, Nat.card_eq_fintype_card, Fintype.card_coe] using hcard'

end Wowii.Proofs.C241
open scoped BigOperators
open Wowii.Spec.C241
namespace Wowii.Proofs.C241

theorem center_dist_le_one {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {x y : Fin n} (hx : x ∈ centers G) (hy : y ∈ centers G) : G.dist x y ≤ 1 := by
  classical
  obtain ⟨a,b,hab⟩ := diameter_exists ht
  obtain ⟨p,hp⟩ := ht.1.exists_isPath a b
  obtain ⟨hA,hC,_⟩ := mid_structure ht hp hab
  rw [hC] at hx hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [G.dist_self]; omega
  · rcases hA with h | h
    · rw [h,G.dist_self]; omega
    · rw [G.dist_eq_one_iff_adj.mpr h]
  · rcases hA with h | h
    · rw [h,G.dist_self]; omega
    · rw [G.dist_eq_one_iff_adj.mpr h.symm]
  · rw [G.dist_self]; omega

theorem center_average_le_one {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) :
    centerAverage G ≤ 1 := by
  unfold centerAverage
  have h : (∑ p ∈ nonzeroCenterPairs G, (G.dist p.1 p.2 : ℚ)) ≤
      ((nonzeroCenterPairs G).card : ℚ) := by
    calc
      _ ≤ ∑ _ ∈ nonzeroCenterPairs G, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hh := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        exact_mod_cast center_dist_le_one ht hh.1 hh.2
      _ = _ := by simp
  by_cases he : (nonzeroCenterPairs G).card = 0
  · simp [he]
  · have hp : (0 : ℚ) < ((nonzeroCenterPairs G).card : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero he
    exact (div_le_iff₀ hp).mpr (by simpa using h)

theorem rational_bound {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {D : Finset (Fin n)} (hd : totalDominating G D) :
    (componentCount G (degreeTwo G) : ℚ) + centerAverage G ≤ (D.card : ℚ) := by
  obtain ⟨v⟩ := ht.1.nonempty
  have hn : 0 < n := Nat.zero_lt_of_lt v.isLt
  have h := verified_strong n G hn (degreeTwo G) D hd
  have h' : (componentCount G (degreeTwo G) : ℚ) + 1 ≤ (D.card : ℚ) := by
    exact_mod_cast h
  exact (add_le_add_left (center_average_le_one ht) _).trans h'

theorem verified_rational : rationalStatement := by
  intro n G ht D hd
  exact rational_bound ht hd

theorem verified : statement := by
  intro n G ht D hd
  simpa using Int.floor_le_floor (rational_bound ht hd)

end Wowii.Proofs.C241
