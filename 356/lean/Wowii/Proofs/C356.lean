import Wowii.Spec.C356

open scoped BigOperators
open Wowii.Spec.C356
namespace Wowii.Proofs.C356

theorem chain_charge {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (h : ℕ) (rank : α → ℕ) (child : α → α)
    (hrank : ∀ u, rank u ≤ h)
    (hz : ∀ u, u ∉ S → rank u = 0)
    (hs : ∀ u ∈ S, rank (child u) + 1 = rank u)
    (hinj : Set.InjOn child ↑S) :
    2 * (∑ u ∈ S, rank u) ≤ (h + 1) * S.card := by
  let f (u : α) : ℤ := (rank u : ℤ) * ((rank u : ℤ) - (h : ℤ))
  have hp (u : α) : f u ≤ 0 := by
    unfold f
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by exact_mod_cast hrank u))
  have hf (u : α) (hu : u ∉ S) : f u = 0 := by simp [f, hz u hu]
  have hsum : (∑ u ∈ S, f u) = ∑ u : α, f u := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro u _ hu
    exact hf u hu
  have hsub : (∑ u : α, f u) ≤ ∑ u ∈ S.image child, f u := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (s := S.image child) (t := Finset.univ) (f := fun x => -f x)
      (Finset.subset_univ _) (fun x _ _ => neg_nonneg.mpr (hp x))
    simpa [Finset.sum_neg_distrib] using hh
  have hc : (∑ u ∈ S.image child, f u) = ∑ u ∈ S, f (child u) := by
    apply Finset.sum_image
    exact hinj
  have hcharge (u : α) (hu : u ∈ S) :
      2 * (rank u : ℤ) - ((h : ℤ) + 1) = f u - f (child u) := by
    have hh : (rank (child u) : ℤ) + 1 = rank u := by exact_mod_cast hs u hu
    unfold f
    rw [show (rank (child u) : ℤ) = (rank u : ℤ) - 1 by omega]
    ring
  have htot : (∑ u ∈ S, (2 * (rank u : ℤ) - ((h : ℤ) + 1))) ≤ 0 := by
    simp only [Finset.sum_congr rfl hcharge, Finset.sum_sub_distrib]
    omega
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at htot
  exact_mod_cast (show 2 * (∑ u ∈ S, (rank u : ℤ)) ≤
      ((h : ℤ) + 1) * (S.card : ℤ) from by nlinarith)

end Wowii.Proofs.C356

open scoped BigOperators
open Wowii.Spec.C356
namespace Wowii.Proofs.C356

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

end Wowii.Proofs.C356

open scoped BigOperators
open Wowii.Spec.C356
namespace Wowii.Proofs.C356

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

end Wowii.Proofs.C356

open scoped BigOperators
open Wowii.Spec.C356
namespace Wowii.Proofs.C356

noncomputable def restrictedNbr {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (x : Fin n) : Finset (Fin n) := by
  classical
  exact A.filter (G.Adj x)

theorem row_cap {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath) (x : Fin n) :
    (restrictedNbr G p.support.toFinset x).card ≤ 2 := by
  unfold restrictedNbr
  classical
  obtain ⟨w,hw,hproj⟩ := point_proj ht hp x
  let U := p.support.toFinset.filter (G.Adj x)
  let f := G.dist a
  have hi : Set.InjOn f ↑U := by
    intro u hu v hv he
    have hu' : u ∈ p.support := by simpa [U] using (Finset.mem_filter.mp hu).1
    have hv' : v ∈ p.support := by simpa [U] using (Finset.mem_filter.mp hv).1
    have hh := path_coords ht hp hu' hv'
    change G.dist a u = G.dist a v at he
    exact ht.1.dist_eq_zero_iff.mp (by omega)
  have himg : (U.image f).card = U.card := Finset.card_image_of_injOn hi
  by_cases h0 : G.dist x w = 0
  · have hz : U.image f ⊆ {G.dist a w - 1, G.dist a w + 1} := by
      intro j hj
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hu',ha⟩ := Finset.mem_filter.mp hu
      have hs : u ∈ p.support := by simpa using hu'
      have hh := hproj u hs
      have h1 := G.dist_eq_one_iff_adj.mpr ha
      have hco := path_coords ht hp hw hs
      change G.dist a u ∈ ({G.dist a w - 1,G.dist a w + 1} : Finset ℕ)
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have hh := Finset.card_le_card hz
    have hc : ({G.dist a w - 1,G.dist a w + 1} : Finset ℕ).card ≤ 2 := by
      rw [Finset.card_pair (by omega)]
    rw [himg] at hh
    exact hh.trans hc
  · have hz : U.image f ⊆ {G.dist a w} := by
      intro j hj
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hu',ha⟩ := Finset.mem_filter.mp hu
      have hs : u ∈ p.support := by simpa using hu'
      have hh := hproj u hs
      have h1 := G.dist_eq_one_iff_adj.mpr ha
      have hwu : w = u := ht.1.dist_eq_zero_iff.mp (by omega)
      simp [f,hwu]
    have hh := Finset.card_le_card hz
    rw [himg,Finset.card_singleton] at hh
    exact hh.trans (by decide)

theorem path_dom_count {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath) (S : Finset (Fin n))
    (hS : totalDominating G S) : G.dist a b + 1 ≤ 2 * S.card := by
  classical
  let A := p.support.toFinset
  have hcard : A.card = G.dist a b + 1 := by
    simp [A, List.toFinset_card_of_nodup hp.support_nodup, isPath_len ht hp]
  have hx (x : Fin n) : 1 ≤ (S.filter (G.Adj x)).card := by
    obtain ⟨y,hy,hxy⟩ := hS x
    exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hxy⟩⟩
  have hb : A.card ≤ ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simpa using (Finset.sum_le_sum (s := A) (f := fun _ => 1) fun x _ => hx x)
  have hsum : (∑ x ∈ A, (S.filter (G.Adj x)).card) = ∑ y ∈ S, (A.filter (G.Adj y)).card := by
    have L (x : Fin n) : (S.filter (G.Adj x)).card = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
      simp
    have R (y : Fin n) : (A.filter (G.Adj y)).card = ∑ x ∈ A, if G.Adj x y then 1 else 0 := by
      simp [G.adj_comm]
    simp only [L,R]
    exact Finset.sum_comm
  have hbound : (∑ y ∈ S, (A.filter (G.Adj y)).card) ≤ 2 * S.card := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s := S) (g := fun _ => 2)
      fun y _ => row_cap ht hp y)
  rw [hcard,hsum] at hb
  exact hb.trans hbound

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

end Wowii.Proofs.C356

open scoped BigOperators
open Wowii.Spec.C356
namespace Wowii.Proofs.C356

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

noncomputable def near {n : ℕ} (G : SimpleGraph (Fin n)) (a b x : Fin n) : ℕ :=
  min (G.dist x a) (G.dist x b)

theorem near_zero {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b x : Fin n} : near G a b x = 0 ↔ x = a ∨ x = b := by
  unfold near
  constructor
  · intro h
    have ha : G.dist x a = 0 ∨ G.dist x b = 0 := by omega
    exact ha.imp ht.1.dist_eq_zero_iff.mp ht.1.dist_eq_zero_iff.mp
  · rintro (rfl | rfl) <;> simp [G.dist_self]

theorem near_step {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b x y : Fin n} (hxy : G.Adj x y) :
    near G a b x ≤ near G a b y + 1 ∧ near G a b y ≤ near G a b x + 1 := by
  have h1 := edge_change ht hxy a
  have h2 := edge_change ht hxy b
  rw [G.dist_comm (u := a) (v := x), G.dist_comm (u := a) (v := y)] at h1
  rw [G.dist_comm (u := b) (v := x), G.dist_comm (u := b) (v := y)] at h2
  unfold near
  omega

theorem closest_unique {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b x u v : Fin n} (hab : a = b ∨ G.Adj a b)
    (hu : u = a ∨ u = b) (hv : v = a ∨ v = b)
    (hh : G.dist x u = G.dist x v) : u = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · rcases hab with hr | ha
    · exact hr
    · have hx := edge_change ht ha x
      omega
  · rcases hab with hr | ha
    · exact hr.symm
    · have hx := edge_change ht ha x
      omega
  · rfl

theorem near_pred_unique {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b x u v : Fin n} (hab : a = b ∨ G.Adj a b)
    (hu : G.Adj x u) (hv : G.Adj x v)
    (hdu : near G a b u + 1 = near G a b x) (hdv : near G a b v + 1 = near G a b x) :
    u = v := by
  have pick (y : Fin n) : ∃ r, (r = a ∨ r = b) ∧ G.dist y r = near G a b y := by
    unfold near
    by_cases h : G.dist y a ≤ G.dist y b
    · exact ⟨a,Or.inl rfl,(min_eq_left h).symm⟩
    · exact ⟨b,Or.inr rfl,(min_eq_right (by omega)).symm⟩
  have upper {r : Fin n} (hr : r = a ∨ r = b) : near G a b x ≤ G.dist x r := by
    rcases hr with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨m,hm,hmu⟩ := pick u
  obtain ⟨k,hk,hkv⟩ := pick v
  have eqx (w r : Fin n) (hw : G.Adj x w) (hr : r = a ∨ r = b)
      (he : G.dist w r = near G a b w) (hn : near G a b w + 1 = near G a b x) :
      G.dist x r = near G a b x := by
    have ht' : G.dist x r ≤ G.dist x w + G.dist w r := ht.1.dist_triangle
    rw [G.dist_eq_one_iff_adj.mpr hw] at ht'
    have hlow := upper hr
    omega
  have hxm := eqx u m hu hm hmu hdu
  have hxk := eqx v k hv hk hkv hdv
  have he := closest_unique ht hab hm hk (hxm.trans hxk.symm)
  subst k
  apply pred_unique ht (a := m) hu hv
  · omega
  · omega

theorem near_tie {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b x y : Fin n} (hab : a = b ∨ G.Adj a b) (hxy : G.Adj x y)
    (he : near G a b x = near G a b y) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases hab with rfl | hab
  · simp [near] at he
    have hh := edge_change ht hxy a
    rw [G.dist_comm (u := a) (v := x),G.dist_comm (u := a) (v := y)] at hh
    omega
  have orient {l r u v : Fin n} (hlr : G.Adj l r) (huv : G.Adj u v)
      (hle : G.dist u l ≤ G.dist u r) (hve : near G l r u = near G l r v) :
      u = l ∧ v = r := by
    have hl := edge_change ht huv l
    have hr := edge_change ht huv r
    have hu := edge_change ht hlr u
    have hv := edge_change ht hlr v
    rw [G.dist_comm (u := l) (v := u),G.dist_comm (u := l) (v := v)] at hl
    rw [G.dist_comm (u := r) (v := u),G.dist_comm (u := r) (v := v)] at hr
    unfold near at hve
    have ha : G.dist u r = G.dist u l + 1 := by omega
    have hb : G.dist v l = G.dist u l + 1 := by omega
    have hc : G.dist v r = G.dist u l := by omega
    by_cases he : u = l
    · have hx : G.dist u l = 0 := ht.1.dist_eq_zero_iff.mpr he
      exact ⟨he, ht.1.dist_eq_zero_iff.mp (by omega)⟩
    · exfalso
      obtain ⟨w,hw,hwd⟩ := pred_dist ht he
      have hwr : G.dist w r ≤ G.dist w l + G.dist l r := ht.1.dist_triangle
      rw [G.dist_eq_one_iff_adj.mpr hlr] at hwr
      have ht' : G.dist u r ≤ G.dist u w + G.dist w r := ht.1.dist_triangle
      rw [G.dist_eq_one_iff_adj.mpr hw] at ht'
      have hwv := pred_unique ht hw huv (show G.dist w r + 1 = G.dist u r by omega)
        (show G.dist v r + 1 = G.dist u r by omega)
      rw [hwv] at hwd
      omega
  by_cases hle : G.dist x a ≤ G.dist x b
  · exact Or.inl (orient hab hxy hle he)
  · exact Or.inr (orient hab.symm hxy (by omega) (by simpa [near,min_comm] using he))

end Wowii.Proofs.C356

open scoped BigOperators
open Wowii.Spec.C356
namespace Wowii.Proofs.C356

theorem mem_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} :
    y ∈ neighbors G x ↔ G.Adj x y := by
  classical
  simp [neighbors]

theorem mem_leaves {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} :
    x ∈ leaves G ↔ (neighbors G x).card = 1 := by
  classical
  simp [leaves]

theorem child_exists {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) (hn : 2 < n)
    {a b x : Fin n} (hab : a = b ∨ G.Adj a b)
    (hx : x ∈ internal G) : ∃ y, G.Adj x y ∧ near G a b y = near G a b x + 1 := by
  classical
  have hN : x ∉ leaves G := (Finset.mem_sdiff.mp hx).2
  have hne : ∃ z : Fin n, x ≠ z := by
    let u : Fin n := ⟨0,by omega⟩
    let v : Fin n := ⟨1,by omega⟩
    have hp : u ≠ v := by
      intro h
      have hh := congrArg Fin.val h
      contradiction
    by_cases hh : x = u
    · exact ⟨v, hh ▸ hp⟩
    · exact ⟨u, hh⟩
  obtain ⟨z,hz⟩ := hne
  obtain ⟨y,hy,_⟩ := pred_dist ht hz
  by_contra! hno
  have hdown (w : Fin n) (hw : G.Adj x w) : near G a b w ≤ near G a b x := by
    have ha := (near_step ht (a := a) (b := b) hw).2
    have hb := hno w hw
    omega
  have huniq (w : Fin n) (hw : G.Adj x w) : w = y := by
    have h1 := hdown w hw
    have h2 := hdown y hy
    by_cases h0 : near G a b x = 0
    · have hwe : near G a b x = near G a b w := by omega
      have hye : near G a b x = near G a b y := by omega
      have htw := near_tie ht hab hw hwe
      have hty := near_tie ht hab hy hye
      rcases hab with h | h
      · rcases htw with ⟨hxa,hwb⟩ | ⟨hxb,hwa⟩ <;> subst b
        · exact (hw.ne (hxa.trans hwb.symm)).elim
        · exact (hw.ne (hxb.trans hwa.symm)).elim
      · rcases htw with ⟨hxa,hwb⟩ | ⟨hxb,hwa⟩ <;>
          rcases hty with ⟨hxa',hyb⟩ | ⟨hxb',hya⟩
        · exact hwb.trans hyb.symm
        · exact (h.ne (hxa.symm.trans hxb')).elim
        · exact (h.ne (hxa'.symm.trans hxb)).elim
        · exact hwa.trans hya.symm
    · have hlt (v : Fin n) (hv : G.Adj x v) : near G a b v + 1 = near G a b x := by
        have hs := (near_step ht (a := a) (b := b) hv).1
        have hl := hdown v hv
        by_contra hn'
        have he : near G a b x = near G a b v := by omega
        have hc := near_tie ht hab hv he
        exact h0 ((near_zero ht).mpr (hc.imp And.left And.left))
      exact near_pred_unique ht hab hw hy (hlt w hw) (hlt y hy)
  have he : neighbors G x = {y} := by
    ext w
    rw [mem_neighbors,Finset.mem_singleton]
    refine ⟨huniq w,?_⟩
    rintro rfl
    exact hy
  apply hN
  exact mem_leaves.mpr (by simp [he])

def follow {α : Type*} [DecidableEq α] (S : Finset α) (c : α → α) : ℕ → α → ℕ
  | 0, _ => 0
  | k + 1, u => if u ∈ S then follow S c k (c u) + 1 else 0

theorem follow_le {α : Type*} [DecidableEq α] (S : Finset α) (c : α → α) (k : ℕ) (u : α) :
    follow S c k u ≤ k := by
  induction k generalizing u with
  | zero => simp [follow]
  | succ k ih =>
    by_cases hu : u ∈ S
    · simp [follow,hu,ih]
    · simp [follow,hu]

theorem avg_int_bound {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) (hn : 2 < n)
    {a b : Fin n} (hab : a = b ∨ G.Adj a b) (h : ℕ)
    (hhi : ∀ x, near G a b x ≤ h) :
    2 * (∑ x ∈ internal G, leafDist G x) ≤ (h+1) * (internal G).card := by
  classical
  let A := internal G
  let c (x : Fin n) := if hx : x ∈ A then Classical.choose (child_exists ht hn hab hx) else x
  have hc (x : Fin n) (hx : x ∈ A) : G.Adj x (c x) ∧ near G a b (c x) = near G a b x + 1 := by
    simpa [c,hx] using Classical.choose_spec (child_exists ht hn hab hx)
  let rank (x : Fin n) := follow A c (h-near G a b x) x
  have hbound (x : Fin n) : rank x ≤ h := (follow_le A c _ _).trans (Nat.sub_le _ _)
  have hz (x : Fin n) (hx : x ∉ A) : rank x = 0 := by
    unfold rank
    generalize (h-near G a b x) = d
    cases d <;> simp [follow,hx]
  have hrel (x : Fin n) (hx : x ∈ A) : rank (c x) + 1 = rank x := by
    have hd := (hc x hx).2
    have hle := hhi (c x)
    have he : h-near G a b x = (h-near G a b (c x)) + 1 := by omega
    conv_rhs => unfold rank; rw [he]
    simp [follow,hx,rank]
  have hinj : Set.InjOn c ↑A := by
    intro x hx y hy he
    have ⟨hx1,hx2⟩ := hc x hx
    have ⟨hy1,hy2⟩ := hc y hy
    rw [← he] at hy1 hy2
    exact near_pred_unique ht hab hx1.symm hy1.symm (by omega) (by omega)
  have hleaf (x : Fin n) : ∃ y ∈ leaves G, G.dist x y ≤ rank x := by
    generalize hdx : h-near G a b x = d
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      by_cases hx : x ∈ A
      · have hd := (hc x hx).2
        have hlim := hhi (c x)
        obtain ⟨y,hy,hy'⟩ := ih (h-near G a b (c x)) (by omega) (c x) rfl
        have hh := hrel x hx
        have ht' : G.dist x y ≤ G.dist x (c x) + G.dist (c x) y := ht.1.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr (hc x hx).1] at ht'
        exact ⟨y,hy,by omega⟩
      · have hh : x ∈ leaves G := by
          by_contra hq
          exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,hq⟩)
        exact ⟨x,hh, by simp [G.dist_self]⟩
  have hcompare (x : Fin n) : leafDist G x ≤ rank x := by
    obtain ⟨y,hy,hd⟩ := hleaf x
    have hr : G.dist x y ∈ Set.range (fun l : ↑(leaves G) => G.dist x l.val) := ⟨⟨y,hy⟩,rfl⟩
    exact (Nat.sInf_le hr).trans hd
  have hsum := Finset.sum_le_sum (s := A) (fun x _ => hcompare x)
  exact (Nat.mul_le_mul_left 2 hsum).trans (chain_charge A h rank c hbound hz hrel hinj)

end Wowii.Proofs.C356

open scoped BigOperators
open Wowii.Spec.C356
namespace Wowii.Proofs.C356

theorem internal_pos {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) (hn : 2 < n) :
    0 < (internal G).card := by
  classical
  by_contra! hz
  have hz' : internal G = ∅ := Finset.card_eq_zero.mp (by omega)
  have all (v : Fin n) : (neighbors G v).card = 1 := by
    apply mem_leaves.mp
    by_contra hv
    have hh : v ∈ internal G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
    simp [hz'] at hh
  let a : Fin n := ⟨0,by omega⟩
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (all a)
  have hab : G.Adj a b := mem_neighbors.mp (by simp [hb])
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp (all b)
  have ha : a ∈ neighbors G b := mem_neighbors.mpr hab.symm
  have hac : a = c := by simpa [hc] using ha
  obtain ⟨v,_,hv⟩ := Finset.exists_of_ssubset (s₁ := ({a,b} : Finset (Fin n)))
    (s₂ := Finset.univ) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun he => by
      have hh := congrArg Finset.card he
      simp [Finset.card_pair hab.ne] at hh
      omega⟩)
  have hva : v ≠ a := fun h => hv (by simp [h])
  have hvb : v ≠ b := fun h => hv (by simp [h])
  obtain ⟨x,hax,hxd⟩ := pred_dist ht hva.symm
  obtain ⟨y,hby,hyd⟩ := pred_dist ht hvb.symm
  have he1 : x = b := by
    have hm := mem_neighbors.mpr hax
    simpa [hb] using hm
  have he2 : y = a := by
    have hm := mem_neighbors.mpr hby
    rw [← hac] at hc
    simpa [hc] using hm
  rw [he1] at hxd
  rw [he2] at hyd
  omega

theorem core {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree) (hn : 2 < n)
    (S : Finset (Fin n)) (hS : totalDominating G S) :
    2 * avgLeafDist G ≤ (S.card : ℚ) ∧ (centers G).card ≤ 2 := by
  classical
  obtain ⟨a,b,hab⟩ := diameter_exists ht
  obtain ⟨p,hp,_⟩ := ht.1.exists_path_of_dist a b
  let h := G.dist a b / 2
  let l := p.getVert h
  let r := p.getVert (G.dist a b - h)
  obtain ⟨hpair,hcent,hlim⟩ := mid_structure ht hp hab
  change l = r ∨ G.Adj l r at hpair
  change centers G = {l,r} at hcent
  change ∀ u, near G l r u ≤ h at hlim
  have hdom := path_dom_count ht hp S hS
  have hdom' : h+1 ≤ S.card := by dsimp [h]; omega
  have havg := avg_int_bound ht hn hpair h hlim
  constructor
  · have hpos : 0 < ((internal G).card : ℚ) := by exact_mod_cast internal_pos ht hn
    unfold avgLeafDist
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpos).mpr
    have hcast : (2 : ℚ) * (∑ x ∈ internal G, (leafDist G x : ℚ)) ≤
        ((h : ℚ) + 1) * ((internal G).card : ℚ) := by exact_mod_cast havg
    exact hcast.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdom') hpos.le)
  · rw [hcent]
    by_cases he : l = r
    · simp [he]
    · rw [Finset.card_pair he]

theorem stronger :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.IsTree →
      ∀ S, totalDominating G S → 2 * avgLeafDist G ≤ (S.card : ℚ) := by
  intro n G hn ht S hS
  exact (core ht hn S hS).1

theorem verified : statement := by
  intro n G hn ht S hS
  obtain ⟨h1,h2⟩ := core ht hn S hS
  have hpos : 0 ≤ avgLeafDist G := by unfold avgLeafDist; positivity
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hpos).trans h1

end Wowii.Proofs.C356
