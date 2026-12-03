import Wowii.Spec.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

theorem order_bound (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 1 < n)
    (hG : G.Connected)
    (h : n * maxTransmission G ≤ 3 * (∑ v : Fin n, eccentricity G v)) : n ≤ 6 := by
  let diam := Finset.univ.sup (eccentricity G)
  have le_diam (u v : Fin n) : G.dist u v ≤ diam :=
    (Finset.le_sup (f := fun w => G.dist u w) (Finset.mem_univ v)).trans
      (Finset.le_sup (f := eccentricity G) (Finset.mem_univ u))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup _ hne (eccentricity G)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup _ hne (fun w => G.dist a w)
  have hdab : diam = G.dist a b := ha.trans hb
  have hD : 0 < diam := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro he
      have hv := congrArg Fin.val he
      contradiction
    exact (hG.pos_dist_of_ne h01).trans_le (le_diam _ _)
  have hrow (x : Fin n) : transmission G x ≤ maxTransmission G :=
    Finset.le_sup (Finset.mem_univ x)
  have htri (v : Fin n) : diam ≤ G.dist a v + G.dist b v := by
    rw [hdab, (G.dist_comm (u := b) (v := v))]
    exact hG.dist_triangle
  have hrows : n * diam ≤ transmission G a + transmission G b := by
    simpa [transmission, Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun v _ => htri v)
  have hecc : (∑ v : Fin n, eccentricity G v) ≤ n * diam := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := eccentricity G) (g := fun _ => diam)
      fun v _ => Finset.le_sup (Finset.mem_univ v))
  have hupper : n * maxTransmission G ≤ n * (3 * diam) := by
    calc
      _ ≤ 3 * (∑ v : Fin n, eccentricity G v) := h
      _ ≤ 3 * (n * diam) := Nat.mul_le_mul_left _ hecc
      _ = _ := by ring
  have hred : maxTransmission G ≤ 3 * diam := by
    by_contra! hh
    exact (not_lt_of_ge hupper) (Nat.mul_lt_mul_of_pos_left hh (by omega))
  have hlower : n * diam ≤ 6 * diam := by
    have haM := hrow a
    have hbM := hrow b
    omega
  by_contra! hlarge
  exact (not_lt_of_ge hlower) (Nat.mul_lt_mul_of_pos_right hlarge hD)

end Wowii.Proofs.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

def reach {n : ℕ} (adj : Fin n → Fin n → Bool) (v : Fin n) :
    ℕ → Fin n → Bool
  | 0, u => u == v
  | k + 1, u => (u == v) ||
      (List.finRange n).any (fun w => adj u w && reach adj v k w)

theorem reach_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {adj : Fin n → Fin n → Bool} (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (v : Fin n) (k : ℕ) (u : Fin n) : reach adj v k u = true ↔ G.dist u v ≤ k := by
  induction k generalizing u with
  | zero =>
    simp [reach, hc.dist_eq_zero_iff]
  | succ k ih =>
    simp only [reach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange,
      true_and, Bool.and_eq_true, hadj, ih]
    constructor
    · rintro (rfl | ⟨w, huw, hw⟩)
      · rw [G.dist_self]; exact Nat.zero_le _
      · have ht : G.dist u v ≤ G.dist u w + G.dist w v := hc.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr huw] at ht
        omega
    · intro h
      by_cases he : u = v
      · exact Or.inl he
      · right
        obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
        cases p with
        | nil => exact (he rfl).elim
        | cons huw q =>
          rename_i w
          refine ⟨w, huw, ?_⟩
          have hq : G.dist w v ≤ q.length := G.dist_le q
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega

theorem dist_lt_order {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (u v : Fin n) : G.dist u v < n := by
  obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist u v
  have hnodup := hp.support_nodup
  have hs : p.support.length = p.length + 1 := by simp
  have hcard : p.support.length ≤ n := by
    simpa using (List.Nodup.length_le_card hnodup)
  omega


def cappedDist {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) : ℕ → ℕ
  | 0 => if reach adj v 0 u then 0 else 1
  | k + 1 => if reach adj v (k + 1) u then cappedDist adj u v k else k + 2

theorem cappedDist_eq {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {adj : Fin n → Fin n → Bool} (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (u v : Fin n) (k : ℕ) : cappedDist adj u v k = min (k + 1) (G.dist u v) := by
  induction k with
  | zero =>
    change (if reach adj v 0 u then 0 else 1) = min 1 (G.dist u v)
    split
    · rename_i h
      have hh := (reach_iff hc hadj v 0 u).mp h
      omega
    · rename_i h
      have hh := mt (reach_iff hc hadj v 0 u).mpr h
      omega
  | succ k ih =>
    change (if reach adj v (k + 1) u then cappedDist adj u v k else k + 2) =
      min (k + 2) (G.dist u v)
    split
    · rename_i h
      have hh := (reach_iff hc hadj v (k + 1) u).mp h
      omega
    · rename_i h
      have hh := mt (reach_iff hc hadj v (k + 1) u).mpr h
      omega

def Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

instance (n : ℕ) : Fintype (Edge n) := by
  unfold Edge
  infer_instance

instance (n : ℕ) : DecidableEq (Edge n) := by
  unfold Edge
  infer_instance

def boolAdj {n : ℕ} (E : Finset (Edge n)) (u v : Fin n) : Bool :=
  if h : u < v then decide ((⟨(u,v),h⟩ : Edge n) ∈ E)
  else if h : v < u then decide ((⟨(v,u),h⟩ : Edge n) ∈ E)
  else false

theorem represents {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ E : Finset (Edge n), ∀ u v, boolAdj E u v = true ↔ G.Adj u v := by
  classical
  let E : Finset (Edge n) := Finset.univ.filter (fun e => G.Adj e.val.1 e.val.2)
  refine ⟨E, ?_⟩
  intro u v
  unfold boolAdj
  split
  · simp [E]
  · rename_i h
    split
    · simpa [E] using (show G.Adj v u ↔ G.Adj u v from ⟨fun h => h.symm, fun h => h.symm⟩)
    · rename_i h'
      have hu : u = v := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
      simp [hu]

end Wowii.Proofs.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

def covered {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun v => (List.finRange n).any fun w => decide (w ∈ S) && adj v w

def minimal {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Bool :=
  covered adj S && (List.finRange n).all fun v => !decide (v ∈ S) || !covered adj (S.erase v)

theorem covered_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → Fin n → Bool} (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (S : Finset (Fin n)) : covered adj S = true ↔ totalDominating G S := by
  simp [covered, totalDominating, List.all_eq_true, List.any_eq_true, hadj]

theorem minimal_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → Fin n → Bool} (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (S : Finset (Fin n)) : minimal adj S = true ↔ minimalTD G S := by
  classical
  simp only [minimal, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq,
    covered_iff hadj, minimalTD]
  constructor
  · rintro ⟨hS, he⟩
    refine ⟨hS, ?_⟩
    intro T hT htd
    obtain ⟨v, hvS, hvT⟩ := Finset.exists_of_ssubset hT
    have hsub : T ⊆ S.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, hT.1 hw⟩
      intro heq
      exact hvT (heq ▸ hw)
    have hh : totalDominating G (S.erase v) := by
      intro w
      obtain ⟨q, hq, ha⟩ := htd w
      exact ⟨q, hsub hq, ha⟩
    exact (he v).elim (fun h => h hvS) (fun h => h hh)
  · rintro ⟨hS, hm⟩
    refine ⟨hS, fun v => ?_⟩
    by_cases hv : v ∈ S
    · exact Or.inr (hm (S.erase v) (Finset.erase_ssubset hv))
    · exact Or.inl hv

def localPremise {n : ℕ} (adj : Fin n → Fin n → Bool) : Prop :=
  let d := fun (u v : Fin n) => cappedDist adj u v (n - 1)
  n * (Finset.univ.sup fun u => ∑ v : Fin n, d u v) ≤
    3 * (∑ v : Fin n, Finset.univ.sup (d v))

instance {n : ℕ} (adj : Fin n → Fin n → Bool) : Decidable (localPremise adj) := by
  unfold localPremise
  infer_instance

def localConclusion {n : ℕ} (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
    ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))),
      minimal adj S = true → covered adj T = true → S.card ≤ T.card

instance {n : ℕ} (adj : Fin n → Fin n → Bool) : Decidable (localConclusion adj) := by
  unfold localConclusion
  infer_instance

theorem fromFinite {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (h : n * maxTransmission G ≤ 3 * (∑ v : Fin n, eccentricity G v))
    (test : ∀ E ∈ (Finset.univ : Finset (Finset (Edge n))),
      localPremise (boolAdj E) → localConclusion (boolAdj E)) : wellTotalDominated G := by
  obtain ⟨E, hE⟩ := represents G
  have heq (u v : Fin n) : cappedDist (boolAdj E) u v (n - 1) = G.dist u v := by
    rw [cappedDist_eq hc hE]
    apply min_eq_right
    have := dist_lt_order hc u v
    omega
  have hp : localPremise (boolAdj E) := by
    unfold localPremise
    simp only [heq]
    exact h
  intro S hS T hT
  exact test E (Finset.mem_univ _) hp S (Finset.mem_univ _) T (Finset.mem_univ _)
    ((minimal_iff hE S).mpr hS) ((covered_iff hE T).mpr hT)

end Wowii.Proofs.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

def branchGood {n : ℕ} (fixed free : Finset (Edge n)) : Prop :=
  ∀ V ∈ free.powerset, localPremise (boolAdj (V ∪ fixed)) →
    localConclusion (boolAdj (V ∪ fixed))

instance {n : ℕ} (fixed free : Finset (Edge n)) : Decidable (branchGood fixed free) := by
  unfold branchGood
  infer_instance

theorem splitBranch {n : ℕ} {fixed free : Finset (Edge n)} (e : Edge n)
    (h0 : branchGood fixed (free.erase e))
    (h1 : branchGood (insert e fixed) (free.erase e)) : branchGood fixed free := by
  intro V hV
  have hs := Finset.mem_powerset.mp hV
  by_cases he : e ∈ V
  · have hh : V.erase e ∈ (free.erase e).powerset :=
      Finset.mem_powerset.mpr (Finset.erase_subset_erase e hs)
    have h' : V.erase e ∪ insert e fixed = V ∪ fixed := by
      ext x
      by_cases hx : x = e
      · simp [hx, he]
      · simp [hx]
    simpa only [h'] using (h1 (V.erase e) hh)
  · have hh : V ∈ (free.erase e).powerset := by
      apply Finset.mem_powerset.mpr
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => he (h ▸ hx), hs hx⟩
    exact h0 V hh

theorem table2 : branchGood (∅ : Finset (Edge 2)) Finset.univ := by decide
theorem table3 : branchGood (∅ : Finset (Edge 3)) Finset.univ := by decide
theorem table4 : branchGood (∅ : Finset (Edge 4)) Finset.univ := by decide

theorem tableTransfer {n : ℕ} (hb : branchGood (∅ : Finset (Edge n)) Finset.univ) :
    ∀ E ∈ (Finset.univ : Finset (Finset (Edge n))),
      localPremise (boolAdj E) → localConclusion (boolAdj E) := by
  intro E _
  simpa using hb E (Finset.mem_powerset.mpr (Finset.subset_univ _))

theorem small_verified (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 1 < n) (hm : n ≤ 4)
    (hc : G.Connected)
    (h : n * maxTransmission G ≤ 3 * (∑ v : Fin n, eccentricity G v)) :
    wellTotalDominated G := by
  apply fromFinite G hc h
  apply tableTransfer
  have ht : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases ht with (rfl | rfl | rfl)
  · exact table2
  · exact table3
  · exact table4

end Wowii.Proofs.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

noncomputable def diameter {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (eccentricity G)

theorem six_equalities (G : SimpleGraph (Fin 6)) (hc : G.Connected)
    (h : 6 * maxTransmission G ≤ 3 * (∑ v : Fin 6, eccentricity G v)) :
    maxTransmission G = 3 * diameter G ∧
      ∀ u, eccentricity G u = diameter G ∧ transmission G u = maxTransmission G := by
  have nonemp : (Finset.univ : Finset (Fin 6)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have he (u : Fin 6) : eccentricity G u ≤ diameter G :=
    Finset.le_sup (Finset.mem_univ u)
  have ht (u : Fin 6) : transmission G u ≤ maxTransmission G :=
    Finset.le_sup (Finset.mem_univ u)
  have hpair (a b : Fin 6) : 6 * G.dist a b ≤ transmission G a + transmission G b := by
    have htri (v : Fin 6) : G.dist a b ≤ G.dist a v + G.dist b v := by
      rw [G.dist_comm (u := b) (v := v)]
      exact hc.dist_triangle
    simpa [transmission, Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun v _ => htri v)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup _ nonemp (eccentricity G)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup _ nonemp (fun w => G.dist a w)
  have hab : diameter G = G.dist a b := ha.trans hb
  have hlow : 6 * diameter G ≤ 2 * maxTransmission G := by
    have hh := hpair a b
    have hta := ht a
    have htb := ht b
    omega
  have hsum : (∑ v : Fin 6, eccentricity G v) ≤ 6 * diameter G := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := eccentricity G) (g := fun _ => diameter G) fun x _ => he x)
  have heq : maxTransmission G = 3 * diameter G := by omega
  refine ⟨heq, fun u => ?_⟩
  have hu : eccentricity G u = diameter G := by
    by_contra hn
    have hh : eccentricity G u < diameter G := lt_of_le_of_ne (he u) hn
    have hs : (∑ v : Fin 6, eccentricity G v) < 6 * diameter G := by
      simpa using (Finset.sum_lt_sum (s := Finset.univ)
        (f := eccentricity G) (g := fun _ => diameter G)
        (fun x _ => he x) ⟨u, Finset.mem_univ _, hh⟩)
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup _ nonemp (fun w => G.dist u w)
  have huw : G.dist u w = diameter G := hw.symm.trans hu
  have hh := hpair u w
  have hm := ht u
  have hn := ht w
  exact ⟨hu, by omega⟩


theorem dist_levels {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (u v : Fin n) (k : ℕ) (hk : k ≤ G.dist u v) :
    ∃ w, G.dist w v = k := by
  generalize hd : G.dist u v = d at hk
  induction d generalizing u with
  | zero =>
    exact ⟨u, by omega⟩
  | succ d ih =>
    by_cases he : k = d + 1
    · exact ⟨u, by omega⟩
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    cases p with
    | nil => simp [G.dist_self] at hd
    | cons hu q =>
      rename_i w
      have hupper : G.dist w v ≤ q.length := G.dist_le q
      have htri : G.dist u v ≤ G.dist u w + G.dist w v := hc.dist_triangle
      rw [G.dist_eq_one_iff_adj.mpr hu] at htri
      simp only [SimpleGraph.Walk.length_cons] at hp
      have hh : G.dist w v = d := by omega
      exact ih w hh (by omega)

theorem six_no_leaf (G : SimpleGraph (Fin 6)) (hc : G.Connected)
    (he : ∀ u, eccentricity G u = diameter G) (hD : 1 < diameter G)
    (u y : Fin 6) (huy : G.Adj u y) : ∃ w, G.Adj u w ∧ w ≠ y := by
  by_contra! hn
  have ne : (Finset.univ : Finset (Fin 6)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup _ ne (fun w => G.dist y w)
  have hyz : G.dist y z = diameter G := hz.symm.trans (he y)
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u z
  have hupper : G.dist u z ≤ diameter G :=
    (Finset.le_sup (f := fun w => G.dist u w) (Finset.mem_univ z)).trans_eq (he u)
  cases p with
  | nil =>
    have hlen : G.dist y u = 1 := G.dist_eq_one_iff_adj.mpr huy.symm
    omega
  | cons huv q =>
    rename_i w
    have hw : w = y := hn w huv
    subst w
    have hq : G.dist y z ≤ q.length := G.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega


noncomputable def nbr {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Adj u)

theorem six_degrees (G : SimpleGraph (Fin 6)) (hc : G.Connected)
    (h : 6 * maxTransmission G ≤ 3 * (∑ v : Fin 6, eccentricity G v)) :
    (∀ u, (nbr G u).card = 2) ∨ (∀ u, (nbr G u).card = 4) := by
  classical
  obtain ⟨hT, he⟩ := six_equalities G hc h
  have hm (u : Fin 6) : transmission G u = 3 * diameter G := (he u).2.trans hT
  have he' (u : Fin 6) : eccentricity G u = diameter G := (he u).1
  have nonemp : (Finset.univ : Finset (Fin 6)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have far (u : Fin 6) : ∃ v, G.dist v u = diameter G := by
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup _ nonemp (fun v => G.dist v u)
    have hr : Finset.univ.sup (fun v => G.dist v u) = eccentricity G u := by
      unfold eccentricity
      congr 1
      funext v
      exact G.dist_comm
    exact ⟨v, hv.symm.trans (hr.trans (he' u))⟩
  have hub : diameter G < 6 := by
    obtain ⟨v, hv⟩ := far 0
    rw [← hv]
    exact dist_lt_order hc _ _
  have lo : 0 < diameter G := by
    have h01 : (0 : Fin 6) ≠ 1 := by decide
    exact (hc.pos_dist_of_ne h01).trans_le
      ((Finset.le_sup (f := fun w => G.dist 0 w) (Finset.mem_univ 1)).trans_eq (he' 0))
  have row (u : Fin 6) : diameter G = 3 ∧ (nbr G u).card = 2 ∨
      diameter G = 2 ∧ (nbr G u).card = 4 := by
    let f (w : Fin 6) : Fin 6 := ⟨G.dist w u, dist_lt_order hc w u⟩
    let A (i : Fin 6) := Finset.univ.filter (fun w => f w = i)
    let c (i : Fin 6) := (A i).card
    have memA (i w : Fin 6) : w ∈ A i ↔ G.dist w u = i.val := by
      simp [A, f, Fin.ext_iff]
    have cards : ∑ i : Fin 6, c i = 6 := by
      simpa [A, c] using
        (Finset.sum_fiberwise Finset.univ f (fun _ => (1 : ℕ)))
    have sums : ∑ i : Fin 6, c i * i.val = 3 * diameter G := by
      have hh := Finset.sum_fiberwise Finset.univ f (fun x => G.dist x u)
      have hw : ∑ i : Fin 6, (∑ x ∈ A i, G.dist x u) = ∑ x : Fin 6, G.dist x u := hh
      have hw2 (i : Fin 6) : ∑ x ∈ A i, G.dist x u = c i * i.val := by
        calc
          _ = ∑ _x ∈ A i, i.val := Finset.sum_congr rfl fun x hx => (memA i x).mp hx
          _ = _ := by simp [c]
      simp only [hw2] at hw
      rw [hw, ← hm u]
      unfold transmission
      exact Finset.sum_congr rfl fun w _ => G.dist_comm
    have c0 : c 0 = 1 := by
      have hA : A 0 = {u} := by
        ext w
        simp [memA, hc.dist_eq_zero_iff]
      simp [c, hA]
    have hdeg : c 1 = (nbr G u).card := by
      change (A 1).card = (nbr G u).card
      apply congrArg Finset.card
      ext w
      rw [memA]
      simpa [nbr] using (show G.dist w u = 1 ↔ G.Adj u w from
        G.dist_eq_one_iff_adj.trans ⟨fun h => h.symm, fun h => h.symm⟩)
    have cp (i : Fin 6) (hi : i.val ≤ diameter G) : 0 < c i := by
      obtain ⟨v, hv⟩ := far u
      obtain ⟨w, hw⟩ := dist_levels hc v u i.val (by omega)
      exact Finset.card_pos.mpr ⟨w, (memA i w).mpr hw⟩
    have cz (i : Fin 6) (hi : diameter G < i.val) : c i = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hle : G.dist w u ≤ diameter G := by
        rw [G.dist_comm (u := w)]
        exact (Finset.le_sup (f := fun x => G.dist u x) (Finset.mem_univ w)).trans_eq (he' u)
      have hwu := (memA i w).mp hw
      omega
    have hl (hd : 1 < diameter G) : 2 ≤ c 1 := by
      obtain ⟨v, hv⟩ := far u
      obtain ⟨w, hw⟩ := dist_levels hc v u 1 (by omega)
      have huw := (G.dist_eq_one_iff_adj.mp hw).symm
      obtain ⟨y, hy, hyw⟩ := six_no_leaf G hc he' hd u w huw
      have hsub : ({y,w} : Finset (Fin 6)) ⊆ A 1 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxy | hxw
        · subst x
          exact (memA 1 _).mpr (G.dist_eq_one_iff_adj.mpr hy.symm)
        · have hh : x = w := Finset.mem_singleton.mp hxw
          subst x
          exact (memA 1 _).mpr hw
      simpa [c, Finset.card_pair hyw] using Finset.card_le_card hsub
    simp [Fin.sum_univ_succ] at cards sums
    interval_cases hd : diameter G
    · have hc2 := cz 2 (by omega)
      have hc3 := cz 3 (by omega)
      have hc4 := cz 4 (by omega)
      have hc5 := cz 5 (by omega)
      omega
    · have hc3 := cz 3 (by omega)
      have hc4 := cz 4 (by omega)
      have hc5 := cz 5 (by omega)
      exact Or.inr ⟨rfl, by omega⟩
    · have hc2 := cp 2 (by omega)
      have hc3 := cp 3 (by omega)
      have hc4 := cz 4 (by omega)
      have hc5 := cz 5 (by omega)
      exact Or.inl ⟨rfl, by omega⟩
    · have hc2 := cp 2 (by omega)
      have hc3 := cp 3 (by omega)
      have hc4 := cp 4 (by omega)
      have hc5 := cz 5 (by omega)
      have hh := hl (by omega)
      omega
    · have hc2 := cp 2 (by omega)
      have hc3 := cp 3 (by omega)
      have hc4 := cp 4 (by omega)
      have hc5 := cp 5 (by omega)
      have hh := hl (by omega)
      omega
  rcases row 0 with ⟨hD, _⟩ | ⟨hD, _⟩
  · left
    intro u
    rcases row u with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact h2
    · omega
  · right
    intro u
    rcases row u with ⟨h3, _⟩ | ⟨_, h4⟩
    · omega
    · exact h4

end Wowii.Proofs.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

theorem mem_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    v ∈ nbr G u ↔ G.Adj u v := by
  classical
  simp [nbr]

theorem degree4_total (G : SimpleGraph (Fin 6)) (hreg : ∀ u, (nbr G u).card = 4) :
    wellTotalDominated G := by
  classical
  have tp {a b : Fin 6} (hab : G.Adj a b) : totalDominating G {a,b} := by
    intro v
    by_cases hva : G.Adj v a
    · exact ⟨a, by simp, hva⟩
    by_cases hvb : G.Adj v b
    · exact ⟨b, by simp, hvb⟩
    have hva' : v ≠ a := fun h => hvb (h.symm ▸ hab)
    have hvb' : v ≠ b := fun h => hva (h.symm ▸ hab.symm)
    have hsub : nbr G v ⊆ ((Finset.univ.erase v).erase a).erase b := by
      intro x hx
      have ha := mem_nbr.mp hx
      have hxv : x ≠ v := ha.ne.symm
      have hxa : x ≠ a := fun h => hva (h ▸ ha)
      have hxb : x ≠ b := fun h => hvb (h ▸ ha)
      simp [hxv, hxa, hxb]
    have hh := Finset.card_le_card hsub
    rw [hreg] at hh
    have h1 : v ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ _
    have h2 : a ∈ (Finset.univ : Finset (Fin 6)).erase v := by simp [Ne.symm hva']
    have h3 : b ∈ ((Finset.univ : Finset (Fin 6)).erase v).erase a := by
      simp [Ne.symm hvb', hab.ne.symm]
    rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1] at hh
    norm_num at hh
  have pair_in (S : Finset (Fin 6)) (hS : totalDominating G S) :
      ∃ a b, G.Adj a b ∧ ({a,b} : Finset (Fin 6)) ⊆ S := by
    obtain ⟨a, ha, _⟩ := hS 0
    obtain ⟨b, hb, hab⟩ := hS a
    exact ⟨a,b,hab, by intro x hx; simp at hx; rcases hx with rfl | rfl; exact ha; exact hb⟩
  intro S hS T hT
  obtain ⟨a,b,hab,hs⟩ := pair_in S hS.1
  obtain ⟨a',b',hab',ht⟩ := pair_in T hT
  have he : ({a,b} : Finset (Fin 6)) = S := by
    by_contra hn
    exact (hS.2 _ (lt_of_le_of_ne hs hn)) (tp hab)
  have hcard := Finset.card_le_card ht
  rw [← he, Finset.card_pair hab.ne]
  simpa [Finset.card_pair hab'.ne] using hcard

theorem degree2_no_triangle (G : SimpleGraph (Fin 6)) (hc : G.Connected)
    (hreg : ∀ u, (nbr G u).card = 2) {a b c : Fin 6}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  classical
  have hh {u v w : Fin 6} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
      nbr G u = {v,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact mem_nbr.mpr huv
      · exact mem_nbr.mpr huw
    · simp [hreg, Finset.card_pair hvw]
  let S : Finset (Fin 6) := {a,b,c}
  have hcard : S.card = 3 := by simp [S, hab.ne, hbc.ne, hca.ne.symm]
  have step {u v : Fin 6} (hu : u ∈ S) (huv : G.Adj u v) : v ∈ S := by
    have hcases : u = a ∨ u = b ∨ u = c := by simpa [S] using hu
    have hN := mem_nbr.mpr huv
    rcases hcases with rfl | rfl | rfl
    · rw [hh hab hca.symm hbc.ne] at hN
      simp [S] at hN ⊢
      tauto
    · rw [hh hab.symm hbc hca.ne.symm] at hN
      simp [S] at hN ⊢
      tauto
    · rw [hh hca hbc.symm hab.ne] at hN
      simp [S] at hN ⊢
      tauto
  have hWalk {u v : Fin 6} (p : G.Walk u v) : u ∈ S → v ∈ S := by
    induction p with
    | nil => exact id
    | cons huv _ ih => exact fun hu => ih (step hu huv)
  have hsub : Finset.univ ⊆ S := by
    intro v _
    obtain ⟨p⟩ := hc.preconnected a v
    exact hWalk p (by simp [S])
  have hc' := Finset.card_le_card hsub
  rw [hcard] at hc'
  norm_num at hc'

theorem degree2_total (G : SimpleGraph (Fin 6)) (hc : G.Connected)
    (hreg : ∀ u, (nbr G u).card = 2) : wellTotalDominated G := by
  classical
  have at_least4 (S : Finset (Fin 6)) (hs : totalDominating G S) : 4 ≤ S.card := by
    let A (x : Fin 6) := S.filter (G.Adj x)
    have hn (x : Fin 6) : 0 < (A x).card := by
      obtain ⟨v, hvS, hxv⟩ := hs x
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS,hxv⟩⟩
    have rows : (∑ x : Fin 6, (A x).card) = 2 * S.card := by
      have hh (x : Fin 6) : (A x).card = ∑ v ∈ S, if G.Adj x v then 1 else 0 := by
        simp [A]
      simp only [hh]
      rw [Finset.sum_comm]
      have hh' (v : Fin 6) : ∑ x : Fin 6, (if G.Adj x v then 1 else 0) = 2 := by
        have he (x : Fin 6) : (if G.Adj x v then 1 else 0) = if G.Adj v x then 1 else 0 := by
          rw [G.adj_comm]
        simp only [he]
        simpa [nbr, Finset.sum_filter] using hreg v
      simp [hh', Nat.mul_comm]
    have hsum : 6 ≤ 2 * S.card := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => (1 : ℕ))
        (g := fun x => (A x).card) (fun x _ => hn x)
      simpa [rows] using hh
    by_contra! hlt
    have hs3 : S.card = 3 := by omega
    have he (x : Fin 6) : (A x).card = 1 := by
      by_contra hne
      have hlt : 1 < (A x).card := by have h := hn x; omega
      have hh := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ => (1 : ℕ))
        (g := fun x => (A x).card) (fun x _ => hn x) ⟨x,Finset.mem_univ _,hlt⟩
      simp [rows, hs3] at hh
    obtain ⟨a, ha, _⟩ := hs 0
    obtain ⟨b, hb, hab⟩ := hs a
    have hex : ∃ c ∈ S, c ∉ ({a,b} : Finset (Fin 6)) := by
      by_contra! hh
      have hle := Finset.card_le_card hh
      rw [hs3, Finset.card_pair hab.ne] at hle
      omega
    obtain ⟨c,hcS,hcne⟩ := hex
    have heqS : S = {a,b,c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp at hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hcS
      · have hh : c ≠ a ∧ c ≠ b := by simpa using hcne
        obtain ⟨hca,hcb⟩ := hh
        simp [hs3, hab.ne, hca.symm, hcb.symm]
    have uniq {x y z : Fin 6} (hy : y ∈ S) (hz : z ∈ S)
        (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (he x)
      have hy' : y ∈ A x := Finset.mem_filter.mpr ⟨hy,hxy⟩
      have hz' : z ∈ A x := Finset.mem_filter.mpr ⟨hz,hxz⟩
      rw [hw, Finset.mem_singleton] at hy' hz'
      exact hy'.trans hz'.symm
    obtain ⟨v,hv,hcv⟩ := hs c
    rcases (show v = a ∨ v = b ∨ v = c by simpa [heqS] using hv) with rfl | rfl | rfl
    · have h := uniq hb hcS hab hcv.symm
      exact hcne (by simp [← h])
    · have h := uniq ha hcS hab.symm hcv.symm
      exact hcne (by simp [← h])
    · exact hcv.ne rfl
  have erase_pair (a b : Fin 6) (hab : G.Adj a b) :
      totalDominating G ((Finset.univ.erase a).erase b) := by
    intro x
    by_contra! hh
    have hsub : nbr G x ⊆ {a,b} := by
      intro w hw
      by_contra hn
      have hwab : w ≠ a ∧ w ≠ b := by simpa using hn
      exact hh w (by simp [hwab.1,hwab.2]) (mem_nbr.mp hw)
    have hEq : nbr G x = {a,b} :=
      Finset.eq_of_subset_of_card_le hsub (by simp [Finset.card_pair hab.ne,hreg])
    have hxa : G.Adj x a := mem_nbr.mp (by simp [hEq])
    have hxb : G.Adj x b := mem_nbr.mp (by simp [hEq])
    exact degree2_no_triangle G hc hreg hab hxb.symm hxa
  intro S hS T hT
  have ht := at_least4 T hT
  suffices S.card ≤ 4 by omega
  by_contra! hn
  obtain ⟨a,ha⟩ : ∃ a, S ⊆ (Finset.univ.erase a) ∨ S = Finset.univ := by
    by_cases h : S = Finset.univ
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨a, _, ha⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne (Finset.subset_univ _) h)
      exact ⟨a, Or.inl (fun v hv => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun he => ha (he ▸ hv))⟩
  obtain ⟨b,hb⟩ : (nbr G a).Nonempty := Finset.card_pos.mp (by rw [hreg]; decide)
  have hab := mem_nbr.mp hb
  let U : Finset (Fin 6) := (Finset.univ.erase a).erase b
  have ha' : a ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ _
  have hb' : b ∈ (Finset.univ : Finset (Fin 6)).erase a := by simp [hab.ne.symm]
  have hU : U.card = 4 := by
    simp [U, Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha']
  have hs' : U ⊆ S := by
    rcases ha with ha | hS'
    · have hh := Finset.card_le_card ha
      rw [Finset.card_erase_of_mem ha'] at hh
      have heq := Finset.eq_of_subset_of_card_le ha (by
        rw [Finset.card_erase_of_mem ha']; simp; omega)
      rw [heq]
      exact Finset.erase_subset _ _
    · exact hS' ▸ Finset.subset_univ _
  have hp : U ⊂ S := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hs', ?_⟩
    intro he
    rw [he] at hU
    omega
  exact hS.2 U hp (erase_pair _ _ hab)

end Wowii.Proofs.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

theorem ecc_le_diam {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    eccentricity G u ≤ diameter G := Finset.le_sup (Finset.mem_univ u)

theorem dist_le_diam {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    G.dist u v ≤ diameter G :=
  (Finset.le_sup (f := fun w => G.dist u w) (Finset.mem_univ v)).trans (ecc_le_diam G u)

theorem dist_step {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {u v : Fin n} (hne : u ≠ v) :
    ∃ w, G.Adj u w ∧ G.dist w v + 1 = G.dist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  cases p with
  | nil => exact (hne rfl).elim
  | cons hu q =>
    rename_i w
    have hupper : G.dist w v ≤ q.length := G.dist_le q
    have htri : G.dist u v ≤ G.dist u w + G.dist w v := hc.dist_triangle
    rw [G.dist_eq_one_iff_adj.mpr hu] at htri
    simp only [SimpleGraph.Walk.length_cons] at hp
    exact ⟨w,hu,by omega⟩

theorem diam_row_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    [Nonempty (Fin n)] : n * diameter G ≤ 2 * maxTransmission G := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup _ hne (eccentricity G)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup _ hne (fun w => G.dist a w)
  have hdab : diameter G = G.dist a b := ha.trans hb
  have htri (v : Fin n) : diameter G ≤ G.dist a v + G.dist b v := by
    rw [hdab, G.dist_comm (u := b) (v := v)]
    exact hc.dist_triangle
  have hr : n * diameter G ≤ transmission G a + transmission G b := by
    simpa [transmission, Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun v _ => htri v)
  have hrow (v : Fin n) : transmission G v ≤ maxTransmission G :=
    Finset.le_sup (Finset.mem_univ _)
  have h1 := hrow a
  have h2 := hrow b
  omega

theorem five_diam (G : SimpleGraph (Fin 5)) (hc : G.Connected)
    (h : 5 * maxTransmission G ≤ 3 * (∑ v : Fin 5, eccentricity G v)) :
    diameter G ≤ 2 := by
  classical
  have hb := diam_row_bound G hc
  have hne : (Finset.univ : Finset (Fin 5)).Nonempty := Finset.univ_nonempty
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup _ hne (eccentricity G)
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_sup _ hne (fun w => G.dist a w)
  have hdab : G.dist d a = diameter G := G.dist_comm.trans (ha.trans hd).symm
  have hlt : diameter G < 5 := by rw [← hdab]; exact dist_lt_order hc _ _
  by_contra! h3
  have hda : d ≠ a := by intro hr; rw [hr,G.dist_self] at hdab; omega
  obtain ⟨c,hdc,hc'⟩ := dist_step hc hda
  have hca : c ≠ a := by intro hr; rw [hr,G.dist_self] at hc'; omega
  obtain ⟨b,hcb,hb'⟩ := dist_step hc hca
  have hba : b ≠ a := by intro hr; rw [hr,G.dist_self] at hb'; omega
  obtain ⟨e,hbe,he'⟩ := dist_step hc hba
  have hval : G.dist a a = 0 := G.dist_self
  have nab : a ≠ b := hba.symm
  have nac : a ≠ c := hca.symm
  have nad : a ≠ d := hda.symm
  have nbc : b ≠ c := hcb.ne.symm
  have nbd : b ≠ d := by intro hr; rw [hr] at hb'; omega
  have ncd : c ≠ d := hdc.ne.symm
  have hab' : G.dist a b = G.dist b a := G.dist_comm
  have hac' : G.dist a c = G.dist c a := G.dist_comm
  have had' : G.dist a d = G.dist d a := G.dist_comm
  have hbc1 : G.dist b c = 1 := G.dist_eq_one_iff_adj.mpr hcb.symm
  have hcd1 : G.dist c d = 1 := G.dist_eq_one_iff_adj.mpr hdc.symm
  have hbd2 : G.dist b d ≤ 2 := by
    have ht : G.dist b d ≤ G.dist b c + G.dist c d := hc.dist_triangle
    omega
  have hcb1 : G.dist c b = 1 := G.dist_eq_one_iff_adj.mpr hcb
  have hstep : diameter G = 3 ∨ diameter G = 4 := by omega
  rcases hstep with hD | hD
  · have hea : e = a := hc.dist_eq_zero_iff.mp (by omega)
    subst e
    have hab1 : G.dist a b = 1 := by omega
    obtain ⟨x,hxU,hx⟩ : ∃ x ∈ (Finset.univ : Finset (Fin 5)), x ∉ ({a,b,c,d} : Finset (Fin 5)) := by
      apply Finset.exists_of_ssubset (s₁ := ({a,b,c,d} : Finset (Fin 5)))
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      intro he
      have eq := congrArg Finset.card he
      simp [nab,nac,nad,nbc,nbd,ncd] at eq
    have hxd : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by simpa using hx
    obtain ⟨hxa,hxb,hxc,hxD⟩ := hxd
    have hU : (Finset.univ : Finset (Fin 5)) = {a,b,c,d,x} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [nab,nac,nad,nbc,nbd,ncd,hxa.symm,hxb.symm,hxc.symm,hxD.symm]
    have ha_x : G.dist b x ≤ 2 := by
      obtain ⟨w,hw,hwlen⟩ := dist_step hc hxa
      have hwU : w ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ _
      rw [hU] at hwU
      have hwc : w = a ∨ w = b ∨ w = c ∨ w = d := by simpa [hw.ne.symm] using hwU
      have ht : G.dist x a ≤ diameter G := dist_le_diam G x a
      have h1 : G.dist w x = 1 := G.dist_eq_one_iff_adj.mpr hw.symm
      have h2 : G.dist b x ≤ G.dist b w + G.dist w x := hc.dist_triangle
      rcases hwc with hwa | hwb | hwc | hwd
      · rw [hwa] at h2
        rw [hwa] at h1
        omega
      · rw [hwb] at h1
        omega
      · rw [hwc] at h2 h1
        omega
      · rw [hwd] at hwlen
        omega
    have hc_x : G.dist c x ≤ 2 := by
      obtain ⟨w,hw,hwlen⟩ := dist_step hc hxD
      have hwU : w ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ _
      rw [hU] at hwU
      have hwc : w = a ∨ w = b ∨ w = c ∨ w = d := by simpa [hw.ne.symm] using hwU
      have ht : G.dist x d ≤ diameter G := dist_le_diam G x d
      have h1 : G.dist w x = 1 := G.dist_eq_one_iff_adj.mpr hw.symm
      have h2 : G.dist c x ≤ G.dist c w + G.dist w x := hc.dist_triangle
      rcases hwc with hwa | hwb | hwc | hwd
      · rw [hwa] at hwlen
        omega
      · rw [hwb] at h2 h1
        omega
      · rw [hwc] at h1
        omega
      · rw [hwd] at h2 h1
        omega
    have heb : eccentricity G b ≤ 2 := by
      apply Finset.sup_le
      intro v hv
      rw [hU] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · simp [G.dist_self]
      · omega
      · exact hbd2
      · exact ha_x
    have hec : eccentricity G c ≤ 2 := by
      apply Finset.sup_le
      intro v hv
      rw [hU] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · simp [G.dist_self]
      · omega
      · exact hc_x
    have hsum : (∑ v : Fin 5, eccentricity G v) ≤ 13 := by
      rw [hU]
      have ha := ecc_le_diam G a
      have hd := ecc_le_diam G d
      have hx := ecc_le_diam G x
      simp [nab,nac,nad,nbc,nbd,ncd,hxa.symm,hxb.symm,hxc.symm,hxD.symm]
      omega
    omega
  · have neh : e ≠ a := by intro hr; rw [hr,G.dist_self] at he'; omega
    have nae : a ≠ e := neh.symm
    have nbe : b ≠ e := hbe.ne
    have nce : c ≠ e := by intro hr; rw [← hr] at he'; omega
    have nde : d ≠ e := by intro hr; rw [← hr] at he'; omega
    have hU : (Finset.univ : Finset (Fin 5)) = {a,b,c,d,e} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [nab,nac,nad,nae,nbc,nbd,nbe,ncd,nce,nde]
    have he1 : G.dist a e = 1 := by
      rw [G.dist_comm (u := a)]
      omega
    have hTA : transmission G a = 10 := by
      unfold transmission
      rw [hU]
      simp [nab,nac,nad,nae,nbc,nbd,nbe,ncd,nce,nde, hval]
      omega
    have hM : 10 ≤ maxTransmission G := hTA ▸ Finset.le_sup (Finset.mem_univ a)
    have heb1 : G.dist e b = 1 := G.dist_eq_one_iff_adj.mpr hbe.symm
    have hbe1 : G.dist b e = 1 := G.dist_eq_one_iff_adj.mpr hbe
    have hce2 : G.dist c e ≤ 2 := by
      have ht : G.dist c e ≤ G.dist c b + G.dist b e := hc.dist_triangle
      omega
    have hed3 : G.dist e d ≤ 3 := by
      have ht : G.dist e d ≤ G.dist e b + G.dist b d := hc.dist_triangle
      omega
    have hec2 : G.dist e c ≤ 2 := by
      rw [G.dist_comm (u := e)]
      exact hce2
    have hee : eccentricity G e ≤ 3 := by
      apply Finset.sup_le
      intro v hv
      rw [hU] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact hed3
      · simp [G.dist_self]
    have heb : eccentricity G b ≤ 2 := by
      apply Finset.sup_le
      intro v hv
      rw [hU] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · simp [G.dist_self]
      · omega
      · exact hbd2
      · omega
    have hec : eccentricity G c ≤ 3 := by
      apply Finset.sup_le
      intro v hv
      rw [hU] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · simp [G.dist_self]
      · omega
      · omega
    have hsum : (∑ v : Fin 5, eccentricity G v) ≤ 16 := by
      rw [hU]
      have ha := ecc_le_diam G a
      have hd := ecc_le_diam G d
      simp [nab,nac,nad,nae,nbc,nbd,nbe,ncd,nce,nde]
      omega
    omega

end Wowii.Proofs.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

theorem td_degree_sum {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : totalDominating G S) : n ≤ ∑ v ∈ S, (nbr G v).card := by
  classical
  let A (x : Fin n) := S.filter (G.Adj x)
  have hn (x : Fin n) : 1 ≤ (A x).card := by
    obtain ⟨v, hvS, hxv⟩ := hS x
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS,hxv⟩⟩
  have rows : (∑ x : Fin n, (A x).card) = ∑ v ∈ S, (nbr G v).card := by
    have hh (x : Fin n) : (A x).card = ∑ v ∈ S, if G.Adj x v then 1 else 0 := by simp [A]
    simp only [hh]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    have he (x : Fin n) : (if G.Adj x v then 1 else 0) = if G.Adj v x then 1 else 0 := by
      rw [G.adj_comm]
    simp [he,nbr]
  simpa [rows] using (Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ => (1 : ℕ)) (g := fun x => (A x).card) fun x _ => hn x)

theorem td_card_ge_two {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hS : totalDominating G S) : 2 ≤ S.card := by
  obtain ⟨a,ha,_⟩ := hS ⟨0,hn⟩
  obtain ⟨b,hb,hab⟩ := hS a
  have hsub : ({a,b} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  simpa [Finset.card_pair hab.ne] using Finset.card_le_card hsub

theorem five_degree_bounds (G : SimpleGraph (Fin 5)) (hc : G.Connected)
    (h : 5 * maxTransmission G ≤ 3 * (∑ v : Fin 5, eccentricity G v)) :
    (∀ u, 2 ≤ (nbr G u).card) ∧
    ((∃ z, (nbr G z).card = 4) → ∀ u, 3 ≤ (nbr G u).card) := by
  classical
  have hD := five_diam G hc h
  have hE (u : Fin 5) : eccentricity G u ≤ 2 := (ecc_le_diam G u).trans hD
  have hlim : (∑ v : Fin 5, eccentricity G v) ≤ 10 := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (2 : ℕ))
      (fun v _ => hE v))
  have ht (u : Fin 5) : transmission G u + (nbr G u).card = 8 := by
    have ht (v : Fin 5) : G.dist u v + (if G.Adj u v then 1 else 0) =
        if u = v then 0 else 2 := by
      by_cases he : u = v
      · subst v
        simp [G.dist_self]
      by_cases ha : G.Adj u v
      · simp [ha,he,G.dist_eq_one_iff_adj.mpr ha]
      · have hdist := (dist_le_diam G u v).trans hD
        have hlow := hc.one_lt_dist_of_ne_of_not_adj he ha
        simp [ha,he]
        omega
    have hl := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => ht v)
    have rr : (∑ v : Fin 5, if u = v then (0 : ℕ) else 2) = 8 := by
      rw [← Finset.sum_erase_add Finset.univ (fun v => if u = v then (0 : ℕ) else 2)
        (Finset.mem_univ u)]
      have hr : (∑ v ∈ (Finset.univ : Finset (Fin 5)).erase u,
          if u = v then (0 : ℕ) else 2) = ∑ _v ∈ (Finset.univ : Finset (Fin 5)).erase u, 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [(Finset.mem_erase.mp hv).1.symm]
      simp [hr]
    rw [rr] at hl
    simpa [Finset.sum_add_distrib, transmission, nbr] using hl
  have hm (u : Fin 5) : transmission G u ≤ maxTransmission G :=
    Finset.le_sup (Finset.mem_univ _)
  constructor
  · intro u
    have hh := ht u
    have hm' := hm u
    omega
  · rintro ⟨z,hz⟩ u
    have hs : nbr G z = Finset.univ.erase z := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        simp [Ne.symm (mem_nbr.mp hv).ne]
      · simp [hz]
    have ez : eccentricity G z ≤ 1 := by
      apply Finset.sup_le
      intro v _
      by_cases he : v = z
      · subst v
        simp [G.dist_self]
      · have hv : v ∈ nbr G z := by simp [hs,he]
        rw [G.dist_eq_one_iff_adj.mpr (mem_nbr.mp hv)]
    have hless : (∑ v : Fin 5, eccentricity G v) < 10 := by
      simpa using (Finset.sum_lt_sum (s := Finset.univ) (g := fun _ => (2 : ℕ))
        (fun v _ => hE v) ⟨z,Finset.mem_univ _,by change eccentricity G z < 2; omega⟩)
    have hh := ht u
    have hm' := hm u
    omega

theorem private_neighbor {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : minimalTD G S) {s : Fin n} (hs : s ∈ S) :
    ∃ x, G.Adj x s ∧ ∀ y ∈ S, G.Adj x y → y = s := by
  classical
  have hn := hS.2 (S.erase s) (Finset.erase_ssubset hs)
  unfold totalDominating at hn
  push_neg at hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨w,hw,ha⟩ := hS.1 x
  have he : w = s := by
    by_contra hh
    exact hx w (Finset.mem_erase.mpr ⟨hh,hw⟩) ha
  exact ⟨x,he ▸ ha,fun y hy hyx => by
    by_contra hh
    exact hx y (Finset.mem_erase.mpr ⟨hh,hy⟩) hyx⟩

theorem five_large_minimal_impossible (G : SimpleGraph (Fin 5))
    (h2 : ∀ u, 2 ≤ (nbr G u).card)
    (h3 : (∃ z, (nbr G z).card = 4) → ∀ u, 3 ≤ (nbr G u).card)
    (S : Finset (Fin 5)) (hS : minimalTD G S) : S.card ≤ 3 := by
  classical
  by_contra! h4
  let W (s : Fin 5) (hs : s ∈ S) := Classical.choose (private_neighbor hS hs)
  have hW (s : Fin 5) (hs : s ∈ S) :
      G.Adj (W s hs) s ∧ ∀ y ∈ S, G.Adj (W s hs) y → y = s :=
    Classical.choose_spec (private_neighbor hS hs)
  have exists_out {x s : Fin 5} (hx : ∀ y ∈ S, G.Adj x y → y = s) :
      ∃ z, z ∉ S ∧ G.Adj x z := by
    by_contra! hh
    have hsub : nbr G x ⊆ {s} := by
      intro y hy
      have ha := mem_nbr.mp hy
      exact Finset.mem_singleton.mpr (hx y (by by_contra hn; exact hh y hn ha) ha)
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    have := h2 x
    omega
  have hpos : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s,hs⟩ := hpos
  obtain ⟨z,hz,_⟩ := exists_out (hW s hs).2
  have hS4 : S = Finset.univ.erase z := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      exact fun he => hz (he ▸ hx)
    · simp; omega
  have hsout (y : Fin 5) (hy : y ∉ S) : y = z := by
    by_contra hn
    exact hy (by simp [hS4,hn])
  have hN (v : Fin 5) (hv : v ∈ S) : W v hv ∈ nbr G z := by
    obtain ⟨y,hy,hay⟩ := exists_out (hW v hv).2
    have he := hsout y hy
    exact mem_nbr.mpr ((he ▸ hay).symm)
  let f : ↑S → Fin 5 := fun v => W v.val v.property
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    change W a.val a.property = W b.val b.property at hab
    have hh : G.Adj (W a.val a.property) b.val := by
      rw [hab]
      exact (hW b.val b.property).1
    exact ((hW a.val a.property).2 b.val b.property hh).symm
  have hsub : (Finset.univ : Finset ↑S).image f ⊆ nbr G z := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact hN v.val v.property
  have hle : 4 ≤ (nbr G z).card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf] at hle
    simp at hle
    omega
  have hup : (nbr G z).card ≤ 4 := by
    have hsub : nbr G z ⊆ Finset.univ.erase z := by
      intro v hv; simp [Ne.symm (mem_nbr.mp hv).ne]
    simpa using Finset.card_le_card hsub
  have hdegree := h3 ⟨z, by omega⟩ (W s hs)
  have hbad : nbr G (W s hs) ⊆ {s,z} := by
    intro y hy
    by_cases hh : y ∈ S
    · simp [(hW s hs).2 y hh (mem_nbr.mp hy)]
    · simp [hsout y hh]
  have hle2 := Finset.card_le_card hbad
  have hsz : s ≠ z := fun he => hz (he ▸ hs)
  rw [Finset.card_pair hsz] at hle2
  omega


theorem five_three_forces_low_degrees (G : SimpleGraph (Fin 5))
    (S : Finset (Fin 5)) (hS : minimalTD G S) (hs3 : S.card = 3) :
    ∀ u, (nbr G u).card ≤ 2 := by
  classical
  have center : ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      S = {a,b,c} ∧ G.Adj a b ∧ G.Adj a c := by
    obtain ⟨a,ha,_⟩ := hS.1 0
    obtain ⟨b,hb,hab⟩ := hS.1 a
    obtain ⟨c,hc,hc'⟩ : ∃ c ∈ S, c ∉ ({a,b} : Finset (Fin 5)) := by
      by_contra! hh
      have hle := Finset.card_le_card hh
      rw [hs3, Finset.card_pair hab.ne] at hle
      omega
    obtain ⟨hca,hcb⟩ : c ≠ a ∧ c ≠ b := by simpa using hc'
    have heq : S = {a,b,c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp at hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      · simp [hs3,hab.ne,hca.symm,hcb.symm]
    obtain ⟨v,hv,hcv⟩ := hS.1 c
    have hh : v = a ∨ v = b ∨ v = c := by simpa [heq] using hv
    rcases hh with he | he | he
    · rw [he] at hcv
      exact ⟨a,b,c,hab.ne,hca.symm,hcb.symm,heq,hab,hcv.symm⟩
    · rw [he] at hcv
      refine ⟨b,a,c,hab.ne.symm,hcb.symm,hca.symm,?_,hab.symm,hcv.symm⟩
      rw [heq]
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · rw [he] at hcv
      exact (hcv.ne rfl).elim
  obtain ⟨a,b,c,nab,nac,nbc,heq,hab,hac⟩ := center
  have ha : a ∈ S := by simp [heq]
  have hb : b ∈ S := by simp [heq]
  have hc : c ∈ S := by simp [heq]
  obtain ⟨x,hxb,hX⟩ := private_neighbor hS hb
  obtain ⟨y,hyc,hY⟩ := private_neighbor hS hc
  have nxy : x ≠ y := by
    intro he
    exact nbc ((hX c hc (he.symm ▸ hyc)).symm)
  have bxOut : x ∉ S := by
    intro hh
    have hx : x = a ∨ x = b ∨ x = c := by simpa [heq] using hh
    rcases hx with h | h | h
    · have hxc : G.Adj x c := h.symm ▸ hac
      exact nbc ((hX c hc hxc).symm)
    · exact hxb.ne h
    · have hxa : G.Adj x a := h.symm ▸ hac.symm
      exact nab (hX a ha hxa)
  have cyOut : y ∉ S := by
    intro hh
    have hy : y = a ∨ y = b ∨ y = c := by simpa [heq] using hh
    rcases hy with h | h | h
    · have hyb : G.Adj y b := h.symm ▸ hab
      exact nbc (hY b hb hyb)
    · have hya : G.Adj y a := h.symm ▸ hab.symm
      exact nac (hY a ha hya)
    · exact hyc.ne h
  have hU : (Finset.univ : Finset (Fin 5)) = {a,b,c,x,y} := by
    obtain ⟨nxa,nxb,nxc⟩ : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [heq] using bxOut
    obtain ⟨nya,nyb,nyc⟩ : y ≠ a ∧ y ≠ b ∧ y ≠ c := by simpa [heq] using cyOut
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [nab,nac,nbc,nxa.symm,nxb.symm,nxc.symm,nya.symm,nyb.symm,nyc.symm,nxy]
  have nbcAdj : ¬ G.Adj b c := by
    intro hbc
    obtain ⟨z,hza,hZ⟩ := private_neighbor hS ha
    have zU : z ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ _
    rw [hU] at zU
    simp only [Finset.mem_insert,Finset.mem_singleton] at zU
    rcases zU with h | h | h | h | h
    · exact hza.ne h
    · exact nac ((hZ c hc (h.symm ▸ hbc)).symm)
    · exact nab ((hZ b hb (h.symm ▸ hbc.symm)).symm)
    · exact nab (hX a ha (h ▸ hza))
    · exact nac (hY a ha (h ▸ hza))
  have nxA : ¬ G.Adj x a := fun h => nab (hX a ha h)
  have nxC : ¬ G.Adj x c := fun h => nbc ((hX c hc h).symm)
  have nyA : ¬ G.Adj y a := fun h => nac (hY a ha h)
  have nyB : ¬ G.Adj y b := fun h => nbc (hY b hb h)
  have huv (v : Fin 5) : v = a ∨ v = b ∨ v = c ∨ v = x ∨ v = y := by
    have hv : v ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ _
    rw [hU] at hv
    simpa using hv
  have small {u v w : Fin 5} (hsub : nbr G u ⊆ {v,w}) : (nbr G u).card ≤ 2 := by
    have hc := Finset.card_le_card hsub
    by_cases he : v = w
    · simp [he] at hc; omega
    · simpa [Finset.card_pair he] using hc
  intro u
  rcases huv u with rfl | rfl | rfl | rfl | rfl
  · apply small (v := b) (w := c)
    intro v hv
    have h := mem_nbr.mp hv
    rcases huv v with rfl | rfl | rfl | rfl | rfl
    · exact (h.ne rfl).elim
    · simp
    · simp
    · exact (nxA h.symm).elim
    · exact (nyA h.symm).elim
  · apply small (v := a) (w := x)
    intro v hv
    have h := mem_nbr.mp hv
    rcases huv v with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact (h.ne rfl).elim
    · exact (nbcAdj h).elim
    · simp
    · exact (nyB h.symm).elim
  · apply small (v := a) (w := y)
    intro v hv
    have h := mem_nbr.mp hv
    rcases huv v with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact (nbcAdj h.symm).elim
    · exact (h.ne rfl).elim
    · exact (nxC h.symm).elim
    · simp
  · apply small (v := b) (w := y)
    intro v hv
    have h := mem_nbr.mp hv
    rcases huv v with rfl | rfl | rfl | rfl | rfl
    · exact (nxA h).elim
    · simp
    · exact (nxC h).elim
    · exact (h.ne rfl).elim
    · simp
  · apply small (v := c) (w := x)
    intro v hv
    have h := mem_nbr.mp hv
    rcases huv v with rfl | rfl | rfl | rfl | rfl
    · exact (nyA h).elim
    · exact (nyB h).elim
    · simp
    · simp
    · exact (h.ne rfl).elim

theorem five_total (G : SimpleGraph (Fin 5)) (hc : G.Connected)
    (h : 5 * maxTransmission G ≤ 3 * (∑ v : Fin 5, eccentricity G v)) :
    wellTotalDominated G := by
  obtain ⟨h2,h3⟩ := five_degree_bounds G hc h
  intro S hS T hT
  have hs := five_large_minimal_impossible G h2 h3 S hS
  have ht := td_card_ge_two (by decide) G T hT
  by_cases hh : S.card = 3
  · have hlo := five_three_forces_low_degrees G S hS hh
    have hsum := td_degree_sum G T hT
    have hh' := Finset.sum_le_sum (s := T) (g := fun _ => 2) (fun v _ => hlo v)
    simp at hh'
    omega
  · omega

end Wowii.Proofs.C321

open scoped BigOperators
open Wowii.Spec.C321
namespace Wowii.Proofs.C321

theorem verified : statement := by
  intro n G hn hc h
  have ht := order_bound n G hn hc h
  by_cases h4 : n ≤ 4
  · exact small_verified n G hn h4 hc h
  · have h56 : n = 5 ∨ n = 6 := by omega
    rcases h56 with rfl | rfl
    · exact five_total G hc h
    · rcases six_degrees G hc h with h2 | h4
      · exact degree2_total G hc h2
      · exact degree4_total G h4

end Wowii.Proofs.C321
