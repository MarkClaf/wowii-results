import Wowii.Spec.C401b
open Wowii.Spec.C401b
namespace Wowii.Proofs.C401b

abbrev V := Fin 15

def group (v : V) : Fin 5 := ⟨v.val / 3, by omega⟩

def connector (i : Fin 5) : V := ⟨3 * i.val, by have := i.isLt; omega⟩

def center : V := 0

def concreteAdj (x y : V) : Prop :=
  (group x = group y ∧ x ≠ y) ∨
  (x.val % 3 = 0 ∧ y.val % 3 = 0 ∧
    ((x = center ∧ y ≠ center) ∨ (y = center ∧ x ≠ center)))

instance : DecidableRel concreteAdj := fun x y => by unfold concreteAdj; infer_instance

def G15 : SimpleGraph V where
  Adj := concreteAdj
  symm := by
    intro x y h
    rcases h with ⟨he,hn⟩ | ⟨hx,hy,h⟩
    · exact Or.inl ⟨he.symm,hn.symm⟩
    · exact Or.inr ⟨hy,hx,h.symm⟩
  loopless := by
    intro x
    simp [concreteAdj]

instance : DecidableRel G15.Adj := fun x y => inferInstanceAs (Decidable (concreteAdj x y))

theorem group_conn (i : Fin 5) : group (connector i) = i := by
  apply Fin.ext
  change (3 * i.val) / 3 = i.val
  omega

theorem conn_val (i : Fin 5) : (connector i).val % 3 = 0 := by
  change (3 * i.val) % 3 = 0
  omega

theorem conn_center (i : Fin 5) : connector i = center ↔ i = 0 := by
  constructor
  · intro h
    apply Fin.ext
    have he := congrArg Fin.val h
    change 3 * i.val = 0 at he
    change i.val = 0
    omega
  · intro h
    subst i
    rfl

theorem inside_edge {x y : V} (hg : group x = group y) (hn : x ≠ y) : G15.Adj x y :=
  Or.inl ⟨hg,hn⟩

theorem outward_edge (i : Fin 5) (hi : i ≠ 0) : G15.Adj center (connector i) :=
  Or.inr ⟨by decide,conn_val i,Or.inl ⟨rfl,fun h => hi ((conn_center i).mp h)⟩⟩

theorem reaches_center (v : V) : G15.Reachable v center := by
  let w := connector (group v)
  have hvw : G15.Reachable v w := by
    by_cases h : v = w
    · rw [← h]
    · exact (inside_edge (group_conn (group v)).symm h).reachable
  have hw0 : G15.Reachable w center := by
    by_cases h : group v = 0
    · rw [show w = center from (conn_center _).mpr h]
    · exact (outward_edge (group v) h).symm.reachable
  exact hvw.trans hw0

theorem graph_connected : G15.Connected :=
  ⟨fun x y => (reaches_center x).trans (reaches_center y).symm⟩

end Wowii.Proofs.C401b
open Wowii.Spec.C401b
namespace Wowii.Proofs.C401b

def enterCost (v : V) : ℕ := if v = connector (group v) then 0 else 1

def routeCost (v w : V) : ℕ :=
  if group v = group w then
    if v = w then 0 else 1
  else
    enterCost v + enterCost w + (if group v = 0 ∨ group w = 0 then 1 else 2)

theorem enter_bound (v : V) : G15.dist v (connector (group v)) ≤ enterCost v := by
  unfold enterCost
  split
  · rename_i h
    rw [← h, G15.dist_self]
  · rename_i h
    rw [G15.dist_eq_one_iff_adj.mpr (inside_edge (group_conn (group v)).symm h)]

theorem bridge_bound (i j : Fin 5) (h : i ≠ j) :
    G15.dist (connector i) (connector j) ≤ (if i = 0 ∨ j = 0 then 1 else 2) := by
  split
  · rename_i hz
    rcases hz with hi | hj
    · subst i
      exact le_of_eq (G15.dist_eq_one_iff_adj.mpr (outward_edge j h.symm))
    · subst j
      exact le_of_eq (G15.dist_eq_one_iff_adj.mpr (outward_edge i h).symm)
  · rename_i hz
    have hi : i ≠ 0 := fun h => hz (.inl h)
    have hj : j ≠ 0 := fun h => hz (.inr h)
    have hh : G15.dist (connector i) (connector j) ≤
        G15.dist (connector i) center + G15.dist center (connector j) :=
      graph_connected.dist_triangle
    rw [G15.dist_eq_one_iff_adj.mpr (outward_edge i hi).symm,
      G15.dist_eq_one_iff_adj.mpr (outward_edge j hj)] at hh
    exact hh

theorem distance_cert (v w : V) : G15.dist v w ≤ routeCost v w := by
  unfold routeCost
  split
  · rename_i h
    split
    · rename_i he
      rw [he,G15.dist_self]
    · rename_i he
      exact le_of_eq (G15.dist_eq_one_iff_adj.mpr (inside_edge h he))
  · rename_i h
    have h1 : G15.dist v w ≤ G15.dist v (connector (group v)) +
        G15.dist (connector (group v)) w := graph_connected.dist_triangle
    have h2 : G15.dist (connector (group v)) w ≤
        G15.dist (connector (group v)) (connector (group w)) +
        G15.dist (connector (group w)) w := graph_connected.dist_triangle
    have hv := enter_bound v
    have hw := enter_bound w
    rw [G15.dist_comm (u := connector (group w)) (v := w)] at h2
    have hb := bridge_bound (group v) (group w) h
    omega

theorem route_cert_sum : ∀ v : V, ∑ w : V, routeCost v w ≤ 43 := by
  decide

theorem transmission_bound : maxTransmission G15 ≤ 43 := by
  apply Finset.sup_le
  intro x _
  exact (Finset.sum_le_sum fun y _ => distance_cert x y).trans (route_cert_sum x)

theorem one_triangle : ∀ v : V, trianglesAt G15 v = 1 := by
  decide

theorem all_triangle_frequency : maxTriangleFrequency G15 = 15 := by
  have hu : Finset.univ.sup (trianglesAt G15) = 1 := by
    apply le_antisymm
    · exact Finset.sup_le fun x _ => (one_triangle x).le
    · have hh := Finset.le_sup (f := trianglesAt G15) (Finset.mem_univ center)
      rwa [one_triangle] at hh
  simp [maxTriangleFrequency,hu,one_triangle]

end Wowii.Proofs.C401b
open Wowii.Spec.C401b
namespace Wowii.Proofs.C401b

def petal (i : Fin 5) (j : Fin 3) : V := ⟨3 * i.val + j.val, by
  have := i.isLt
  have := j.isLt
  omega⟩

theorem petal_group (i : Fin 5) (j : Fin 3) : group (petal i j) = i := by
  apply Fin.ext
  change (3 * i.val + j.val) / 3 = i.val
  have := i.isLt
  have := j.isLt
  omega

theorem nonzero_petal_adj_in_group (i : Fin 5) (j : Fin 3) (hj : j ≠ 0)
    {x : V} (ha : G15.Adj (petal i j) x) : group x = i := by
  have ha' : concreteAdj (petal i j) x := ha
  rcases ha' with ⟨he,_⟩ | ⟨hm,_,_⟩
  · exact he.symm.trans (petal_group i j)
  · change (3 * i.val + j.val) % 3 = 0 at hm
    have hz : j.val = 0 := by have := j.isLt; omega
    exact (hj (Fin.ext hz)).elim

theorem two_in_each_group {S : Finset V} (hS : twiceDominating G15 S) (i : Fin 5) :
    2 ≤ (S.filter (fun v => group v = i)).card := by
  have two_of_pair {x y : V} (hx : x ∈ S) (hy : y ∈ S)
      (h1 : group x = i) (h2 : group y = i) (hne : x ≠ y) :
      2 ≤ (S.filter (fun v => group v = i)).card := by
    have hsub : ({x,y} : Finset V) ⊆ S.filter (fun v => group v = i) := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx,h1⟩
      · exact Finset.mem_filter.mpr ⟨hy,h2⟩
    simpa only [Finset.card_pair hne] using Finset.card_le_card hsub
  have missing (j : Fin 3) (hj : j ≠ 0) (hm : petal i j ∉ S) :
      2 ≤ (S.filter (fun v => group v = i)).card := by
    obtain ⟨x,hx,y,hy,hxy,hxa,hya⟩ := hS (petal i j) hm
    exact two_of_pair hx hy (nonzero_petal_adj_in_group i j hj hxa)
      (nonzero_petal_adj_in_group i j hj hya) hxy
  by_cases h1 : petal i 1 ∈ S
  · by_cases h2 : petal i 2 ∈ S
    · refine two_of_pair h1 h2 (petal_group i 1) (petal_group i 2) ?_
      intro he
      have hv := congrArg Fin.val he
      change 3 * i.val + 1 = 3 * i.val + 2 at hv
      omega
    · exact missing 2 (by decide) h2
  · exact missing 1 (by decide) h1

theorem domination_lower {S : Finset V} (hS : twiceDominating G15 S) : 10 ≤ S.card := by
  have hsplit := Finset.card_eq_sum_card_fiberwise (f := group) (s := S)
    (t := Finset.univ) (by intro _ _; exact Finset.mem_univ _)
  rw [hsplit]
  have hh : (∑ i : Fin 5, (2 : ℕ)) ≤ ∑ i : Fin 5, (S.filter (fun v => group v = i)).card :=
    Finset.sum_le_sum (fun i _ => two_in_each_group hS i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.reduceMul] using hh

theorem counterexample : Wowii.Spec.C401b.refutation := by
  intro h
  obtain ⟨S,hS,hs⟩ := h 15 G15 (by decide) graph_connected
  have hlow := domination_lower hS
  have hhigh := transmission_bound
  rw [all_triangle_frequency] at hs
  omega

end Wowii.Proofs.C401b
open Wowii.Spec.C401b
namespace Wowii.Proofs.C401b

theorem route_cost_step : ∀ r u v : V, G15.Adj u v → routeCost r v ≤ routeCost r u + 1 := by
  decide

theorem route_cost_zero (v : V) : routeCost v v = 0 := by
  simp [routeCost]

theorem route_cost_le_walk (r : V) {u v : V} (p : G15.Walk u v) :
    routeCost r v ≤ routeCost r u + p.length := by
  induction p with
  | nil => simp
  | @cons u w v ha q ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have h := route_cost_step r u w ha
    omega

theorem exact_distance (v w : V) : G15.dist v w = routeCost v w := by
  apply (distance_cert v w).antisymm
  obtain ⟨p,hp⟩ := graph_connected.exists_walk_length_eq_dist v w
  have h := route_cost_le_walk v p
  simpa only [route_cost_zero,hp,zero_add] using h

theorem route_cost_witness : (∑ w : V, routeCost 4 w) = 43 := by
  decide

theorem exact_transmission : maxTransmission G15 = 43 := by
  apply transmission_bound.antisymm
  have h := Finset.le_sup (f := transmission G15) (Finset.mem_univ (4 : V))
  change transmission G15 4 ≤ maxTransmission G15 at h
  simpa only [transmission,exact_distance,route_cost_witness] using h

def dominationWitness : Finset V := Finset.univ.filter (fun v => v.val % 3 ≠ 0)

theorem witness_domination : twiceDominating G15 dominationWitness := by
  unfold twiceDominating
  decide

theorem witness_card : dominationWitness.card = 10 := by
  decide

theorem exact_domination : (∃ S, twiceDominating G15 S ∧ S.card = 10) ∧
    ∀ S, twiceDominating G15 S → 10 ≤ S.card :=
  ⟨⟨dominationWitness,witness_domination,witness_card⟩,fun _ h => domination_lower h⟩

end Wowii.Proofs.C401b
