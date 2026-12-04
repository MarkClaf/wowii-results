import Wowii.Spec.C186

namespace Wowii.Proofs.C186.WitnessDraft

def listedEdges : Finset (Fin 8 × Fin 8) :=
  {(0,3), (0,4), (0,6), (0,7), (1,4), (1,5), (2,3), (2,5), (2,6), (3,7), (4,6)}

def witness : SimpleGraph (Fin 8) where
  Adj x y := x ≠ y ∧ ((x,y) ∈ listedEdges ∨ (y,x) ∈ listedEdges)
  symm := fun {_ _} h => ⟨h.1.symm,h.2.symm⟩
  loopless := fun _ h => h.1 rfl

instance witnessDecidable : DecidableRel witness.Adj := by
  intro a b
  change Decidable (a ≠ b ∧ ((a,b) ∈ listedEdges ∨ (b,a) ∈ listedEdges))
  infer_instance

def metricTable : Fin 8 → Fin 8 → ℕ :=
  ![![0, 2, 2, 1, 1, 3, 1, 1],
    ![2, 0, 2, 3, 1, 1, 2, 3],
    ![2, 2, 0, 1, 2, 1, 1, 2],
    ![1, 3, 1, 0, 2, 2, 2, 1],
    ![1, 1, 2, 2, 0, 2, 1, 2],
    ![3, 1, 1, 2, 2, 0, 2, 3],
    ![1, 2, 1, 2, 1, 2, 0, 2],
    ![1, 3, 2, 1, 2, 3, 2, 0]]


end Wowii.Proofs.C186.WitnessDraft

namespace Wowii.Proofs.C186.WitnessDraft
open Classical

def withinL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    : ℕ → Fin n → Fin n → Bool
  | 0, x, y => decide (x=y)
  | k+1, x, y => decide (x=y) || (List.finRange n).any (fun z =>
      decide (G.Adj x z) && withinL G k z y)

theorem withinL_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (x y : Fin n) :
    withinL G k x y = true ↔ ∃ p : G.Walk x y, p.length ≤ k := by
  induction k generalizing x y with
  | zero =>
    constructor
    · intro h
      simp only [withinL, decide_eq_true_eq] at h
      subst y
      exact ⟨.nil,by simp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => simp [withinL]
      | cons h p =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
  | succ k ih =>
    simp only [withinL, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true, ih]
    constructor
    · rintro (rfl | ⟨z,hxz,p,hp⟩)
      · exact ⟨.nil,by simp⟩
      · exact ⟨.cons hxz p,by simpa using Nat.succ_le_succ hp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | cons h p =>
        exact Or.inr ⟨_,h,p,by simpa using hp⟩

-- Intended numerical checks: exact listed distances by a walk bound at d
-- and (when d>0) a failed bounded walk search at d−1.
-- The final proof must derive distances from withinL_spec; a lookup table alone does not certify them.
end Wowii.Proofs.C186.WitnessDraft


namespace Wowii.Proofs.C186.WitnessDraft

theorem known_short : ∀ x y : Fin 8, withinL witness (metricTable x y) x y = true := by decide

theorem known_lower : ∀ x y : Fin 8, metricTable x y = 0 ∨
    withinL witness (metricTable x y - 1) x y = false := by decide

theorem connected : witness.Connected :=
  ⟨fun x y => by
    obtain ⟨p, _⟩ := (withinL_spec witness _ x y).mp (known_short x y)
    exact ⟨p⟩⟩

theorem distance (x y : Fin 8) : witness.dist x y = metricTable x y := by
  obtain ⟨p, hp⟩ := (withinL_spec witness _ x y).mp (known_short x y)
  have upper := (witness.dist_le p).trans hp
  rcases known_lower x y with h | h
  · omega
  · by_contra hne
    obtain ⟨q, hq⟩ := connected.exists_walk_length_eq_dist x y
    have hlen : q.length ≤ metricTable x y - 1 := by omega
    have hh := (withinL_spec witness _ x y).mpr ⟨q,hlen⟩
    simp [h] at hh

end Wowii.Proofs.C186.WitnessDraft
namespace Wowii.Proofs.C186.WitnessDraft
open Wowii.Spec.C186

def witnessSq : SimpleGraph (Fin 8) where
  Adj x y := x ≠ y ∧ metricTable x y ≤ 2
  symm := fun {x y} h => ⟨h.1.symm, by rw [← distance y x, witness.dist_comm, distance]; exact h.2⟩
  loopless := fun _ h => h.1 rfl

instance : DecidableRel witnessSq.Adj := by
  intro x y
  change Decidable (x ≠ y ∧ metricTable x y ≤ 2)
  infer_instance

theorem square_eq : square witness = witnessSq := by
  ext x y
  change (x ≠ y ∧ witness.dist x y ≤ 2) ↔ (x ≠ y ∧ metricTable x y ≤ 2)
  rw [distance]

def squareMetric (x y : Fin 8) : ℕ := if x = y then 0 else if metricTable x y ≤ 2 then 1 else 2

theorem square_short : ∀ x y : Fin 8, withinL witnessSq (squareMetric x y) x y = true := by decide

theorem square_lower : ∀ x y : Fin 8, squareMetric x y = 0 ∨
    withinL witnessSq (squareMetric x y - 1) x y = false := by decide

theorem sq_connected : witnessSq.Connected :=
  ⟨fun x y => by
    obtain ⟨p, _⟩ := (withinL_spec witnessSq _ x y).mp (square_short x y)
    exact ⟨p⟩⟩

theorem sq_distance (x y : Fin 8) : witnessSq.dist x y = squareMetric x y := by
  obtain ⟨p, hp⟩ := (withinL_spec witnessSq _ x y).mp (square_short x y)
  have upper := (witnessSq.dist_le p).trans hp
  rcases square_lower x y with h | h
  · omega
  · by_contra hne
    obtain ⟨q, hq⟩ := sq_connected.exists_walk_length_eq_dist x y
    have hlen : q.length ≤ squareMetric x y - 1 := by omega
    have hh := (withinL_spec witnessSq _ x y).mpr ⟨q,hlen⟩
    simp [h] at hh

def givenCenter : Finset (Fin 8) := {2,4,6}

def sqEccTable (v : Fin 8) := (Finset.univ : Finset (Fin 8)).sup (squareMetric v)

theorem center_eq : center (square witness) = givenCenter := by
  have hE (v : Fin 8) : ecc (square witness) v = sqEccTable v := by
    rw [square_eq]
    exact congrArg (fun f : Fin 8 → ℕ => (Finset.univ : Finset (Fin 8)).sup f)
      (funext (sq_distance v))
  have hC : ∀ v : Fin 8, (∀ w, sqEccTable v ≤ sqEccTable w) ↔ v ∈ givenCenter := by decide
  ext v
  simp only [center, Finset.mem_filter, Finset.mem_univ, true_and, hE]
  exact hC v

theorem openUnion_eq : openUnion witness givenCenter = ({0,1,2,3,4,5,6} : Finset (Fin 8)) := by
  have h : ∀ v : Fin 8, (∃ w : Fin 8, w ∈ givenCenter ∧ witness.Adj w v) ↔
      v ∈ ({0,1,2,3,4,5,6} : Finset (Fin 8)) := by decide
  ext v
  simpa only [openUnion, Finset.mem_filter, Finset.mem_univ, true_and] using h v

theorem givenCenter_ne : givenCenter.Nonempty := ⟨2, by decide⟩

theorem setEcc_eq : setEcc witness givenCenter = 2 := by
  have hne : givenCenter.Nonempty := givenCenter_ne
  unfold setEcc
  rw [dif_pos hne]
  have ht : (fun x : Fin 8 => (givenCenter.image (witness.dist x)).min' (hne.image _)) =
      (fun x : Fin 8 => (givenCenter.image (metricTable x)).min' (hne.image _)) := by
    funext x
    have hdist : witness.dist x = metricTable x := funext (distance x)
    exact congrArg (fun f : Fin 8 → ℕ => (givenCenter.image f).min' (hne.image f)) hdist
  rw [ht]
  exact (by decide : (Finset.univ : Finset (Fin 8)).sup
    (fun x => (givenCenter.image (metricTable x)).min' (givenCenter_ne.image _)) = 2)

theorem rhs_eq : rhs witness = 11 := by
  unfold rhs
  dsimp only
  rw [center_eq, openUnion_eq, setEcc_eq]
  decide

end Wowii.Proofs.C186.WitnessDraft
namespace Wowii.Proofs.C186.WitnessDraft

abbrev V := Fin 8

def BadSmall (S : Finset V) : Prop :=
  (∀ x, x ∈ S ∨ ∃ y, y ∈ S ∧ witness.Adj y x) →
  ∃ x, x ∈ S ∧ (∃ y, y ∈ S ∧ x ≠ y) ∧ ∀ z, z ∈ S → ¬ witness.Adj x z

instance (S : Finset V) : Decidable (BadSmall S) := by unfold BadSmall; infer_instance

theorem small_triples (a : V) : ∀ b c : V, BadSmall {a,b,c} := by
  fin_cases a <;> decide

theorem zero_not_cover : ¬ (∀ x : V, x ∈ (∅ : Finset V) ∨
    ∃ y, y ∈ (∅ : Finset V) ∧ witness.Adj y x) := by decide

def cycleVertices : Fin 3 → Finset V := ![{0,4,6}, {0,3,7}, {1,4,6,2,5}]

theorem cycle_after_delete : ∀ a : V, ∃ i : Fin 3, a ∉ cycleVertices i := by decide

theorem three_representation {S : Finset V} (hne : S.Nonempty) (h : S.card ≤ 3) :
    ∃ a b c : V, S = {a,b,c} := by
  obtain ⟨a,ha⟩ := hne
  have hc := Finset.card_erase_of_mem ha
  by_cases hne' : (S.erase a).Nonempty
  · obtain ⟨b,hb⟩ := hne'
    have hbS := Finset.mem_of_mem_erase hb
    have hcc := Finset.card_erase_of_mem hb
    by_cases hne'' : ((S.erase a).erase b).Nonempty
    · have heq : ((S.erase a).erase b).card = 1 := by
        have hp := Finset.card_pos.mpr hne''
        omega
      obtain ⟨c,he⟩ := Finset.card_eq_one.mp heq
      refine ⟨a,b,c,?_⟩
      rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, he]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne''
      refine ⟨a,b,b,?_⟩
      rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, he]
      simp
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne'
    refine ⟨a,a,a,?_⟩
    rw [← Finset.insert_erase ha, he]
    simp

theorem at_most_one_excluded (S : Finset V) (h : 6 < S.card) :
    ∃ a : V, Finset.univ.erase a ⊆ S := by
  classical
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hsmall : (Finset.univ \ S).card ≤ 1 := by omega
  by_cases hp : (Finset.univ \ S).Nonempty
  · have h1 : (Finset.univ \ S).card = 1 := by have := Finset.card_pos.mpr hp; omega
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
    refine ⟨a,?_⟩
    intro x hx
    by_contra hn
    have hh : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
    rw [ha] at hh
    exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp hh)
  · refine ⟨0,?_⟩
    intro x hx
    by_contra hn
    exact hp ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩⟩

end Wowii.Proofs.C186.WitnessDraft
namespace Wowii.Proofs.C186.Foundation
open Wowii.Spec.C186
variable {V : Type*} [Fintype V] [DecidableEq V]
def Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (↑S : Set V)).Connected

def Covered (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ ∃ y ∈ S, G.Adj y x
omit [Fintype V] [DecidableEq V] in
theorem crossing_walk {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (P : V → Prop)
    (hx : P x) (hy : ¬P y) : ∃ a b, P a ∧ ¬P b ∧ G.Adj a b := by
  classical
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c he q ih =>
    by_cases hb : P b
    · exact ih hb hy
    · exact ⟨a,b,hx,hb,he⟩

omit [Fintype V] [DecidableEq V] in
theorem crossing {G : SimpleGraph V} {x y : V} (p : G.Reachable x y) (P : V → Prop)
    (hx : P x) (hy : ¬P y) : ∃ a b, P a ∧ ¬P b ∧ G.Adj a b := by
  obtain ⟨w⟩ := p
  exact crossing_walk w P hx hy

omit [DecidableEq V] in
theorem only_neighbor_degree_one {G : SimpleGraph V} {x y z : V}
    (hx : degreeOn G Finset.univ x = 1) (hy : G.Adj x y) (hz : G.Adj x z) :
    y = z := by
  classical
  unfold degreeOn at hx
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hx
  have hym : y ∈ Finset.univ.filter (G.Adj x) := by simp [hy]
  have hzm : z ∈ Finset.univ.filter (G.Adj x) := by simp [hz]
  rw [ha] at hym hzm
  exact (Finset.mem_singleton.mp hym).trans (Finset.mem_singleton.mp hzm).symm

omit [DecidableEq V] in
theorem adjacent_leaves_order_le_two {G : SimpleGraph V} (hG : G.Connected) {a b : V}
    (hab : G.Adj a b) (ha : degreeOn G Finset.univ a = 1)
    (hb : degreeOn G Finset.univ b = 1) : Fintype.card V ≤ 2 := by
  classical
  have h : ∀ x : V, x = a ∨ x = b := by
    intro x
    by_contra hn
    obtain ⟨y,z,hy,hz,he⟩ := crossing (hG.preconnected a x) (fun t => t = a ∨ t = b)
      (Or.inl rfl) hn
    rcases hy with rfl | rfl
    · exact hz (Or.inr (only_neighbor_degree_one ha he hab))
    · exact hz (Or.inl (only_neighbor_degree_one hb he hab.symm))
  have hsub : (Finset.univ : Finset V) ⊆ {a,b} := fun x _ => by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h x
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_univ,Finset.card_pair hab.ne] using hc

omit [Fintype V] [DecidableEq V] in
theorem lift_reachable {G : SimpleGraph V} {S : Finset V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (hb : b ∈ S) (hS : ∀ x ∈ p.support, x ∈ S) :
    (G.induce (↑S : Set V)).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons y z w he q ih =>
    have hz : z ∈ S := hS z (by simp [SimpleGraph.Walk.support_cons])
    have hq (x : V) (hx : x ∈ q.support) : x ∈ S :=
      hS x (by simp [SimpleGraph.Walk.support_cons,hx])
    have hz' : (G.induce (↑S : Set V)).Adj ⟨y,ha⟩ ⟨z,hz⟩ := he
    exact hz'.reachable.trans (ih hz hb hq)

omit [DecidableEq V] in
theorem interior_has_two_neighbors {G : SimpleGraph V} {a b x : V} {p : G.Walk a b}
    (hp : p.IsPath) (hx : x ∈ p.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    degreeOn G Finset.univ x ≠ 1 := by
  obtain ⟨i,hi,hib⟩ := p.mem_support_iff_exists_getVert.mp hx
  have hii : i ≠ 0 := by
    intro h
    subst i
    exact hxa (by simpa using hi.symm)
  have hij : i < p.length := by
    by_contra hn
    have he : i = p.length := by omega
    rw [he, SimpleGraph.Walk.getVert_length] at hi
    exact hxb hi.symm
  have hai : i - 1 + 1 = i := by omega
  have h₁ := p.adj_getVert_succ (i := i-1) (by omega : i-1 < p.length)
  have h₂ := p.adj_getVert_succ (i := i) hij
  rw [hai,hi] at h₁
  rw [hi] at h₂
  intro hdeg
  have hEq := only_neighbor_degree_one hdeg h₁.symm h₂
  have hIdx := hp.getVert_injOn
    (show i-1 ≤ p.length from by omega) (show i+1 ≤ p.length from by omega) hEq
  omega

noncomputable def internals (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => degreeOn G Finset.univ x ≠ 1)

omit [DecidableEq V] in
theorem mem_internals {G : SimpleGraph V} {x : V} :
    x ∈ internals G ↔ degreeOn G Finset.univ x ≠ 1 := by
  classical
  simp [internals]

omit [DecidableEq V] in
theorem internals_connected_dominating {G : SimpleGraph V} (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    Conn G (internals G) ∧ (∀ x, Covered G (internals G) x) := by
  classical
  have hCov (x : V) : Covered G (internals G) x := by
    by_cases hx : x ∈ internals G
    · exact Or.inl hx
    have hd : degreeOn G Finset.univ x = 1 := by simpa [mem_internals] using hx
    obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x
    obtain ⟨p⟩ := hG.preconnected x y
    obtain ⟨z,hz,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hy.symm p
    have hzd : degreeOn G Finset.univ z ≠ 1 := by
      intro h
      have hh := adjacent_leaves_order_le_two hG hz hd h
      omega
    exact Or.inr ⟨z,mem_internals.mpr hzd,hz.symm⟩
  obtain ⟨a⟩ := hG.nonempty
  have hne : (internals G).Nonempty := by
    rcases hCov a with h | ⟨b,hb,_⟩
    · exact ⟨a,h⟩
    · exact ⟨b,hb⟩
  refine ⟨(SimpleGraph.connected_iff _).mpr ⟨?_,?_⟩,hCov⟩
  · intro u v
    obtain ⟨p,hp⟩ := hG.exists_isPath u.val v.val
    apply lift_reachable p u.property v.property
    intro x hx
    by_cases hu : x = u.val
    · exact hu.symm ▸ u.property
    by_cases hv : x = v.val
    · exact hv.symm ▸ v.property
    exact mem_internals.mpr (interior_has_two_neighbors hp hx hu hv)
  · obtain ⟨x,hx⟩ := hne
    exact ⟨⟨x,hx⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem conn_graph_mono {G T : SimpleGraph V} {D : Finset V}
    (hTG : T ≤ G) (hD : Conn T D) : Conn G D := by
  let f : T.induce (↑D : Set V) →g G.induce (↑D : Set V) :=
    ⟨id,fun h => hTG h⟩
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun x y => (hD.preconnected x y).map f,hD.nonempty⟩

omit [DecidableEq V] in
theorem internals_card {G : SimpleGraph V} :
    (internals G).card + leafCount G = Fintype.card V := by
  classical
  unfold internals leafCount
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset V)) (p := fun x => degreeOn G Finset.univ x = 1)
  simpa [Nat.add_comm] using h

omit [DecidableEq V] in
theorem spanning_tree_gives_domination {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) :
    ∃ D, Conn G D ∧ (∀ x, Covered G D x) ∧ D.card + leafCount T = Fintype.card V := by
  obtain ⟨hD,hCov⟩ := internals_connected_dominating hT.isConnected hn
  refine ⟨internals T,conn_graph_mono hTG hD,?_,internals_card⟩
  intro x
  rcases hCov x with h | ⟨y,hy,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨y,hy,hTG he⟩

omit [DecidableEq V] in
theorem leafMax_attained {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = leafMax G := by
  classical
  let S := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k)
  obtain ⟨T,hTG,hTree⟩ := hG.exists_isTree_le
  have hBound : leafCount T ≤ Fintype.card V := by
    unfold leafCount
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset V))
      (p := fun v => degreeOn T Finset.univ v = 1)
  have hMem : leafCount T ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),T,hTG,hTree,rfl⟩
  obtain ⟨k,hk,hEq⟩ := Finset.exists_mem_eq_sup S ⟨_,hMem⟩ id
  obtain ⟨T',hT'G,hT',hT'count⟩ := (Finset.mem_filter.mp hk).2
  exact ⟨T',hT'G,hT',hT'count.trans hEq.symm⟩

omit [DecidableEq V] in
theorem optimal_leaf_tree_gives_domination {G : SimpleGraph V} (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    ∃ D, Conn G D ∧ (∀ x, Covered G D x) ∧ D.card + leafMax G = Fintype.card V := by
  obtain ⟨T,hTG,hT,hEq⟩ := leafMax_attained hG
  rw [← hEq]
  exact spanning_tree_gives_domination hTG hT hn

end Wowii.Proofs.C186.Foundation
namespace Wowii.Proofs.C186.WitnessDraft

open Wowii.Spec.C186
open Wowii.Proofs.C186.Foundation

theorem leaf_upper : leafMax witness ≤ 4 := by
  obtain ⟨D,hConn,hCover,hCard⟩ := optimal_leaf_tree_gives_domination connected (by decide)
  rw [Fintype.card_fin] at hCard
  by_contra hn
  have hSmall : D.card ≤ 3 := by omega
  obtain ⟨a,b,c,rfl⟩ := three_representation (by
    obtain ⟨x⟩ := hConn.nonempty
    exact ⟨x.val,x.property⟩) hSmall
  obtain ⟨x,hx,⟨y,hy,hxy⟩,hisol⟩ := small_triples a b c hCover
  obtain ⟨p⟩ := hConn.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨z,hxz,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne
    (show (⟨x,hx⟩ : (↑({a,b,c} : Finset V) : Set V)) ≠ ⟨y,hy⟩ from
     fun e => hxy (congrArg Subtype.val e)) p
  exact hisol z.val z.property hxz

def chosenTreeEdges : Finset (V × V) :=
  {(0,3), (0,4), (0,6), (0,7), (1,4), (2,5), (2,6)}

def chosenTree : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x,y) ∈ chosenTreeEdges ∨ (y,x) ∈ chosenTreeEdges)
  symm := fun {_ _} h => ⟨h.1.symm,h.2.symm⟩
  loopless := fun _ h => h.1 rfl

instance : DecidableRel chosenTree.Adj := by
  intro x y
  change Decidable (x ≠ y ∧ ((x,y) ∈ chosenTreeEdges ∨ (y,x) ∈ chosenTreeEdges))
  infer_instance

def chosenTreeDegree (x : V) : ℕ :=
  ((Finset.univ : Finset V).filter (chosenTree.Adj x)).card

theorem degree_eq (x : V) : chosenTreeDegree x = chosenTree.degree x := by
  simp only [chosenTreeDegree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

theorem chosen_tree : chosenTree.IsTree := by
  have hwalk : ∀ x : V, withinL chosenTree 4 x 0 = true := by decide
  have hreach (x : V) : chosenTree.Reachable x 0 := by
    obtain ⟨p,_⟩ := (withinL_spec chosenTree 4 x 0).mp (hwalk x)
    exact ⟨p⟩
  have hc : chosenTree.Connected := ⟨fun x y => (hreach x).trans (hreach y).symm⟩
  have hsum : (∑ x, chosenTreeDegree x) = 14 := by decide
  simp_rw [degree_eq] at hsum
  rw [chosenTree.sum_degrees_eq_twice_card_edges] at hsum
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hc,?_⟩
  simp only [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,Fintype.card_fin]
  omega

theorem chosenTree_leaves_computable :
    ((Finset.univ : Finset V).filter (fun x => chosenTreeDegree x = 1)).card = 4 := by decide

theorem chosenTree_leaves : leafCount chosenTree = 4 := by
  calc
    leafCount chosenTree = ((Finset.univ : Finset V).filter (fun x => chosenTreeDegree x = 1)).card := by
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, degreeOn, chosenTreeDegree]
      let P := chosenTree.Adj x
      have he : (@Finset.filter V P (fun a => Classical.propDecidable (P a)) Finset.univ) =
          (@Finset.filter V P (fun a => instDecidableRelVAdjChosenTree x a) Finset.univ) := by
        ext y
        simp
      exact Iff.of_eq (congrArg (fun S : Finset V => S.card = 1) he)
    _ = 4 := chosenTree_leaves_computable

theorem chosenEdges_subset : chosenTreeEdges ⊆ listedEdges := by decide

theorem chosenTree_le : chosenTree ≤ witness := by
  intro x y h
  exact ⟨h.1,h.2.imp (fun e => chosenEdges_subset e) (fun e => chosenEdges_subset e)⟩

theorem lower_of_tree {W : Type*} [Fintype W] {G T : SimpleGraph W}
    (hT : T ≤ G) (ht : T.IsTree) : leafCount T ≤ leafMax G := by
  classical
  have hb : leafCount T ≤ Fintype.card W := by
    unfold leafCount
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset W))
      (p := fun v => degreeOn T Finset.univ v = 1)
  apply Finset.le_sup (f := id) (b := leafCount T)
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (by omega),T,hT,ht,rfl⟩

theorem leaf_lower : 4 ≤ leafMax witness := by
  rw [← chosenTree_leaves]
  exact lower_of_tree chosenTree_le chosen_tree

theorem leaf_exact : leafMax witness = 4 := Nat.le_antisymm leaf_upper leaf_lower

end Wowii.Proofs.C186.WitnessDraft
namespace Wowii.Proofs.C186.WitnessDraft
open Wowii.Spec.C186

def ColorOK (S : Finset V) (c : V → Bool) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → witness.Adj x y → c x ≠ c y

theorem to_twoColor (S : Finset V) (h : (witness.induce (↑S : Set V)).IsBipartite) :
    ∃ c : V → Bool, ColorOK S c := by
  classical
  obtain ⟨c⟩ := h
  let color (v : V) := if hv : v ∈ S then finTwoEquiv (c ⟨v,hv⟩) else false
  refine ⟨color,?_⟩
  intro x y hx hy he
  have hs : (witness.induce (↑S : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ := he
  simpa [color,hx,hy] using (fun h => c.valid hs (finTwoEquiv.injective h) :
    finTwoEquiv (c ⟨x,hx⟩) ≠ finTwoEquiv (c ⟨y,hy⟩))

theorem no_odd_cycle_color (S : Finset V) (c : V → Bool) (hc : ColorOK S c)
    (i : Fin 3) (hi : cycleVertices i ⊆ S) : False := by
  have tri : ∀ a b c : Bool, a ≠ b → b ≠ c → c ≠ a → False := by decide
  have penta : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
    intro a b c d e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all
  fin_cases i
  · exact tri _ _ _ (hc (hi (by decide : 0 ∈ cycleVertices 0)) (hi (by decide : 4 ∈ cycleVertices 0)) (by decide))
           (hc (hi (by decide : 4 ∈ cycleVertices 0)) (hi (by decide : 6 ∈ cycleVertices 0)) (by decide))
           (hc (hi (by decide : 6 ∈ cycleVertices 0)) (hi (by decide : 0 ∈ cycleVertices 0)) (by decide))
  · exact tri _ _ _ (hc (hi (by decide : 0 ∈ cycleVertices 1)) (hi (by decide : 3 ∈ cycleVertices 1)) (by decide))
           (hc (hi (by decide : 3 ∈ cycleVertices 1)) (hi (by decide : 7 ∈ cycleVertices 1)) (by decide))
           (hc (hi (by decide : 7 ∈ cycleVertices 1)) (hi (by decide : 0 ∈ cycleVertices 1)) (by decide))
  · exact penta _ _ _ _ _
           (hc (hi (by decide : 1 ∈ cycleVertices 2)) (hi (by decide : 4 ∈ cycleVertices 2)) (by decide))
           (hc (hi (by decide : 4 ∈ cycleVertices 2)) (hi (by decide : 6 ∈ cycleVertices 2)) (by decide))
           (hc (hi (by decide : 6 ∈ cycleVertices 2)) (hi (by decide : 2 ∈ cycleVertices 2)) (by decide))
           (hc (hi (by decide : 2 ∈ cycleVertices 2)) (hi (by decide : 5 ∈ cycleVertices 2)) (by decide))
           (hc (hi (by decide : 5 ∈ cycleVertices 2)) (hi (by decide : 1 ∈ cycleVertices 2)) (by decide))

theorem bip_upper : bipMax witness ≤ 6 := by
  classical
  unfold bipMax
  apply Finset.sup_le
  intro S hS
  by_contra! h
  have hb := (Finset.mem_filter.mp hS).2
  obtain ⟨c,hc⟩ := to_twoColor S hb
  obtain ⟨a,ha⟩ := at_most_one_excluded S h
  obtain ⟨i,hi⟩ := cycle_after_delete a
  refine no_odd_cycle_color S c hc i ?_
  intro x hx
  apply ha
  exact Finset.mem_erase.mpr ⟨fun hxa => hi (hxa ▸ hx), Finset.mem_univ _⟩

def bipWitness : Finset V := {1,2,3,5,6,7}
def bipColor (x : V) : Bool := decide (x ∈ ({1,2,7} : Finset V))

theorem bip_lower : 6 ≤ bipMax witness := by
  have hc : ∀ x y : V, x ∈ bipWitness → y ∈ bipWitness → witness.Adj x y →
      bipColor x ≠ bipColor y := by decide
  have hb : (witness.induce (↑bipWitness : Set V)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun x => finTwoEquiv.symm (bipColor x.val)) ?_⟩
    intro x y he
    exact fun h => hc x.val y.val x.property y.property he (finTwoEquiv.symm.injective h)
  have hle : bipWitness.card ≤ bipMax witness := by
    classical
    unfold bipMax
    apply Finset.le_sup (f := Finset.card)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hb⟩
  exact (by decide : 6 = bipWitness.card) ▸ hle

theorem bip_exact : bipMax witness = 6 := Nat.le_antisymm bip_upper bip_lower

end Wowii.Proofs.C186.WitnessDraft

namespace Wowii.Proofs.C186
open Wowii.Spec.C186
open WitnessDraft

theorem verified : refutation := by
  intro h
  have h0 := h (Fin 8) witness (by decide) connected
  rw [rhs_eq, leaf_exact, bip_exact] at h0
  omega

end Wowii.Proofs.C186
