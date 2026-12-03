import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Wowii.Spec.C381

noncomputable section

def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact G.neighborFinset v

def supports {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ u ∈ neighbors G v, (neighbors G u).card = 1)

def supportNeighborhood {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  (supports G).biUnion (neighbors G)

def isolatedSupportNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact (supportNeighborhood G).filter
    (fun v => ∀ u ∈ supportNeighborhood G, ¬ G.Adj v u)

def maxSupportDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (supports G).sup (fun v => (neighbors G v).card)

def IsTotalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, ∃ u ∈ D, G.Adj v u

def totalDominationNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ D : Finset (Fin n), IsTotalDominating G D ∧ D.card = k then
    Nat.find h else 0

def statement : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)), 2 < n → T.IsTree →
    0 < (maxSupportDegree T - 1) ∧
      ((isolatedSupportNeighbors T).card : ℚ) / ((maxSupportDegree T - 1 : ℕ) : ℚ) ≤
        (totalDominationNumber T : ℚ)

end

end Wowii.Spec.C381
