import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

open scoped BigOperators
namespace Wowii.Spec.C241

noncomputable def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Adj v)

noncomputable def degreeTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (neighbors G v).card = 2)

noncomputable def closedNeighborhood {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ A ∨ ∃ s ∈ A, G.Adj v s)

noncomputable def componentCount {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ℕ := Nat.card (G.induce (↑(closedNeighborhood G A) : Set (Fin n))).ConnectedComponent

noncomputable def ecc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Finset.univ.sup (G.dist v)

noncomputable def centers {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∀ w, ecc G v ≤ ecc G w)

noncomputable def nonzeroCenterPairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) :=
  ((centers G) ×ˢ (centers G)).filter (fun p => G.dist p.1 p.2 ≠ 0)

noncomputable def centerAverage {n : ℕ} (G : SimpleGraph (Fin n)) : ℚ :=
  (∑ p ∈ nonzeroCenterPairs G, (G.dist p.1 p.2 : ℚ)) / (nonzeroCenterPairs G).card

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, ∃ d ∈ D, G.Adj v d

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree →
    ∀ D, totalDominating G D →
      ⌊(componentCount G (degreeTwo G) : ℚ) + centerAverage G⌋ ≤ (D.card : ℤ)

def rationalStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree →
    ∀ D, totalDominating G D →
      (componentCount G (degreeTwo G) : ℚ) + centerAverage G ≤ (D.card : ℚ)

def strongStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
    ∀ A D, totalDominating G D → componentCount G A + 1 ≤ D.card

end Wowii.Spec.C241
