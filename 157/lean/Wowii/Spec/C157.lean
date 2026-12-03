import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
namespace Wowii.Spec.C157

noncomputable def nbr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Adj v)

noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => (nbr G v).card = 1)

noncomputable def leafMaximum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k => ∃ T ≤ G, T.IsTree ∧ (leaves T).card = k).sup id

noncomputable def ecc {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : ℕ :=
  Finset.univ.sup (fun v => G.dist v r)

def isCenter {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  ∀ v, ecc G r ≤ ecc G v

noncomputable def outerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2 ∧
    G.dist e.1 r = ecc G r ∧ G.dist e.2 r = ecc G r

noncomputable def maximumOuterEdges {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (isCenter G)).sup fun r => (outerEdges G r).card

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    ((leaves G).card : ℝ) + Real.sqrt (2 * (maximumOuterEdges G : ℝ)) ≤ (leafMaximum G : ℝ)

end Wowii.Spec.C157
