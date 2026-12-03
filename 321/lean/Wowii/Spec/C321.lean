import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators
namespace Wowii.Spec.C321

noncomputable def eccentricity {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Finset.univ.sup (fun w => G.dist v w)

noncomputable def transmission {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  ∑ w : Fin n, G.dist v w

noncomputable def maxTransmission {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (transmission G)

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

def minimalTD {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  totalDominating G S ∧ ∀ T ⊂ S, ¬ totalDominating G T

def wellTotalDominated {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S, minimalTD G S → ∀ T, totalDominating G T → S.card ≤ T.card

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 < n → G.Connected →
    n * maxTransmission G ≤ 3 * (∑ v : Fin n, eccentricity G v) →
    wellTotalDominated G

end Wowii.Spec.C321
