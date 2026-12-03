import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Wowii.Spec.C401b

def twiceDominating {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, v ∉ S →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj v x ∧ G.Adj v y

def trianglePairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2)

def trianglesAt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : ℕ := (trianglePairs G v).card

def maxTriangleFrequency {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun v => trianglesAt G v = Finset.univ.sup (trianglesAt G))).card

noncomputable def transmission {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  ∑ w, G.dist v w

noncomputable def maxTransmission {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (transmission G)

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 < n → G.Connected →
    ∃ S, twiceDominating G S ∧ S.card ≤ (3 * maxTransmission G) / maxTriangleFrequency G

def refutation : Prop := ¬ statement

end Wowii.Spec.C401b
