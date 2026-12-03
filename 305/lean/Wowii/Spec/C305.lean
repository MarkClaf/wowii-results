import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace Wowii.Spec.C305

noncomputable def edgeOpen {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun z => G.Adj x z ∨ G.Adj y z)

noncomputable def complementOpenMax {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => Gᶜ.Adj p.1 p.2)).sup
    (fun p => (edgeOpen Gᶜ p.1 p.2).card)

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, ∃ d ∈ D, G.Adj v d

def hasNonedge {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y

def commonCondition {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

def meaningfulStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected → hasNonedge G →
    ∃ D, totalDominating G D ∧ D.card ≤ (2 * complementOpenMax G + 2) / 3

def diameterTwoStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected → hasNonedge G → commonCondition G →
    ∃ D, totalDominating G D ∧ D.card ≤ (2 * complementOpenMax G + 2) / 3

def strongStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected → hasNonedge G → commonCondition G →
    ∃ D, totalDominating G D ∧ D.card ≤ complementOpenMax G / 2 + 1

def literalStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected →
    ∃ D, totalDominating G D ∧ D.card ≤ (2 * complementOpenMax G + 2) / 3

def zeroConventionRefutation : Prop := ¬ literalStatement

def classicStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected →
    ∃ D, totalDominating G D ∧ 3 * D.card ≤ 2 * n

end Wowii.Spec.C305
