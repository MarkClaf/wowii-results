import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators
namespace Wowii.Spec.C342344

noncomputable def nbr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Adj v)

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (nbr G v).card

noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => degree G v = 1)

noncomputable def support {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ l ∈ leaves G, G.Adj v l)

noncomputable def isolatedSupport {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact (support G).filter (fun v => ∀ w ∈ support G, ¬ G.Adj v w)

noncomputable def annihilation {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (fun S : Finset (Fin n) =>
    2 * (∑ v ∈ S, degree G v) ≤ ∑ v : Fin n, degree G v)).sup Finset.card

noncomputable def fragment {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  support G ∪ leaves G

noncomputable def componentCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card (G.induce (↑(fragment G) : Set (Fin n))).ConnectedComponent

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

def statement342 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.IsTree →
    ∃ D, totalDominating G D ∧ D.card ≤
      annihilation Gᶜ + ((isolatedSupport G).card + 1) / 2

def statement344 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.IsTree →
    ∃ D, totalDominating G D ∧ D.card ≤ annihilation Gᶜ + componentCount G - 1

end Wowii.Spec.C342344
