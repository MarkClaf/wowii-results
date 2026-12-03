import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators
namespace Wowii.Spec.C356

noncomputable def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Adj v)

noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => (neighbors G v).card = 1)

noncomputable def internal {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ \ leaves G

noncomputable def leafDist {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  sInf (Set.range fun l : ↑(leaves G) => G.dist v l.val)

noncomputable def ecc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Finset.univ.sup (G.dist v)

noncomputable def centers {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∀ w, ecc G v ≤ ecc G w

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

noncomputable def avgLeafDist {n : ℕ} (G : SimpleGraph (Fin n)) : ℚ :=
  (∑ v ∈ internal G, (leafDist G v : ℚ)) / ((internal G).card : ℚ)

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.IsTree →
    ∀ S, totalDominating G S → ((centers G).card : ℚ) * avgLeafDist G ≤ (S.card : ℚ)

end Wowii.Spec.C356
