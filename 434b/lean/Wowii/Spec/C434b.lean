import Wowii.Spec.C434a
import Mathlib.Combinatorics.SimpleGraph.Metric

open Wowii.Spec.C434a
namespace Wowii.Spec.C434b

noncomputable def maxDegreeInducedMinDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  minLocalDegree G (maxDegreeVertices G)

noncomputable def graphDiameter {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (fun v => Finset.univ.sup (G.dist v))

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 < n → G.Connected →
    (∃ D, independentDominating G D ∧
      D.card ≤ maxDegreeInducedMinDegree G + 1 + szekeresWilf Gᶜ) ∧
    (2 < graphDiameter G →
      ∃ D, independentDominating G D ∧
        D.card ≤ maxDegreeInducedMinDegree G + szekeresWilf Gᶜ)

def strongStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∃ x y, G.Adj x y) →
    ∃ D, independentDominating G D ∧
      D.card ≤ szekeresWilf Gᶜ + min 1 (maxDegreeInducedMinDegree G)

end Wowii.Spec.C434b
