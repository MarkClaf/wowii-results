import Mathlib

namespace Wowii.Spec.C111

open scoped BigOperators

variable {V : Type*} [Fintype V]

def IndependentOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ¬ G.Adj x y

noncomputable def independenceOn (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (S.powerset.filter (IndependentOn G)).sup Finset.card

noncomputable def independence (G : SimpleGraph V) : ℕ :=
  independenceOn G Finset.univ

noncomputable def neighbors (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj v)

noncomputable def degree (G : SimpleGraph V) (v : V) : ℕ :=
  (neighbors G v).card

noncomputable def localIndependence (G : SimpleGraph V) (v : V) : ℕ :=
  independenceOn G (neighbors G v)

noncomputable def avgLocalIndependence (G : SimpleGraph V) : ℚ :=
  (∑ v, (localIndependence G v : ℚ)) / Fintype.card V

noncomputable def maxDegreeSet (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter fun s => ∀ v, degree G v ≤ degree G s

noncomputable def neighborhood (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ s ∈ S, G.Adj s v

noncomputable def m (G : SimpleGraph V) : ℕ :=
  (neighborhood Gᶜ (maxDegreeSet Gᶜ)).card

noncomputable def product (G : SimpleGraph V) : ℚ :=
  (m G : ℚ) * (avgLocalIndependence G - 1)

def statement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.Connected → (independence G : ℤ) ≤ ⌈1 + product G⌉

def strongStatement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.Connected → 2 ≤ independence G →
    ((independence G : ℚ) - 1)^2 / independence G ≤ product G

def sharpStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ G : SimpleGraph (Fin a × Bool),
    G.Connected ∧ independence G = a ∧ product G = ((a : ℚ) - 1)^2 / a

end Wowii.Spec.C111
