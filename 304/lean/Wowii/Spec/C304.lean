import Wowii.Spec.C305
import Mathlib.Combinatorics.SimpleGraph.Metric

open Wowii.Spec.C305
namespace Wowii.Spec.C304

def cliqueOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

noncomputable def nonneighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)

noncomputable def localCliqueSize {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact ((nonneighbors G v).powerset.filter (cliqueOn G)).sup Finset.card

noncomputable def maxLocalClique {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (localCliqueSize G)

noncomputable def attainers {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => localCliqueSize G v = maxLocalClique G)

def conclusion {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ D, totalDominating G D ∧ 2 * D.card ≤ (attainers G).card + complementOpenMax G

def meaningfulStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected → hasNonedge G → conclusion G

def shortDistanceStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected →
    hasNonedge G → complementOpenMax G < n → conclusion G

def literalStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected → conclusion G

def zeroConventionRefutation : Prop := ¬literalStatement

end Wowii.Spec.C304
