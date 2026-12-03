import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace Wowii.Spec.C446

noncomputable def neighborsIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) := by
  classical
  exact S.filter (G.Adj v)

noncomputable def nbr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  neighborsIn G Finset.univ v

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (nbr G v).card

noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => degree G v = 1)

noncomputable def support {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ w ∈ leaves G, G.Adj v w)

noncomputable def minDegreeVertices {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∀ w, degree G v ≤ degree G w)

noncomputable def privateNeighborCount {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun v => (neighborsIn G S v).card = 1)).card

noncomputable def supportAtLeast {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => k ≤ (neighborsIn G (leaves G) v).card)

def kIndependent {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (I : Finset (Fin n)) : Prop :=
  ∀ v ∈ I, (neighborsIn G I v).card ≤ k - 1

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 < n → G.Connected →
    ∀ I, kIndependent G 2 I →
      I.card ≤ privateNeighborCount G (minDegreeVertices G) +
        ((Finset.univ : Finset (Fin n)) \ support G).card

def strongStatement : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), 3 < n → 0 < k → G.Connected →
    ∀ I, kIndependent G k I →
      I.card ≤ n - (supportAtLeast G k).card

def unrestrictedStatement : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ k →
    ∀ I, kIndependent G k I →
      I.card ≤ n - (supportAtLeast G k).card

end Wowii.Spec.C446
