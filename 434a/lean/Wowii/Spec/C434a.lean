import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Wowii.Spec.C434a

noncomputable def localNeighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact W.filter (G.Adj v)

noncomputable def localDegree {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (v : Fin n) : ℕ :=
  (localNeighbors G W v).card

noncomputable def minLocalDegree {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) : ℕ :=
  if h : W.Nonempty then
    (W.image (localDegree G W)).min' (h.image (localDegree G W))
  else 0

noncomputable def szekeresWilf {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powerset).sup (minLocalDegree G)

noncomputable def maxDegreeVertices {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∀ w, localDegree G Finset.univ w ≤ localDegree G Finset.univ v)

def clique {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y

def maximalClique {n : ℕ} (G : SimpleGraph (Fin n))
    (W C : Finset (Fin n)) : Prop :=
  C ⊆ W ∧ clique G C ∧ ∀ E ⊆ W, clique G E → C ⊆ E → E = C

def pureCliques {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ C, maximalClique G W C → C.card = r + 1

def degeneracyBound {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ U ⊆ W, U.Nonempty → ∃ u ∈ U, localDegree G U u ≤ r

def independentDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  (∀ x ∈ D, ∀ y ∈ D, ¬G.Adj x y) ∧
    ∀ x, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

def pureTwoLowStatement : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)),
    ¬clique G W → degeneracyBound G W r → pureCliques G W r →
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬G.Adj x y ∧
      localDegree G W x = r ∧ localDegree G W y = r

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 < n → G.Connected →
    ∃ D, independentDominating G D ∧
      D.card ≤ (maxDegreeVertices G).card + 2 * (szekeresWilf Gᶜ / 2)

def allGraphsStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∃ D, independentDominating G D ∧
      D.card ≤ (maxDegreeVertices G).card + 2 * (szekeresWilf Gᶜ / 2)

def independentMaxStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∃ x y, G.Adj x y) →
    (∀ x ∈ maxDegreeVertices G, ∀ y ∈ maxDegreeVertices G, ¬G.Adj x y) →
    ∃ D, independentDominating G D ∧ D.card ≤ szekeresWilf Gᶜ

end Wowii.Spec.C434a
