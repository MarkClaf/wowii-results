import Mathlib

namespace Wowii.Spec.C392b
open Classical

noncomputable def neighborsIn {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter (G.Adj v)

noncomputable def minimumVertices {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.degree v = G.minDegree)

noncomputable def degreeTwoVertices {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.degree v = 2)

noncomputable def oneDegreeTwoNeighbor {n : ℕ}
    (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (neighborsIn G (degreeTwoVertices G) v).card = 1)

def twoDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v ∉ D, 2 ≤ (neighborsIn G D v).card

noncomputable def gammaTwo {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset (Fin n), twoDominating G D ∧ D.card = k}

noncomputable def matchingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected →
    gammaTwo G ≤
      matchingNumber (G.induce {v | v ∉ minimumVertices G}) +
        (minimumVertices G).card + (oneDegreeTwoNeighbor G).card

end Wowii.Spec.C392b
