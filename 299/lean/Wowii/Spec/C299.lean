import Mathlib

namespace Wowii.Spec.C299
open Classical

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

noncomputable def gammaT {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n), totalDominating G S ∧ S.card = k}

noncomputable def degreeSum {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ v ∈ S, G.degree v

noncomputable def annihilation {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin n), degreeSum G S ≤ G.edgeFinset.card ∧ S.card = k}

noncomputable def countDegree {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => G.degree v = d)).card

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected →
    gammaT G ≤ annihilation G + countDegree G 2

def noDegreeTwoStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected → countDegree G 2 = 0 →
    gammaT G ≤ (3*n + 2*countDegree G 1)/6 ∧
      (3*n + 2*countDegree G 1)/6 ≤ annihilation G

end Wowii.Spec.C299
