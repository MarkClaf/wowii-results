import Mathlib

namespace Wowii.Spec.C434d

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

def independentDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  (∀ x ∈ D, ∀ y ∈ D, ¬G.Adj x y) ∧
    ∀ x, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

noncomputable def ecc {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) : ℕ :=
  Finset.univ.sup (G.dist x)

noncomputable def periphery {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => ecc G x = Finset.univ.sup (ecc G))

def closedNbr {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Set (Fin n) :=
  {v | v ∈ X ∨ ∃ x ∈ X, G.Adj v x}

noncomputable def componentCount {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce (closedNbr G X)).ConnectedComponent

def pack4 {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 4 ≤ G.dist a b

noncomputable def rho4 {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (pack4 G)).sup Finset.card

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 < n → G.Connected →
    ∃ D, independentDominating G D ∧ D.card + componentCount G (periphery G) ≤ szekeresWilf Gᶜ + 2

def packingStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected →
    ∃ D, independentDominating G D ∧ D.card + rho4 G ≤ szekeresWilf Gᶜ + 2

def closedNbrStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected → ∀ X : Finset (Fin n), X.Nonempty →
    ∃ D, independentDominating G D ∧ D.card + componentCount G X ≤ szekeresWilf Gᶜ + 2

end Wowii.Spec.C434d
