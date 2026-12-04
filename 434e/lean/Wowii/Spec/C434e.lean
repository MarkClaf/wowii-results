import Mathlib

namespace Wowii.Spec.C434e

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

noncomputable def ecc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Finset.univ.sup (G.dist v)

noncomputable def radius {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf (Set.range (ecc G))

noncomputable def center {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ecc G v = radius G)

noncomputable def setEcc {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then
    Finset.univ.sup (fun v => (S.image (G.dist v)).min' (h.image _))
  else 0

noncomputable def indepDomNum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ D, independentDominating G D ∧ D.card = k}

noncomputable def outsideClosed {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Gᶜ.Adj v)

def independentDominatingOn {n : ℕ} (G : SimpleGraph (Fin n))
    (S D : Finset (Fin n)) : Prop :=
  D ⊆ S ∧ (∀ x ∈ D, ∀ y ∈ D, ¬G.Adj x y) ∧
    ∀ x ∈ S, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

noncomputable def localID {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ D, independentDominatingOn G S D ∧ D.card = k}

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 < n → G.Connected →
    indepDomNum G + setEcc G (center G) ≤ szekeresWilf Gᶜ + 2

def slackStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → G.Connected → ∀ v,
    let R := outsideClosed G v
    let s := R.card - localID G R
    (1 ≤ s → setEcc G (center G) ≤ s + 1) ∧ (s = 0 → radius G ≤ 2)

def extremeStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → radius G = 2 →
    indepDomNum G = szekeresWilf Gᶜ + 1 → setEcc G (center G) ≤ 1

end Wowii.Spec.C434e
