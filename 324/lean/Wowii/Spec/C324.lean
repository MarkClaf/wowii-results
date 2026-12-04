import Mathlib

namespace Wowii.Spec.C324

noncomputable def edgeOpen {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun z => G.Adj x z ∨ G.Adj y z)

noncomputable def complementOpenMax {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => Gᶜ.Adj p.1 p.2)).sup
    (fun p => (edgeOpen Gᶜ p.1 p.2).card)

def degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  (Finset.univ.filter (G.Adj v)).card

def degreeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (List.finRange n).map (degree G)

def insertDesc (d : ℕ) : List ℕ → List ℕ
  | [] => [d]
  | x :: xs => if x ≤ d then d :: x :: xs else x :: insertDesc d xs

def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def hhStep : List ℕ → List ℕ
  | [] => []
  | d :: ds => sortDesc ((ds.take d).map Nat.pred ++ ds.drop d)

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, ∃ d ∈ D, G.Adj v d

def wellTotalDominated {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ D, totalDominating G D →
    (∀ E ⊆ D, totalDominating G E → E = D) →
    ∀ E, totalDominating G E → D.card ≤ E.card

def allZeroResidue : ℕ → List ℕ → ℕ
  | 0, xs => xs.length
  | fuel+1, xs => if xs.headD 0 = 0 then xs.length else allZeroResidue fuel (hhStep xs)

def residue {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  allZeroResidue n (sortDesc (degreeList G))

def premise {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  complementOpenMax G ≤ 1 + residue G

def complementComponentsUniversal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x, ∃ z, Gᶜ.Reachable x z ∧ ∀ y, Gᶜ.Reachable x y → ¬G.Adj z y

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 < n → G.Connected →
    premise G → wellTotalDominated G

def structuralStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 < n → G.Connected →
    premise G → complementComponentsUniversal G

end Wowii.Spec.C324
