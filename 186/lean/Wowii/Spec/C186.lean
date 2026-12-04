import Mathlib

namespace Wowii.Spec.C186

variable {V : Type*} [Fintype V]

noncomputable def ecc (G : SimpleGraph V) (v : V) : ℕ :=
  Finset.univ.sup (G.dist v)

noncomputable def diameter (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (ecc G)

def square (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.dist x y ≤ 2
  symm := fun {_ _} h => ⟨h.1.symm, G.dist_comm ▸ h.2⟩
  loopless := fun _ h => h.1 rfl

noncomputable def periphery (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ecc G v = diameter G)

noncomputable def degreeOn (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ := by
  classical
  exact (S.filter (G.Adj v)).card

noncomputable def leafCount (T : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => degreeOn T Finset.univ v = 1)).card

noncomputable def leafMax (G : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k)).sup id

noncomputable def bipMax (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter
    (fun S : Finset V => (G.induce (↑S : Set V)).IsBipartite)).sup Finset.card

noncomputable def center (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∀ w, ecc G v ≤ ecc G w)

noncomputable def openUnion (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ w ∈ S, G.Adj w v)

noncomputable def setEcc (G : SimpleGraph V) (S : Finset V) : ℕ :=
  if hs : S.Nonempty then
    Finset.univ.sup (fun x => (S.image (G.dist x)).min' (hs.image _))
  else 0

noncomputable def rhs (G : SimpleGraph V) : ℕ :=
  let S := center (square G)
  (openUnion G S).card + 2*setEcc G S

def statement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    2 ≤ Fintype.card V → G.Connected → rhs G ≤ leafMax G + bipMax G

def refutation : Prop := ¬ statement.{0}

end Wowii.Spec.C186
