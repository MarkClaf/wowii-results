import Mathlib

namespace Wowii.Spec.C182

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

def neighboringIndices {m : ℕ} (i j : Fin m) : Prop :=
  (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val

def isLongOddCliqueBlowup (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ), 9 ≤ m ∧ m % 2 = 1 ∧ ∃ f : V → Fin m,
    Function.Surjective f ∧
    ∀ x y, G.Adj x y ↔ x ≠ y ∧ (f x = f y ∨ neighboringIndices (f x) (f y))

noncomputable def peripheralDegree (G : SimpleGraph V) : ℕ :=
  (periphery (square G)).sup (degreeOn (square G) (periphery (square G)))

noncomputable def ambientPeripheralDegree (G : SimpleGraph V) : ℕ :=
  (periphery (square G)).sup (degreeOn (square G) Finset.univ)

def statement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    2 ≤ Fintype.card V → G.Connected →
      peripheralDegree G + diameter G ≤ leafMax G + bipMax G

def ambientStatement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    2 ≤ Fintype.card V → G.Connected →
      ambientPeripheralDegree G + diameter G ≤ leafMax G + bipMax G

def equalityStatement.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.Connected → 4 ≤ diameter G →
      (leafMax G + bipMax G = Fintype.card V + 1 ↔ isLongOddCliqueBlowup G)

end Wowii.Spec.C182
