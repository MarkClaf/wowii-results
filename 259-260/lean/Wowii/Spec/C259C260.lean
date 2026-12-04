import Mathlib

namespace Wowii.Spec.C259C260

variable {V : Type*} [Fintype V]

noncomputable def ecc (G : SimpleGraph V) (v : V) : ℕ :=
  Finset.univ.sup (G.dist v)

noncomputable def diameter (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (ecc G)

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

noncomputable def maxDegreeSet (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => degreeOn G Finset.univ v = Finset.univ.sup (degreeOn G Finset.univ))

noncomputable def externalNeighbors (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ X ∧ ∃ w ∈ X, G.Adj w v)

def totalDominating (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

noncomputable def gammaT (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, totalDominating G S ∧ S.card = k}

def statement259 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected → 2 ≤ Fintype.card V →
    2 * (externalNeighbors G (maxDegreeSet G)).card ≤ gammaT G * leafMax G

def statement260 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected → 2 ≤ Fintype.card V →
    2 * (externalNeighbors G (periphery G)).card ≤ gammaT G * leafMax G

def arbitrarySetStatement : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V), G.Connected →
    2 ≤ Fintype.card V → 3 ≤ leafMax G →
    2 * (externalNeighbors G X).card ≤ gammaT G * leafMax G

end Wowii.Spec.C259C260
