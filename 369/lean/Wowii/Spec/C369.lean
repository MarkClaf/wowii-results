import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace Wowii.Spec.C369

def degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  (Finset.univ.filter (G.Adj v)).card

def degreeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (List.finRange n).map (degree G)

def ddMode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  let L := degreeList G
  let U := L.toFinset
  (U.filter (fun x => L.count x = U.sup (fun y => L.count y))).card

def insertDesc (d : ℕ) : List ℕ → List ℕ
  | [] => [d]
  | x :: xs => if x ≤ d then d :: x :: xs else x :: insertDesc d xs

def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def hhStep : List ℕ → List ℕ
  | [] => []
  | d :: ds => sortDesc ((ds.take d).map Nat.pred ++ ds.drop d)

def untilZero : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, xs =>
      if xs = [] ∨ 0 ∈ xs then 0 else 1 + untilZero fuel (hhStep xs)

def firstZeroStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  untilZero n (sortDesc (degreeList G))

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, ∃ d ∈ D, G.Adj v d

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 < n → G.IsTree →
    ∀ D, totalDominating G D → ddMode G + (n % 2) * firstZeroStep G ≤ D.card

def refutation : Prop := ¬ statement

def exactCertificate (n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj),
    G.IsTree ∧ @ddMode n G dec = 1 ∧ @firstZeroStep n G dec = 6 ∧
    (∃ D, totalDominating G D ∧ D.card = 6) ∧
    (∀ D, totalDominating G D → 6 ≤ D.card)

def certificate31 : Prop := exactCertificate 31
def certificate29 : Prop := exactCertificate 29

end Wowii.Spec.C369
