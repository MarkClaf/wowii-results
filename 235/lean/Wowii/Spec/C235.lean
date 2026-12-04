import Mathlib

namespace Wowii.Spec.C235

noncomputable def ecc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Finset.univ.sup (G.dist v)

noncomputable def diameter {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (ecc G)

noncomputable def periphery {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ecc G x = diameter G)

noncomputable def peripheryDistance {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  sInf (Set.range (fun p : ↥(periphery G) => G.dist v p))

noncomputable def peripheryEcc {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (peripheryDistance G)

noncomputable def bipartiteFlag {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact if G.IsBipartite then 1 else 0

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

def exactConclusion {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  2 * peripheryEcc G + 3 * bipartiteFlag G ≤ 3 * S.card

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected →
    ∀ S, totalDominating G S → exactConclusion G S

def henningYeoStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected →
    ∀ S, totalDominating G S → 3 * peripheryEcc G + 2 ≤ 4 * S.card

end Wowii.Spec.C235
