import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace Wowii.Spec.C432b

noncomputable def nbr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Adj v)

noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => (nbr G v).card = 1)

noncomputable def support {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ w ∈ leaves G, G.Adj v w)

noncomputable def residual {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ \ support G

def independent {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ¬G.Adj x y

def independentDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  independent G D ∧ ∀ x, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

noncomputable def parityDelta {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : ℤ :=
  ((Finset.univ.filter (fun x => G.dist r x % 2 = 0)).card : ℤ) -
  ((Finset.univ.filter (fun x => G.dist r x % 2 = 1)).card : ℤ)

noncomputable def minParityDelta {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 < n) : ℤ :=
  (Finset.univ.image (parityDelta G)).min'
    ⟨parityDelta G ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩

noncomputable def bipartiteFlag {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ := by
  classical
  exact if G.IsBipartite then 1 else 0

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 3 < n), G.Connected →
    ∃ D, independentDominating G D ∧
      (D.card : ℤ) ≤ (residual G).card + minParityDelta G hn * bipartiteFlag G

open scoped BigOperators

def MatchingIn {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, e.1 ∈ U ∧ e.2 ∈ U ∧ G.Adj e.1 e.2) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

noncomputable def matchingNumber {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (MatchingIn G U)).sup Finset.card

def matchingStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 < n → G.Connected →
    ∃ D, independentDominating G D ∧
      D.card ≤ n - (support G).card - matchingNumber G (residual G)

end Wowii.Spec.C432b
