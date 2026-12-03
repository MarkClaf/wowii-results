import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Wowii.Spec.C323

noncomputable def edgeOpen {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun z => G.Adj x z ∨ G.Adj y z)

noncomputable def complementOpenMax {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => Gᶜ.Adj p.1 p.2)).sup
    (fun p => (edgeOpen Gᶜ p.1 p.2).card)

noncomputable def oddLayer {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => G.dist v x % 2 = 1)

noncomputable def horizontalEdges {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧
    G.dist v p.1 % 2 = 1 ∧ G.dist v p.1 = G.dist v p.2)

noncomputable def oddScore {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℤ :=
  ((oddLayer G v).card : ℤ) - (horizontalEdges G v).card

noncomputable def maxScore {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 < n) : ℤ :=
  (Finset.univ.image (oddScore G)).max'
    ⟨oddScore G ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩,Finset.mem_univ _,rfl⟩⟩

def premise {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 < n) : Prop :=
  (complementOpenMax G : ℤ) ≤ 1 + maxScore G hn

def totalDominating {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, ∃ d ∈ D, G.Adj v d

def wellTotalDominated {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ D, totalDominating G D →
    (∀ E ⊆ D, totalDominating G E → E = D) →
    ∀ E, totalDominating G E → D.card ≤ E.card

def statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 1 < n), G.Connected →
    premise G hn → wellTotalDominated G

def strongStatement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 1 < n), G.Connected → premise G hn →
    ∀ D, totalDominating G D →
      ∃ x ∈ D, ∃ y ∈ D, G.Adj x y ∧ totalDominating G {x,y}

end Wowii.Spec.C323
