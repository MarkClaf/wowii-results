import Wowii.Spec.C369
open scoped BigOperators
open Wowii.Spec.C369
namespace Wowii.Proofs.C369

def parentFromTable {n : ℕ} (table : List ℕ) (v : Fin n) : Fin n :=
  let p := (table[v.val]?).getD 0
  if h : p < n then ⟨p,h⟩ else v

def parentalAdj {n : ℕ} (root : Fin n) (p : Fin n → Fin n) (x y : Fin n) : Prop :=
  (x ≠ root ∧ p x = y) ∨ (y ≠ root ∧ p y = x)

instance {n : ℕ} (root : Fin n) (p : Fin n → Fin n) : DecidableRel (parentalAdj root p) :=
  fun x y => by unfold parentalAdj; infer_instance

def parentGraph {n : ℕ} (root : Fin n) (p : Fin n → Fin n)
    (hBelow : ∀ x, x ≠ root → (p x).val < x.val) : SimpleGraph (Fin n) where
  Adj := parentalAdj root p
  symm := by intro x y h; exact h.symm
  loopless := by
    intro x h
    rcases h with ⟨hx,he⟩ | ⟨hx,he⟩ <;>
      exact (Nat.ne_of_lt (hBelow x hx)) (congrArg Fin.val he)

instance {n : ℕ} (root : Fin n) (p : Fin n → Fin n)
    (hBelow : ∀ x, x ≠ root → (p x).val < x.val) :
    DecidableRel (parentGraph root p hBelow).Adj :=
  fun x y => inferInstanceAs (Decidable (parentalAdj root p x y))

theorem parent_connected {n : ℕ} (root : Fin n) (p : Fin n → Fin n)
    (hBelow : ∀ x, x ≠ root → (p x).val < x.val) :
    (parentGraph root p hBelow).Connected := by
  letI : Nonempty (Fin n) := ⟨root⟩
  let G := parentGraph root p hBelow
  have reach (a : ℕ) : ∀ x : Fin n, x.val = a → G.Reachable x root := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro x hx
      by_cases he : x = root
      · exact he.symm ▸ SimpleGraph.Reachable.rfl
      · have hp : G.Adj x (p x) := Or.inl ⟨he,rfl⟩
        have hd : (p x).val < a := hx ▸ hBelow x he
        exact hp.reachable.trans (ih _ hd (p x) rfl)
  exact ⟨fun x y => (reach x.val x rfl).trans (reach y.val y rfl).symm⟩

theorem degree_agrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :
    degree G x = G.degree x := by
  have h : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by
    ext y
    simp
  simp only [degree, SimpleGraph.degree, h]

theorem tree_of_connected_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (hs : (∑ v, degree G v) + 2 = 2*n) : G.IsTree := by
  have hh := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree_agrees] at hs
  rw [hh] at hs
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hc,?_⟩
  simp only [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,Fintype.card_fin]
  omega

def supportSet {n : ℕ} (s : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => 3 ≤ x.val ∧ x.val ≤ s.val)

def witnessedLeaf {n : ℕ} (table : List ℕ) (v : Fin n) : Fin n :=
  parentFromTable table v

theorem lower_from_leaf_witnesses {n : ℕ} {G : SimpleGraph (Fin n)} {A D : Finset (Fin n)}
    (f : Fin n → Fin n) (hf : ∀ v ∈ A, ∀ w, G.Adj (f v) w → w = v)
    (hd : totalDominating G D) : A.card ≤ D.card := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨w,hw,hvw⟩ := hd (f v)
  exact hf v hv w hvw ▸ hw

end Wowii.Proofs.C369
open scoped BigOperators
open Wowii.Spec.C369
namespace Wowii.Proofs.C369

def parentTable31 : List ℕ :=
  [0,0,1,0,3,1,5,2,7,3,3,3,4,4,4,4,4,5,5,5,6,6,6,6,7,7,7,8,8,8,8]

abbrev V31 := Fin 31

def parent31 : V31 → V31 := parentFromTable parentTable31

theorem parent31Below : ∀ v : V31, v ≠ 0 → (parent31 v).val < v.val := by
  decide

def G31 : SimpleGraph V31 := parentGraph 0 parent31 parent31Below

instance : DecidableRel G31.Adj :=
  fun x y => inferInstanceAs (Decidable (parentalAdj 0 parent31 x y))

theorem degreeSum31 : (∑ v : V31, degree G31 v) + 2 = 2*31 := by
  decide

theorem tree31 : G31.IsTree :=
  tree_of_connected_sum G31 (parent_connected 0 parent31 parent31Below) degreeSum31

theorem mode31 : ddMode G31 = 1 := by
  decide

theorem first31 : firstZeroStep G31 = 6 := by
  decide

def supports31 : Finset V31 := supportSet 8

def leaf31 : V31 → V31 :=
  witnessedLeaf [0,0,0,9,12,17,20,24,27]

theorem supports31_card : supports31.card = 6 := by
  decide

theorem support31_dom : totalDominating G31 supports31 := by
  unfold totalDominating
  decide

theorem forced31 : ∀ v ∈ supports31, ∀ w, G31.Adj (leaf31 v) w → w = v := by
  decide

theorem verified_certificate31 : certificate31 := by
  refine ⟨G31,inferInstance,tree31,mode31,first31,
    ⟨supports31,support31_dom,supports31_card⟩,?_⟩
  intro D hD
  simpa only [supports31_card] using lower_from_leaf_witnesses leaf31 forced31 hD

theorem verified_refutation : refutation := by
  intro h
  have hh := h 31 G31 (by decide) tree31 supports31 support31_dom
  rw [mode31,first31,supports31_card] at hh
  omega

end Wowii.Proofs.C369
open scoped BigOperators
open Wowii.Spec.C369
namespace Wowii.Proofs.C369

def parentTable29 : List ℕ :=
  [0,0,1,0,3,1,5,2,7,3,3,4,4,4,4,5,5,5,6,6,6,6,7,7,7,8,8,8,8]

abbrev V29 := Fin 29

def parent29 : V29 → V29 := parentFromTable parentTable29

theorem parent29Below : ∀ v : V29, v ≠ 0 → (parent29 v).val < v.val := by
  decide

def G29 : SimpleGraph V29 := parentGraph 0 parent29 parent29Below

instance : DecidableRel G29.Adj :=
  fun x y => inferInstanceAs (Decidable (parentalAdj 0 parent29 x y))

theorem degreeSum29 : (∑ v : V29, degree G29 v) + 2 = 2*29 := by
  decide

theorem tree29 : G29.IsTree :=
  tree_of_connected_sum G29 (parent_connected 0 parent29 parent29Below) degreeSum29

theorem mode29 : ddMode G29 = 1 := by
  decide

theorem first29 : firstZeroStep G29 = 6 := by
  decide

def supports29 : Finset V29 := supportSet 8

def leaf29 : V29 → V29 :=
  witnessedLeaf [0,0,0,9,11,15,18,22,25]

theorem supports29_card : supports29.card = 6 := by
  decide

theorem support29_dom : totalDominating G29 supports29 := by
  unfold totalDominating
  decide

theorem forced29 : ∀ v ∈ supports29, ∀ w, G29.Adj (leaf29 v) w → w = v := by
  decide

theorem verified_certificate29 : certificate29 := by
  refine ⟨G29,inferInstance,tree29,mode29,first29,
    ⟨supports29,support29_dom,supports29_card⟩,?_⟩
  intro D hD
  simpa only [supports29_card] using lower_from_leaf_witnesses leaf29 forced29 hD

end Wowii.Proofs.C369
