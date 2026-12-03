import Wowii.Spec.C304
import Wowii.Proofs.C305

open Wowii.Spec.C305 Wowii.Proofs.C305
open Wowii.Spec.C304
namespace Wowii.Proofs.C304

@[simp] theorem mem_nonneighbors {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ nonneighbors G v ↔ w ≠ v ∧ ¬G.Adj v w := by
  classical
  simp [nonneighbors]

theorem nonneighbors_eq_outer {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    nonneighbors G v = outer G v := by
  ext w
  simp only [mem_nonneighbors,mem_outer]

theorem empty_clique {n : ℕ} (G : SimpleGraph (Fin n)) : cliqueOn G ∅ := by
  intro x hx _ _ _
  simp at hx

theorem singleton_clique {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    cliqueOn G {v} := by
  intro x hx y hy hne
  have h1 := Finset.mem_singleton.mp hx
  have h2 := Finset.mem_singleton.mp hy
  exact (hne (h1.trans h2.symm)).elim

theorem pair_clique {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} (h : G.Adj v w) :
    cliqueOn G {v,w} := by
  classical
  intro x hx y hy hne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · exact h
  · exact h.symm
  · exact (hne rfl).elim

theorem local_clique_card_le {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    {S : Finset (Fin n)} (hS : S ⊆ nonneighbors G v) (hc : cliqueOn G S) :
    S.card ≤ localCliqueSize G v := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,hc⟩)

theorem local_le_max {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    localCliqueSize G v ≤ maxLocalClique G :=
  Finset.le_sup (f := localCliqueSize G) (Finset.mem_univ v)

theorem local_clique_exists {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ∃ Q ⊆ nonneighbors G v, cliqueOn G Q ∧ Q.card = localCliqueSize G v := by
  classical
  let F := (nonneighbors G v).powerset.filter (cliqueOn G)
  have hf : F.Nonempty := ⟨∅,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),empty_clique G⟩⟩
  obtain ⟨Q,hq,h⟩ := Finset.exists_mem_eq_sup F hf Finset.card
  have hm := Finset.mem_filter.mp hq
  exact ⟨Q,Finset.mem_powerset.mp hm.1,hm.2,h.symm⟩

theorem max_attained {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 < n) :
    ∃ v, localCliqueSize G v = maxLocalClique G := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_sup Finset.univ h (localCliqueSize G)
  exact ⟨v,hv.symm⟩

@[simp] theorem mem_attainers {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} :
    v ∈ attainers G ↔ localCliqueSize G v = maxLocalClique G := by
  simp [attainers]

theorem attainers_pos {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 < n) :
    0 < (attainers G).card := by
  obtain ⟨v,h⟩ := max_attained G hn
  exact Finset.card_pos.mpr ⟨v,mem_attainers.mpr h⟩

theorem pred_dist {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {u r : Fin n} (hne : u ≠ r) : ∃ v, G.Adj u v ∧ G.dist v r + 1 = G.dist u r := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u r
  cases p with
  | nil => exact (hne rfl).elim
  | cons hu q =>
    rename_i w
    have hupper : G.dist w r ≤ q.length := G.dist_le q
    have htri : G.dist u r ≤ G.dist u w + G.dist w r := hc.dist_triangle
    rw [G.dist_eq_one_iff_adj.mpr hu] at htri
    simp only [SimpleGraph.Walk.length_cons] at hp
    exact ⟨w,hu,by omega⟩


theorem edge_exists {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 < n) (hc : G.Connected) :
    ∃ x y, G.Adj x y := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have he : x ≠ y := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 1 at hh
    omega
  obtain ⟨z,hz,_⟩ := pred_dist hc he
  exact ⟨x,z,hz⟩

theorem attainers_ge_two_of_q_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hnc : hasNonedge G) (hq : maxLocalClique G ≤ 1) :
    2 ≤ (attainers G).card := by
  classical
  obtain ⟨v,w,hvw,hG⟩ := hnc
  have hf (u z : Fin n) (hz : z ∈ nonneighbors G u) : u ∈ attainers G := by
    have hsub : ({z} : Finset (Fin n)) ⊆ nonneighbors G u := Finset.singleton_subset_iff.mpr hz
    have h₁ : 1 ≤ localCliqueSize G u := by
      simpa only [Finset.card_singleton] using local_clique_card_le hsub (singleton_clique G z)
    have h₂ := local_le_max G u
    exact mem_attainers.mpr (by omega)
  have hv := hf v w (mem_nonneighbors.mpr ⟨hvw.symm,hG⟩)
  have hw := hf w v (mem_nonneighbors.mpr ⟨hvw,fun h => hG h.symm⟩)
  have hsub : ({v,w} : Finset (Fin n)) ⊆ attainers G := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hw
  simpa only [Finset.card_pair hvw] using Finset.card_le_card hsub

theorem pair_dom_of_q_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hq : maxLocalClique G ≤ 1) {u v : Fin n} (ha : G.Adj u v) :
    totalDominating G {u,v} := by
  classical
  intro x
  by_cases hxu : G.Adj x u
  · exact ⟨u,by simp,hxu⟩
  by_cases hxv : G.Adj x v
  · exact ⟨v,by simp,hxv⟩
  have hux : u ≠ x := by
    intro he
    exact hxv (he ▸ ha)
  have hvx : v ≠ x := by
    intro he
    exact hxu (he ▸ ha.symm)
  have hsub : ({u,v} : Finset (Fin n)) ⊆ nonneighbors G x := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_nonneighbors.mpr ⟨hux,hxu⟩
    · exact mem_nonneighbors.mpr ⟨hvx,hxv⟩
  have hl := (local_clique_card_le hsub (pair_clique ha)).trans (local_le_max G x)
  rw [Finset.card_pair ha.ne] at hl
  omega

theorem q_small {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 < n) (hc : G.Connected)
    (hnc : hasNonedge G) (hq : maxLocalClique G ≤ 1) : conclusion G := by
  classical
  obtain ⟨u,v,ha⟩ := edge_exists hn hc
  have hf := attainers_ge_two_of_q_le_one hnc hq
  have hM := max_ge_two hnc
  refine ⟨{u,v},pair_dom_of_q_le_one hq ha,?_⟩
  rw [Finset.card_pair ha.ne]
  omega

end Wowii.Proofs.C304

open Wowii.Spec.C305 Wowii.Proofs.C305
open Wowii.Spec.C304
namespace Wowii.Proofs.C304

theorem chosen_vertex_bound {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (hM : complementOpenMax G < n) (hB : (outer G v).Nonempty) :
    ∃ D, totalDominating G D ∧ D.card ≤ (outer G v).card + 1 ∧
      D.card + (outer G v).card ≤ complementOpenMax G + 1 := by
  classical
  obtain ⟨w,hwB⟩ := hB
  let N := neighbors G v
  let B := outer G v
  let M := complementOpenMax G
  let c := n - M
  have hc : 0 < c := by dsimp [c]; omega
  have hpart : B.card + N.card + 1 = n := neighbor_partition G v
  have hcb (u : Fin n) (hu : u ∈ B) : c ≤ (common G v u).card := by
    have hu' := mem_outer.mp hu
    have h := nonedge_card hu'.1.symm hu'.2
    dsimp [c,M]
    omega
  have hcommon (u : Fin n) : common G v u ⊆ N :=
    fun z hz => mem_neighbors.mpr (mem_common.mp hz).1
  have kr := (hcb w hwB).trans (Finset.card_le_card (hcommon w))
  obtain ⟨Z,hZN,hZ⟩ := Finset.exists_subset_card_eq (s := N) (n := c-1) (by omega)
  let R := N \ Z
  have hR : R.card + Z.card = N.card := Finset.card_sdiff_add_card_eq_card hZN
  have hpick (u : ↥B) : ∃ z ∈ R, G.Adj (u : Fin n) z := by
    by_contra! he
    have hh : common G v u ⊆ Z := by
      intro z hz
      have hNN := hcommon u hz
      by_contra hnot
      exact he z (Finset.mem_sdiff.mpr ⟨hNN,hnot⟩) (mem_common.mp hz).2
    have hle := Finset.card_le_card hh
    have hlow := hcb u u.property
    omega
  let f (u : ↥B) : Fin n := Classical.choose (hpick u)
  let A := B.attach.image f
  have hf (u : ↥B) : f u ∈ R ∧ G.Adj (u : Fin n) (f u) :=
    Classical.choose_spec (hpick u)
  have hAsub : A ⊆ R := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hf u).1
  have hfA (u : ↥B) : f u ∈ A := Finset.mem_image.mpr ⟨u,by simp,rfl⟩
  have hAR := Finset.card_le_card hAsub
  have hAB : A.card ≤ B.card := by simpa [A] using (Finset.card_image_le (s := B.attach) (f := f))
  have hCard : (insert v A).card ≤ A.card + 1 := Finset.card_insert_le _ _
  refine ⟨insert v A,?_,?_,?_⟩
  · intro u
    by_cases huv : u = v
    · subst u
      let w' : ↥B := ⟨w,hwB⟩
      have hwN : f w' ∈ N := (Finset.mem_sdiff.mp (hf w').1).1
      exact ⟨f w',Finset.mem_insert_of_mem (hfA w'),mem_neighbors.mp hwN⟩
    · by_cases had : G.Adj v u
      · exact ⟨v,Finset.mem_insert_self _ _,had.symm⟩
      · let u' : ↥B := ⟨u,mem_outer.mpr ⟨huv,had⟩⟩
        exact ⟨f u',Finset.mem_insert_of_mem (hfA u'),(hf u').2⟩
  · change (insert v A).card ≤ B.card + 1
    omega
  · change (insert v A).card + B.card ≤ M + 1
    dsimp [c] at hZ
    omega

theorem common_nonempty_if_short {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : complementOpenMax G < n) {v u : Fin n} (hu : u ∈ outer G v) :
    (common G v u).Nonempty := by
  have hu' := mem_outer.mp hu
  have h := nonedge_card (Ne.symm hu'.1) hu'.2
  exact Finset.card_pos.mp (by omega : 0 < (common G v u).card)

theorem cover_with_image {n : ℕ} {G : SimpleGraph (Fin n)} {T R : Finset (Fin n)}
    (h : ∀ u ∈ T, ∃ v ∈ R, G.Adj u v) :
    ∃ C ⊆ R, C.card ≤ T.card ∧ ∀ u ∈ T, ∃ v ∈ C, G.Adj u v := by
  classical
  let f (u : ↥T) := Classical.choose (h u u.property)
  let C := T.attach.image f
  have hf (u : ↥T) : f u ∈ R ∧ G.Adj (u : Fin n) (f u) :=
    Classical.choose_spec (h u u.property)
  refine ⟨C,?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
    exact (hf u).1
  · simpa [C] using (Finset.card_image_le (s := T.attach) (f := f))
  · intro u hu
    let t : ↥T := ⟨u,hu⟩
    exact ⟨f t,Finset.mem_image.mpr ⟨t,by simp,rfl⟩,(hf t).2⟩

theorem short_save_on_big_clique {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    {Q : Finset (Fin n)} (hM : complementOpenMax G < n)
    (hQ : Q ⊆ outer G v) (hc : cliqueOn G Q) (h3 : 3 ≤ Q.card) :
    ∃ D, totalDominating G D ∧ D.card ≤ (outer G v).card := by
  classical
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨a,ha⟩ := common_nonempty_if_short hM (hQ hu)
  obtain ⟨hva,hua⟩ := mem_common.mp ha
  have pick (w : Fin n) (hw : w ∈ outer G v \ Q) :
      ∃ z ∈ neighbors G v, G.Adj w z := by
    obtain ⟨z,hz⟩ := common_nonempty_if_short hM (Finset.mem_sdiff.mp hw).1
    exact ⟨z,mem_neighbors.mpr (mem_common.mp hz).1,(mem_common.mp hz).2⟩
  obtain ⟨C,_,hC,hcov⟩ := cover_with_image pick
  let D := insert v (insert a (insert u C))
  have hV : v ∈ D := Finset.mem_insert_self _ _
  have hA : a ∈ D := by simp [D]
  have hU : u ∈ D := by simp [D]
  have hsub : C ⊆ D := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  refine ⟨D,?_,?_⟩
  · intro w
    by_cases hv : w = v
    · subst w
      exact ⟨a,hA,hva⟩
    by_cases hadj : G.Adj v w
    · exact ⟨v,hV,hadj.symm⟩
    have hw : w ∈ outer G v := mem_outer.mpr ⟨hv,hadj⟩
    by_cases he : w ∈ Q
    · by_cases hwu : w = u
      · subst w
        exact ⟨a,hA,hua⟩
      · exact ⟨u,hU,hc w he u hu hwu⟩
    · obtain ⟨z,hz,ha⟩ := hcov w (Finset.mem_sdiff.mpr ⟨hw,he⟩)
      exact ⟨z,hsub hz,ha⟩
  · have h₁ := Finset.card_insert_le v (insert a (insert u C))
    have h₂ := Finset.card_insert_le a (insert u C)
    have h₃ := Finset.card_insert_le u C
    have hsplit := Finset.card_sdiff_add_card_eq_card hQ
    change D.card ≤ _ at h₁
    omega

theorem same_of_unique_attainer {n : ℕ} {G : SimpleGraph (Fin n)}
    (hf : (attainers G).card = 1) {v u : Fin n}
    (hv : v ∈ attainers G) (hu : u ∈ attainers G) : v = u := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hf
  rw [hz,Finset.mem_singleton] at hv hu
  exact hv.trans hu.symm

theorem short_pair_if_q_two_unique {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (hM : complementOpenMax G < n) (hv : v ∈ attainers G)
    (hq : maxLocalClique G = 2) (hf : (attainers G).card = 1)
    (hB : (outer G v).Nonempty) :
    ∃ D, totalDominating G D ∧ D.card = 2 := by
  classical
  have cross (x : Fin n) (hx : x ∈ outer G v) (a : Fin n) (ha : a ∈ neighbors G v) :
      G.Adj x a := by
    by_contra hxa
    have hx' := mem_outer.mp hx
    have hva := mem_neighbors.mp ha
    have hav : v ≠ x := Ne.symm hx'.1
    have hax : a ≠ x := fun e => hx'.2 (e ▸ hva)
    have hs : ({v,a} : Finset (Fin n)) ⊆ nonneighbors G x := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_nonneighbors.mpr ⟨hav,fun hxv => hx'.2 hxv.symm⟩
      · exact mem_nonneighbors.mpr ⟨hax,hxa⟩
    have hlo := local_clique_card_le hs (pair_clique hva)
    rw [Finset.card_pair hva.ne] at hlo
    have hle := local_le_max G x
    have hxx : x ∈ attainers G := mem_attainers.mpr (by omega)
    exact hx'.1 (same_of_unique_attainer hf hxx hv)
  obtain ⟨x,hx⟩ := hB
  obtain ⟨a,ha⟩ := common_nonempty_if_short hM hx
  obtain ⟨hva,hxa⟩ := mem_common.mp ha
  have hA : a ∈ neighbors G v := mem_neighbors.mpr hva
  refine ⟨{a,x},?_,Finset.card_pair hxa.ne.symm⟩
  intro w
  by_cases he : w = v
  · subst w
    exact ⟨a,by simp,hva⟩
  by_cases hadj : G.Adj v w
  · exact ⟨x,by simp,(cross x hx w (mem_neighbors.mpr hadj)).symm⟩
  · exact ⟨a,by simp,cross w (mem_outer.mpr ⟨he,hadj⟩) a hA⟩

theorem verified_short : shortDistanceStatement := by
  classical
  intro n G hn hc hnc hM
  by_cases hq : maxLocalClique G ≤ 1
  · exact q_small G hn hc hnc hq
  obtain ⟨v,hv⟩ := max_attained G hn
  obtain ⟨Q,hqsub,hcl,hqcard⟩ := local_clique_exists G v
  rw [hv] at hqcard
  rw [nonneighbors_eq_outer] at hqsub
  have hB : (outer G v).Nonempty := (Finset.card_pos.mp (by omega : 0 < Q.card)).mono hqsub
  obtain ⟨D,hD,h₁,h₂⟩ := chosen_vertex_bound hM hB
  have hf := attainers_pos G hn
  by_cases hb : 2 * D.card ≤ (attainers G).card + complementOpenMax G
  · exact ⟨D,hD,hb⟩
  have hf1 : (attainers G).card = 1 := by omega
  have hMeven : complementOpenMax G = 2 * (outer G v).card := by omega
  by_cases he : maxLocalClique G = 2
  · obtain ⟨C,hC,hCcard⟩ := short_pair_if_q_two_unique hM (mem_attainers.mpr hv) he hf1 hB
    have hqle := Finset.card_le_card hqsub
    exact ⟨C,hC,by omega⟩
  · obtain ⟨C,hC,hCc⟩ := short_save_on_big_clique hM hqsub hcl (by omega)
    exact ⟨C,hC,by omega⟩

end Wowii.Proofs.C304

open Wowii.Spec.C305 Wowii.Proofs.C305
open Wowii.Spec.C304
namespace Wowii.Proofs.C304

noncomputable def boundary {n : ℕ} (G : SimpleGraph (Fin n)) (Q : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => x ∉ Q ∧ ∃ q ∈ Q, G.Adj x q)

noncomputable def outside {n : ℕ} (G : SimpleGraph (Fin n)) (Q : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ \ (Q ∪ boundary G Q)

@[simp] theorem mem_boundary {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    {x : Fin n} : x ∈ boundary G Q ↔ x ∉ Q ∧ ∃ q ∈ Q, G.Adj x q := by
  classical
  simp [boundary]

@[simp] theorem mem_outside {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    {x : Fin n} : x ∈ outside G Q ↔ x ∉ Q ∧ ∀ q ∈ Q, ¬G.Adj x q := by
  classical
  simp only [outside,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,mem_boundary]
  constructor
  · intro h
    have hn : x ∉ Q := fun hx => h (Or.inl hx)
    exact ⟨hn,fun q hq ha => h (Or.inr ⟨hn,q,hq,ha⟩)⟩
  · rintro ⟨hn,hnAdj⟩ (hx | ⟨_,q,hq,ha⟩)
    · exact hn hx
    · exact hnAdj q hq ha

theorem boundary_partition {n : ℕ} (G : SimpleGraph (Fin n)) (Q : Finset (Fin n)) :
    Q.card + (boundary G Q).card + (outside G Q).card = n := by
  classical
  have hd : Disjoint Q (boundary G Q) :=
    Finset.disjoint_left.mpr (fun _ hq ha => (mem_boundary.mp ha).1 hq)
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q ∪ boundary G Q))
  change (outside G Q).card + (Q ∪ boundary G Q).card = _ at h
  rw [Finset.card_union_of_disjoint hd,Finset.card_univ,Fintype.card_fin] at h
  omega

theorem boundary_nonempty {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    (hc : G.Connected) (hQ : Q.Nonempty) (hX : (outside G Q).Nonempty) :
    (boundary G Q).Nonempty := by
  obtain ⟨q,hq⟩ := hQ
  obtain ⟨x,hx⟩ := hX
  obtain ⟨p⟩ := hc q x
  have step {a b : Fin n} (w : G.Walk a b) :
      a ∈ Q → b ∉ Q → (boundary G Q).Nonempty := by
    induction w with
    | nil => exact fun ha hb => (hb ha).elim
    | @cons a c b ha r ih =>
      intro h₁ h₂
      classical
      by_cases h : c ∈ Q
      · exact ih h h₂
      · exact ⟨c,mem_boundary.mpr ⟨h,a,h₁,ha.symm⟩⟩
  exact step p hq (mem_outside.mp hx).1

theorem clique_set_of_two_dominates {n : ℕ} {G : SimpleGraph (Fin n)} {Q D : Finset (Fin n)}
    (hcl : cliqueOn G Q) (hD : D ⊆ Q) (hcard : 2 ≤ D.card) :
    ∀ x ∈ Q, ∃ y ∈ D, G.Adj x y := by
  classical
  intro x hx
  by_contra! hh
  have hs : D ⊆ {x} := by
    intro w hw
    apply Finset.mem_singleton.mpr
    by_contra he
    exact hh w hw (hcl x hx w (hD hw) (Ne.symm he))
  have hb := Finset.card_le_card hs
  rw [Finset.card_singleton] at hb
  omega

theorem dominate_clique_and_boundary {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    (hcl : cliqueOn G Q) (hq : 2 ≤ Q.card) (ha : (boundary G Q).Nonempty)
    (hlarge : 4 ≤ Q.card + (boundary G Q).card) :
    ∃ D : Finset (Fin n), (∀ u ∈ Q, ∃ d ∈ D, G.Adj u d) ∧
      (∀ u ∈ boundary G Q, ∃ d ∈ D, G.Adj u d) ∧
      2 * D.card ≤ Q.card + (boundary G Q).card := by
  classical
  by_cases hle : Q.card ≤ (boundary G Q).card
  · exact ⟨Q,clique_set_of_two_dominates hcl Finset.Subset.rfl hq,
      fun u hu => (mem_boundary.mp hu).2,by omega⟩
  have hpick (u : Fin n) (hu : u ∈ boundary G Q) := (mem_boundary.mp hu).2
  obtain ⟨C,hCQ,hC,hcov⟩ := cover_with_image hpick
  by_cases hsmall : 2 ≤ C.card
  · exact ⟨C,clique_set_of_two_dominates hcl hCQ hsmall,hcov,by omega⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨u,hu,_⟩ := hcov a ha
  have hs2 : (C.card) < Q.card := by omega
  obtain ⟨v,hv,hvNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hs2
  have hCsub : insert v C ⊆ Q := Finset.insert_subset_iff.mpr ⟨hv,hCQ⟩
  have hCcard : (insert v C).card = 2 := by
    rw [Finset.card_insert_of_notMem hvNot]
    have hcP := Finset.card_pos.mpr (show C.Nonempty from ⟨u,hu⟩)
    omega
  refine ⟨insert v C,clique_set_of_two_dominates hcl hCsub (by omega),?_,by omega⟩
  intro x hx
  obtain ⟨z,hz,haz⟩ := hcov x hx
  exact ⟨z,Finset.mem_insert_of_mem hz,haz⟩

theorem dominate_outside_with_budget {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    (hc : G.Connected) (hQ : Q.Nonempty) :
    ∃ D : Finset (Fin n), (∀ u ∈ outside G Q, ∃ d ∈ D, G.Adj u d) ∧ D.card ≤ (outside G Q).card := by
  classical
  let X := outside G Q
  let I := X.filter (fun u => ∃ p ∈ X, G.Adj u p)
  let J := X \ I
  have hIsub : I ⊆ X := Finset.filter_subset _ _
  have hsplit : J.card + I.card = X.card := Finset.card_sdiff_add_card_eq_card hIsub
  obtain ⟨q,hq⟩ := hQ
  have hpick (u : Fin n) (hu : u ∈ J) : ∃ d ∈ boundary G Q, G.Adj u d := by
    obtain ⟨huX,huI⟩ := Finset.mem_sdiff.mp hu
    have hunQ := (mem_outside.mp huX).1
    obtain ⟨d,had,_⟩ := pred_dist hc (show u ≠ q from fun e => hunQ (e.symm ▸ hq))
    have hdnQ : d ∉ Q := fun hd => (mem_outside.mp huX).2 d hd had
    have hdnX : d ∉ X := fun hd => huI (Finset.mem_filter.mpr ⟨huX,d,hd,had⟩)
    have hdA : d ∈ boundary G Q := by
      by_contra he
      exact hdnX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hdnQ,he]⟩)
    exact ⟨d,hdA,had⟩
  obtain ⟨C,_,hC,hcov⟩ := cover_with_image hpick
  have hcU := Finset.card_union_le I C
  refine ⟨I ∪ C,?_,by change (I ∪ C).card ≤ X.card; omega⟩
  intro u hu
  by_cases h : u ∈ I
  · obtain ⟨p,hp,hap⟩ := (Finset.mem_filter.mp h).2
    have hpI : p ∈ I := Finset.mem_filter.mpr ⟨hp,u,hu,hap.symm⟩
    exact ⟨p,Finset.mem_union_left _ hpI,hap⟩
  · obtain ⟨p,hp,hap⟩ := hcov u (Finset.mem_sdiff.mpr ⟨hu,h⟩)
    exact ⟨p,Finset.mem_union_right _ hp,hap⟩

theorem exceptional_two_one {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    (hc : G.Connected) (hcl : cliqueOn G Q)
    (hA : (boundary G Q).card = 1) (hX : (outside G Q).Nonempty) :
    ∃ D, totalDominating G D ∧ D.card ≤ (outside G Q).card + 1 := by
  classical
  let X := outside G Q
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hA
  have haA : a ∈ boundary G Q := ha ▸ (Finset.mem_singleton_self a)
  obtain ⟨_,u,hu,hau⟩ := mem_boundary.mp haA
  obtain ⟨z,hz,hzmax⟩ := Finset.exists_max_image X (fun w => G.dist w a) hX
  let D := ({a,u} : Finset (Fin n)) ∪ X.erase z
  have haD : a ∈ D := Finset.mem_union_left _ (by simp)
  have huD : u ∈ D := Finset.mem_union_left _ (by simp)
  refine ⟨D,?_,?_⟩
  · intro w
    by_cases hwQ : w ∈ Q
    · by_cases he : w = u
      · subst w
        exact ⟨a,haD,hau.symm⟩
      · exact ⟨u,huD,hcl w hwQ u hu he⟩
    by_cases hwA : w ∈ boundary G Q
    · have he : w = a := by simpa only [ha,Finset.mem_singleton] using hwA
      subst w
      exact ⟨u,huD,hau⟩
    have hwX : w ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hwQ,hwA]⟩
    have hwa : w ≠ a := fun e => hwA (e.symm ▸ haA)
    obtain ⟨p,hwp,hpred⟩ := pred_dist hc hwa
    have hpQ : p ∉ Q := fun h => (mem_outside.mp hwX).2 p h hwp
    by_cases hpA : p ∈ boundary G Q
    · have he : p = a := by simpa only [ha,Finset.mem_singleton] using hpA
      subst p
      exact ⟨a,haD,hwp⟩
    have hpX : p ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hpQ,hpA]⟩
    have hpz : p ≠ z := by
      intro he
      have hl := hzmax w hwX
      rw [he] at hpred
      omega
    exact ⟨p,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hpz,hpX⟩),hwp⟩
  · have hcD := Finset.card_union_le ({a,u} : Finset (Fin n)) (X.erase z)
    have hpair : ({a,u} : Finset (Fin n)).card = 2 := Finset.card_pair hau.ne
    rw [hpair] at hcD
    change D.card ≤ 2 + (X.erase z).card at hcD
    have hnot := Finset.card_erase_add_one hz
    change D.card ≤ X.card + 1
    omega

theorem max_equals_order_case {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 < n)
    (hc : G.Connected) (hnc : hasNonedge G) (hM : complementOpenMax G = n) :
    conclusion G := by
  classical
  by_cases hq : maxLocalClique G ≤ 1
  · exact q_small G hn hc hnc hq
  obtain ⟨v,hv⟩ := max_attained G hn
  obtain ⟨Q,hsub,hcl,hQ⟩ := local_clique_exists G v
  rw [hv] at hQ
  let X := outside G Q
  let A := boundary G Q
  have hpart : Q.card + A.card + X.card = n := boundary_partition G Q
  have hvX : v ∈ X := by
    apply mem_outside.mpr
    constructor
    · intro h
      exact (mem_nonneighbors.mp (hsub h)).1 rfl
    · intro x hx
      exact (mem_nonneighbors.mp (hsub hx)).2
  have hxAtt : X ⊆ attainers G := by
    intro x hx
    have hx' := mem_outside.mp hx
    have hs : Q ⊆ nonneighbors G x := by
      intro u hu
      exact mem_nonneighbors.mpr ⟨fun e => hx'.1 (e ▸ hu),hx'.2 u hu⟩
    have hlo := local_clique_card_le hs hcl
    have hHi := local_le_max G x
    exact mem_attainers.mpr (by omega)
  have hcount := Finset.card_le_card hxAtt
  have hq₂ : 2 ≤ Q.card := by omega
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega : 0 < Q.card)
  have hAne : A.Nonempty := boundary_nonempty hc hQne ⟨v,hvX⟩
  have haP := Finset.card_pos.mpr hAne
  by_cases hlarge : 4 ≤ Q.card + A.card
  · obtain ⟨D,hDQ,hDA,hDcard⟩ := dominate_clique_and_boundary hcl hq₂ hAne hlarge
    obtain ⟨E,hEX,hEcard⟩ := dominate_outside_with_budget hc hQne
    refine ⟨D ∪ E,?_,?_⟩
    · intro w
      by_cases hwQ : w ∈ Q
      · obtain ⟨d,hd,ha⟩ := hDQ w hwQ
        exact ⟨d,Finset.mem_union_left _ hd,ha⟩
      by_cases hwA : w ∈ A
      · obtain ⟨d,hd,ha⟩ := hDA w hwA
        exact ⟨d,Finset.mem_union_left _ hd,ha⟩
      have hwX : w ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [A,hwQ,hwA]⟩
      obtain ⟨d,hd,ha⟩ := hEX w hwX
      exact ⟨d,Finset.mem_union_right _ hd,ha⟩
    · have hh := Finset.card_union_le D E
      change E.card ≤ X.card at hEcard
      change 2 * D.card ≤ Q.card + A.card at hDcard
      omega
  · have hA' : A.card = 1 := by omega
    obtain ⟨D,hD,hDcard⟩ := exceptional_two_one hc hcl hA' ⟨v,hvX⟩
    change D.card ≤ X.card + 1 at hDcard
    exact ⟨D,hD,by omega⟩

theorem verified : Wowii.Spec.C304.meaningfulStatement := by
  intro n G hn hc hnc
  have hM := max_le_order G
  by_cases he : complementOpenMax G < n
  · exact verified_short n G hn hc hnc he
  · exact max_equals_order_case G hn hc hnc (by omega)


theorem verified_zero_refutation : Wowii.Spec.C304.zeroConventionRefutation := by
  classical
  intro h
  let G : SimpleGraph (Fin 3) := ⊤
  have hc : G.Connected := by
    refine ⟨fun x y => ?_⟩
    by_cases he : x = y
    · rw [he]
    · have hh : G.Adj x y := by simpa [G] using he
      exact hh.reachable
  have hM : complementOpenMax G = 0 := by simp [G,complementOpenMax]
  have hnon (v : Fin 3) : nonneighbors G v = ∅ := by
    ext x
    simp only [mem_nonneighbors,Finset.notMem_empty,iff_false]
    rintro ⟨hne,hn⟩
    exact hn (by simpa [G] using Ne.symm hne)
  have hloc (v : Fin 3) : localCliqueSize G v = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold localCliqueSize
    apply Finset.sup_le
    intro S hS
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    rw [hnon v] at hsub
    have he : S = ∅ := Finset.Subset.antisymm hsub (Finset.empty_subset _)
    rw [he, Finset.card_empty]
  have hq : maxLocalClique G = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold maxLocalClique
    exact Finset.sup_le (fun v _ => (hloc v).le)
  have hf : (attainers G).card = 3 := by simp [attainers,hloc,hq]
  obtain ⟨D,hD,hs⟩ := h 3 G (by decide) hc
  rw [hf,hM] at hs
  obtain ⟨x,hx,_⟩ := hD 0
  obtain ⟨y,hy,ha⟩ := hD x
  have hsub : ({x,y} : Finset (Fin 3)) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hD₂ := Finset.card_le_card hsub
  rw [Finset.card_pair ha.ne] at hD₂
  omega

end Wowii.Proofs.C304
