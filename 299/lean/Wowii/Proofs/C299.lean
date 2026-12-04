import Wowii.Spec.C299

namespace Wowii.Proofs.C299
open Classical

def hitsAll {V : Type*} (T : Finset V) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, ∃ v ∈ e, v ∈ T

noncomputable def deleteIncident {V : Type*} (E : Finset (Finset V))
    (S : Finset V) : Finset (Finset V) :=
  E.filter (fun e => Disjoint e S)

theorem transversal_reduction_step {V : Type*} (A : Finset V)
    (E : Finset (Finset V)) (S X T : Finset V)
    (hS : S ⊆ A) (hX : X ⊆ S) (hT : T ⊆ A \ S)
    (hXhit : ∀ e ∈ E, ¬ Disjoint e S → ∃ v ∈ e, v ∈ X)
    (hThit : hitsAll T (deleteIncident E S))
    (hpay : 4 * X.card + (deleteIncident E S).card ≤ S.card + E.card)
    (hsmall : 4 * T.card ≤ (A \ S).card + (deleteIncident E S).card) :
    ∃ U : Finset V, U ⊆ A ∧ hitsAll U E ∧ 4 * U.card ≤ A.card + E.card := by
  classical
  have hcard := Finset.card_union_le X T
  have hs := Finset.card_le_card hS
  have hs' := Finset.card_sdiff_of_subset hS
  refine ⟨X ∪ T, ?_, ?_, ?_⟩
  · exact Finset.union_subset (hX.trans hS) (hT.trans Finset.sdiff_subset)
  · intro e he
    by_cases h : Disjoint e S
    · obtain ⟨v, hv, hvt⟩ := hThit e (Finset.mem_filter.mpr ⟨he,h⟩)
      exact ⟨v, hv, Finset.mem_union_right _ hvt⟩
    · obtain ⟨v, hv, hvx⟩ := hXhit e he h
      exact ⟨v,hv,Finset.mem_union_left _ hvx⟩
  · omega

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Classical

noncomputable def weight {V : Type*} (E : Finset (Finset V)) : ℕ :=
  ∑ e ∈ E, max 1 (4-e.card)

theorem weighted_transversal_reduction_step {V : Type*} (A : Finset V)
    (E : Finset (Finset V)) (S X T : Finset V)
    (hS : S ⊆ A) (hX : X ⊆ S) (hT : T ⊆ A \ S)
    (hXhit : ∀ e ∈ E, ¬ Disjoint e S → ∃ v ∈ e, v ∈ X)
    (hThit : hitsAll T (deleteIncident E S))
    (hpay : 4 * X.card + weight (deleteIncident E S) ≤ S.card + weight E)
    (hsmall : 4 * T.card ≤ (A \ S).card + weight (deleteIncident E S)) :
    ∃ U : Finset V, U ⊆ A ∧ hitsAll U E ∧ 4 * U.card ≤ A.card + weight E := by
  classical
  have hcard := Finset.card_union_le X T
  have hs := Finset.card_le_card hS
  have hs' := Finset.card_sdiff_of_subset hS
  refine ⟨X ∪ T, Finset.union_subset (hX.trans hS) (hT.trans Finset.sdiff_subset), ?_, ?_⟩
  · intro e he
    by_cases h : Disjoint e S
    · obtain ⟨v,hv,hvt⟩ := hThit e (Finset.mem_filter.mpr ⟨he,h⟩)
      exact ⟨v,hv,Finset.mem_union_right _ hvt⟩
    · obtain ⟨v,hv,hvx⟩ := hXhit e he h
      exact ⟨v,hv,Finset.mem_union_left _ hvx⟩
  · omega
end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Classical

theorem weight_budget_removed {V : Type*} (E D : Finset (Finset V)) (S : Finset V)
    (hDE : D ⊆ E) (hrem : ∀ e ∈ D, ¬ Disjoint e S) :
    weight (deleteIncident E S) + weight D ≤ weight E := by
  classical
  have hdis : Disjoint (deleteIncident E S) D := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact hrem e h₂ (Finset.mem_filter.mp h₁).2
  have hin : deleteIncident E S ∪ D ⊆ E :=
    Finset.union_subset (Finset.filter_subset _ _) hDE
  unfold weight
  rw [← Finset.sum_union hdis]
  exact Finset.sum_le_sum_of_subset hin

theorem reducible_small_edge {V : Type*} (A : Finset V) (E : Finset (Finset V))
    (e : Finset V) (he : e ∈ E) (hn : e.Nonempty) (hc : e.card ≤ 2)
    (hin : e ⊆ A) :
    ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
      (∀ f ∈ E, ¬ Disjoint f S → ∃ v ∈ f, v ∈ X) ∧
      4*X.card + weight (deleteIncident E S) ≤ S.card + weight E := by
  classical
  obtain ⟨x,hx⟩ := hn
  have hne0 : e.Nonempty := ⟨x,hx⟩
  have hsingleton (v : V) (hv : v ∈ A) (D : Finset (Finset V))
      (hD : D ⊆ E) (hDv : ∀ f ∈ D, v ∈ f) (hw : 3 ≤ weight D) :
      ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
        (∀ f ∈ E, ¬ Disjoint f S → ∃ v ∈ f, v ∈ X) ∧
        4*X.card + weight (deleteIncident E S) ≤ S.card + weight E := by
    refine ⟨{v},{v},by simp,by simpa using hv,Finset.Subset.rfl,?_ ,?_⟩
    · intro f _ h
      have hmem : v ∈ f := by simpa using h
      exact ⟨v,hmem,by simp⟩
    · have hh := weight_budget_removed E D {v} hD fun f hf => by simpa using hDv f hf
      simp only [Finset.card_singleton, mul_one]
      omega
  by_cases h1 : e.card=1
  · apply hsingleton x (hin hx) {e} (by simpa using he) _ _
    · simpa using hx
    · simp [weight, h1]
  have h2 : e.card=2 := by
    have hp := Finset.card_pos.mpr hne0
    omega
  by_cases hh : ∃ v ∈ e, ∃ f ∈ E, f ≠ e ∧ v ∈ f
  · obtain ⟨v,hve,f,hfe,hne,hvf⟩ := hh
    apply hsingleton v (hin hve) (insert f {e}) _ _ _
    · exact Finset.insert_subset_iff.mpr ⟨hfe,by simpa using he⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hvf
      · rwa [Finset.mem_singleton.mp ha]
    · have hfmem : f ∉ ({e}:Finset (Finset V)) := by simpa using hne
      simp only [weight, Finset.sum_insert hfmem, Finset.sum_singleton, h2]
      omega
  · refine ⟨e,{x},hne0,hin,by simpa using hx,?_ ,?_⟩
    · intro f hf hg
      have hfe : f=e := by
        by_contra hn'
        obtain ⟨v,hv1,hv2⟩ := Finset.not_disjoint_iff.mp hg
        exact hh ⟨v,hv2,f,hf,hn',hv1⟩
      exact ⟨x,hfe.symm ▸ hx,by simp⟩
    · have hh' := weight_budget_removed E {e} e (by simpa using he) fun f hf => by
        rw [Finset.mem_singleton.mp hf, Finset.disjoint_left]
        exact fun dis => dis hx hx
      simp only [weight,Finset.sum_singleton,h2] at hh'
      change 4*({x}:Finset V).card + weight (deleteIncident E e) ≤ e.card + weight E
      simp only [Finset.card_singleton, mul_one, h2]
      unfold weight
      omega
end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Classical

theorem reducible_mixed_incidence {V : Type*} (A : Finset V) (E : Finset (Finset V))
    (e f : Finset V) (u v : V) (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (he : e ∈ E) (hf : f ∈ E) (hef : e ≠ f)
    (heu : u ∈ e) (hfu : u ∈ f)
    (hvonly : ∀ g ∈ E, v ∈ g → g = e) :
    ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
      (∀ g ∈ E, ¬ Disjoint g S → ∃ w ∈ g, w ∈ X) ∧
      4 * X.card + weight (deleteIncident E S) ≤ S.card + weight E := by
  classical
  let S : Finset V := {u, v}
  have hS : S ⊆ A := Finset.insert_subset_iff.mpr ⟨hu, by simpa using hv⟩
  have hcardS : S.card = 2 := by simp [S, Finset.card_pair huv]
  have huS : u ∈ S := by simp [S]
  have hit : ∀ g ∈ E, ¬ Disjoint g S → u ∈ g := by
    intro g hg hh
    obtain ⟨w, hwg, hws⟩ := Finset.not_disjoint_iff.mp hh
    have hor : w = u ∨ w = v := by simpa [S] using hws
    rcases hor with rfl | rfl
    · exact hwg
    · rwa [hvonly g hg hwg]
  have hrem : ∀ g ∈ ({e, f} : Finset (Finset V)), ¬ Disjoint g S := by
    intro g hg
    have hor : g = e ∨ g = f := by simpa using hg
    apply Finset.not_disjoint_iff.mpr
    refine ⟨u, ?_, huS⟩
    rcases hor with rfl | rfl
    · exact heu
    · exact hfu
  have hsub : ({e, f} : Finset (Finset V)) ⊆ E :=
    Finset.insert_subset_iff.mpr ⟨he, by simpa using hf⟩
  have hb := weight_budget_removed E {e, f} S hsub hrem
  have hw : 2 ≤ weight ({e, f} : Finset (Finset V)) := by
    have hn : e ∉ ({f} : Finset (Finset V)) := by simpa using hef
    simp only [weight, Finset.sum_insert hn, Finset.sum_singleton]
    omega
  refine ⟨S, {u}, ⟨u, huS⟩, hS, by simpa using huS, ?_, ?_⟩
  · intro g hg hgs
    exact ⟨u, hit g hg hgs, by simp⟩
  · simp only [Finset.card_singleton, mul_one, hcardS]
    omega

theorem reducible_isolated_triple {V : Type*} (A : Finset V) (E : Finset (Finset V))
    (e : Finset V) (u : V) (he : e ∈ E) (hu : u ∈ e) (hcard : e.card = 3)
    (heA : e ⊆ A) (hisol : ∀ g ∈ E, ¬ Disjoint g e → g = e) :
    ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
      (∀ g ∈ E, ¬ Disjoint g S → ∃ w ∈ g, w ∈ X) ∧
      4 * X.card + weight (deleteIncident E S) ≤ S.card + weight E := by
  classical
  have hneg : ∀ g ∈ ({e} : Finset (Finset V)), ¬ Disjoint g e := by
    intro g hg
    rw [Finset.mem_singleton.mp hg]
    exact Finset.not_disjoint_iff.mpr ⟨u, hu, hu⟩
  have hb := weight_budget_removed E {e} e (by simpa using he) hneg
  refine ⟨e, {u}, ⟨u, hu⟩, heA, by simpa using hu, ?_, ?_⟩
  · intro g hg hge
    rw [hisol g hg hge]
    exact ⟨u, hu, by simp⟩
  · simp only [Finset.card_singleton, mul_one, hcard]
    change weight (deleteIncident E e) + weight ({e} : Finset (Finset V)) ≤ weight E at hb
    have hw : 1 ≤ weight ({e} : Finset (Finset V)) := by simp [weight]
    omega

end Wowii.Proofs.C299

open Classical
theorem dual_neighbors_at_least_three {V : Type*} (E : Finset (Finset V))
    (e : Finset V) (_he : e ∈ E) (h3 : 3 ≤ e.card)
    (hinc : ∀ v ∈ e, 2 ≤ (E.filter (fun f => v ∈ f)).card)
    (hlinear : ∀ f ∈ E, f ≠ e → (e ∩ f).card ≤ 1) :
    3 ≤ (E.filter (fun f => f ≠ e ∧ ¬Disjoint e f)).card := by
  classical
  have hc : ∀ v, ∃ f, v ∈ e → f ∈ E ∧ f ≠ e ∧ v ∈ f := by
    intro v
    by_cases hv : v ∈ e
    · have hns : ¬ (E.filter (fun f => v ∈ f)) ⊆ {e} := by
        intro hs
        have h := Finset.card_le_card hs
        have hh := hinc v hv
        simp only [Finset.card_singleton] at h
        omega
      obtain ⟨f, hf, hne⟩ := Finset.not_subset.mp hns
      exact ⟨f, fun _ => ⟨(Finset.mem_filter.mp hf).1,
        fun heq => hne (Finset.mem_singleton.mpr heq), (Finset.mem_filter.mp hf).2⟩⟩
    · exact ⟨e, fun h => (hv h).elim⟩
  choose f hf using hc
  have hinj : Set.InjOn f (↑e : Set V) := by
    intro a ha b hb hab
    have hfa := hf a ha
    have hfb := hf b hb
    exact Finset.card_le_one_iff.mp (hlinear _ hfa.1 hfa.2.1)
      (Finset.mem_inter.mpr ⟨ha,hfa.2.2⟩)
      (Finset.mem_inter.mpr ⟨hb, hab.symm ▸ hfb.2.2⟩)
  have hsub : e.image f ⊆ E.filter (fun g => g ≠ e ∧ ¬Disjoint e g) := by
    intro g hg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
    have h := hf v hv
    exact Finset.mem_filter.mpr ⟨h.1,h.2.1,Finset.not_disjoint_iff.mpr ⟨v,hv,h.2.2⟩⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at h
  exact h3.trans h
open Classical
namespace Wowii.Proofs.C299

theorem cycle_of_min_two {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
  classical
  by_contra! hn
  have ha : G.IsAcyclic := fun v p hp => hn v p hp
  let a : V := Classical.choice inferInstance
  let c := G.connectedComponentMk a
  let A := c.toSimpleGraph
  letI : Fintype c.supp := Fintype.ofFinite _
  have ht : A.IsTree := ha.isTree_connectedComponent c
  let a' : c.supp := ⟨a,rfl⟩
  have lifts (x : c.supp) (y : V) (hy : G.Adj x.val y) : y ∈ c.supp := by
    have hx : G.connectedComponentMk x.val = c := x.property
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := G) hy).symm.trans hx
  have hd (x : c.supp) : A.degree x = G.degree x := by
    let emb : c.supp ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have hh : (A.neighborFinset x).map emb = G.neighborFinset x.val := by
      ext y
      rw [Finset.mem_map,SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨u,hu,rfl⟩
        simpa only [SimpleGraph.mem_neighborFinset] using hu
      · intro hy
        let u : c.supp := ⟨y,lifts x y hy⟩
        refine ⟨u,?_,rfl⟩
        simpa only [SimpleGraph.mem_neighborFinset] using hy
    rw [SimpleGraph.degree,SimpleGraph.degree,← hh,Finset.card_map]
  have hpos : 0 < (A.neighborFinset a').card := by
    change 0 < A.degree a'
    rw [hd]
    have := hdeg a
    exact lt_of_lt_of_le (by decide : 0 < 2) this
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hpos
  have hbAdj : A.Adj a' b := by simpa only [SimpleGraph.mem_neighborFinset] using hb
  have hbne := hbAdj.ne
  letI : Nontrivial c.supp := ⟨a',b,hbne⟩
  obtain ⟨x,hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  have hx' := hdeg x.val
  rw [hd] at hx
  omega


theorem shortest_cycle_of_min_two {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
      ∀ (w : V) (q : G.Walk w w), q.IsCycle → p.length ≤ q.length := by
  classical
  let S : Set ℕ := {k | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = k}
  obtain ⟨v,p,hp⟩ := cycle_of_min_two G hdeg
  have hne : S.Nonempty := ⟨p.length,v,p,hp,rfl⟩
  obtain ⟨w,q,hq,hqS⟩ := Nat.sInf_mem hne
  refine ⟨w,q,hq,?_⟩
  intro u s hs
  rw [hqS]
  exact Nat.sInf_le (show s.length ∈ S from ⟨u,s,hs,rfl⟩)


theorem endpoint_edge_length_one {V : Type*} {G : SimpleGraph V} {u v : V}
    {q : G.Walk u v} (hq : q.IsPath) (he : s(u,v) ∈ q.edges) : q.length = 1 := by
  cases q with
  | nil => simp at he
  | @cons x y z h p =>
    rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at he
    rcases he with hfirst | htail
    · rcases Sym2.eq_iff.mp hfirst with hsame | hswap
      · have hyz := hsame.2
        subst v
        have heq := (SimpleGraph.Walk.isPath_iff_eq_nil p).mp hq.of_cons
        simp [heq]
      · exact (h.ne hswap.1).elim
    · have hx := p.fst_mem_support_of_mem_edges htail
      have hn : u ∉ p.support := by
        have hn := hq.support_nodup
        rw [SimpleGraph.Walk.support_cons,List.nodup_cons] at hn
        exact hn.1
      exact (hn hx).elim

theorem no_short_path_before_cycle {V : Type*} {G : SimpleGraph V}
    {s u v : V} {p : G.Walk s s}
    (hmin : ∀ (w : V) (q : G.Walk w w), q.IsCycle → p.length ≤ q.length)
    (h : G.Adj v u) {q : G.Walk u v} (hq : q.IsPath) (hlo : 2 ≤ q.length) :
    p.length ≤ q.length + 1 := by
  have hne : s(v,u) ∉ q.edges := by
    intro he
    have hf : s(u,v) ∈ q.edges := by
      rwa [Sym2.eq_swap]
    have := endpoint_edge_length_one hq hf
    omega
  have hcy := (SimpleGraph.Walk.cons_isCycle_iff q h).mpr ⟨hq,hne⟩
  simpa only [SimpleGraph.Walk.length_cons] using hmin v (SimpleGraph.Walk.cons h q) hcy

end Wowii.Proofs.C299

namespace Wowii.Proofs.C299

def dualSimple {V : Type*} (E : Finset (Finset V)) : SimpleGraph (↑E : Set (Finset V)) where
  Adj x y := x ≠ y ∧ ¬ Disjoint x.val y.val
  symm := fun {_ _} h => ⟨h.1.symm,fun he => h.2 he.symm⟩
  loopless := fun _ h => h.1 rfl

theorem dual_degree_eq {V : Type*} (E : Finset (Finset V)) (x : (↑E : Set (Finset V))) :
    (by classical exact (dualSimple E).degree x) =
      (by classical exact (E.filter (fun f => f ≠ x.val ∧ ¬Disjoint x.val f)).card) := by
  classical
  let e : (↑E : Set (Finset V)) ↪ Finset V := ⟨Subtype.val,Subtype.val_injective⟩
  have h : ((dualSimple E).neighborFinset x).map e =
      E.filter (fun f => f ≠ x.val ∧ ¬Disjoint x.val f) := by
    ext f
    rw [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hu' : (dualSimple E).Adj x u := by simpa only [SimpleGraph.mem_neighborFinset] using hu
      exact ⟨u.property,fun he => hu'.1 (Subtype.ext he.symm),hu'.2⟩
    · rintro ⟨hf,hfx,hd⟩
      let u : (↑E : Set (Finset V)) := ⟨f,hf⟩
      have hu : (dualSimple E).Adj x u := ⟨fun he => hfx (congrArg Subtype.val he).symm,hd⟩
      exact ⟨u,by simpa only [SimpleGraph.mem_neighborFinset] using hu,rfl⟩
  rw [← h,Finset.card_map,SimpleGraph.degree]

theorem dual_shortest_cycle {V : Type*} (E : Finset (Finset V)) (hne : E.Nonempty)
    (h3 : ∀ e ∈ E, 3 ≤ e.card)
    (hinc : ∀ e ∈ E, ∀ v ∈ e, 2 ≤ (by classical exact (E.filter (fun f => v ∈ f)).card))
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, f ≠ e → (by classical exact (e ∩ f).card) ≤ 1) :
    ∃ (v : (↑E : Set (Finset V))) (p : (dualSimple E).Walk v v), p.IsCycle ∧
      ∀ (w : (↑E : Set (Finset V))) (q : (dualSimple E).Walk w w), q.IsCycle → p.length ≤ q.length := by
  classical
  obtain ⟨e,he⟩ := hne
  letI : Nonempty (↑E : Set (Finset V)) := ⟨⟨e,he⟩⟩
  apply shortest_cycle_of_min_two
  intro x
  rw [dual_degree_eq]
  exact (by decide : 2 ≤ 3).trans
    (dual_neighbors_at_least_three E x.val x.property (h3 _ x.property)
      (hinc _ x.property) (hlinear _ x.property))

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299

theorem cycle_segment_path {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) (i j : ℕ) (hij : i ≤ j) (hj : j < p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.IsPath ∧ q.length = j-i := by
  let q := (p.drop i).take (j-i)
  have hlen : q.length = j-i := by
    unfold q
    rw [SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_length,min_eq_left (by omega)]
  have he : (p.drop i).getVert (j-i) = p.getVert j := by
    rw [SimpleGraph.Walk.drop_getVert,show i+(j-i)=j by omega]
  have hcoord (k : ℕ) (hk : k ≤ j-i) : q.getVert k = p.getVert (i+k) := by
    unfold q
    rw [SimpleGraph.Walk.take_getVert,min_eq_right hk,SimpleGraph.Walk.drop_getVert]
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def,List.nodup_iff_injective_get]
    intro a b hab
    have ha : a.val ≤ q.length := by have h := a.isLt; have hh := q.length_support; omega
    have hb : b.val ≤ q.length := by have h := b.isLt; have hh := q.length_support; omega
    have huv : q.getVert a.val = q.getVert b.val := by
      rw [q.getVert_eq_support_getElem ha,q.getVert_eq_support_getElem hb]
      exact hab
    have hac : a.val ≤ j-i := by omega
    have hbc : b.val ≤ j-i := by omega
    rw [hcoord _ hac,hcoord _ hbc] at huv
    have hh := hp.getVert_injOn' (by change i+a.val ≤ p.length-1; omega)
      (by change i+b.val ≤ p.length-1; omega) huv
    exact Fin.ext (by omega)
  refine ⟨q.copy rfl he,?_,?_⟩
  · simpa using hq
  · simpa using hlen

theorem shortest_cycle_no_chord {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle)
    (hmin : ∀ (w : V) (q : G.Walk w w), q.IsCycle → p.length ≤ q.length)
    (i j : ℕ) (hh : i+2 ≤ j) (hj : j < p.length) (hg : j-i+1 < p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro ha
  obtain ⟨q,hq,hq'⟩ := cycle_segment_path hp i j (by omega) hj
  have h := no_short_path_before_cycle hmin ha.symm hq (by omega)
  omega

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299

def cycleNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val+1) % k,Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem alternating_cycle_prefix {V : Type*} {k : ℕ}
    (e : Fin k → Finset V) (x : Fin k → V)
    (h₀ : ∀ i, x i ∈ e i) (h₁ : ∀ i, x i ∈ e (cycleNext i)) :
    ∃ T : Finset V, T ⊆ Finset.univ.image x ∧ T.card ≤ k/2 ∧
      ∀ i : Fin k, i.val < 2*(k/2) → ∃ v ∈ e i, v ∈ T := by
  classical
  let idx : Fin (k/2) → Fin k := fun j => ⟨2*j.val,by have := j.isLt; omega⟩
  let T := Finset.univ.image (x ∘ idx)
  refine ⟨T,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨idx j,Finset.mem_univ _,rfl⟩
  · exact Finset.card_image_le.trans_eq (by simp)
  · intro i hi
    let j : Fin (k/2) := ⟨i.val/2,by omega⟩
    have hhit : x (idx j) ∈ e i := by
      by_cases h : i.val % 2 = 0
      · have heq : idx j = i := by
          apply Fin.ext
          change 2*(i.val/2)=i.val
          omega
        exact heq ▸ h₀ (idx j)
      · have ho : 2*(i.val/2)+1=i.val := by omega
        have heq : cycleNext (idx j) = i := by
          apply Fin.ext
          change (2*(i.val/2)+1)%k = i.val
          rw [ho,Nat.mod_eq_of_lt i.isLt]
        exact heq ▸ h₁ (idx j)
    exact ⟨x (idx j),hhit,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

theorem alternating_even_cycle {V : Type*} {k : ℕ}
    (e : Fin k → Finset V) (x : Fin k → V) (hk : k%2=0)
    (h₀ : ∀ i, x i ∈ e i) (h₁ : ∀ i, x i ∈ e (cycleNext i)) :
    ∃ T : Finset V, T ⊆ Finset.univ.image x ∧ T.card ≤ k/2 ∧
      ∀ i : Fin k, ∃ v ∈ e i, v ∈ T := by
  obtain ⟨T,hS,hc,hT⟩ := alternating_cycle_prefix e x h₀ h₁
  exact ⟨T,hS,hc,fun i => hT i (by have := i.isLt; omega)⟩

theorem alternating_odd_cycle {V : Type*} {k : ℕ}
    (e : Fin k → Finset V) (x : Fin k → V) (hk : k%2=1)
    (h₀ : ∀ i, x i ∈ e i) (h₁ : ∀ i, x i ∈ e (cycleNext i))
    (z : V) (hz : ∀ i : Fin k, i.val = k-1 → z ∈ e i) :
    ∃ T : Finset V, (by classical exact T ⊆ insert z (Finset.univ.image x)) ∧ T.card ≤ k/2+1 ∧ z ∈ T ∧
      ∀ i : Fin k, ∃ v ∈ e i, v ∈ T := by
  classical
  obtain ⟨T,hS,hc,hT⟩ := alternating_cycle_prefix e x h₀ h₁
  refine ⟨insert z T,?_,?_,?_,?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (hS h)
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · exact Finset.mem_insert_self _ _
  · intro i
    by_cases h : i.val < 2*(k/2)
    · obtain ⟨v,hv,hv'⟩ := hT i h
      exact ⟨v,hv,Finset.mem_insert_of_mem hv'⟩
    · have hi := i.isLt
      exact ⟨z,hz i (by omega), Finset.mem_insert_self _ _⟩

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299

theorem alternating_cycle_reduction {V : Type*} {k : ℕ} (A : Finset V)
    (E : Finset (Finset V)) (hk : 0 < k) (e : Fin k → Finset V) (x : Fin k → V)
    (he : Function.Injective e) (hx : Function.Injective x)
    (heE : ∀ i, e i ∈ E) (hxA : ∀ i, x i ∈ A)
    (h₀ : ∀ i, x i ∈ e i) (h₁ : ∀ i, x i ∈ e (cycleNext i))
    (hinc : ∀ i f, f ∈ E → x i ∈ f → f = e i ∨ f = e (cycleNext i))
    (hodd : k%2=1 → ∃ z ∈ A, (∀ i, z ≠ x i) ∧
      (∀ i : Fin k, i.val = k-1 → z ∈ e i) ∧
      ∃ f ∈ E, z ∈ f ∧ (∀ i, f ≠ e i) ∧
        (∀ g ∈ E, z ∈ g → g = f ∨ ∃ i, g=e i)) :
    ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
      (∀ f ∈ E, ¬ Disjoint f S → ∃ v ∈ f, v ∈ X) ∧
      4*X.card + (deleteIncident E S).card ≤ S.card + E.card := by
  classical
  let U : Finset V := Finset.univ.image x
  let D : Finset (Finset V) := Finset.univ.image e
  have hUc : U.card = k := by
    unfold U
    rw [Finset.card_image_of_injective _ hx]
    simp
  have hDc : D.card = k := by
    unfold D
    rw [Finset.card_image_of_injective _ he]
    simp
  have hUA : U ⊆ A := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hxA i
  have hDE : D ⊆ E := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact heE i
  have hDhit : ∀ S : Finset V, U ⊆ S → ∀ f ∈ D, ¬ Disjoint f S := by
    intro S hUS f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.not_disjoint_iff.mpr ⟨x i,h₀ i,hUS (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  have hlocal : ∀ f ∈ E, ¬ Disjoint f U → f ∈ D := by
    intro f hf hn
    obtain ⟨y,hy,hyU⟩ := Finset.not_disjoint_iff.mp hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hyU
    rcases hinc i f hf hy with h | h
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩
    · exact Finset.mem_image.mpr ⟨cycleNext i,Finset.mem_univ _,h.symm⟩
  have hhitImg {T : Finset V}
      (ht : ∀ i, ∃ v ∈ e i, v ∈ T) : ∀ f ∈ D, ∃ v ∈ f, v ∈ T := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact ht i
  have hbudget {S : Finset V} {B : Finset (Finset V)} (hBE : B ⊆ E)
      (hB : ∀ f ∈ B, ¬Disjoint f S) :
      (deleteIncident E S).card+B.card ≤ E.card := by
    have hdis : Disjoint (deleteIncident E S) B := by
      rw [Finset.disjoint_left]
      intro f hf hb
      exact hB f hb (Finset.mem_filter.mp hf).2
    have hIncluded : deleteIncident E S ∪ B ⊆ E := Finset.union_subset (Finset.filter_subset _ _) hBE
    have hh := Finset.card_le_card hIncluded
    rwa [Finset.card_union_of_disjoint hdis] at hh
  by_cases hp : k%2=0
  · obtain ⟨T,ht,hc,hhit⟩ := alternating_even_cycle e x hp h₀ h₁
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hb := hbudget hDE (hDhit U (fun _ h => h))
    exact ⟨U,T,hne,hUA,ht,fun f hf h => hhitImg hhit f (hlocal f hf h),by omega⟩
  · have ho : k%2=1 := by omega
    obtain ⟨z,hzA,hzx,hzlast,f,hfE,hfz,hfo,hzc⟩ := hodd ho
    obtain ⟨T,ht,hc,hzT,hhit⟩ := alternating_odd_cycle e x ho h₀ h₁ z hzlast
    let S := insert z U
    let B := insert f D
    have hzU : z ∉ U := by
      intro hz
      obtain ⟨i,_,heq⟩ := Finset.mem_image.mp hz
      exact hzx i heq.symm
    have hfD : f ∉ D := by
      intro hf
      obtain ⟨i,_,heq⟩ := Finset.mem_image.mp hf
      exact hfo i heq.symm
    have hSc : S.card = k+1 := by rw [show S = insert z U from rfl, Finset.card_insert_of_notMem hzU,hUc]
    have hBc : B.card = k+1 := by rw [show B = insert f D from rfl, Finset.card_insert_of_notMem hfD,hDc]
    have hB (g : Finset V) (hg : g ∈ B) : ¬ Disjoint g S := by
      rcases Finset.mem_insert.mp hg with h | h
      · subst g
        exact Finset.not_disjoint_iff.mpr ⟨z,hfz,Finset.mem_insert_self _ _⟩
      · exact hDhit S (Finset.subset_insert _ _) g h
    have hBE : B ⊆ E := Finset.insert_subset hfE hDE
    have hb := hbudget hBE hB
    refine ⟨S,T,⟨z,Finset.mem_insert_self _ _⟩,Finset.insert_subset hzA hUA,ht,?_,by omega⟩
    intro g hg h
    obtain ⟨y,hy,hyS⟩ := Finset.not_disjoint_iff.mp h
    rcases Finset.mem_insert.mp hyS with h | h
    · subst y
      rcases hzc g hg hy with heq | ⟨i,heq⟩
      · exact ⟨z,hy,hzT⟩
      · exact heq.symm ▸ hhit i
    · have hDU := Finset.not_disjoint_iff.mpr ⟨y,hy,h⟩
      exact hhitImg hhit g (hlocal g hg hDU)

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299

theorem one_of_two_incident {V : Type*} (E : Finset (Finset V)) (x : V)
    (a b : Finset V) (hab : a ≠ b) (ha : a ∈ E) (hb : b ∈ E)
    (hxa : x ∈ a) (hxb : x ∈ b)
    (h : (by classical exact (E.filter (fun f => x ∈ f)).card) ≤ 2) :
    ∀ f ∈ E, x ∈ f → f=a ∨ f=b := by
  classical
  let F := E.filter (fun f => x ∈ f)
  have hin : ({a,b} : Finset (Finset V)) ⊆ F := by
    intro f hf
    rcases Finset.mem_insert.mp hf with hf | hf
    · subst f
      exact Finset.mem_filter.mpr ⟨ha,hxa⟩
    · obtain rfl := Finset.mem_singleton.mp hf
      exact Finset.mem_filter.mpr ⟨hb,hxb⟩
  have heq : ({a,b} : Finset (Finset V)) = F := by
    apply Finset.eq_of_subset_of_card_le hin
    rwa [Finset.card_pair hab]
  intro f hf hxf
  have hf' : f ∈ F := Finset.mem_filter.mpr ⟨hf,hxf⟩
  rw [← heq] at hf'
  simpa [Finset.mem_insert,Finset.mem_singleton] using hf'

theorem next_val {k : ℕ} (i : Fin k) :
    (cycleNext i).val = if i.val+1<k then i.val+1 else 0 := by
  unfold cycleNext
  dsimp only
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have hh : i.val+1=k := by have := i.isLt; omega
    simp [hh]

theorem next_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : cycleNext i ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  rw [next_val] at hh
  split at hh <;> omega

theorem next_next_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : cycleNext (cycleNext i) ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  rw [next_val, next_val] at hh
  split at hh <;> split at hh <;> omega

theorem label_cycle_neighbors {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) :
    (Function.Injective (fun i : Fin p.length => p.getVert i.val)) ∧
      ∀ i : Fin p.length, G.Adj (p.getVert i.val) (p.getVert (cycleNext i).val) := by
  constructor
  · intro a b h
    apply Fin.ext
    exact hp.getVert_injOn' (by change a.val≤p.length-1; have := a.isLt; omega)
      (by change b.val≤p.length-1; have := b.isLt; omega) h
  · intro i
    have he := p.adj_getVert_succ i.isLt
    rw [next_val]
    split
    · exact he
    · have hi : i.val+1=p.length := by have := i.isLt; omega
      rw [hi,SimpleGraph.Walk.getVert_length] at he
      simpa using he

theorem shared_labels_injective {V : Type*} {k : ℕ} (hk : 3 ≤ k)
    (E : Finset (Finset V)) (e : Fin k → Finset V) (x : Fin k → V)
    (he : Function.Injective e) (heE : ∀ i, e i ∈ E)
    (h₀ : ∀ i, x i ∈ e i) (h₁ : ∀ i, x i ∈ e (cycleNext i))
    (hInc : ∀ i, (by classical exact (E.filter (fun f => x i ∈ f)).card) ≤ 2) :
    Function.Injective x := by
  classical
  intro i j hij
  have he' := one_of_two_incident E (x i) (e i) (e (cycleNext i))
    (fun heq => next_ne (by omega) i (he heq).symm) (heE i) (heE (cycleNext i)) (h₀ i) (h₁ i) (hInc i)
  rcases he' (e j) (heE j) (hij.symm ▸ (h₀ j)) with h | h
  · exact (he h).symm
  · have hj := he h
    rcases he' (e (cycleNext j)) (heE _) (hij.symm ▸ (h₁ j)) with h' | h'
    · have hf := he h'
      exact False.elim (next_next_ne hk i (hj ▸ hf))
    · have hf := he h'
      exact False.elim (next_ne (by omega) j (hj.symm ▸ hf))

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299

theorem odd_extra_at_last {V : Type*} (A : Finset V) (E : Finset (Finset V))
    {v : (↑E : Set (Finset V))} {p : (dualSimple E).Walk v v} (hp : p.IsCycle)
    (hmin : ∀ (w : (↑E : Set (Finset V))) (q : (dualSimple E).Walk w w),
      q.IsCycle → p.length ≤ q.length)
    (hA : ∀ f ∈ E, f ⊆ A)
    (h3 : ∀ f ∈ E, 3 ≤ f.card)
    (hlinear : ∀ f ∈ E, ∀ g ∈ E, f ≠ g → (by classical exact (f∩g).card) ≤ 1)
    (hinc : ∀ x ∈ A, (by classical exact (E.filter (fun f => x ∈ f)).card) = 2)
    (x : Fin p.length → V) (_hxi : Function.Injective x)
    (h₀ : ∀ i, x i ∈ (p.getVert i.val).val)
    (h₁ : ∀ i, x i ∈ (p.getVert (cycleNext i).val).val) :
    ∃ z ∈ A, (∀ i, z ≠ x i) ∧
      (∀ i : Fin p.length, i.val = p.length-1 → z ∈ (p.getVert i.val).val) ∧
      ∃ f ∈ E, z ∈ f ∧ (∀ i : Fin p.length, f ≠ (p.getVert i.val).val) ∧
        (∀ g ∈ E, z ∈ g → g = f ∨ ∃ i : Fin p.length, g=(p.getVert i.val).val) := by
  classical
  let k := p.length
  have hk : 3 ≤ k := hp.three_le_length
  let e : Fin k → Finset V := fun i => (p.getVert i.val).val
  have heE : ∀ i, e i ∈ E := fun i => (p.getVert i.val).property
  have hei : Function.Injective e := fun a b h => (label_cycle_neighbors hp).1 (Subtype.ext h)
  let last : Fin k := ⟨k-1,by omega⟩
  let prev : Fin k := ⟨k-2,by omega⟩
  let first : Fin k := ⟨0,by omega⟩
  have hpv : cycleNext prev = last := by
    apply Fin.ext
    rw [next_val]
    change (if k-2+1<k then k-2+1 else 0) = k-1
    rw [if_pos (by omega)]
    omega
  have hfv : cycleNext last = first := by
    apply Fin.ext
    rw [next_val]
    change (if k-1+1<k then k-1+1 else 0)=0
    rw [if_neg (by omega)]
  have hvp : x prev ∈ e last := hpv ▸ (h₁ prev)
  have hvl : x last ∈ e last := h₀ last
  have hbl : x last ∈ e first := hfv ▸ (h₁ last)
  have hS : ¬e last ⊆ {x prev,x last} := by
    intro hs
    have h := Finset.card_le_card hs
    have hb := Finset.card_insert_le (x prev) ({x last} : Finset V)
    have h3' := h3 _ (heE last)
    simp only [Finset.card_singleton] at hb
    omega
  obtain ⟨z,hz,hznot⟩ := Finset.not_subset.mp hS
  have hzA := hA _ (heE last) hz
  have hzp : z ≠ x prev := fun hh => hznot (Finset.mem_insert.mpr (Or.inl hh))
  have hzl : z ≠ x last := fun hh => hznot
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hh)))
  have hn (i : Fin k) (hi : i ≠ last) : z ∉ e i := by
    intro hzi
    by_cases h : i=prev
    · subst i
      have hNE : e last ≠ e prev := by
        intro h
        have hh := congrArg Fin.val (hei h)
        change k-1=k-2 at hh
        omega
      have h2 := hlinear _ (heE last) _ (heE prev) hNE
      exact hzp (Finset.card_le_one_iff.mp h2
        (Finset.mem_inter.mpr ⟨hz,hzi⟩) (Finset.mem_inter.mpr ⟨hvp,h₀ prev⟩))
    · by_cases hf : i=first
      · subst i
        have hNE : e last ≠ e first := by
          intro h
          have hh := congrArg Fin.val (hei h)
          change k-1=0 at hh
          omega
        have h2 := hlinear _ (heE last) _ (heE first) hNE
        exact hzl (Finset.card_le_one_iff.mp h2
          (Finset.mem_inter.mpr ⟨hz,hzi⟩) (Finset.mem_inter.mpr ⟨hvl,hbl⟩))
      · have hlast : i.val ≠ k-1 := fun h => hi (Fin.ext h)
        have hprev : i.val ≠ k-2 := fun h' => h (Fin.ext h')
        have hfirst : i.val ≠ 0 := fun h' => hf (Fin.ext h')
        have hi' := i.isLt
        have hval : last.val = k-1 := rfl
        have hx := shortest_cycle_no_chord hp hmin i.val last.val (by omega) (by omega) (by omega)
        exact hx ⟨fun hh => hi ((label_cycle_neighbors hp).1 hh),
          Finset.not_disjoint_iff.mpr ⟨z,hzi,hz⟩⟩
  have hzf : ∀ i : Fin k, z ≠ x i := by
    intro i h
    by_cases heq : i=last
    · subst i
      exact hzl h
    · exact hn i heq (h.symm ▸ h₀ i)
  have hInc := hinc z hzA
  have hsub : ¬ (E.filter (fun f => z ∈ f)) ⊆ {e last} := by
    intro h
    have hh := Finset.card_le_card h
    simp only [Finset.card_singleton] at hh
    omega
  obtain ⟨f,hf,hfo⟩ := Finset.not_subset.mp hsub
  obtain ⟨hfE,hfz⟩ := Finset.mem_filter.mp hf
  have hfne : f ≠ e last := fun h => hfo (Finset.mem_singleton.mpr h)
  have hfo' (i : Fin k) : f ≠ e i := by
    intro h
    by_cases heq : i=last
    · subst i
      exact hfne h
    · exact hn i heq (h ▸ hfz)
  refine ⟨z,hzA,hzf,?_,f,hfE,hfz,hfo',?_⟩
  · intro i hi
    have h : i=last := Fin.ext hi
    exact h.symm ▸ hz
  · intro g hg hzg
    rcases one_of_two_incident E z f (e last) hfne hfE (heE last) hfz hz (by omega) g hg hzg with h | h
    · exact Or.inl h
    · exact Or.inr ⟨last,h⟩

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299

theorem linear_two_incidence_cycle_reduction {V : Type*} (A : Finset V)
    (E : Finset (Finset V)) (hE : E.Nonempty)
    (hA : ∀ f ∈ E, f ⊆ A)
    (h3 : ∀ f ∈ E, 3 ≤ f.card)
    (hlinear : ∀ f ∈ E, ∀ g ∈ E, f ≠ g → (by classical exact (f∩g).card) ≤ 1)
    (hinc : ∀ x ∈ A, (by classical exact (E.filter (fun f => x ∈ f)).card) = 2) :
    ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
      (∀ f ∈ E, ¬ Disjoint f S → ∃ v ∈ f, v ∈ X) ∧
      4*X.card + (deleteIncident E S).card ≤ S.card + E.card := by
  classical
  obtain ⟨v,p,hp,hmin⟩ := dual_shortest_cycle E hE h3
    (fun f hf x hx => by rw [hinc x (hA f hf hx)]) (fun f hf g hg h => hlinear f hf g hg h.symm)
  let k := p.length
  have hk : 3 ≤ k := hp.three_le_length
  let e : Fin k → Finset V := fun i => (p.getVert i.val).val
  have he : Function.Injective e := fun a b h => (label_cycle_neighbors hp).1 (Subtype.ext h)
  have heE (i : Fin k) : e i ∈ E := (p.getVert i.val).property
  have hshared (i : Fin k) : ∃ x ∈ e i, x ∈ e (cycleNext i) :=
    Finset.not_disjoint_iff.mp ((label_cycle_neighbors hp).2 i).2
  choose x h₀ h₁ using hshared
  have hxA (i : Fin k) := hA _ (heE i) (h₀ i)
  have hInc (i : Fin k) : (E.filter (fun f => x i ∈ f)).card ≤ 2 := by rw [hinc _ (hxA i)]
  have hxi := shared_labels_injective hk E e x he heE h₀ h₁ hInc
  have hAll (i : Fin k) : ∀ f ∈ E, x i ∈ f → f = e i ∨ f = e (cycleNext i) :=
    one_of_two_incident E (x i) (e i) (e (cycleNext i))
      (fun h => next_ne (by omega) i (he h).symm)
      (heE _) (heE _) (h₀ i) (h₁ i) (hInc i)
  exact alternating_cycle_reduction A E (by omega) e x he hxi heE hxA h₀ h₁ hAll
    (fun _ => odd_extra_at_last A E hp hmin hA h3 hlinear hinc x hxi h₀ h₁)

end Wowii.Proofs.C299

namespace Wowii.Proofs.C299
open Classical
theorem reducible_three_incident {V : Type*} (A : Finset V) (E : Finset (Finset V))
    (v : V) (hv : v ∈ A) (hd : 3 ≤ (E.filter (fun e => v ∈ e)).card) :
    ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
      (∀ f ∈ E, ¬ Disjoint f S → ∃ w ∈ f, w ∈ X) ∧
      4 * X.card + weight (deleteIncident E S) ≤ S.card + weight E := by
  classical
  let D := E.filter (fun e => v ∈ e)
  have hD : D ⊆ E := Finset.filter_subset _ _
  have hDv : ∀ f ∈ D, v ∈ f := fun f hf => (Finset.mem_filter.mp hf).2
  have hw : D.card ≤ weight D := by
    calc
      D.card = ∑ _ ∈ D, (1 : ℕ) := by simp
      _ ≤ weight D := Finset.sum_le_sum (fun e _ => le_max_left 1 (4 - e.card))
  refine ⟨{v}, {v}, by simp, by simpa using hv, Finset.Subset.rfl, ?_, ?_⟩
  · intro f _ h
    exact ⟨v, by simpa using h, by simp⟩
  · have hb := weight_budget_removed E D {v} hD fun f hf => by simpa using hDv f hf
    change 3 ≤ D.card at hd
    simp only [Finset.card_singleton, mul_one]
    omega
end Wowii.Proofs.C299


namespace Wowii.Proofs.C299
open Classical
theorem reducible_parallel_incidence {V : Type*} (A : Finset V) (E : Finset (Finset V))
    (e f : Finset V) (u v : V) (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (he : e ∈ E) (hf : f ∈ E) (hef : e ≠ f)
    (heu : u ∈ e) (hfu : u ∈ f)
    (hparallel : ∀ g ∈ E, v ∈ g → u ∈ g) :
    ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
      (∀ g ∈ E, ¬ Disjoint g S → ∃ w ∈ g, w ∈ X) ∧
      4 * X.card + weight (deleteIncident E S) ≤ S.card + weight E := by
  classical
  let S : Finset V := {u, v}
  have hS : S ⊆ A := Finset.insert_subset_iff.mpr ⟨hu, by simpa using hv⟩
  have hcardS : S.card = 2 := by simp [S, Finset.card_pair huv]
  have huS : u ∈ S := by simp [S]
  have hit : ∀ g ∈ E, ¬ Disjoint g S → u ∈ g := by
    intro g hg hh
    obtain ⟨w, hwg, hws⟩ := Finset.not_disjoint_iff.mp hh
    have hor : w = u ∨ w = v := by simpa [S] using hws
    rcases hor with rfl | rfl
    · exact hwg
    · exact hparallel g hg hwg
  have hrem : ∀ g ∈ ({e, f} : Finset (Finset V)), ¬ Disjoint g S := by
    intro g hg
    have hor : g = e ∨ g = f := by simpa using hg
    apply Finset.not_disjoint_iff.mpr
    refine ⟨u, ?_, huS⟩
    rcases hor with rfl | rfl
    · exact heu
    · exact hfu
  have hsub : ({e, f} : Finset (Finset V)) ⊆ E :=
    Finset.insert_subset_iff.mpr ⟨he, by simpa using hf⟩
  have hb := weight_budget_removed E {e, f} S hsub hrem
  have hw : 2 ≤ weight ({e, f} : Finset (Finset V)) := by
    have hn : e ∉ ({f} : Finset (Finset V)) := by simpa using hef
    simp only [weight, Finset.sum_insert hn, Finset.sum_singleton]
    omega
  refine ⟨S, {u}, ⟨u, huS⟩, hS, by simpa using huS, ?_, ?_⟩
  · intro g hg hgs
    exact ⟨u, hit g hg hgs, by simp⟩
  · simp only [Finset.card_singleton, mul_one, hcardS]
    omega


end Wowii.Proofs.C299

namespace Wowii.Proofs.C299
open Classical
theorem reduce_to_uniform_three {V : Type*} (A : Finset V) (E : Finset (Finset V))
    (hE : ∀ e ∈ E, e ⊆ A ∧ 3 ≤ e.card) :
    ∃ F : Finset (Finset V), (∀ f ∈ F, f ⊆ A ∧ f.card = 3) ∧ F.card ≤ weight E ∧
      ∀ T : Finset V, hitsAll T F → hitsAll T E := by
  classical
  have hchoice : ∀ e : ↥E, ∃ f : Finset V, f ⊆ e.val ∧ f.card = 3 := by
    intro e
    exact Finset.exists_subset_card_eq (hE e.val e.property).2
  choose tri htri hcard using hchoice
  refine ⟨E.attach.image tri, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨(htri e).trans (hE e.val e.property).1, hcard e⟩
  · have hw : E.card ≤ weight E := by
      calc
        E.card = ∑ _ ∈ E, (1 : ℕ) := by simp
        _ ≤ weight E := Finset.sum_le_sum fun e _ => le_max_left 1 (4-e.card)
    exact (Finset.card_image_le.trans (by simpa using hw))
  · intro T hT e he
    let e' : ↥E := ⟨e, he⟩
    have hm : tri e' ∈ E.attach.image tri :=
      Finset.mem_image.mpr ⟨e', Finset.mem_attach _ _, rfl⟩
    obtain ⟨v, hv, hvt⟩ := hT _ hm
    exact ⟨v, htri e' hv, hvt⟩
end Wowii.Proofs.C299

namespace Wowii.Proofs.C299

theorem triple_weight_eq_card {V : Type*} (E : Finset (Finset V))
    (h : ∀ e ∈ E, e.card = 3) : weight E = E.card := by
  classical
  unfold weight
  calc
    (∑ e ∈ E, max 1 (4-e.card)) = ∑ _ ∈ E, 1 := Finset.sum_congr rfl (by intro e he; rw [h e he]; decide)
    _ = E.card := by simp

theorem triple_reducible {V : Type*} (A : Finset V) (E : Finset (Finset V)) (hne : E.Nonempty)
    (hE : ∀ e ∈ E, e ⊆ A ∧ e.card = 3) :
    ∃ S X : Finset V, S.Nonempty ∧ S ⊆ A ∧ X ⊆ S ∧
      (∀ f ∈ E, ¬ Disjoint f S → ∃ v ∈ f, v ∈ X) ∧
      4*X.card + weight (deleteIncident E S) ≤ S.card + weight E := by
  classical
  by_contra hn
  let inc (v : V) := E.filter (fun f => v ∈ f)
  have hi (v : V) (hv : v ∈ A) : (inc v).card ≤ 2 := by
    by_contra! hh
    exact hn (reducible_three_incident A E v hv (show 3 ≤ (inc v).card by omega))
  have hex (v : V) (hv : v ∈ A) : (inc v).card = 2 := by
    have hle := hi v hv
    by_contra! hne
    by_cases hz : (inc v).card = 0
    · have hEmpty := Finset.card_eq_zero.mp hz
      have hall (f : Finset V) (hf : f ∈ E) : v ∉ f := by
        intro h
        have hm : f ∈ inc v := Finset.mem_filter.mpr ⟨hf,h⟩
        simp [hEmpty] at hm
      have heq : deleteIncident E {v} = E := by
        ext f
        simp only [deleteIncident,Finset.mem_filter]
        constructor
        · exact And.left
        · intro hf
          exact ⟨hf,by simpa using hall f hf⟩
      exact hn ⟨{v},∅,by simp,by simpa using hv,Finset.empty_subset _,by
        intro f hf hd
        exact (hd (by simpa using hall f hf)).elim,by simp [heq]⟩
    · have ho : (inc v).card = 1 := by omega
      obtain ⟨e,he⟩ := Finset.card_eq_one.mp ho
      have hm : e ∈ inc v := by simp [he]
      have heE := (Finset.mem_filter.mp hm).1
      have hev := (Finset.mem_filter.mp hm).2
      have hvonly (g : Finset V) (hg : g ∈ E) (hvg : v ∈ g) : g = e := by
        have hh : g ∈ inc v := Finset.mem_filter.mpr ⟨hg,hvg⟩
        simpa [he] using hh
      by_cases hmix : ∃ u ∈ e, (inc u).card ≥ 2
      · obtain ⟨u,hu,huc⟩ := hmix
        have huA := (hE e heE).1 hu
        have huv : u ≠ v := by
          intro h
          subst u
          omega
        have hs : ¬ inc u ⊆ {e} := by
          intro h
          have hh := Finset.card_le_card h
          simp only [Finset.card_singleton] at hh
          omega
        obtain ⟨f,hf,hne'⟩ := Finset.not_subset.mp hs
        have hfu := (Finset.mem_filter.mp hf).2
        have hfE := (Finset.mem_filter.mp hf).1
        have hef : e ≠ f := fun h => hne' (Finset.mem_singleton.mpr h.symm)
        exact hn (reducible_mixed_incidence A E e f u v huA hv huv heE hfE hef hu hfu hvonly)
      · have hisol (g : Finset V) (hg : g ∈ E) (hd : ¬Disjoint g e) : g=e := by
          obtain ⟨u,hug,hue⟩ := Finset.not_disjoint_iff.mp hd
          by_contra! hm
          have hsub : ({e,g} : Finset (Finset V)) ⊆ inc u := by
            intro f hf
            simp only [Finset.mem_insert,Finset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨heE,hue⟩
            · exact Finset.mem_filter.mpr ⟨hg,hug⟩
          have hh := Finset.card_le_card hsub
          rw [Finset.card_pair hm.symm] at hh
          exact hmix ⟨u,hue,hh⟩
        exact hn (reducible_isolated_triple A E e v heE hev (hE e heE).2 (hE e heE).1 hisol)
  have hlin (e : Finset V) (he : e ∈ E) (f : Finset V) (hf : f ∈ E) (hef : e ≠ f) :
      (e∩f).card ≤ 1 := by
    by_contra! hh
    have hne : (e∩f).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u,hu⟩ := hne
    have hrest : ((e∩f).erase u).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hu]
      omega
    obtain ⟨v,hv⟩ := hrest
    obtain ⟨hvne,hvm⟩ := Finset.mem_erase.mp hv
    obtain ⟨hue,huf⟩ := Finset.mem_inter.mp hu
    obtain ⟨hve,hvf⟩ := Finset.mem_inter.mp hvm
    have hvA := (hE e he).1 hve
    have huA := (hE e he).1 hue
    have hi2 := hi v hvA
    have hpar (g : Finset V) (hg : g ∈ E) (hvg : v ∈ g) : u ∈ g := by
      rcases one_of_two_incident E v e f hef he hf hve hvf hi2 g hg hvg with rfl | rfl
      · exact hue
      · exact huf
    exact hn (reducible_parallel_incidence A E e f u v huA hvA hvne.symm he hf hef hue huf hpar)
  obtain ⟨S,X,hs,hsA,hXS,hHit,hBudget⟩ :=
    linear_two_incidence_cycle_reduction A E hne (fun e he => (hE e he).1)
      (fun e he => by rw [(hE e he).2]) hlin hex
  have h1 := triple_weight_eq_card E (fun e he => (hE e he).2)
  have h2 := triple_weight_eq_card (deleteIncident E S)
    (fun e he => (hE e (Finset.mem_filter.mp he).1).2)
  exact hn ⟨S,X,hs,hsA,hXS,hHit,by rwa [h1,h2]⟩

end Wowii.Proofs.C299

namespace Wowii.Proofs.C299

theorem triple_transversal {V : Type*} (A : Finset V) (E : Finset (Finset V))
    (hE : ∀ e ∈ E, e ⊆ A ∧ e.card=3) :
    ∃ T : Finset V, T ⊆ A ∧ hitsAll T E ∧ 4*T.card ≤ A.card+E.card := by
  classical
  generalize hn : A.card = n
  induction n using Nat.strong_induction_on generalizing A E with
  | h n ih =>
    by_cases he : E.Nonempty
    · obtain ⟨S,X,hne,hs,hx,hhit,hpay⟩ := triple_reducible A E he hE
      have hsub : ∀ f ∈ deleteIncident E S, f ⊆ A \ S ∧ f.card=3 := by
        intro f hf
        obtain ⟨hfE,hfS⟩ := Finset.mem_filter.mp hf
        obtain ⟨hfA,hf3⟩ := hE f hfE
        refine ⟨?_,hf3⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hfA hx,fun h => Finset.disjoint_left.mp hfS hx h⟩
      have hlt : (A \ S).card < n := by
        rw [Finset.card_sdiff_of_subset hs,← hn]
        have := Finset.card_pos.mpr hne
        have _ := Finset.card_le_card hs
        omega
      obtain ⟨T,ht,hT,hbudget⟩ := ih _ hlt (A\S) (deleteIncident E S) hsub rfl
      have h1 := triple_weight_eq_card E (fun f hf => (hE f hf).2)
      have h2 := triple_weight_eq_card (deleteIncident E S) (fun f hf => (hsub f hf).2)
      rw [h1,h2] at hpay
      rw [← hn]
      exact transversal_reduction_step A E S X T hs hx ht hhit hT hpay hbudget
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp he
      exact ⟨∅,Finset.empty_subset _,by simp [hitsAll,h0],by simp⟩

theorem weighted_transversal {V : Type*} (A : Finset V) (E : Finset (Finset V))
    (hE : ∀ e ∈ E, e ⊆ A ∧ e.Nonempty) :
    ∃ T : Finset V, T ⊆ A ∧ hitsAll T E ∧ 4*T.card ≤ A.card+weight E := by
  classical
  generalize hn : A.card = n
  induction n using Nat.strong_induction_on generalizing A E with
  | h n ih =>
    by_cases hsmall : ∃ e ∈ E, e.card < 3
    · obtain ⟨e,he,hc⟩ := hsmall
      obtain ⟨S,X,hne,hs,hx,hHit,hPay⟩ := reducible_small_edge A E e he (hE e he).2 (by omega) (hE e he).1
      have hsub : ∀ f ∈ deleteIncident E S, f ⊆ A\S ∧ f.Nonempty := by
        intro f hf
        obtain ⟨hfE,hfS⟩ := Finset.mem_filter.mp hf
        refine ⟨?_,(hE f hfE).2⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨(hE f hfE).1 hx,fun h => Finset.disjoint_left.mp hfS hx h⟩
      have hlt : (A\S).card < n := by
        rw [Finset.card_sdiff_of_subset hs,← hn]
        have := Finset.card_pos.mpr hne
        have _ := Finset.card_le_card hs
        omega
      obtain ⟨T,ht,hT,hbudget⟩ := ih _ hlt (A\S) (deleteIncident E S) hsub rfl
      rw [← hn]
      exact weighted_transversal_reduction_step A E S X T hs hx ht hHit hT hPay hbudget
    · have ht : ∀ f ∈ E, f ⊆ A ∧ 3≤f.card := by
        intro f hf
        refine ⟨(hE f hf).1,?_⟩
        by_contra! h
        exact hsmall ⟨f,hf,h⟩
      obtain ⟨F,hF,hc,hHit⟩ := reduce_to_uniform_three A E ht
      obtain ⟨T,hTA,hTF,htb⟩ := triple_transversal A F hF
      exact ⟨T,hTA,hHit T hTF,by omega⟩

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299

theorem sum_image_le_sum_of_nonnegative {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → β) (g : β → ℕ) :
    (∑ b ∈ A.image f, g b) ≤ ∑ a ∈ A, g (f a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A h ih =>
    rw [Finset.image_insert,Finset.sum_insert h]
    by_cases hh : f a ∈ A.image f
    · rw [Finset.insert_eq_of_mem hh]
      omega
    · rw [Finset.sum_insert hh]
      omega

noncomputable def notServed {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun v => ¬ ∃ x ∈ D, G.Adj v x)

noncomputable def eligibleNbr {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) :=
  R.filter (G.Adj v)

theorem td_from_weighted_nbrs {n : ℕ} (G : SimpleGraph (Fin n)) (D R : Finset (Fin n))
    (h : ∀ v ∈ notServed G D, (eligibleNbr G R v).Nonempty) :
    4 * gammaT G ≤
      4 * D.card + R.card + ∑ v ∈ notServed G D, max 1 (4 - (eligibleNbr G R v).card) := by
  classical
  let B := notServed G D
  let F := B.image (eligibleNbr G R)
  have hF : ∀ f ∈ F, f ⊆ R ∧ f.Nonempty := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨Finset.filter_subset _ _,h x hx⟩
  obtain ⟨T,hTR,hHit,hbudget⟩ := weighted_transversal R F hF
  have hU : totalDominating G (D ∪ T) := by
    intro x
    by_cases hb : x ∈ B
    · have hf : eligibleNbr G R x ∈ F := Finset.mem_image_of_mem _ hb
      obtain ⟨y,hy,hyT⟩ := hHit _ hf
      exact ⟨y,Finset.mem_union_right _ hyT,(Finset.mem_filter.mp hy).2⟩
    · have hx : ∃ y ∈ D, G.Adj x y := by
        by_contra! hh
        apply hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun ⟨y,hy,he⟩ => hh y hy he⟩
      obtain ⟨y,hy,he⟩ := hx
      exact ⟨y,Finset.mem_union_left _ hy,he⟩
  have hMin : gammaT G ≤ (D∪T).card := by
    unfold gammaT
    exact Nat.sInf_le ⟨D∪T,hU,rfl⟩
  have hUnion := Finset.card_union_le D T
  have hweight : weight F ≤ ∑ v ∈ B, max 1 (4-(eligibleNbr G R v).card) := by
    unfold weight F
    exact sum_image_le_sum_of_nonnegative B (eligibleNbr G R) (fun f => max 1 (4-f.card))
  change 4 * gammaT G ≤ 4 * D.card + R.card + ∑ v ∈ B, max 1 (4-(eligibleNbr G R v).card)
  omega

theorem td_from_large_nbrs {n : ℕ} (G : SimpleGraph (Fin n)) (D R : Finset (Fin n))
    (h : ∀ v ∈ notServed G D, 3 ≤ (eligibleNbr G R v).card) :
    4 * gammaT G ≤ 4 * D.card + R.card + (notServed G D).card := by
  classical
  have hb := td_from_weighted_nbrs G D R
    (fun v hv => Finset.card_pos.mp (by have := h v hv; omega))
  have hconst : (∑ v ∈ notServed G D, max 1 (4-(eligibleNbr G R v).card)) =
      (notServed G D).card := by
    calc
      _ = ∑ _ ∈ notServed G D, 1 := Finset.sum_congr rfl (by intro v hv; have := h v hv; omega)
      _ = _ := by simp
  rwa [hconst] at hb

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299

noncomputable def leafSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.degree v = 1)

noncomputable def supportSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ u ∈ leafSet G, G.Adj v u)

theorem one_neighbor_only {n : ℕ} {G : SimpleGraph (Fin n)} {x y z : Fin n}
    (h : G.degree x = 1) (hy : G.Adj x y) (hz : G.Adj x z) : y=z := by
  classical
  have hy' : y ∈ G.neighborFinset x := by simpa using hy
  have hz' : z ∈ G.neighborFinset x := by simpa using hz
  have hc : (G.neighborFinset x).card ≤ 1 := h.le
  exact Finset.card_le_one_iff.mp hc hy' hz'

theorem leaves_not_adj {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 2<n)
    {x y : Fin n} (hx : x ∈ leafSet G) (hy : y ∈ leafSet G) : ¬ G.Adj x y := by
  classical
  intro ha
  have hdx : G.degree x = 1 := by simpa [leafSet] using hx
  have hdy : G.degree y = 1 := by simpa [leafSet] using hy
  have hclosed : ∀ {a b}, G.Walk a b → (a=x ∨ a=y) → b=x ∨ b=y := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u w z he p ih =>
      intro hh
      apply ih
      rcases hh with rfl | rfl
      · exact Or.inr (one_neighbor_only hdx he ha)
      · exact Or.inl (one_neighbor_only hdy he ha.symm)
  have hall : ∀ z : Fin n, z=x ∨ z=y := by
    intro z
    obtain ⟨p⟩ := hG.preconnected x z
    exact hclosed p (Or.inl rfl)
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {x,y} := by
    intro z _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hall z
  have hb := Finset.card_le_card hsub
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_pair ha.ne] at hb
  omega

theorem leaf_support_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 2<n) :
    Disjoint (leafSet G) (supportSet G) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hs
  have hh : ∃ u ∈ leafSet G, G.Adj x u := by simpa [supportSet] using hs
  obtain ⟨u,hu,ha⟩ := hh
  exact leaves_not_adj hG hn hx hu ha

theorem connected_positive_degree {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hn : 1<n) (v : Fin n) : 0<G.degree v := by
  classical
  obtain ⟨u,hu⟩ := Fintype.exists_ne_of_one_lt_card (by simpa using hn : 1<Fintype.card (Fin n)) v
  obtain ⟨p⟩ := hG.preconnected v u
  obtain ⟨w,hw,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hu.symm p
  exact Finset.card_pos.mpr ⟨w,by simpa using hw⟩

theorem nonleaf_degree_ge_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 1<n) (h2 : countDegree G 2 = 0) {v : Fin n}
    (hv : v ∉ leafSet G) : 3≤G.degree v := by
  classical
  have hpos := connected_positive_degree hG hn v
  have h1 : G.degree v ≠ 1 := by simpa [leafSet] using hv
  have h2' : G.degree v ≠ 2 := by
    intro he
    have hm : v ∈ (Finset.univ : Finset (Fin n)).filter (fun x => G.degree x = 2) := by simp [he]
    have hh := Finset.card_pos.mpr ⟨v,hm⟩
    change 0 < countDegree G 2 at hh
    omega
  omega

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299

noncomputable def reserveSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (leafSet G ∪ supportSet G)

noncomputable def nearSupport {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  (reserveSet G).filter (fun x => ∃ y ∈ supportSet G, G.Adj x y)

theorem support_le_leaves {n : ℕ} (G : SimpleGraph (Fin n)) :
    (supportSet G).card ≤ (leafSet G).card := by
  classical
  have h (v : Fin n) : ∃ a, v ∈ supportSet G → a ∈ leafSet G ∧ G.Adj v a := by
    by_cases hv : v ∈ supportSet G
    · obtain ⟨a,ha,he⟩ := (show ∃ a ∈ leafSet G, G.Adj v a from by simpa [supportSet] using hv)
      exact ⟨a,fun _ => ⟨ha,he⟩⟩
    · exact ⟨v,fun hh => (hv hh).elim⟩
  choose f hf using h
  have hinj : Set.InjOn f (↑(supportSet G) : Set (Fin n)) := by
    intro a ha b hb he
    have hdeg : G.degree (f a)=1 := by simpa [leafSet] using (hf a ha).1
    have he' := (hf b hb).2.symm
    rw [← he] at he'
    exact one_neighbor_only hdeg (hf a ha).2.symm he'
  have hsub : (supportSet G).image f ⊆ leafSet G := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact (hf v hv).1
  have hl := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj] at hl

theorem partition_counts {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 2<n) :
    (leafSet G).card+(supportSet G).card+(reserveSet G).card = n := by
  classical
  have hls := Finset.card_union_of_disjoint (leaf_support_disjoint hG hn)
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (leafSet G ∪ supportSet G))
  change (reserveSet G).card + (leafSet G ∪ supportSet G).card = Fintype.card (Fin n) at h
  rw [hls,Fintype.card_fin] at h
  omega

theorem sum_leaf_neighbors_le {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    (∑ v ∈ B, ((leafSet G).filter (G.Adj v)).card) ≤ (leafSet G).card := by
  classical
  calc
    _ = ∑ v ∈ B, ∑ x ∈ leafSet G, (if G.Adj v x then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x ∈ leafSet G, ∑ v ∈ B, (if G.Adj v x then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ ≤ ∑ _ ∈ leafSet G, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Finset.sum_filter]
      have hcard : (B.filter (fun v => G.Adj v x)).card ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro u v hu hv
        have hx1 : G.degree x = 1 := by simpa [leafSet] using hx
        exact one_neighbor_only hx1 (Finset.mem_filter.mp hu).2.symm (Finset.mem_filter.mp hv).2.symm
      simpa using hcard
    _ = _ := by simp

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299

theorem td_upper_given_support_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 2<n) (hG : G.Connected) (h2 : countDegree G 2 = 0)
    (hS : ∀ v ∈ supportSet G, ∃ u, G.Adj v u ∧ u ∉ leafSet G) :
    gammaT G ≤ (3*n+2*countDegree G 1)/6 := by
  classical
  let L := leafSet G
  let S := supportSet G
  let R := reserveSet G
  let T := nearSupport G
  let U := R \ T
  let B := notServed G S
  let C := notServed G (S∪T)
  have hT : T ⊆ R := Finset.filter_subset _ _
  have hTm (v : Fin n) : v ∈ T ↔ v ∈ R ∧ ∃ w ∈ S,G.Adj v w := by
    simp [T,nearSupport,R,S]
  have hRm (v : Fin n) : v ∈ R ↔ v ∉ L ∧ v ∉ S := by
    simp [R,reserveSet,L,S]
  have hBm (v : Fin n) : v ∈ B ↔ ¬ ∃ w ∈ S,G.Adj v w := by simp [B,notServed]
  have hCm (v : Fin n) : v ∈ C ↔ ¬ ∃ w ∈ S∪T,G.Adj v w := by simp [C,notServed]
  have noLeafNbr (v w : Fin n) (h : v ∉ S) (ha : G.Adj v w) : w ∉ L := by
    intro hh
    apply h
    simpa [S,supportSet] using (show ∃ u ∈ leafSet G,G.Adj v u from ⟨w,hh,ha⟩)
  have noServedLeaf (v : Fin n) (hv : v ∈ L) : ∃ w ∈ S,G.Adj v w := by
    have h := connected_positive_degree hG (by omega) v
    obtain ⟨w,hw⟩ := Finset.card_pos.mp h
    have ha : G.Adj v w := by simpa using hw
    exact ⟨w,by simpa [S,supportSet] using
      (show ∃ u ∈ leafSet G,G.Adj w u from ⟨v,hv,ha.symm⟩),ha⟩
  have hBnotL (v : Fin n) (hv : v ∈ B) : v ∉ L := fun h => (hBm v).mp hv (noServedLeaf v h)
  have hBS : B ⊆ U ∪ S := by
    intro v hv
    by_cases hs : v ∈ S
    · exact Finset.mem_union_right _ hs
    · have hvR : v ∈ R := (hRm v).mpr ⟨hBnotL v hv,hs⟩
      have hnT : v ∉ T := fun ht => (hBm v).mp hv ((hTm v).mp ht).2
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvR,hnT⟩)
  have hBc := (Finset.card_le_card hBS).trans (Finset.card_union_le U S)
  have hAne (v : Fin n) (hv : v ∈ B) : (eligibleNbr G R v).Nonempty := by
    have hx : ∃ w, G.Adj v w ∧ w ∉ L := by
      by_cases hs : v ∈ S
      · exact hS v hs
      · obtain ⟨w,hw⟩ := Finset.card_pos.mp (connected_positive_degree hG (by omega) v)
        have ha : G.Adj v w := by simpa using hw
        exact ⟨w,ha,noLeafNbr v w hs ha⟩
    obtain ⟨w,hw,hwL⟩ := hx
    have hwS : w ∉ S := fun h => (hBm v).mp hv ⟨w,h,hw⟩
    exact ⟨w,Finset.mem_filter.mpr ⟨(hRm w).mpr ⟨hwL,hwS⟩,hw⟩⟩
  have hrow (v : Fin n) (hv : v ∈ B) :
      (eligibleNbr G R v).card + (L.filter (G.Adj v)).card = G.degree v := by
    have hdis : Disjoint (eligibleNbr G R v) (L.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hR hL
      exact ((hRm w).mp (Finset.mem_filter.mp hR).1).1 (Finset.mem_filter.mp hL).1
    have heq : eligibleNbr G R v ∪ L.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_union,eligibleNbr,Finset.mem_filter,SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (h | h) <;> exact h.2
      · intro hw
        by_cases hL : w ∈ L
        · exact Or.inr ⟨hL,hw⟩
        · have hnS : w ∉ S := fun h => (hBm v).mp hv ⟨w,h,hw⟩
          exact Or.inl ⟨(hRm w).mpr ⟨hL,hnS⟩,hw⟩
    unfold SimpleGraph.degree
    rw [← heq,Finset.card_union_of_disjoint hdis]
  have hsum : (∑ v ∈ B, max 1 (4-(eligibleNbr G R v).card)) ≤ B.card+L.card := by
    calc
      _ ≤ ∑ v ∈ B, (1+(L.filter (G.Adj v)).card) := by
        apply Finset.sum_le_sum
        intro v hv
        have hrow' := hrow v hv
        have hdeg := nonleaf_degree_ge_three hG (by omega) h2 (hBnotL v hv)
        omega
      _ ≤ B.card+L.card := by
        rw [Finset.sum_add_distrib]
        simpa using Nat.add_le_add_left (sum_leaf_neighbors_le G B) B.card
  have hBoundA := td_from_weighted_nbrs G S R hAne
  change 4*gammaT G ≤ 4*S.card+R.card+∑ v ∈ B,max 1 (4-(eligibleNbr G R v).card) at hBoundA
  have hCU : C ⊆ U := by
    intro v hv
    have hvL : v ∉ L := by
      intro hl
      obtain ⟨w,hw,he⟩ := noServedLeaf v hl
      exact (hCm v).mp hv ⟨w,Finset.mem_union_left _ hw,he⟩
    have hvS : v ∉ S := by
      intro hs
      obtain ⟨u,hu,hnL⟩ := hS v hs
      by_cases huS : u ∈ S
      · exact (hCm v).mp hv ⟨u,Finset.mem_union_left _ huS,hu⟩
      · have huT : u ∈ T := (hTm u).mpr ⟨(hRm u).mpr ⟨hnL,huS⟩,v,hs,hu.symm⟩
        exact (hCm v).mp hv ⟨u,Finset.mem_union_right _ huT,hu⟩
    have hvT : v ∉ T := by
      intro ht
      obtain ⟨w,hw,ha⟩ := ((hTm v).mp ht).2
      exact (hCm v).mp hv ⟨w,Finset.mem_union_left _ hw,ha⟩
    exact Finset.mem_sdiff.mpr ⟨(hRm v).mpr ⟨hvL,hvS⟩,hvT⟩
  have hCrows (v : Fin n) (hv : v ∈ C) : 3≤(eligibleNbr G U v).card := by
    obtain ⟨hvL,hvS⟩ := (hRm v).mp (Finset.mem_sdiff.mp (hCU hv)).1
    have hEq : eligibleNbr G U v = G.neighborFinset v := by
      ext w
      simp only [eligibleNbr,Finset.mem_filter,SimpleGraph.mem_neighborFinset]
      constructor
      · exact And.right
      · intro hw
        have hwS : w ∉ S := fun hh => (hCm v).mp hv ⟨w,Finset.mem_union_left _ hh,hw⟩
        have hwT : w ∉ T := fun hh => (hCm v).mp hv ⟨w,Finset.mem_union_right _ hh,hw⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨(hRm w).mpr ⟨noLeafNbr v w hvS hw,hwS⟩,hwT⟩,hw⟩
    rw [hEq,← SimpleGraph.degree]
    exact nonleaf_degree_ge_three hG (by omega) h2 hvL
  have hBoundB := td_from_large_nbrs G (S∪T) U hCrows
  change 4*gammaT G ≤ 4*(S∪T).card+U.card+C.card at hBoundB
  have hU := Finset.card_sdiff_add_card_eq_card hT
  change U.card+T.card=R.card at hU
  have hCc := Finset.card_le_card hCU
  have hSt := Finset.card_union_le S T
  have hLs := support_le_leaves G
  have hPart := partition_counts hG hn
  change L.card+S.card+R.card=n at hPart
  change S.card ≤ L.card at hLs
  change gammaT G ≤ (3*n+2*L.card)/6
  omega

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299

theorem upper_no_degree_two {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 2<n) (hG : G.Connected) (h2 : countDegree G 2=0) :
    gammaT G ≤ (3*n+2*countDegree G 1)/6 := by
  classical
  by_cases hS : ∀ v ∈ supportSet G, ∃ u, G.Adj v u ∧ u ∉ leafSet G
  · exact td_upper_given_support_neighbors G hn hG h2 hS
  · push_neg at hS
    obtain ⟨v,hv,h⟩ := hS
    have hstay : ∀ {x y}, G.Walk x y → (x=v ∨ G.Adj v x) → y=v ∨ G.Adj v y := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons a b c he q ih =>
        intro ha
        apply ih
        rcases ha with rfl | ha
        · exact Or.inr he
        · have ha1 : G.degree a=1 := by simpa [leafSet] using h a ha
          exact Or.inl (one_neighbor_only ha1 he ha.symm)
    have hAll (x : Fin n) : x=v ∨ G.Adj v x := by
      obtain ⟨p⟩ := hG.preconnected v x
      exact hstay p (Or.inl rfl)
    have hne : v ∉ leafSet G := fun hl =>
      (Finset.disjoint_left.mp (leaf_support_disjoint hG hn)) hl hv
    have hbig := nonleaf_degree_ge_three hG (by omega) h2 hne
    have hcard : G.degree v = n-1 := by
      have he : G.neighborFinset v = (Finset.univ : Finset (Fin n)).erase v := by
        ext x
        simp only [Finset.mem_erase,Finset.mem_univ,and_true,SimpleGraph.mem_neighborFinset]
        exact ⟨fun ha => ha.ne.symm, fun hh => (hAll x).resolve_left hh⟩
      rw [SimpleGraph.degree,he,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]
    have hn4 : 4≤n := by omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (connected_positive_degree hG (by omega) v)
    have hvw : G.Adj v w := by simpa using hw
    have hDom : totalDominating G {v,w} := by
      intro x
      rcases hAll x with rfl | he
      · exact ⟨w,by simp,hvw⟩
      · exact ⟨v,by simp,he.symm⟩
    have hMin : gammaT G ≤ ({v,w} : Finset (Fin n)).card := by
      unfold gammaT
      exact Nat.sInf_le ⟨{v,w},hDom,rfl⟩
    rw [Finset.card_pair hvw.ne] at hMin
    omega

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Classical Wowii.Spec.C299

theorem gammaT_le_witness {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (h : totalDominating G S) : gammaT G ≤ S.card := by
  unfold gammaT
  exact Nat.sInf_le ⟨S, h, rfl⟩

theorem annihilation_ge_witness {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (h : degreeSum G S ≤ G.edgeFinset.card) :
    S.card ≤ annihilation G := by
  unfold annihilation
  have hb : BddAbove {k : ℕ | ∃ T : Finset (Fin n),
      degreeSum G T ≤ G.edgeFinset.card ∧ T.card = k} := by
    refine ⟨n, ?_⟩
    rintro k ⟨T, _, rfl⟩
    simpa using T.card_le_univ
  exact le_csSup hb ⟨S, h, rfl⟩

theorem blend_transversal_bounds (g s l q t n : ℕ)
    (hn : n = l + s + q) (hsl : s ≤ l)
    (hA : 4*g + t ≤ 5*s + 2*q + l)
    (hB : 2*g ≤ 2*s + q + t) :
    g ≤ (3*n + 2*l)/6 := by
  omega

theorem degree_budget_for_prefix (r l M k : ℕ)
    (hM : 3*r ≤ M) (hk : 6*k + l ≤ 3*r) :
    2*k*M + l*r ≤ r*M := by
  have h₁ := Nat.mul_le_mul_right M hk
  have h₂ := Nat.mul_le_mul_left l hM
  nlinarith only [h₁, h₂]

theorem leaf_prefix_size (l r : ℕ) (hlr : l ≤ 3*r) :
    let k := (3*r-l)/6
    k ≤ r ∧ 6*k+l ≤ 3*r ∧ l+k = (3*(l+r)+2*l)/6 := by
  omega

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Classical
open scoped BigOperators

theorem exists_small_prefix_sum {V : Type*} (R : Finset V) (d : V → ℕ) (k : ℕ)
    (hk : k ≤ R.card) :
    ∃ S : Finset V, S ⊆ R ∧ S.card = k ∧
      R.card * (∑ x ∈ S, d x) ≤ k * (∑ x ∈ R, d x) := by
  classical
  have hne : (R.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨S, hS, hmin⟩ := (R.powersetCard k).exists_min_image (fun T => ∑ x ∈ T, d x) hne
  obtain ⟨hSR, hsk⟩ := Finset.mem_powersetCard.mp hS
  let T := R \ S
  have horder : ∀ x ∈ S, ∀ y ∈ T, d x ≤ d y := by
    intro x hx y hy
    obtain ⟨hyR, hyS⟩ := Finset.mem_sdiff.mp hy
    let U := insert y (S.erase x)
    have hyEr : y ∉ S.erase x := fun h => hyS (Finset.mem_of_mem_erase h)
    have hUR : U ⊆ R := Finset.insert_subset_iff.mpr ⟨hyR, (Finset.erase_subset _ _).trans hSR⟩
    have hUk : U.card = k := by
      rw [show U = insert y (S.erase x) from rfl, Finset.card_insert_of_notMem hyEr,
        Finset.card_erase_of_mem hx, ← hsk]
      have hp := Finset.card_pos.mpr ⟨x,hx⟩
      omega
    have h := hmin U (Finset.mem_powersetCard.mpr ⟨hUR,hUk⟩)
    have hs : (∑ z ∈ S.erase x, d z) + d x = ∑ z ∈ S, d z :=
      Finset.sum_erase_add _ _ hx
    rw [show U = insert y (S.erase x) from rfl, Finset.sum_insert hyEr, ← hs] at h
    omega
  have hmul : T.card * (∑ x ∈ S, d x) ≤ S.card * (∑ y ∈ T, d y) := by
    have hh : (∑ x ∈ S, ∑ y ∈ T, d x) ≤ ∑ x ∈ S, ∑ y ∈ T, d y :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => horder x hx y hy
    simp only [Finset.sum_const, nsmul_eq_mul] at hh
    rw [← Finset.mul_sum] at hh
    exact hh
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    exact fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  have hstuff : S ∪ T = R := by
    ext x
    simp only [T, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun ha => hSR ha) fun ha => ha.1, fun hx => by
      by_cases h : x ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩⟩
  have hc : S.card + T.card = R.card := by
    rw [← Finset.card_union_of_disjoint hdis, hstuff]
  have hs : (∑ x ∈ S, d x) + (∑ x ∈ T, d x) = ∑ x ∈ R, d x := by
    rw [← Finset.sum_union hdis, hstuff]
  refine ⟨S,hSR,hsk,?_⟩
  rw [← hc, ← hs, ← hsk, add_mul, mul_add]
  exact Nat.add_le_add_left hmul _
end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Classical Wowii.Spec.C299

theorem lower_no_degree_two {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 2 < n) (hG : G.Connected) (h2 : countDegree G 2 = 0) :
    (3*n+2*countDegree G 1)/6 ≤ annihilation G := by
  classical
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let L : Finset (Fin n) := Finset.univ.filter (fun v => G.degree v = 1)
  let R : Finset (Fin n) := Finset.univ \ L
  let l := L.card
  let r := R.card
  let M := degreeSum G R
  let m := G.edgeFinset.card
  have hn' : n = l+r := by
    have ha := Finset.card_sdiff_of_subset (show L ⊆ Finset.univ from Finset.subset_univ _)
    change r = Finset.univ.card - l at ha
    have hb : l ≤ n := by simpa [l] using L.card_le_univ
    simp only [Finset.card_univ, Fintype.card_fin] at ha
    omega
  have hL : degreeSum G L = l := by
    unfold degreeSum
    calc
      (∑ x ∈ L, G.degree x) = ∑ _ ∈ L, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      _ = l := by simp [l]
  have hsum : 2*m = l+M := by
    have hD : Disjoint L R := by
      rw [Finset.disjoint_left]
      exact fun _ hv hz => (Finset.mem_sdiff.mp hz).2 hv
    have hU : L ∪ R = Finset.univ := by simp [R]
    have h := G.sum_degrees_eq_twice_card_edges
    rw [← hU, Finset.sum_union hD] at h
    change degreeSum G L + M = 2*m at h
    rw [hL] at h
    omega
  have hb : n ≤ m+1 := by
    simpa only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Fintype.card_fin, m]
      using hG.card_vert_le_card_edgeSet_add_one
  have hr : 0 < r := by
    by_contra! hr
    have hRE : R = ∅ := Finset.card_eq_zero.mp (by omega : R.card = 0)
    have hM : M = 0 := by simp [M, degreeSum, hRE]
    omega
  have hlm : l ≤ m := by omega
  have hM3 : 3*r ≤ M := by
    have hpos := hG.preconnected.degree_pos_of_nontrivial
    have hnone : (Finset.univ.filter (fun v : Fin n => G.degree v = 2)) = ∅ :=
      Finset.card_eq_zero.mp h2
    have hdeg : ∀ v ∈ R, 3 ≤ G.degree v := by
      intro v hv
      have hv1 : G.degree v ≠ 1 := by
        simpa [L] using (Finset.mem_sdiff.mp hv).2
      have hv2 : G.degree v ≠ 2 := by
        intro e
        have hx : v ∈ Finset.univ.filter (fun v => G.degree v = 2) := by simp [e]
        rw [hnone] at hx
        simp at hx
      have hv0 := hpos v
      omega
    have hh : (∑ _ ∈ R, (3:ℕ)) ≤ ∑ v ∈ R, G.degree v :=
      Finset.sum_le_sum hdeg
    simpa [degreeSum, M, r, mul_comm] using hh
  change (3*n+2*l)/6 ≤ annihilation G
  by_cases hlr : l ≤ 3*r
  · let k := (3*r-l)/6
    obtain ⟨hk,hk6,heq⟩ := leaf_prefix_size l r hlr
    change k ≤ r at hk
    change 6*k+l ≤ 3*r at hk6
    change l+k = (3*(l+r)+2*l)/6 at heq
    obtain ⟨S,hSR,hSk,havg⟩ := exists_small_prefix_sum R (fun v => G.degree v) k hk
    have hdis : Disjoint L S := by
      rw [Finset.disjoint_left]
      exact fun _ hL hS => (Finset.mem_sdiff.mp (hSR hS)).2 hL
    have hbudget := degree_budget_for_prefix r l M k hM3 hk6
    change r * (degreeSum G S) ≤ k*M at havg
    have aux : r*(2*degreeSum G S+l) ≤ r*M := by
      have hh := Nat.mul_le_mul_left 2 havg
      nlinarith only [hh,hbudget]
    have hds := Nat.le_of_mul_le_mul_left aux hr
    have hcost : degreeSum G (L∪S) ≤ m := by
      unfold degreeSum
      rw [Finset.sum_union hdis]
      change degreeSum G L + degreeSum G S ≤ m
      rw [hL]
      omega
    have hw := annihilation_ge_witness G (L∪S) hcost
    rw [Finset.card_union_of_disjoint hdis, hSk] at hw
    change l + k ≤ annihilation G at hw
    omega
  · have hf : (3*n+2*l)/6 ≤ l := by omega
    exact hf.trans (annihilation_ge_witness G L (hL ▸ hlm))
end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299

noncomputable abbrev TwoVert {n : ℕ} (G : SimpleGraph (Fin n)) : Type := by
  classical
  exact {v : Fin n // G.degree v = 2}

noncomputable def twoFintype {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (TwoVert G) :=
  Fintype.ofFinite _

noncomputable def augCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  @Fintype.card (TwoVert G) (twoFintype G)

noncomputable def augEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    Sum (Fin n) (TwoVert G) ≃ Fin (n+augCount G) := by
  classical
  letI := twoFintype G
  exact (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

noncomputable def oldEmb {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n ↪ Fin (n+augCount G) :=
  ⟨fun v => augEquiv G (.inl v),fun _ _ h => Sum.inl.inj ((augEquiv G).injective h)⟩

noncomputable def leafEmb {n : ℕ} (G : SimpleGraph (Fin n)) : TwoVert G ↪ Fin (n+augCount G) :=
  ⟨fun v => augEquiv G (.inr v),fun _ _ h => Sum.inr.inj ((augEquiv G).injective h)⟩

def augSum {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Sum (Fin n) (TwoVert G)) where
  Adj x y := match x,y with
    | .inl u,.inl v => G.Adj u v
    | .inl u,.inr v => u=v.val
    | .inr u,.inl v => v=u.val
    | .inr _,.inr _ => False
  symm := by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless := by
    intro x h
    cases x
    · exact G.loopless _ h
    · exact h

noncomputable def augGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+augCount G)) :=
  (augSum G).comap (augEquiv G).symm

theorem aug_old_old {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (augGraph G).Adj (oldEmb G u) (oldEmb G v) ↔ G.Adj u v := by
  change (augSum G).Adj ((augEquiv G).symm (augEquiv G (.inl u)))
    ((augEquiv G).symm (augEquiv G (.inl v))) ↔ _
  simp only [Equiv.symm_apply_apply]
  rfl

theorem aug_old_leaf {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (v : TwoVert G) :
    (augGraph G).Adj (oldEmb G u) (leafEmb G v) ↔ u=v.val := by
  change (augSum G).Adj ((augEquiv G).symm (augEquiv G (.inl u)))
    ((augEquiv G).symm (augEquiv G (.inr v))) ↔ _
  simp only [Equiv.symm_apply_apply]
  rfl

theorem aug_leaf_leaf {n : ℕ} (G : SimpleGraph (Fin n)) (u v : TwoVert G) :
    ¬(augGraph G).Adj (leafEmb G u) (leafEmb G v) := by
  change ¬ (augSum G).Adj ((augEquiv G).symm (augEquiv G (.inr u)))
    ((augEquiv G).symm (augEquiv G (.inr v)))
  simp only [Equiv.symm_apply_apply]
  exact id

theorem aug_vertex_cases {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin (n+augCount G)) :
    (∃ v, x=oldEmb G v) ∨ ∃ v, x=leafEmb G v := by
  obtain ⟨a,rfl⟩ := (augEquiv G).surjective x
  cases a with
  | inl u => exact Or.inl ⟨u,rfl⟩
  | inr u => exact Or.inr ⟨u,rfl⟩

theorem augCount_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    augCount G = countDegree G 2 := by
  classical
  unfold augCount countDegree
  have he : TwoVert G ≃ (↑((Finset.univ : Finset (Fin n)).filter (fun v => G.degree v=2)) : Set (Fin n)) :=
    { toFun := fun v => ⟨v.val,by simp⟩
      invFun := fun v => ⟨v.val,by simpa using v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI := twoFintype G
  exact (Fintype.card_congr he).trans (Fintype.card_coe _)

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299

theorem old_not_leaf {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (v : TwoVert G) :
    oldEmb G u ≠ leafEmb G v := by
  intro h
  have he := (augEquiv G).injective h
  contradiction

theorem aug_degree_leaf {n : ℕ} (G : SimpleGraph (Fin n)) (u : TwoVert G) :
    (augGraph G).degree (leafEmb G u) = 1 := by
  classical
  have he : (augGraph G).neighborFinset (leafEmb G u) = {oldEmb G u.val} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
    rcases aug_vertex_cases G x with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · constructor
      · intro h
        rw [(aug_old_leaf G v u).mp h.symm]
      · intro he
        have hu := (oldEmb G).injective he
        exact ((aug_old_leaf G v u).mpr hu).symm
    · exact ⟨fun h => (aug_leaf_leaf G u v h).elim,fun h => (old_not_leaf G u.val v h.symm).elim⟩
  rw [SimpleGraph.degree,he,Finset.card_singleton]

theorem aug_degree_old {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (augGraph G).degree (oldEmb G u) = G.degree u + if G.degree u=2 then 1 else 0 := by
  classical
  let M := (G.neighborFinset u).map (oldEmb G)
  let X : Finset (Fin (n+augCount G)) :=
    if h : G.degree u=2 then {leafEmb G ⟨u,h⟩} else ∅
  have he : (augGraph G).neighborFinset (oldEmb G u) = M∪X := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset,Finset.mem_union]
    rcases aug_vertex_cases G y with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · have hvX : oldEmb G v ∉ X := by
        unfold X
        split
        · simp [old_not_leaf]
        · simp
      have hvM : oldEmb G v ∈ M ↔ G.Adj u v := by
        simp [M]
      rw [or_iff_left hvX, hvM, aug_old_old]
    · have hvM : leafEmb G v ∉ M := by
        intro hv
        obtain ⟨w,_,he⟩ := Finset.mem_map.mp hv
        exact old_not_leaf G w v he
      rw [or_iff_right hvM, aug_old_leaf]
      unfold X
      split
      · rw [Finset.mem_singleton]
        constructor
        · intro h
          exact congrArg (leafEmb G) (Subtype.ext h.symm)
        · intro h
          exact (congrArg Subtype.val ((leafEmb G).injective h)).symm
      · simp only [Finset.notMem_empty,iff_false]
        intro h
        exact ‹G.degree u ≠ 2› (h.symm ▸ v.property)
  have hdis : Disjoint M X := by
    rw [Finset.disjoint_left]
    intro y hy hz
    unfold X at hz
    split at hz
    · obtain rfl := Finset.mem_singleton.mp hz
      obtain ⟨w,_,he⟩ := Finset.mem_map.mp hy
      exact old_not_leaf G w _ he
    · simp at hz
  rw [SimpleGraph.degree,he,Finset.card_union_of_disjoint hdis]
  have hM : M.card = G.degree u := by simp only [M,Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree]
  have hX : X.card = if G.degree u=2 then 1 else 0 := by
    unfold X
    split <;> simp_all
  rw [hM,hX]

theorem aug_connected {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    (augGraph G).Connected := by
  classical
  obtain ⟨v⟩ := hG.nonempty
  let hom : G →g augGraph G := ⟨oldEmb G,fun {a b} h => (aug_old_old G a b).mpr h⟩
  have hR (x : Fin (n+augCount G)) : (augGraph G).Reachable x (oldEmb G v) := by
    rcases aug_vertex_cases G x with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · exact (hG.preconnected w v).map hom
    · have he : (augGraph G).Adj (oldEmb G w.val) (leafEmb G w) := (aug_old_leaf G _ _).mpr rfl
      exact he.symm.reachable.trans ((hG.preconnected w.val v).map hom)
  letI : Nonempty (Fin (n+augCount G)) := ⟨oldEmb G v⟩
  exact ⟨fun x y => (hR x).trans (hR y).symm⟩

theorem aug_no_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    Wowii.Spec.C299.countDegree (augGraph G) 2 = 0 := by
  classical
  unfold Wowii.Spec.C299.countDegree
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hd := (Finset.mem_filter.mp hx).2
  rcases aug_vertex_cases G x with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · rw [aug_degree_old] at hd
    split at hd <;> omega
  · rw [aug_degree_leaf] at hd
    omega

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299

theorem aug_domination_transfer {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 2<n) :
    gammaT G ≤ gammaT (augGraph G) := by
  classical
  have hone (x : TwoVert G) : ∃ y, G.Adj x.val y := by
    have hh : 0 < G.degree x.val := by rw [x.property]; decide
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hh
    exact ⟨y,by simpa using hy⟩
  choose w hw using hone
  let f : Fin (n+augCount G) → Fin n := fun x =>
    match (augEquiv G).symm x with
    | .inl x => x
    | .inr y => w y
  have fOld (v : Fin n) : f (oldEmb G v) = v := by
    unfold f
    change (match (augEquiv G).symm (augEquiv G (.inl v)) with
      | .inl x => x
      | .inr y => w y) = v
    rw [Equiv.symm_apply_apply]
  have fLeaf (v : TwoVert G) : f (leafEmb G v) = w v := by
    unfold f
    change (match (augEquiv G).symm (augEquiv G (.inr v)) with
      | .inl x => x
      | .inr y => w y) = w v
    rw [Equiv.symm_apply_apply]
  let H := augGraph G
  have hDom : totalDominating H Finset.univ := by
    intro x
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (connected_positive_degree (aug_connected G hG) (by omega) x)
    exact ⟨y,Finset.mem_univ _,by simpa using hy⟩
  let B : Set ℕ := {k | ∃ S : Finset (Fin (n+augCount G)), totalDominating H S ∧ S.card=k}
  have hne : B.Nonempty := ⟨_,Finset.univ,hDom,rfl⟩
  obtain ⟨S,hS,hSc⟩ := Nat.sInf_mem hne
  change gammaT G ≤ sInf B
  let D := S.image f
  have hTD : totalDominating G D := by
    intro x
    obtain ⟨y,hy,hAdj⟩ := hS (oldEmb G x)
    rcases aug_vertex_cases G y with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · have he := (aug_old_old G x v).mp hAdj
      exact ⟨v,Finset.mem_image.mpr ⟨_,hy,fOld v⟩,he⟩
    · have he := (aug_old_leaf G x v).mp hAdj
      exact ⟨w v,Finset.mem_image.mpr ⟨_,hy,fLeaf v⟩,he.symm ▸ hw v⟩
  exact (Nat.sInf_le (show D.card ∈ {k : ℕ | ∃ S, totalDominating G S ∧ S.card=k} from ⟨D,hTD,rfl⟩)).trans
    (hSc ▸ (show D.card ≤ S.card from Finset.card_image_le))

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299
open scoped BigOperators

theorem aug_edges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (augGraph G).edgeFinset.card = G.edgeFinset.card + augCount G := by
  classical
  letI := twoFintype G
  let H := augGraph G
  have ha : ∑ u : Fin n, (if G.degree u=2 then 1 else 0 : ℕ) = countDegree G 2 := by
    unfold countDegree
    rw [← Finset.sum_filter]
    simp
  have hb : ∑ _ : TwoVert G, (1 : ℕ) = augCount G := by simp [augCount]
  have hu : ∑ x, H.degree x = (∑ x, G.degree x) + 2*augCount G := by
    calc
      _ = ∑ x : Sum (Fin n) (TwoVert G), H.degree (augEquiv G x) :=
        (Equiv.sum_comp (augEquiv G) (fun x => H.degree x)).symm
      _ = (∑ u : Fin n, H.degree (oldEmb G u)) + ∑ u : TwoVert G, H.degree (leafEmb G u) := by
        rw [Fintype.sum_sum_type]
        rfl
      _ = (∑ u : Fin n, (G.degree u + if G.degree u=2 then 1 else 0)) + ∑ _ : TwoVert G, 1 := by
        simp_rw [H,aug_degree_old,aug_degree_leaf]
      _ = _ := by rw [Finset.sum_add_distrib,ha,hb,← augCount_eq]; omega
  rw [H.sum_degrees_eq_twice_card_edges,G.sum_degrees_eq_twice_card_edges] at hu
  change H.edgeFinset.card = G.edgeFinset.card+augCount G
  omega

end Wowii.Proofs.C299
namespace Wowii.Proofs.C299
open Wowii.Spec.C299
open scoped BigOperators

theorem aug_annihilation_transfer {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 2<n) :
    annihilation (augGraph G) ≤ annihilation G + augCount G := by
  classical
  letI := twoFintype G
  let H := augGraph G
  unfold annihilation at *
  refine csSup_le ?_ ?_
  · refine ⟨0,∅,?_ ,by simp⟩
    simp [degreeSum]
  intro k hk
  obtain ⟨S,hS,hSc⟩ := hk
  let A : Finset (Fin n) := Finset.univ.filter (fun v => oldEmb G v ∈ S)
  let R : Finset (TwoVert G) := Finset.univ.filter (fun v => leafEmb G v ∈ S)
  have hEq : S = A.map (oldEmb G) ∪ R.map (leafEmb G) := by
    ext x
    constructor
    · intro hx
      rcases aug_vertex_cases G x with ⟨v,rfl⟩ | ⟨v,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hv).2
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hv).2
  have hDis : Disjoint (A.map (oldEmb G)) (R.map (leafEmb G)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u,_,hx⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,hy⟩ := Finset.mem_map.mp hy
    exact old_not_leaf G u v (hx.trans hy.symm)
  have hC : A.card+R.card=k := by
    rw [hEq,Finset.card_union_of_disjoint hDis,Finset.card_map,Finset.card_map] at hSc
    exact hSc
  have hR : R.card≤augCount G := Finset.card_le_univ R
  have hsum : degreeSum G A+R.card ≤ degreeSum H S := by
    rw [hEq]
    unfold degreeSum
    rw [Finset.sum_union hDis,Finset.sum_map,Finset.sum_map]
    have hl : ∑ b ∈ R, H.degree (leafEmb G b) = R.card := by
      simp only [H,aug_degree_leaf,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    rw [hl]
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro a _
    change G.degree a≤(augGraph G).degree (oldEmb G a)
    rw [aug_degree_old]
    omega
  have hb : degreeSum G A + R.card ≤ G.edgeFinset.card + augCount G :=
    hsum.trans (by simpa only [H,aug_edges] using hS)
  by_cases hc : A.card ≤ augCount G - R.card
  · have hzero : 0 ≤ sSup {k : ℕ | ∃ S, degreeSum G S ≤ G.edgeFinset.card ∧ S.card = k} := Nat.zero_le _
    omega
  · obtain ⟨B,hBA,hBC⟩ := Finset.exists_subset_card_eq (show augCount G-R.card ≤ A.card from by omega)
    let K := A \ B
    have hKc : K.card+B.card=A.card := Finset.card_sdiff_add_card_eq_card hBA
    have hKsum : degreeSum G K+degreeSum G B = degreeSum G A := by
      unfold degreeSum K
      exact Finset.sum_sdiff hBA
    have hBsum : B.card ≤ degreeSum G B := by
      calc
        _ = ∑ _ ∈ B, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun v hv => connected_positive_degree hG (by omega) v)
    have hfeas : degreeSum G K ≤ G.edgeFinset.card := by omega
    have hAn := annihilation_ge_witness G K hfeas
    unfold annihilation at hAn
    omega

theorem verified_no_degree_two : noDegreeTwoStatement := by
  intro n G hn hG h2
  exact ⟨upper_no_degree_two G hn hG h2,lower_no_degree_two G hn hG h2⟩

theorem verified : statement := by
  intro n G hn hG
  have ha := verified_no_degree_two (n+augCount G) (augGraph G) (by omega)
    (aug_connected G hG) (aug_no_two G)
  have h1 := aug_domination_transfer G hG hn
  have h2 := aug_annihilation_transfer G hG hn
  exact h1.trans (ha.1.trans (ha.2.trans (by simpa only [augCount_eq] using h2)))

end Wowii.Proofs.C299
