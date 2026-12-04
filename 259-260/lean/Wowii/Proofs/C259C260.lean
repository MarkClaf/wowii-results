import Wowii.Spec.C259C260



namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

theorem two_mul_card_image_le {A C : Type*} (s : Finset A) (f : A → C)
    [DecidableEq C] (hpair : ∀ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y) :
    2 * (s.image f).card ≤ s.card := by
  classical
  have htwo (c : C) (hc : c ∈ s.image f) : 2 ≤ (s.filter (fun a => f a = c)).card := by
    obtain ⟨x,hxs,hfx⟩ := Finset.mem_image.mp hc
    obtain ⟨y,hys,hxy,heq⟩ := hpair x hxs
    have hcard : 1 < (s.filter (fun a => f a = c)).card :=
      Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs,hfx⟩,
        y, Finset.mem_filter.mpr ⟨hys,heq.symm.trans hfx⟩, hxy⟩
    omega
  calc
    2 * (s.image f).card = ∑ _c ∈ s.image f, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ s.image f, (s.filter (fun a => f a = c)).card :=
      Finset.sum_le_sum htwo
    _ = s.card := (Finset.card_eq_sum_card_image f s).symm

theorem totalDom_components_count {V : Type*} [Fintype V] (G : SimpleGraph V)
    (D : Finset V) (hD : totalDominating G D) :
    2 * ((Finset.univ : Finset (↑D : Set V)).image
      (G.induce (↑D : Set V)).connectedComponentMk).card ≤ D.card := by
  classical
  let HD := G.induce (↑D : Set V)
  have h := two_mul_card_image_le (Finset.univ : Finset (↑D : Set V))
    HD.connectedComponentMk (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hD x.val
      let y' : (↑D : Set V) := ⟨y, hy⟩
      have hadj : HD.Adj x y' := hxy
      exact ⟨y', Finset.mem_univ _, hadj.ne,
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj⟩)
  simpa [HD] using h

end Wowii.Proofs.C259C260

namespace Wowii.Proofs.C259C260

def fiberGraph {V C : Type*} (G : SimpleGraph V) (f : V → C) : SimpleGraph C where
  Adj a b := a ≠ b ∧ ∃ u v, G.Adj u v ∧ f u = a ∧ f v = b
  symm := by
    intro a b h
    obtain ⟨hne,u,v,huv,hu,hv⟩ := h
    exact ⟨hne.symm,v,u,huv.symm,hv,hu⟩
  loopless := by intro a h; exact h.1 rfl

theorem fiberGraph_connected {V C : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (f : V → C) (hf : Function.Surjective f) : (fiberGraph G f).Connected := by
  have lift {u v : V} (p : G.Walk u v) : (fiberGraph G f).Reachable (f u) (f v) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c h p ih =>
      by_cases hEq : f a = f b
      · rw [hEq]
        exact ih
      · have he : (fiberGraph G f).Adj (f a) (f b) := ⟨hEq,a,b,h,rfl,rfl⟩
        exact he.reachable.trans ih
  have hC : Nonempty C := hG.nonempty.map f
  refine { preconnected := ?_, nonempty := hC }
  intro a b
  obtain ⟨u,rfl⟩ := hf a
  obtain ⟨v,rfl⟩ := hf b
  exact (hG.preconnected u v).elim lift

end Wowii.Proofs.C259C260
namespace Wowii.Proofs.C259C260
open Classical
open scoped Sym2
theorem fiberTree_endpoint_union {V C : Type*} [Fintype C]
    (G : SimpleGraph V) (f : V → C) (T : SimpleGraph C)
    [DecidableRel T.Adj] (hT : T ≤ fiberGraph G f) :
    ∃ R : Finset V, R.card ≤ 2 * T.edgeFinset.card ∧
      ∀ a b, T.Adj a b → ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ f x = a ∧ f y = b := by
  classical
  let E := T.edgeFinset
  have hex (e : E) : ∃ p : V × V, G.Adj p.1 p.2 ∧ s(f p.1, f p.2) = e.val := by
    refine Sym2.ind (f := fun z => z ∈ E →
      ∃ p : V × V, G.Adj p.1 p.2 ∧ s(f p.1, f p.2) = z) ?_ e.val e.property
    intro a b he
    have hab : T.Adj a b := by
      simpa only [E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
    obtain ⟨_,x,y,hxy,hxa,hyb⟩ := hT hab
    exact ⟨(x,y),hxy,by rw [hxa,hyb]⟩
  choose p hp using hex
  let A : E → Finset V := fun e => { (p e).1, (p e).2 }
  let R := E.attach.biUnion A
  have hcard (e : E) : (A e).card ≤ 2 := by
    simpa [A] using Finset.card_insert_le (p e).1 ({(p e).2} : Finset V)
  refine ⟨R, ?_, ?_⟩
  · calc
      R.card ≤ ∑ e ∈ E.attach, (A e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E.attach, (2 : ℕ) := Finset.sum_le_sum (fun e _ => hcard e)
      _ = 2 * T.edgeFinset.card := by simp [E, Nat.mul_comm]
  · intro a b hab
    have he : s(a,b) ∈ E := by
      simpa only [E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hab
    let e : E := ⟨s(a,b),he⟩
    have hx : (p e).1 ∈ R := Finset.mem_biUnion.mpr ⟨e, by simp, by simp [A]⟩
    have hy : (p e).2 ∈ R := Finset.mem_biUnion.mpr ⟨e, by simp, by simp [A]⟩
    have eqp : s(f (p e).1, f (p e).2) = s(a,b) := (hp e).2
    rcases Sym2.eq_iff.mp eqp with h | h
    · exact ⟨_,hx,_,hy,(hp e).1,h.1,h.2⟩
    · exact ⟨_,hy,_,hx,(hp e).1.symm,h.2,h.1⟩

end Wowii.Proofs.C259C260

theorem connected_via_fibers {A C : Type*} (H : SimpleGraph A) (Q : SimpleGraph C)
    (hQ : Q.Connected) (f : A → C) (s : C → A)
    (hWithin : ∀ x, H.Reachable x (s (f x)))
    (hBridge : ∀ a b, Q.Adj a b → ∃ x y, H.Adj x y ∧ f x = a ∧ f y = b) :
    H.Connected := by
  have lift {a b : C} (p : Q.Walk a b) : H.Reachable (s a) (s b) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hab p ih =>
      obtain ⟨x,y,hxy,hx,hy⟩ := hBridge a b hab
      have hxa : H.Reachable x (s a) := by simpa only [hx] using hWithin x
      have hyb : H.Reachable y (s b) := by simpa only [hy] using hWithin y
      exact ((hxa.symm.trans hxy.reachable).trans hyb).trans ih
  refine { preconnected := ?_, nonempty := hQ.nonempty.map s }
  intro x y
  have hmid : H.Reachable (s (f x)) (s (f y)) :=
    (hQ.preconnected (f x) (f y)).elim lift
  exact ((hWithin x).trans hmid).trans (hWithin y).symm

theorem totalDom_attachment {V : Type*} {G : SimpleGraph V} {D : Finset V}
    (hD : ∀ v, ∃ w ∈ D, G.Adj v w) :
    ∃ p : V → (↑D : Set V), Function.Surjective p ∧
      ∀ v, v = (p v).val ∨ G.Adj v (p v).val := by
  classical
  have h (v : V) : ∃ w : (↑D : Set V),
      (v ∈ D → v = w.val) ∧ (v = w.val ∨ G.Adj v w.val) := by
    by_cases hv : v ∈ D
    · exact ⟨⟨v,hv⟩,fun _ => rfl,Or.inl rfl⟩
    · obtain ⟨w,hw,hadj⟩ := hD v
      exact ⟨⟨w,hw⟩,fun h => False.elim (hv h),Or.inr hadj⟩
  choose p hp using h
  refine ⟨p,?_,fun v => (hp v).2⟩
  intro w
  exact ⟨w.val,Subtype.ext (((hp w.val).1 w.property).symm)⟩

theorem component_rep_reachable_in_union {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (D R : Finset V) (p : V → (↑D : Set V))
    (hp : ∀ v, v = (p v).val ∨ G.Adj v (p v).val)
    (r : (G.induce (↑D : Set V)).ConnectedComponent → (↑D : Set V))
    (hr : ∀ c, (G.induce (↑D : Set V)).connectedComponentMk (r c) = c) :
    ∀ x : (↑(D ∪ R) : Set V),
      (G.induce (↑(D ∪ R) : Set V)).Reachable x
        ⟨(r ((G.induce (↑D : Set V)).connectedComponentMk (p x.val))).val,
          Finset.mem_union_left R (r ((G.induce (↑D : Set V)).connectedComponentMk (p x.val))).property⟩ := by
  classical
  let HD := G.induce (↑D : Set V)
  let H := G.induce (↑(D ∪ R) : Set V)
  have hsub : (↑D : Set V) ⊆ (↑(D ∪ R) : Set V) := by
    intro v hv
    exact Finset.mem_union_left R hv
  let j : HD →g H := (G.induceHomOfLE hsub).toHom
  intro x
  let c := HD.connectedComponentMk (p x.val)
  change H.Reachable x (j (r c))
  have h₁ : H.Reachable x (j (p x.val)) := by
    rcases hp x.val with hEq | hAdj
    · have hEq' : x = j (p x.val) := Subtype.ext hEq
      rw [← hEq']
    · have h : H.Adj x (j (p x.val)) := hAdj
      exact h.reachable
  have h₂ : HD.Reachable (p x.val) (r c) :=
    SimpleGraph.ConnectedComponent.exact (show HD.connectedComponentMk (p x.val) = HD.connectedComponentMk (r c) from (hr c).symm)
  exact h₁.trans (h₂.map j)
namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

theorem connected_dom_extension_counted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (hG : G.Connected) (hD : totalDominating G D) :
    ∃ (A : Finset V) (c : ℕ), D ⊆ A ∧ (G.induce (↑A : Set V)).Connected ∧
      2*c ≤ D.card ∧ A.card + 2 ≤ D.card + 2*c := by
  classical
  let HD := G.induce (↑D : Set V)
  let C := HD.ConnectedComponent
  have hs : Function.Surjective HD.connectedComponentMk := fun c => c.exists_rep
  letI : Fintype C := Fintype.ofSurjective HD.connectedComponentMk hs
  obtain ⟨p,hp,hpAdj⟩ := totalDom_attachment hD
  let f : V → C := fun v => HD.connectedComponentMk (p v)
  have hf : Function.Surjective f := hs.comp hp
  let Q := fiberGraph G f
  have hQ : Q.Connected := fiberGraph_connected hG f hf
  obtain ⟨T,hT,ht⟩ := hQ.exists_isTree_le
  obtain ⟨R,hR,hE⟩ := fiberTree_endpoint_union G f T hT
  let A := D ∪ R
  let LA := G.induce (↑A : Set V)
  have hDA : D ⊆ A := Finset.subset_union_left
  let rep (c : C) := Classical.choose (hs c)
  have hrep (c : C) : HD.connectedComponentMk (rep c) = c := Classical.choose_spec (hs c)
  let s (c : C) : (↑A : Set V) := ⟨(rep c).val,hDA (rep c).property⟩
  have hLift : LA.Connected := by
    apply connected_via_fibers LA T ht.isConnected (fun x => f x.val) s
    · intro x
      exact component_rep_reachable_in_union G D R p hpAdj rep hrep x
    · intro c c' hc
      obtain ⟨x,hx,y,hy,hxy,hxf,hyf⟩ := hE c c' hc
      exact ⟨⟨x,Finset.mem_union_right D hx⟩,⟨y,Finset.mem_union_right D hy⟩,
        hxy,hxf,hyf⟩
  have hcount := totalDom_components_count G D hD
  have himg : (Finset.univ : Finset (↑D : Set V)).image HD.connectedComponentMk =
      (Finset.univ : Finset C) := by
    ext c
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      obtain ⟨x,hx⟩ := hs c
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
  change 2 * ((Finset.univ : Finset (↑D : Set V)).image HD.connectedComponentMk).card ≤
    D.card at hcount
  rw [himg, Finset.card_univ] at hcount
  change 2 * Fintype.card C ≤ D.card at hcount
  have hEdge := ht.card_edgeFinset
  have hA : A.card ≤ D.card+R.card := Finset.card_union_le _ _
  exact ⟨A,Fintype.card C,hDA,hLift,hcount,by omega⟩

end Wowii.Proofs.C259C260
namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

variable {V : Type*} [Fintype V] [DecidableEq V]
def Conn (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (↑S : Set V)).Connected
def Covered (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ ∃ y ∈ S, G.Adj y x
omit [Fintype V] [DecidableEq V] in
theorem conn_nonempty {G : SimpleGraph V} {S : Finset V} (hc : Conn G S) :
    S.Nonempty := by
  obtain ⟨x⟩ := hc.nonempty
  exact ⟨x.1, x.2⟩

-- This block is reused from the project's audited WOWII 182 proof.
def leafAttachment (D : Finset V) (T : SimpleGraph (↑D : Set V))
    (p : V → (↑D : Set V)) : SimpleGraph V where
  Adj x y := (∃ (hx : x ∈ D) (hy : y ∈ D), T.Adj ⟨x,hx⟩ ⟨y,hy⟩) ∨
    (x ∉ D ∧ (p x).val = y) ∨ (y ∉ D ∧ (p y).val = x)
  symm := by
    intro x y he
    rcases he with ⟨hx,hy,ht⟩ | ⟨hx,hp⟩ | ⟨hy,hp⟩
    · exact Or.inl ⟨hy,hx,ht.symm⟩
    · exact Or.inr (Or.inr ⟨hx,hp⟩)
    · exact Or.inr (Or.inl ⟨hy,hp⟩)
  loopless := by
    intro x he
    rcases he with ⟨hx,_,ht⟩ | ⟨hx,hp⟩ | ⟨hx,hp⟩
    · exact T.loopless ⟨x,hx⟩ ht
    · exact hx (hp ▸ (p x).2)
    · exact hx (hp ▸ (p x).2)

omit [Fintype V] [DecidableEq V] in
theorem leafAttachment_outside {D : Finset V} {T : SimpleGraph (↑D : Set V)}
    {p : V → (↑D : Set V)} {x y : V} (hx : x ∉ D) :
    (leafAttachment D T p).Adj x y ↔ (p x).val = y := by
  constructor
  · rintro (⟨hx',_,_⟩ | ⟨_,hp⟩ | ⟨_,hp⟩)
    · exact False.elim (hx hx')
    · exact hp
    · exact False.elim (hx (hp ▸ (p y).2))
  · intro hp
    exact Or.inr (Or.inl ⟨hx,hp⟩)

omit [Fintype V] [DecidableEq V] in
theorem leafAttachment_le {D : Finset V} {G : SimpleGraph V}
    {T : SimpleGraph (↑D : Set V)} (hT : T ≤ G.induce (↑D : Set V)) {p : V → (↑D : Set V)}
    (hp : ∀ x ∉ D, G.Adj x (p x).val) : leafAttachment D T p ≤ G := by
  intro x y he
  rcases he with ⟨_,_,ht⟩ | ⟨hx,he⟩ | ⟨hy,he⟩
  · exact hT ht
  · exact he ▸ hp x hx
  · exact he ▸ (hp y hy).symm

omit [Fintype V] [DecidableEq V] in
theorem leafAttachment_connected {D : Finset V} {T : SimpleGraph (↑D : Set V)}
    (hT : T.Connected) (p : V → (↑D : Set V)) : (leafAttachment D T p).Connected := by
  obtain ⟨a⟩ := hT.nonempty
  let T' := leafAttachment D T p
  let f : T →g T' := ⟨Subtype.val,fun {x y} h => Or.inl ⟨x.2,y.2,h⟩⟩
  have hreach (x : V) : T'.Reachable x a.val := by
    classical
    by_cases hx : x ∈ D
    · exact (hT.preconnected ⟨x,hx⟩ a).map f
    · have hxp : T'.Adj x (p x).val := (leafAttachment_outside hx).mpr rfl
      exact hxp.reachable.trans ((hT.preconnected (p x) a).map f)
  exact (SimpleGraph.connected_iff T').mpr
    ⟨fun x y => (hreach x).trans (hreach y).symm,⟨a.val⟩⟩

omit [DecidableEq V] in
theorem leafAttachment_tree {D : Finset V} {T : SimpleGraph (↑D : Set V)}
    (hT : T.IsTree) (p : V → (↑D : Set V)) : (leafAttachment D T p).IsTree := by
  classical
  let T' := leafAttachment D T p
  let O := Finset.univ \ D
  let A := T.edgeFinset.image (Sym2.map Subtype.val)
  let B := O.attach.image (fun x => s(x.val,(p x.val).val))
  have hSub : T'.edgeFinset ⊆ A ∪ B := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y he
    have hadj := (T'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
    rcases hadj with ⟨hx,hy,ht⟩ | ⟨hx,hp⟩ | ⟨hy,hp⟩
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨s(⟨x,hx⟩,⟨y,hy⟩),
        SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr ht),rfl⟩
    · apply Finset.mem_union_right
      have hxo : x ∈ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
      exact Finset.mem_image.mpr ⟨⟨x,hxo⟩,Finset.mem_attach _ _,by rw [hp]⟩
    · apply Finset.mem_union_right
      have hyo : y ∈ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hy⟩
      exact Finset.mem_image.mpr ⟨⟨y,hyo⟩,Finset.mem_attach _ _,
        Sym2.eq_iff.mpr (Or.inr ⟨rfl,hp⟩)⟩
  have hA : A.card ≤ T.edgeFinset.card := Finset.card_image_le
  have hB : B.card ≤ O.card := by
    have hh : B.card ≤ O.attach.card := Finset.card_image_le
    simpa only [Finset.card_attach] using hh
  have hO : O.card = Fintype.card V - D.card := by
    simp [O,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hUpper := (Finset.card_le_card hSub).trans (Finset.card_union_le A B)
  have hD : D.card ≤ Fintype.card V := by simpa using Finset.card_le_card (Finset.subset_univ D)
  have hEdge := hT.card_edgeFinset
  have hDCard : Fintype.card (↑D : Set V) = D.card := by
    let e : (↑D : Set V) ≃ {x // x ∈ D} :=
      ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.val,x.property⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_coe D)
  rw [hDCard] at hEdge
  have hC : T'.Connected := leafAttachment_connected hT.isConnected p
  have hLower := hC.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at hLower
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hC,?_⟩
  simp only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  change T'.edgeFinset.card + 1 = Fintype.card V
  omega

omit [DecidableEq V] in
theorem leafAttachment_count {D : Finset V} {T : SimpleGraph (↑D : Set V)}
    (p : V → (↑D : Set V)) :
    Fintype.card V - D.card ≤ leafCount (leafAttachment D T p) := by
  classical
  let T' := leafAttachment D T p
  have hSub : Finset.univ \ D ⊆ Finset.univ.filter (fun v => degreeOn T' Finset.univ v = 1) := by
    intro x hx
    have hxo := (Finset.mem_sdiff.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hEq : Finset.univ.filter (T'.Adj x) = {(p x).val} := by
      ext y
      simp [T',leafAttachment_outside hxo,eq_comm]
    unfold degreeOn
    rw [hEq,Finset.card_singleton]
  simpa [leafCount,T',Finset.card_sdiff_of_subset (Finset.subset_univ _)] using Finset.card_le_card hSub

omit [DecidableEq V] in
theorem leafMax_lower {G T : SimpleGraph V} (hT : T ≤ G) (ht : T.IsTree) :
    leafCount T ≤ leafMax G := by
  classical
  have hb : leafCount T ≤ Fintype.card V := by
    unfold leafCount
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset V))
      (p := fun v => degreeOn T Finset.univ v = 1)
  apply Finset.le_sup (f := id) (b := leafCount T)
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (by omega),T,hT,ht,rfl⟩

omit [DecidableEq V] in
theorem domination_gives_leaves {G : SimpleGraph V} {D : Finset V}
    (hD : Conn G D) (hCov : ∀ x, Covered G D x) :
    Fintype.card V ≤ leafMax G + D.card := by
  classical
  obtain ⟨T,hT,ht⟩ := hD.exists_isTree_le
  obtain ⟨a,ha⟩ := conn_nonempty hD
  have ex (x : V) (hx : x ∉ D) : ∃ y : (↑D : Set V), G.Adj x y.val := by
    rcases hCov x with h | ⟨y,hy,he⟩
    · exact False.elim (hx h)
    · exact ⟨⟨y,hy⟩,he.symm⟩
  let p (x : V) : (↑D : Set V) := if hx : x ∉ D then Classical.choose (ex x hx) else ⟨a,ha⟩
  have hp (x : V) (hx : x ∉ D) : G.Adj x (p x).val := by
    simpa [p,hx] using Classical.choose_spec (ex x hx)
  have hB := leafMax_lower (leafAttachment_le hT hp) (leafAttachment_tree ht p)
  have hC := leafAttachment_count (T := T) p
  omega



omit [DecidableEq V] in
theorem total_dom_tree_leaf_count_bound (G : SimpleGraph V) (D : Finset V)
    (hG : G.Connected) (hD : totalDominating G D) :
    ∃ c : ℕ, 2*c ≤ D.card ∧ Fintype.card V + 2 ≤ leafMax G + D.card + 2*c := by
  classical
  obtain ⟨A,c,hDA,hA,hc,hcard⟩ := connected_dom_extension_counted G D hG hD
  have hcov : ∀ x, Covered G A x := by
    intro x
    obtain ⟨y,hy,hxy⟩ := hD x
    exact Or.inr ⟨y,hDA hy,hxy.symm⟩
  have hleaf := domination_gives_leaves hA hcov
  exact ⟨c,hc,by omega⟩

end Wowii.Proofs.C259C260
namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

variable {V : Type*} [DecidableEq V]
omit [DecidableEq V] in
theorem cover_mono {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T) {x : V} :
    Covered G S x → Covered G T x := by
  rintro (hx | ⟨y,hy,he⟩)
  · exact Or.inl (h hx)
  · exact Or.inr ⟨y,h hy,he⟩

omit [DecidableEq V] in
theorem connect_inside {G : SimpleGraph V} {S T : Finset V} (h : S ⊆ T)
    (hc : Conn G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    (G.induce (↑T : Set V)).Reachable ⟨x,h hx⟩ ⟨y,h hy⟩ := by
  let f : G.induce (↑S : Set V) →g G.induce (↑T : Set V) :=
    ⟨fun z => ⟨z.1,h z.2⟩, fun e => e⟩
  exact (hc.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map f

omit [DecidableEq V] in
theorem conn_singleton (G : SimpleGraph V) (x : V) : Conn G {x} := by
  apply (SimpleGraph.connected_iff _).mpr
  refine ⟨?_,⟨⟨x,Finset.mem_singleton_self x⟩⟩⟩
  intro u v
  have hu : u.val = x := Finset.mem_singleton.mp u.property
  have hv : v.val = x := Finset.mem_singleton.mp v.property
  have huv : u = v := Subtype.ext (hu.trans hv.symm)
  subst v
  exact SimpleGraph.Reachable.rfl

theorem conn_union {G : SimpleGraph V} {S T : Finset V}
    (hS : Conn G S) (hT : Conn G T) {a b : V} (ha : a ∈ S) (hb : b ∈ T)
    (he : G.Adj a b) : Conn G (S ∪ T) := by
  apply (SimpleGraph.connected_iff _).mpr
  have hSubS : S ⊆ S ∪ T := fun _ h => Finset.mem_union_left _ h
  have hSubT : T ⊆ S ∪ T := fun _ h => Finset.mem_union_right _ h
  let a' : (↑(S ∪ T) : Set V) := ⟨a,hSubS ha⟩
  let b' : (↑(S ∪ T) : Set V) := ⟨b,hSubT hb⟩
  have hAB : (G.induce (↑(S ∪ T) : Set V)).Reachable a' b' := by
    exact SimpleGraph.Adj.reachable he
  refine ⟨?_,⟨a'⟩⟩
  have reach (z : (↑(S ∪ T) : Set V)) :
      (G.induce (↑(S ∪ T) : Set V)).Reachable a' z := by
    obtain ⟨z,hz⟩ := z
    obtain hs | ht := Finset.mem_union.mp hz
    · exact connect_inside hSubS hS ha hs
    · exact hAB.trans (connect_inside hSubT hT hb ht)
  intro x y
  exact (reach x).symm.trans (reach y)

theorem conn_insert {G : SimpleGraph V} {S : Finset V} (hS : Conn G S) {x : V}
    (hx : Covered G S x) : Conn G (insert x S) := by
  obtain h | ⟨y,hy,hey⟩ := hx
  · rwa [Finset.insert_eq_of_mem h]
  have h := conn_union (conn_singleton G x) hS (Finset.mem_singleton_self x) hy hey.symm
  rwa [Finset.singleton_union] at h

omit [DecidableEq V] in
theorem crossing_walk {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (P : V → Prop)
    (hx : P x) (hy : ¬P y) : ∃ a b, P a ∧ ¬P b ∧ G.Adj a b := by
  classical
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c he q ih =>
    by_cases hb : P b
    · exact ih hb hy
    · exact ⟨a,b,hx,hb,he⟩

omit [DecidableEq V] in
theorem crossing {G : SimpleGraph V} {x y : V} (p : G.Reachable x y) (P : V → Prop)
    (hx : P x) (hy : ¬P y) : ∃ a b, P a ∧ ¬P b ∧ G.Adj a b := by
  obtain ⟨w⟩ := p
  exact crossing_walk w P hx hy

omit [DecidableEq V] in
theorem crossing_inside {G : SimpleGraph V} {T S : Finset V}
    (hc : Conn G T) (hx : S.Nonempty) (hst : S ⊆ T) {y : V} (hy : y ∈ T)
    (hyn : y ∉ S) : ∃ a ∈ S, ∃ b ∈ T, b ∉ S ∧ G.Adj a b := by
  obtain ⟨x,hx⟩ := hx
  let x' : (↑T : Set V) := ⟨x,hst hx⟩
  let y' : (↑T : Set V) := ⟨y,hy⟩
  obtain ⟨a,b,ha,hb,he⟩ := crossing (hc.preconnected x' y')
    (fun z => z.val ∈ S) hx hyn
  exact ⟨a.val,ha,b.val,b.property,hb,he⟩



variable [Fintype V]

noncomputable def coverSet (G : SimpleGraph V) (D : Finset V) : Finset V :=
  Finset.univ.filter (Covered G D)

theorem degree_le_leafMax (G : SimpleGraph V) (hG : G.Connected) (v : V) :
    degreeOn G Finset.univ v ≤ leafMax G := by
  classical
  let d := degreeOn G Finset.univ v
  let F := (Finset.univ : Finset V).powerset.filter
    (fun S => Conn G S ∧ S.card+d ≤ (coverSet G S).card)
  have hv : ({v} : Finset V) ∈ F := by
    have hEq : coverSet G {v} = insert v (Finset.univ.filter (G.Adj v)) := by
      ext x
      simp [coverSet,Covered]
    have hnot : v ∉ (Finset.univ.filter (G.Adj v) : Finset V) := by simp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), conn_singleton G v, ?_⟩
    rw [hEq, Finset.card_insert_of_notMem hnot, Finset.card_singleton]
    unfold d degreeOn
    omega
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card ⟨{v},hv⟩
  obtain ⟨hconn,hbudget⟩ := (Finset.mem_filter.mp hS).2
  have hAll : ∀ x, Covered G S x := by
    intro x
    by_contra hx
    obtain ⟨u,hu⟩ := conn_nonempty hconn
    obtain ⟨a,b,ha,hb,hab⟩ := crossing (hG.preconnected u x) (Covered G S) (Or.inl hu) hx
    have haS : a ∉ S := fun hh => hb (Or.inr ⟨a,hh,hab⟩)
    let T := insert a S
    have hST : S ⊆ T := Finset.subset_insert _ _
    have hbSn : b ∉ coverSet G S := fun h => hb (Finset.mem_filter.mp h).2
    have hsub : insert b (coverSet G S) ⊆ coverSet G T := by
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hcov
      · subst y
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr
          ⟨a,Finset.mem_insert_self _ _,hab⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,cover_mono hST (Finset.mem_filter.mp hcov).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hbSn] at hcard
    have hTsize : T.card = S.card + 1 := Finset.card_insert_of_notMem haS
    have hT : T ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      conn_insert hconn ha, by omega⟩
    have hbad := hmax T hT
    omega
  have hn := domination_gives_leaves hconn hAll
  have hcov : (coverSet G S).card ≤ Fintype.card V := by
    simpa using Finset.card_le_card (Finset.subset_univ (coverSet G S))
  change d ≤ leafMax G
  omega
end Wowii.Proofs.C259C260


open Wowii.Spec.C259C260
theorem externalNeighbors_card_le_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (L : ℕ)
    (hdeg : ∀ w, degreeOn G Finset.univ w ≤ L) :
    (externalNeighbors G X).card ≤ X.card * L := by
  classical
  let A : V → Finset V := fun w => Finset.univ.filter (G.Adj w)
  have hsub : externalNeighbors G X ⊆ X.biUnion A := by
    intro v hv
    have hex : v ∉ X ∧ ∃ w ∈ X, G.Adj w v := by
      simpa [externalNeighbors] using hv
    obtain ⟨w, hw, hvw⟩ := hex.2
    exact Finset.mem_biUnion.mpr ⟨w, hw, by simp [A, hvw]⟩
  calc
    _ ≤ (X.biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ X, (A w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ X, L := Finset.sum_le_sum (fun w _ => by
      simpa [A, degreeOn] using hdeg w)
    _ = X.card * L := by simp


theorem arithmetic_core {n k l c x y : ℕ} (hk : 2 ≤ k) (hl : 3 ≤ l)
    (hc : 2*c ≤ k) (hn : n + 2 ≤ l + k + 2*c) (hy₁ : y ≤ x*l) (hy₂ : y + x ≤ n) :
    2*y ≤ k*l := by
  by_cases h : x ≤ c
  · have hxl : x*l ≤ c*l := Nat.mul_le_mul_right l h
    have hcl : (2*c)*l ≤ k*l := Nat.mul_le_mul_right l hc
    rw [Nat.mul_assoc] at hcl
    omega
  · have hprod : 0 ≤ ((k : ℤ) - 2) * ((l : ℤ) - 3) := by
      apply mul_nonneg <;> omega
    have hlin : 2*y + 6 ≤ 2*l + 3*k := by omega
    have hlin' : (2 : ℤ) * (y : ℤ) + 6 ≤ 2 * (l : ℤ) + 3 * (k : ℤ) := by
      exact_mod_cast hlin
    have hgoal : (2 : ℤ) * (y : ℤ) ≤ (k : ℤ) * (l : ℤ) := by
      nlinarith only [hprod, hlin']
    exact_mod_cast hgoal


namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

theorem minimum_total_dom_set {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ D : Finset V, totalDominating G D ∧ D.card = gammaT G ∧ 2 ≤ D.card := by
  classical
  have hAll : totalDominating G (Finset.univ : Finset V) := by
    intro v
    obtain ⟨w,hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
    obtain ⟨p⟩ := hG.preconnected v w
    obtain ⟨u,hu,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hvw.symm p
    exact ⟨u,Finset.mem_univ _,hu⟩
  have h := Nat.sInf_mem (show {k : ℕ | ∃ S : Finset V, totalDominating G S ∧ S.card = k}.Nonempty
    from ⟨Fintype.card V,Finset.univ,hAll,Finset.card_univ⟩)
  obtain ⟨D,hD,hSize⟩ := h
  obtain ⟨x⟩ := hG.nonempty
  obtain ⟨v,hv,_⟩ := hD x
  obtain ⟨w,hw,ha⟩ := hD v
  exact ⟨D,hD,hSize,Finset.one_lt_card.mpr ⟨v,hv,w,hw,ha.ne⟩⟩

theorem verified_arbitrary_set : arbitrarySetStatement := by
  classical
  intro V _ G X hG hn hL
  obtain ⟨D,hD,hgamma,hk⟩ := minimum_total_dom_set G hG hn
  obtain ⟨c,hc,hbound⟩ := total_dom_tree_leaf_count_bound G D hG hD
  have hy := externalNeighbors_card_le_mul G X (leafMax G) (degree_le_leafMax G hG)
  have hd : Disjoint (externalNeighbors G X) X := by
    rw [Finset.disjoint_left]
    intro v hv hvX
    have hex : v ∉ X ∧ ∃ w ∈ X, G.Adj w v := by
      simpa [externalNeighbors] using hv
    exact hex.1 hvX
  have hsum : (externalNeighbors G X).card + X.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hd]
    simpa using Finset.card_le_card (Finset.subset_univ (externalNeighbors G X ∪ X))
  rw [← hgamma]
  exact arithmetic_core hk hL hc hbound hy hsum

end Wowii.Proofs.C259C260
namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

theorem verified_259 : statement259 := by
  classical
  intro V _ G hG hn
  by_cases hL : 3 ≤ leafMax G
  · exact verified_arbitrary_set G (maxDegreeSet G) hG hn hL
  obtain ⟨D,hD,hg,hg2⟩ := minimum_total_dom_set G hG hn
  let M := maxDegreeSet G
  let K := Finset.univ.filter (fun v : V => v ∉ M)
  let d (x : V) := degreeOn G Finset.univ x
  let m := Finset.univ.sup d
  have hmem (v : V) : v ∈ M ↔ d v = m := by simp [M,maxDegreeSet,d,m]
  have hdMax (v : V) : d v ≤ m := Finset.le_sup (f := d) (Finset.mem_univ _)
  have hdLow (v : V) : 1 ≤ d v := by
    obtain ⟨w,_,hwa⟩ := hD v
    exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwa⟩⟩
  have hdUp (v : V) : d v ≤ 2 := by
    have h := degree_le_leafMax G hG v
    change d v ≤ leafMax G at h
    omega
  have hmUp : m ≤ 2 := Finset.sup_le fun v _ => hdUp v
  have hYK : externalNeighbors G M ⊆ K := by
    intro v hv
    have hh : v ∉ M ∧ ∃ w ∈ M, G.Adj w v := by simpa [externalNeighbors] using hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1⟩
  have hcard := Finset.card_le_card hYK
  by_cases hm : m = 2
  · have hL2 : 2 ≤ leafMax G := by
      have h : m ≤ leafMax G := Finset.sup_le fun v _ => degree_le_leafMax G hG v
      omega
    have hsum : (∑ v : V, (d v + if v ∈ K then 1 else 0)) = 2 * Fintype.card V := by
      calc
        _ = ∑ _v : V, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : v ∈ M
          · have hh := (hmem v).1 hv
            have hnv : v ∉ K := by simp [K,hv]
            rw [if_neg hnv,hh,hm]
          · have hh : d v ≠ m := fun he => hv ((hmem v).2 he)
            have hvK : v ∈ K := by simp [K,hv]
            have hlow := hdLow v
            have hup := hdUp v
            rw [if_pos hvK]
            omega
        _ = _ := by simp [Nat.mul_comm]
    rw [Finset.sum_add_distrib] at hsum
    have hK : (∑ v : V, if v ∈ K then (1 : ℕ) else 0) = K.card := by simp
    rw [hK] at hsum
    have edgeSum : (∑ v : V, d v) = 2 * G.edgeFinset.card := by
      simpa only [d, degreeOn, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using G.sum_degrees_eq_twice_card_edges
    rw [edgeSum] at hsum
    have hEdge := hG.card_vert_le_card_edgeSet_add_one
    simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hEdge
    have hY : (externalNeighbors G M).card ≤ 2 := by omega
    have hGamma : 2 ≤ gammaT G := by omega
    have hp := Nat.mul_le_mul hGamma hL2
    change 2 * (externalNeighbors G M).card ≤ gammaT G * leafMax G
    omega
  · have hKempty : K = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hnot := (Finset.mem_filter.mp hv).2
      have h₁ := hdLow v
      have h₂ := hdMax v
      exact hnot ((hmem v).2 (by omega))
    rw [hKempty] at hcard
    change 2 * (externalNeighbors G M).card ≤ gammaT G * leafMax G
    simp only [Finset.card_empty] at hcard
    have hz : (externalNeighbors G M).card = 0 := by omega
    simp [hz]

end Wowii.Proofs.C259C260

namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

theorem maxdeg_two_has_spanning_path [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hdeg : ∀ x, degreeOn G Finset.univ x ≤ 2) :
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ ∀ x, x ∈ p.support := by
  classical
  let K := (Finset.range (Fintype.card V)).filter
    (fun k => ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ p.length = k)
  obtain ⟨w⟩ := hG.nonempty
  have h0 : 0 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Fintype.card_pos_iff.mpr ⟨w⟩),
    w,w,SimpleGraph.Walk.nil,SimpleGraph.Walk.IsPath.nil,rfl⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image K id ⟨0,h0⟩
  obtain ⟨u,v,p,hp,hpk⟩ := (Finset.mem_filter.mp hk).2
  have maxPath {a b : V} {q : G.Walk a b} (hq : q.IsPath) : q.length ≤ p.length := by
    have hmem : q.length ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hq.length_lt,a,b,q,hq,rfl⟩
    simpa [hpk] using hmax q.length hmem
  refine ⟨u,v,p,hp,?_⟩
  intro x
  by_contra hx
  obtain ⟨a,b,ha,hb,hab⟩ := crossing (hG.preconnected u x)
    (fun z => z ∈ p.support) p.start_mem_support hx
  have hstart : a ≠ u := by
    intro he
    subst a
    have he' := maxPath (hp.cons hb (h := hab.symm))
    simp only [SimpleGraph.Walk.length_cons] at he'
    omega
  have hend : a ≠ v := by
    intro he
    subst a
    have hb' : b ∉ p.reverse.support := by simpa [SimpleGraph.Walk.support_reverse] using hb
    have he' := maxPath (hp.reverse.cons hb' (h := hab.symm))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse] at he'
    omega
  obtain ⟨i,hi,hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
  have hi0 : 0 < i := by
    by_contra hh
    have hzero : i = 0 := by omega
    rw [hzero, SimpleGraph.Walk.getVert_zero] at hi
    exact hstart hi.symm
  have hiL : i < p.length := by
    by_contra hh
    have he : i = p.length := by omega
    rw [he,SimpleGraph.Walk.getVert_length] at hi
    exact hend hi.symm
  let l := p.getVert (i-1)
  let r := p.getVert (i+1)
  have hl : G.Adj a l := by
    have h := p.adj_getVert_succ (i := i-1) (by omega)
    rw [show i-1+1=i by omega, hi] at h
    exact h.symm
  have hr : G.Adj a r := by
    have h := p.adj_getVert_succ hiL
    rwa [hi] at h
  have hlr : l ≠ r := by
    intro h
    have h' := hp.getVert_injOn (show i-1 ∈ {j | j ≤ p.length} by exact (by omega : i-1 ≤ p.length))
      (show i+1 ∈ {j | j ≤ p.length} by exact (by omega : i+1 ≤ p.length)) h
    omega
  have hbl : b ≠ l := fun h => hb (h.symm ▸ p.getVert_mem_support (i-1))
  have hbr : b ≠ r := fun h => hb (h.symm ▸ p.getVert_mem_support (i+1))
  have hsub : ({b,l,r} : Finset V) ⊆ Finset.univ.filter (G.Adj a) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
  have hc := (Finset.card_le_card hsub).trans (hdeg a)
  have hbn : b ∉ ({l,r} : Finset V) := by simp [hbl,hbr]
  rw [Finset.card_insert_of_notMem hbn,Finset.card_pair hlr] at hc
  omega

end Wowii.Proofs.C259C260


namespace Wowii.Proofs.C259C260
open Classical

theorem iso_dist_of_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) (hH : H.Connected) (x y : V) :
    H.dist (e x) (e y) = G.dist x y := by
  apply Nat.le_antisymm
  · obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x y
    have h := H.dist_le (p.map e.toHom)
    simpa [hp] using h
  · obtain ⟨p,hp⟩ := hH.exists_walk_length_eq_dist (e x) (e y)
    have h := G.dist_le (p.map e.symm.toHom)
    simpa [hp] using h

theorem pathGraph_walk_length_bounds {n : ℕ} {x y : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk x y) :
      x.val ≤ y.val+p.length ∧ y.val ≤ x.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rcases SimpleGraph.pathGraph_adj.mp h with h | h <;>
      simp only [SimpleGraph.Walk.length_cons] <;> omega

theorem pathGraph_monotone_walk {n : ℕ} (x y : Fin n) (hxy : x.val ≤ y.val) :
    ∃ p : (SimpleGraph.pathGraph n).Walk x y, p.length = y.val-x.val := by
  let P := fun d : ℕ => ∀ a b : Fin n, a.val ≤ b.val → b.val-a.val = d →
    ∃ p : (SimpleGraph.pathGraph n).Walk a b, p.length = d
  have hP : ∀ d, P d := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb
      have h : a = b := Fin.ext (by omega)
      subst b
      exact ⟨.nil,rfl⟩
    | succ d ih =>
      intro a b ha hb
      let a' : Fin n := ⟨a.val+1,by have := b.isLt; omega⟩
      have he : (SimpleGraph.pathGraph n).Adj a a' :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      have hle : a'.val ≤ b.val := by change a.val+1 ≤ b.val; omega
      have hd : b.val-a'.val = d := by change b.val-(a.val+1) = d; omega
      obtain ⟨p,h⟩ := ih a' b hle hd
      exact ⟨.cons he p,by simp [h]⟩
  exact hP _ x y hxy rfl

theorem pathGraph_dist_eq {n : ℕ} (x y : Fin n) :
    (SimpleGraph.pathGraph n).dist x y = max (x.val-y.val) (y.val-x.val) := by
  let G := SimpleGraph.pathGraph n
  have reach := SimpleGraph.pathGraph_preconnected n
  obtain ⟨p,hp⟩ := (reach x y).exists_walk_length_eq_dist
  obtain ⟨h₁,h₂⟩ := pathGraph_walk_length_bounds p
  rw [hp] at h₁ h₂
  apply Nat.le_antisymm
  · by_cases hxy : x.val ≤ y.val
    · obtain ⟨q,hq⟩ := pathGraph_monotone_walk x y hxy
      have h := G.dist_le q
      change G.dist x y ≤ max (x.val-y.val) (y.val-x.val)
      rw [hq] at h
      exact h.trans (le_max_right _ _)
    · obtain ⟨q,hq⟩ := pathGraph_monotone_walk y x (by omega)
      have h := G.dist_le q
      change G.dist x y ≤ max (x.val-y.val) (y.val-x.val)
      rw [show G.dist x y = G.dist y x from G.dist_comm]
      rw [hq] at h
      exact h.trans (le_max_left _ _)
  · exact max_le (by omega) (by omega)

end Wowii.Proofs.C259C260
namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

theorem pathGraph_ecc_eq {n : ℕ} (x : Fin (n+2)) :
    ecc (SimpleGraph.pathGraph (n+2)) x = max x.val (n+1-x.val) := by
  unfold ecc
  apply le_antisymm
  · apply Finset.sup_le
    intro y _
    rw [pathGraph_dist_eq]
    obtain hy := y.isLt
    exact max_le ((Nat.sub_le _ _).trans (le_max_left _ _))
      ((Nat.sub_le_sub_right (show y.val ≤ n+1 by omega) _).trans (le_max_right _ _))
  · have h0 := Finset.le_sup (f := (SimpleGraph.pathGraph (n+2)).dist x) (Finset.mem_univ (0 : Fin (n+2)))
    have h1 := Finset.le_sup (f := (SimpleGraph.pathGraph (n+2)).dist x)
      (Finset.mem_univ (Fin.last (n+1)))
    rw [pathGraph_dist_eq] at h0 h1
    simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_sub, Fin.val_last] at h0 h1
    exact max_le ((le_max_left _ _).trans h0) ((le_max_right _ _).trans h1)

theorem pathGraph_dist_periphery_endpoint {n : ℕ} {x : Fin (n+2)}
    (hx : x ∈ periphery (SimpleGraph.pathGraph (n+2))) :
    x.val=0 ∨ x.val=n+1 := by
  unfold periphery at hx
  have he := (Finset.mem_filter.mp hx).2
  rw [pathGraph_ecc_eq] at he
  have hb := Finset.le_sup (f := ecc (SimpleGraph.pathGraph (n+2)))
    (Finset.mem_univ (0 : Fin (n+2)))
  rw [pathGraph_ecc_eq] at hb
  simp only [Fin.val_zero, Nat.sub_zero] at hb
  have h := ((le_max_right _ _).trans hb).trans he.ge
  have hn := x.isLt
  have h₀ : n+1 ≤ max x.val (n+1-x.val) := h
  by_cases hmid : x.val ≤ n+1-x.val
  · rw [max_eq_right hmid] at h₀
    exact Or.inl (by omega)
  · rw [max_eq_left (by omega)] at h₀
    exact Or.inr (by omega)

theorem pathGraph_periphery_neighbors_le_two (n : ℕ) :
    (externalNeighbors (SimpleGraph.pathGraph (n+2))
      (periphery (SimpleGraph.pathGraph (n+2)))).card ≤ 2 := by
  classical
  let a : Fin (n+2) := ⟨1,by omega⟩
  let b : Fin (n+2) := ⟨n,by omega⟩
  have hsub : externalNeighbors (SimpleGraph.pathGraph (n+2))
      (periphery (SimpleGraph.pathGraph (n+2))) ⊆ {a,b} := by
    intro v hv
    have hx : v ∉ periphery (SimpleGraph.pathGraph (n+2)) ∧
        ∃ w ∈ periphery (SimpleGraph.pathGraph (n+2)), (SimpleGraph.pathGraph (n+2)).Adj w v := by
      simpa [externalNeighbors] using hv
    obtain ⟨w,hw,ha⟩ := hx.2
    rcases pathGraph_dist_periphery_endpoint hw with h0 | hn
    · have he : v = a := Fin.ext (by
        rcases SimpleGraph.pathGraph_adj.mp ha with he | he <;> change v.val=1 <;> omega)
      simp [he]
    · have he : v = b := Fin.ext (by
        have hlt := v.isLt
        rcases SimpleGraph.pathGraph_adj.mp ha with he | he <;> change v.val=n <;> omega)
      simp [he]
  have hb := Finset.card_insert_le a ({b} : Finset (Fin (n+2)))
  exact (Finset.card_le_card hsub).trans (by simpa using hb)

end Wowii.Proofs.C259C260
namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260

theorem iso_ecc {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.Connected) (hH : H.Connected) (x : V) : ecc H (e x) = ecc G x := by
  unfold ecc
  apply le_antisymm
  · apply Finset.sup_le
    intro z _
    obtain ⟨y,rfl⟩ := e.toEquiv.surjective z
    change H.dist (e x) (e y) ≤ Finset.univ.sup (G.dist x)
    rw [iso_dist_of_connected e hG hH]
    exact Finset.le_sup (f := G.dist x) (Finset.mem_univ y)
  · apply Finset.sup_le
    intro y _
    rw [←iso_dist_of_connected e hG hH x y]
    exact Finset.le_sup (f := H.dist (e x)) (Finset.mem_univ (e y))

theorem iso_diameter {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.Connected) (hH : H.Connected) : diameter H = diameter G := by
  unfold diameter
  apply le_antisymm
  · apply Finset.sup_le
    intro z _
    obtain ⟨y,rfl⟩ := e.toEquiv.surjective z
    change ecc H (e y) ≤ Finset.univ.sup (ecc G)
    rw [iso_ecc e hG hH]
    exact Finset.le_sup (f := ecc G) (Finset.mem_univ y)
  · apply Finset.sup_le
    intro y _
    rw [←iso_ecc e hG hH y]
    exact Finset.le_sup (f := ecc H) (Finset.mem_univ (e y))

theorem iso_mem_periphery {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.Connected) (hH : H.Connected) (x : V) : e x ∈ periphery H ↔ x ∈ periphery G := by
  simp only [periphery,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [iso_ecc e hG hH, iso_diameter e hG hH]

theorem iso_external_periphery_card_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.Connected) (hH : H.Connected) :
    (externalNeighbors H (periphery H)).card = (externalNeighbors G (periphery G)).card := by
  classical
  have hh : (externalNeighbors G (periphery G)).image e.toEquiv = externalNeighbors H (periphery H) := by
    ext y
    obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
    simp only [Finset.mem_image, Equiv.apply_eq_iff_eq, exists_eq_right]
    simp only [externalNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
    change (x ∉ periphery G ∧ ∃ w ∈ periphery G, G.Adj w x) ↔
      (e x ∉ periphery H ∧ ∃ w ∈ periphery H, H.Adj w (e x))
    rw [iso_mem_periphery e hG hH]
    constructor
    · rintro ⟨hn,w,hw,he⟩
      exact ⟨hn,e w,(iso_mem_periphery e hG hH w).mpr hw,e.toHom.map_adj he⟩
    · rintro ⟨hn,y,hy,he⟩
      obtain ⟨w,rfl⟩ := e.toEquiv.surjective y
      exact ⟨hn,w,(iso_mem_periphery e hG hH w).mp hy,e.map_rel_iff.mp he⟩
  rw [← hh,Finset.card_image_of_injective _ e.toEquiv.injective]

theorem cycleGraph_periphery_all (n : ℕ) :
    periphery (SimpleGraph.cycleGraph (n+2)) = Finset.univ := by
  classical
  let G := SimpleGraph.cycleGraph (n+2)
  have hG : G.Connected := SimpleGraph.cycleGraph_connected (n := n+1)
  have heq (x y : Fin (n+2)) : ecc G x = ecc G y := by
    let s := y-x
    let e : G ≃g G :=
      { toEquiv := Equiv.addRight s
        map_rel_iff' := by intro a b; change G.Adj (a+s) (b+s) ↔ G.Adj a b
                           simp only [G, SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub] }
    have h : e x = y := by change x+(y-x)=y; abel
    simpa only [h] using (iso_ecc e hG hG x).symm
  ext x
  simp only [periphery,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  change ecc G x = diameter G
  apply le_antisymm
  · exact Finset.le_sup (f := ecc G) (Finset.mem_univ _)
  · exact Finset.sup_le (fun y _ => le_of_eq (heq y x))
end Wowii.Proofs.C259C260

namespace Wowii.Proofs.C259C260
open Classical

def Wrap {n : ℕ} (x y : Fin (n+2)) : Prop :=
  (x.val = 0 ∧ y.val = n+1) ∨ (y.val = 0 ∧ x.val = n+1)

theorem wrap_symm {n : ℕ} {x y : Fin (n+2)} (h : Wrap x y) : Wrap y x := h.symm

theorem cycleGraph_adj_iff_path_or_wrap {n : ℕ} {x y : Fin (n+2)} :
    (SimpleGraph.cycleGraph (n+2)).Adj x y ↔
      (SimpleGraph.pathGraph (n+2)).Adj x y ∨ Wrap x y := by
  rw [SimpleGraph.cycleGraph_adj', SimpleGraph.pathGraph_adj]
  have hxy := Fin.intCast_val_sub_eq_sub_add_ite x y
  have hyx := Fin.intCast_val_sub_eq_sub_add_ite y x
  have hx := x.isLt
  have hy := y.isLt
  unfold Wrap
  by_cases h : x ≤ y
  · by_cases h' : y ≤ x
    · simp only [if_pos h, if_pos h'] at hxy hyx
      change x.val ≤ y.val at h
      change y.val ≤ x.val at h'
      omega
    · simp only [if_pos h, if_neg h'] at hxy hyx
      change x.val ≤ y.val at h
      change ¬y.val ≤ x.val at h'
      omega
  · have h' : y ≤ x := le_of_lt (lt_of_not_ge h)
    simp only [if_pos h', if_neg h] at hxy hyx
    change ¬x.val ≤ y.val at h
    change y.val ≤ x.val at h'
    omega

theorem extra_edge_only_wrap {n : ℕ} (G : SimpleGraph (Fin (n+2)))
    (hle : SimpleGraph.pathGraph (n+2) ≤ G)
    (hd : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 2)
    {x y : Fin (n+2)} (hxy : G.Adj x y)
    (hn : ¬(SimpleGraph.pathGraph (n+2)).Adj x y) : Wrap x y := by
  classical
  have endpoint {u v : Fin (n+2)} (huv : G.Adj u v)
      (hn : ¬(SimpleGraph.pathGraph (n+2)).Adj u v) : u.val = 0 ∨ u.val=n+1 := by
    by_contra! h
    have hu := u.isLt
    let l : Fin (n+2) := ⟨u.val-1,by omega⟩
    let r : Fin (n+2) := ⟨u.val+1,by omega⟩
    have hpl : (SimpleGraph.pathGraph (n+2)).Adj u l := SimpleGraph.pathGraph_adj.mpr
      (Or.inr (by change u.val-1+1=u.val; omega))
    have hpr : (SimpleGraph.pathGraph (n+2)).Adj u r := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have hlr : l ≠ r := fun e => by
      have he := congrArg Fin.val e
      change u.val-1=u.val+1 at he
      omega
    have hvl : v ≠ l := fun e => hn (e.symm ▸ hpl)
    have hvr : v ≠ r := fun e => hn (e.symm ▸ hpr)
    have hnmem : v ∉ ({l,r} : Finset (Fin (n+2))) := by simp [hvl,hvr]
    have hs : ({v,l,r} : Finset (Fin (n+2))) ⊆ Finset.univ.filter (G.Adj u) := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle hpl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle hpr⟩
    have hc := (Finset.card_le_card hs).trans (hd u)
    rw [Finset.card_insert_of_notMem hnmem,Finset.card_pair hlr] at hc
    omega
  obtain ho | hi := endpoint hxy hn
  · obtain ho' | hi' := endpoint hxy.symm (fun h => hn h.symm)
    · exact (hxy.ne (Fin.ext (ho.trans ho'.symm))).elim
    · exact Or.inl ⟨ho,hi'⟩
  · obtain ho' | hi' := endpoint hxy.symm (fun h => hn h.symm)
    · exact Or.inr ⟨ho',hi⟩
    · exact (hxy.ne (Fin.ext (hi.trans hi'.symm))).elim

theorem path_or_cycle_over_spanning_path {n : ℕ} (G : SimpleGraph (Fin (n+2)))
    (hle : SimpleGraph.pathGraph (n+2) ≤ G)
    (hd : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 2) :
    G = SimpleGraph.pathGraph (n+2) ∨ G = SimpleGraph.cycleGraph (n+2) := by
  classical
  by_cases hr : G.Adj 0 (Fin.last (n+1))
  · right
    ext x y
    rw [cycleGraph_adj_iff_path_or_wrap]
    constructor
    · intro ha
      by_cases h : (SimpleGraph.pathGraph (n+2)).Adj x y
      · exact Or.inl h
      · exact Or.inr (extra_edge_only_wrap G hle hd ha h)
    · rintro (hp | hw)
      · exact hle hp
      · rcases hw with ⟨hx,hy⟩ | ⟨hy,hx⟩
        · have e₁ : x=0 := Fin.ext hx
          have e₂ : y=Fin.last (n+1) := Fin.ext hy
          simpa [e₁,e₂] using hr
        · have e₁ : y=0 := Fin.ext hy
          have e₂ : x=Fin.last (n+1) := Fin.ext hx
          simpa [e₁,e₂] using hr.symm
  · left
    apply le_antisymm ?_ hle
    intro x y ha
    by_contra hn
    rcases extra_edge_only_wrap G hle hd ha hn with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · have e₁ : x=0 := Fin.ext hx
      have e₂ : y=Fin.last (n+1) := Fin.ext hy
      exact hr (e₁ ▸ e₂ ▸ ha)
    · have e₁ : y=0 := Fin.ext hy
      have e₂ : x=Fin.last (n+1) := Fin.ext hx
      exact hr (e₁ ▸ e₂ ▸ ha.symm)

end Wowii.Proofs.C259C260

namespace Wowii.Proofs.C259C260
open Classical Wowii.Spec.C259C260
theorem maxdeg_two_periphery_neighbors_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hdeg : ∀ x, degreeOn G Finset.univ x ≤ 2) :
    (externalNeighbors G (periphery G)).card ≤ 2 := by
  classical
  obtain ⟨u,v,p,hp,hfull⟩ := maxdeg_two_has_spanning_path G hG hdeg
  let get (i : Fin (p.length+1)) := p.getVert i.val
  have hinj : Function.Injective get := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn (by change i.val ≤ p.length; omega)
      (by change j.val ≤ p.length; omega) hij
  have hsurj : Function.Surjective get := by
    intro x
    obtain ⟨i,hi,hl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hfull x)
    exact ⟨⟨i,by omega⟩,hi⟩
  let e0 := Equiv.ofBijective get ⟨hinj,hsurj⟩
  have hsize : p.length+1 = Fintype.card V := by
    simpa using Fintype.card_congr e0
  have hpos : p.length ≠ 0 := by omega
  obtain ⟨n,hnlen⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let e : Fin (n+2) ≃ V := (finCongr (by omega : n+2 = p.length+1)).trans e0
  have he (i : Fin (n+2)) : e i = p.getVert i.val := rfl
  let J : SimpleGraph (Fin (n+2)) := {
    Adj a b := G.Adj (e a) (e b)
    symm := fun {_ _} h => h.symm
    loopless := fun _ h => h.ne rfl }
  let iso : J ≃g G := ⟨e, fun {_ _} => Iff.rfl⟩
  have hJ : J.Connected := (SimpleGraph.Iso.connected_iff iso).mpr hG
  have hle : SimpleGraph.pathGraph (n+2) ≤ J := by
    intro i j hij
    change G.Adj (e i) (e j)
    rw [he,he]
    rcases SimpleGraph.pathGraph_adj.mp hij with h | h
    · rw [←h]
      exact p.adj_getVert_succ (by omega)
    · rw [←h]
      exact (p.adj_getVert_succ (by omega)).symm
  have hdJ (i : Fin (n+2)) : (Finset.univ.filter (J.Adj i)).card ≤ 2 := by
    let F := Finset.univ.filter (J.Adj i)
    have hsub : F.image e ⊆ Finset.univ.filter (G.Adj (e i)) := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    have hh := (Finset.card_le_card hsub).trans (hdeg (e i))
    rw [Finset.card_image_of_injective _ e.injective] at hh
    exact hh
  rw [iso_external_periphery_card_eq iso hJ hG]
  rcases path_or_cycle_over_spanning_path J hle hdJ with hh | hh
  · rw [hh]
    exact pathGraph_periphery_neighbors_le_two n
  · rw [hh,cycleGraph_periphery_all]
    simp [externalNeighbors]

theorem verified_260 : statement260 := by
  classical
  intro V _ G hG hn
  by_cases hL : 3 ≤ leafMax G
  · exact verified_arbitrary_set G (periphery G) hG hn hL
  obtain ⟨D,hD,hg,hg2⟩ := minimum_total_dom_set G hG hn
  have hγ : 2 ≤ gammaT G := by omega
  have hdUp (v : V) : degreeOn G Finset.univ v ≤ 2 :=
    (degree_le_leafMax G hG v).trans (by omega)
  by_cases hL₂ : 2 ≤ leafMax G
  · have hb := maxdeg_two_periphery_neighbors_le_two G hG hn hdUp
    have hp := Nat.mul_le_mul hγ hL₂
    omega
  have hdeg (v : V) : G.degree v ≤ 1 := by
    have h := degree_le_leafMax G hG v
    rw [degreeOn, ← SimpleGraph.neighborFinset_eq_filter, ← SimpleGraph.degree] at h
    omega
  have hs : (∑ v : V, G.degree v) ≤ Fintype.card V := by
    calc
      _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = _ := by simp
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  have hEdge := hG.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hEdge
  have h2 : Fintype.card V ≤ 2 := by omega
  have hL₁ : 1 ≤ leafMax G := by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w,_,hw⟩ := hD v
    exact (Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩).trans_le
      (degree_le_leafMax G hG v)
  let S := periphery G
  let Y := externalNeighbors G S
  have hY : Y.card ≤ 1 := by
    by_cases h : Y.Nonempty
    · obtain ⟨v,hv⟩ := h
      have hh := (Finset.mem_filter.mp hv).2
      obtain ⟨w,hw,_⟩ := hh.2
      have hdis : Disjoint Y S := by
        rw [Finset.disjoint_left]
        intro x hx hxS
        exact (Finset.mem_filter.mp hx).2.1 hxS
      have hsz := Finset.card_le_card (Finset.subset_univ (Y ∪ S))
      rw [Finset.card_union_of_disjoint hdis, Finset.card_univ] at hsz
      have hpos := Finset.card_pos.mpr ⟨w,hw⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
      decide
  have hp := Nat.mul_le_mul hγ hL₁
  change 2*Y.card ≤ gammaT G * leafMax G
  omega
end Wowii.Proofs.C259C260

