import Mathlib
import Wowii.Spec.C235

open Wowii.Spec.C235
namespace Wowii.Proofs.C235

@[simp] theorem mem_periphery {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} :
    x ∈ periphery G ↔ ecc G x = diameter G := by
  simp [periphery]

theorem dist_le_ecc {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) :
    G.dist x y ≤ ecc G x := by
  exact Finset.le_sup (f := G.dist x) (Finset.mem_univ y)

theorem ecc_le_diameter {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    ecc G x ≤ diameter G := by
  exact Finset.le_sup (f := ecc G) (Finset.mem_univ x)

theorem diametral_pair {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    ∃ a ∈ periphery G, ∃ b ∈ periphery G, G.dist a b = diameter G := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (ecc G)
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (G.dist a)
  have he : G.dist a b = diameter G := hb.symm.trans ha.symm
  refine ⟨a,mem_periphery.mpr ha.symm,b,mem_periphery.mpr ?_,he⟩
  have hab := dist_le_ecc G b a
  rw [G.dist_comm (u := b) (v := a), he] at hab
  exact (ecc_le_diameter G b).antisymm hab

theorem far_vertex {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    ∃ x : Fin n, ∀ p ∈ periphery G, peripheryEcc G ≤ G.dist x p := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (peripheryDistance G)
  refine ⟨x,?_⟩
  intro p hp
  rw [show peripheryEcc G = peripheryDistance G x from hx]
  exact Nat.sInf_le ⟨⟨p,hp⟩,rfl⟩

theorem periphery_distance_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    {x : Fin n} (hx : x ∈ periphery G) : peripheryDistance G x = 0 := by
  have h : peripheryDistance G x ≤ G.dist x x :=
    Nat.sInf_le (show G.dist x x ∈ Set.range (fun p : ↥(periphery G) => G.dist x p) from
      ⟨⟨x,hx⟩,rfl⟩)
  rw [G.dist_self] at h
  omega

theorem periphery_ecc_eq_outside {n : ℕ} (G : SimpleGraph (Fin n)) :
    peripheryEcc G = (Finset.univ \ periphery G).sup (peripheryDistance G) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    by_cases hx : x ∈ periphery G
    · rw [periphery_distance_zero hx]
      exact Nat.zero_le _
    · exact Finset.le_sup (f := peripheryDistance G)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,hx⟩)
  · exact Finset.sup_mono (Finset.subset_univ _)

theorem totalDom_card_two {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 ≤ n)
    {S : Finset (Fin n)} (hS : totalDominating G S) : 2 ≤ S.card := by
  classical
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨u,hu,_⟩ := hS x
  obtain ⟨v,hv,ha⟩ := hS u
  have hsub : ({u,v} : Finset (Fin n)) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with h | h
    · exact h.symm ▸ hu
    · exact h.symm ▸ hv
  simpa only [Finset.card_pair ha.ne] using Finset.card_le_card hsub

theorem dist_le_three_two_dom {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {S : Finset (Fin n)} (hS : totalDominating G S) (hs : S.card ≤ 2) (x y : Fin n) :
    G.dist x y ≤ 3 := by
  classical
  obtain ⟨u,hu,hxu⟩ := hS x
  obtain ⟨v,hv,hyv⟩ := hS y
  have huv : G.dist u v ≤ 1 := by
    by_cases he : u = v
    · rw [he, G.dist_self]; omega
    · obtain ⟨w,hw,huw⟩ := hS u
      have hew : w = v := by
        by_contra! hne
        have hsub : ({u,v,w} : Finset (Fin n)) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with h | h | h
          · exact h.symm ▸ hu
          · exact h.symm ▸ hv
          · exact h.symm ▸ hw
        have hcard : ({u,v,w} : Finset (Fin n)).card = 3 := by simp [he,huw.ne,hne.symm]
        have hl := Finset.card_le_card hsub
        omega
      rw [← hew,G.dist_eq_one_iff_adj.mpr huw]
  have h1 : G.dist x y ≤ G.dist x u + G.dist u y := hc.dist_triangle
  have h2 : G.dist u y ≤ G.dist u v + G.dist v y := hc.dist_triangle
  rw [G.dist_eq_one_iff_adj.mpr hxu] at h1
  rw [G.dist_eq_one_iff_adj.mpr hyv.symm] at h2
  omega

end Wowii.Proofs.C235

open Wowii.Spec.C235
namespace Wowii.Proofs.C235

theorem other_color {a b c : Fin 2} (h : a ≠ b) : a = c ↔ b ≠ c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

theorem walk_parity {n : ℕ} {G : SimpleGraph (Fin n)} (C : G.Coloring (Fin 2))
    {x y : Fin n} (w : G.Walk x y) : C x = C y ↔ w.length % 2 = 0 := by
  induction w with
  | nil => simp
  | @cons x u y h q ih =>
    rw [other_color (C.valid h), ne_eq, ih, SimpleGraph.Walk.length_cons]
    omega

theorem distance_parity {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (C : G.Coloring (Fin 2)) (x y : Fin n) : C x = C y ↔ G.dist x y % 2 = 0 := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist x y
  simpa only [hw] using walk_parity C w

end Wowii.Proofs.C235

open Wowii.Spec.C235
namespace Wowii.Proofs.C235

theorem two_dom_bipartite_periphery {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hc : G.Connected) (hb : G.IsBipartite)
    {S : Finset (Fin n)} (hS : totalDominating G S) (hSc : S.card ≤ 2) :
    peripheryEcc G ≤ 1 := by
  classical
  obtain ⟨C⟩ := hb
  obtain ⟨a,hap,b,hbp,hab⟩ := diametral_pair G hn
  obtain ⟨x,hx⟩ := far_vertex G hn
  by_contra! hbad
  have hxnp : x ∉ periphery G := by
    intro hp
    have h := hx x hp
    rw [G.dist_self] at h
    omega
  have hlt : ecc G x < diameter G :=
    lt_of_le_of_ne (ecc_le_diameter G x) (fun he => hxnp (mem_periphery.mpr he))
  have hD : diameter G ≤ 3 := hab ▸ dist_le_three_two_dom hc hS hSc a b
  have hxa := hx a hap
  have hxb := hx b hbp
  have hLa := dist_le_ecc G x a
  have hLb := dist_le_ecc G x b
  have h1 : G.dist x a = 2 := by omega
  have h2 : G.dist x b = 2 := by omega
  have h3 : G.dist a b = 3 := by omega
  have hCa := (distance_parity hc C x a).2 (by omega)
  have hCb := (distance_parity hc C x b).2 (by omega)
  have hCab := (distance_parity hc C a b).1 (hCa.symm.trans hCb)
  omega


end Wowii.Proofs.C235

open Wowii.Spec.C235
namespace Wowii.Proofs.C235
variable {V : Type*} {G : SimpleGraph V}
theorem twice_card_components_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    (h : ∀ x, ∃ y, H.Adj x y) :
    2 * Nat.card H.ConnectedComponent ≤ Fintype.card W := by
  classical
  have hs : ∀ c : H.ConnectedComponent,
      ∃ x y : W, H.connectedComponentMk x = c ∧ H.connectedComponentMk y = c ∧ x ≠ y := by
    intro c
    refine Quot.inductionOn c ?_
    intro x
    obtain ⟨y, hy⟩ := h x
    exact ⟨x, y, rfl, SimpleGraph.ConnectedComponent.sound hy.symm.reachable, hy.ne⟩
  choose x y hx hy hne using hs
  let f : H.ConnectedComponent × Bool → W := fun p => if p.2 then y p.1 else x p.1
  have hlabel (p : H.ConnectedComponent × Bool) : H.connectedComponentMk (f p) = p.1 := by
    obtain ⟨c, b⟩ := p
    cases b
    · exact hx c
    · exact hy c
  have hf : Function.Injective f := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hab
    have hh := congrArg H.connectedComponentMk hab
    rw [hlabel, hlabel] at hh
    change a = b at hh
    subst b
    cases i <;> cases j
    · rfl
    · exact (hne a hab).elim
    · exact (hne a hab.symm).elim
    · rfl
  letI : Fintype H.ConnectedComponent :=
    Fintype.ofInjective (fun a => f (a, false)) (fun _ _ hh => congrArg Prod.fst (hf hh))
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Nat.card_eq_fintype_card, Nat.mul_comm] using hc

def assignedQuotient {C : Type*} (G : SimpleGraph V) (owner : V → C) : SimpleGraph C where
  Adj a b := a ≠ b ∧ ∃ x y : V, owner x = a ∧ owner y = b ∧ G.Adj x y
  symm := by
    rintro a b ⟨hne, x, y, hx, hy, hxy⟩
    exact ⟨Ne.symm hne, y, x, hy, hx, hxy.symm⟩
  loopless := by
    intro a h
    exact h.1 rfl

theorem assignedQuotient_reachable {C : Type*} (owner : V → C) {a b : V}
    (h : G.Reachable a b) : (assignedQuotient G owner).Reachable (owner a) (owner b) := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
      by_cases hEq : owner a = owner b
      · rwa [hEq]
      · exact (show (assignedQuotient G owner).Adj (owner a) (owner b) from
          ⟨hEq, a, b, rfl, rfl, hab⟩).reachable.trans ih

theorem assignedQuotient_preconnected {C : Type*} (owner : V → C)
    (hs : Function.Surjective owner) (hG : G.Preconnected) :
    (assignedQuotient G owner).Preconnected := by
  rintro a b
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  exact assignedQuotient_reachable owner (hG x y)

theorem induce_preconnected_of_component_bridges {S U : Set V} (hSU : S ⊆ U)
    (own : V → S) (hown : ∀ v, v = (own v : V) ∨ G.Adj v (own v))
    (T : SimpleGraph (G.induce S).ConnectedComponent) (hT : T.Preconnected)
    (hedge : ∀ {a b}, T.Adj a b → ∃ x y : U,
      (G.induce S).connectedComponentMk (own x) = a ∧
      (G.induce S).connectedComponentMk (own y) = b ∧ G.Adj x y) :
    (G.induce U).Preconnected := by
  let inc : G.induce S →g G.induce U :=
    { toFun := fun v => ⟨v, hSU v.property⟩
      map_rel' := fun h => h }
  have hat (x : U) : (G.induce U).Reachable x (inc (own x)) := by
    rcases hown x with h | h
    · have he : x = inc (own x) := Subtype.ext h
      rw [← he]
    · exact (show (G.induce U).Adj x (inc (own x)) from h).reachable
  have hsame (x y : S) (h : (G.induce S).connectedComponentMk x =
      (G.induce S).connectedComponentMk y) :
      (G.induce U).Reachable (inc x) (inc y) := by
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
    exact ⟨p.map inc⟩
  have hwalk {a b} (p : T.Walk a b) : ∀ x y : S,
      (G.induce S).connectedComponentMk x = a →
      (G.induce S).connectedComponentMk y = b →
      (G.induce U).Reachable (inc x) (inc y) := by
    induction p with
    | nil =>
        intro x y hx hy
        exact hsame x y (hx.trans hy.symm)
    | cons he _ ih =>
        intro x y hx hy
        obtain ⟨r, s, hr, hs, hrs⟩ := hedge he
        have edge : (G.induce U).Adj r s := hrs
        exact (hsame x (own r) (hx.trans hr.symm)).trans
          ((hat r).symm.trans (edge.reachable.trans ((hat s).trans (ih (own s) y hs hy))))
  intro x y
  obtain ⟨p⟩ := hT ((G.induce S).connectedComponentMk (own x))
    ((G.induce S).connectedComponentMk (own y))
  exact (hat x).trans ((hwalk p (own x) (own y) rfl rfl).trans (hat y).symm)

theorem exists_tree_with_edge_budget {C : Type*} [Fintype C] (Q : SimpleGraph C)
    (hQ : Q.Connected) :
    ∃ T : SimpleGraph C, T ≤ Q ∧ T.Connected ∧ Nat.card T.edgeSet + 1 = Fintype.card C := by
  classical
  obtain ⟨T, hle, ht⟩ := hQ.exists_isTree_le
  exact ⟨T, hle, ht.isConnected, by simpa [Nat.card_eq_fintype_card] using (SimpleGraph.isTree_iff_connected_and_card.mp ht).2⟩

theorem exists_bridge_endpoints {C : Type*} [Finite C] (owner : V → C)
    (T : SimpleGraph C) (hle : T ≤ assignedQuotient G owner) :
    ∃ U : Finset V, U.card ≤ 2 * Nat.card T.edgeSet ∧
      ∀ {a b}, T.Adj a b → ∃ x y : V, x ∈ U ∧ y ∈ U ∧
        owner x = a ∧ owner y = b ∧ G.Adj x y := by
  classical
  have hchoose : ∀ e : T.edgeSet, ∃ a b : C, ∃ x y : V,
      (e : Sym2 C) = Sym2.mk (a,b) ∧ owner x = a ∧ owner y = b ∧ G.Adj x y := by
    rintro ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e ?_
    intro a b h
    obtain ⟨_, x, y, hx, hy, hxy⟩ := hle (show T.Adj a b from h)
    exact ⟨a,b,x,y,rfl,hx,hy,hxy⟩
  choose l r x y hkey hx hy hadj using hchoose
  letI : Fintype T.edgeSet := Fintype.ofFinite _
  let f : T.edgeSet × Bool → V := fun p => if p.2 then y p.1 else x p.1
  let U : Finset V := Finset.univ.image f
  have hX (e : T.edgeSet) : x e ∈ U := by
    exact Finset.mem_image.mpr ⟨(e,false), Finset.mem_univ _, rfl⟩
  have hY (e : T.edgeSet) : y e ∈ U := by
    exact Finset.mem_image.mpr ⟨(e,true), Finset.mem_univ _, rfl⟩
  refine ⟨U, ?_, ?_⟩
  · have hh : U.card ≤ Fintype.card (T.edgeSet × Bool) :=
      (Finset.card_image_le (f := f) (s := Finset.univ)).trans_eq (Finset.card_univ)
    simpa [Fintype.card_prod, Nat.card_eq_fintype_card, Nat.mul_comm] using hh
  · intro a b hab
    let e : T.edgeSet := ⟨Sym2.mk (a,b), hab⟩
    have ha : a = l e ∨ a = r e := by
      have hh : a ∈ (e : Sym2 C) := by change a ∈ Sym2.mk (a,b); simp
      simpa [hkey e] using hh
    have hb : b = l e ∨ b = r e := by
      have hh : b ∈ (e : Sym2 C) := by change b ∈ Sym2.mk (a,b); simp
      simpa [hkey e] using hh
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hab.ne (ha.trans hb.symm)).elim
    · exact ⟨x e, y e, hX e, hY e, (hx e).trans ha.symm, (hy e).trans hb.symm, hadj e⟩
    · exact ⟨y e, x e, hY e, hX e, (hy e).trans ha.symm, (hx e).trans hb.symm, (hadj e).symm⟩
    · exact (hab.ne (ha.trans hb.symm)).elim

theorem total_domination_small_connected_core [Fintype V]
    (hG : G.Connected) (S : Finset V) (hdom : ∀ v, ∃ x ∈ S, G.Adj v x)
    (a b c : V) :
    ∃ U : Finset V, a ∈ U ∧ b ∈ U ∧ c ∈ U ∧
      (G.induce (U : Set V)).Connected ∧ U.card ≤ 2 * S.card + 1 := by
  classical
  let H := G.induce (S : Set V)
  let mk : ↥(S : Set V) → H.ConnectedComponent := H.connectedComponentMk
  have hms : Function.Surjective mk := by
    intro d
    refine Quot.inductionOn d ?_
    intro x
    exact ⟨x, rfl⟩
  letI : Fintype H.ConnectedComponent := Fintype.ofSurjective mk hms
  have hcore (x : (S : Set V)) : ∃ y, H.Adj x y := by
    obtain ⟨v, hv, h⟩ := hdom x
    exact ⟨⟨v,hv⟩,h⟩
  have hhalf : 2 * Fintype.card H.ConnectedComponent ≤ S.card := by
    simpa [Nat.card_eq_fintype_card] using twice_card_components_le H hcore
  have hd : ∀ v, ∃ x : (S : Set V), G.Adj v x := by
    intro v
    obtain ⟨x,hx,h⟩ := hdom v
    exact ⟨⟨x,hx⟩, h⟩
  choose nb hnb using hd
  let own (v : V) : (S : Set V) := if hv : v ∈ S then ⟨v,hv⟩ else nb v
  have hown v : v = (own v : V) ∨ G.Adj v (own v) := by
    by_cases hv : v ∈ S
    · left
      simp [own,hv]
    · right
      simpa [own,hv] using hnb v
  let label (v : V) : H.ConnectedComponent := mk (own v)
  have hlabel : Function.Surjective label := by
    intro d
    obtain ⟨v,rfl⟩ := hms d
    exact ⟨v, by simp [label, own]⟩
  have hn : Nonempty H.ConnectedComponent := ⟨label a⟩
  have hQ : (assignedQuotient G label).Connected :=
    { preconnected := assignedQuotient_preconnected label hlabel hG.preconnected
      nonempty := hn }
  obtain ⟨T,hTle,hT,hCard⟩ := exists_tree_with_edge_budget (assignedQuotient G label) hQ
  obtain ⟨E,hE,hbridge⟩ := exists_bridge_endpoints label T hTle
  let U := insert a (insert b (insert c (S ∪ E)))
  have hUS : S ⊆ U := by intro v hv; simp [U,hv]
  have hUE : E ⊆ U := by intro v hv; simp [U,hv]
  have hpre : (G.induce (U : Set V)).Preconnected := by
    refine induce_preconnected_of_component_bridges hUS own hown T hT.preconnected ?_
    intro i j hij
    obtain ⟨x,y,hx,hy,hlx,hly,hxy⟩ := hbridge hij
    exact ⟨⟨x,hUE hx⟩,⟨y,hUE hy⟩,hlx,hly,hxy⟩
  have ha : a ∈ U := by simp [U]
  have hb : b ∈ U := by simp [U]
  have hc : c ∈ U := by simp [U]
  refine ⟨U,ha,hb,hc,{ preconnected := hpre, nonempty := ⟨⟨a,ha⟩⟩ },?_⟩
  have h1 := Finset.card_insert_le (s := insert b (insert c (S ∪ E))) (a := a)
  have h2 := Finset.card_insert_le (s := insert c (S ∪ E)) (a := b)
  have h3 := Finset.card_insert_le (s := S ∪ E) (a := c)
  have h4 := Finset.card_union_le S E
  change (insert a (insert b (insert c (S ∪ E)))).card ≤ 2 * S.card + 1
  omega

theorem perimeter_prefix_dist (hG : G.Connected) {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) (i : ℕ) (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have ha := G.dist_le (p.take i)
  have hb := G.dist_le (p.drop i)
  rw [SimpleGraph.Walk.take_length, min_eq_left hi] at ha
  rw [SimpleGraph.Walk.drop_length] at hb
  have hc : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b :=
    hG.dist_triangle
  omega

theorem triameter_le_twice_order [Fintype V] (hG : G.Connected) (a b c : V) :
    G.dist a b + G.dist b c + G.dist c a + 2 ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist a b
  let P (d : ℕ) := ∃ i : Fin (p.length+1), G.dist c (p.getVert i.val) = d
  have eP : ∃ d, P d := ⟨_,0,rfl⟩
  let d := Nat.find eP
  obtain ⟨j,hj⟩ := Nat.find_spec eP
  have hj' : G.dist c (p.getVert j.val) = d := hj
  have hmin (i : Fin (p.length+1)) : d ≤ G.dist c (p.getVert i.val) :=
    Nat.find_min' eP ⟨i,rfl⟩
  obtain ⟨q,hq⟩ := hG.exists_walk_length_eq_dist c (p.getVert j.val)
  have hqd : q.length = d := hq.trans hj'
  let f : Fin (p.length+1) ⊕ Fin q.length → V :=
    Sum.elim (fun i => p.getVert i.val) (fun i => q.getVert i.val)
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) he
    · change p.getVert i.val = p.getVert j.val at he
      have di := perimeter_prefix_dist hG p hp i.val (by have := i.isLt; omega)
      have dj := perimeter_prefix_dist hG p hp j.val (by have := j.isLt; omega)
      rw [he,dj] at di
      exact congrArg Sum.inl (Fin.ext di.symm)
    · change p.getVert i.val = q.getVert j.val at he
      have di := hmin i
      rw [he,perimeter_prefix_dist hG q hq j.val (Nat.le_of_lt j.isLt)] at di
      have hj := j.isLt
      omega
    · change q.getVert i.val = p.getVert j.val at he
      have dj := hmin j
      rw [←he,perimeter_prefix_dist hG q hq i.val (Nat.le_of_lt i.isLt)] at dj
      have hi := i.isLt
      omega
    · change q.getVert i.val = q.getVert j.val at he
      have di := perimeter_prefix_dist hG q hq i.val (Nat.le_of_lt i.isLt)
      have dj := perimeter_prefix_dist hG q hq j.val (Nat.le_of_lt j.isLt)
      rw [he,dj] at di
      exact congrArg Sum.inr (Fin.ext di.symm)
  have hCard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hCard
  have ha := perimeter_prefix_dist hG p hp j.val (by have := j.isLt; omega)
  have hb := G.dist_le (p.drop j.val)
  rw [SimpleGraph.Walk.drop_length] at hb
  have hbc : G.dist b c ≤ G.dist b (p.getVert j.val) + G.dist (p.getVert j.val) c :=
    hG.dist_triangle
  have hca : G.dist c a ≤ G.dist c (p.getVert j.val) + G.dist (p.getVert j.val) a :=
    hG.dist_triangle
  have h1 : G.dist b (p.getVert j.val) = G.dist (p.getVert j.val) b := SimpleGraph.dist_comm
  have h2 : G.dist (p.getVert j.val) c = G.dist c (p.getVert j.val) := SimpleGraph.dist_comm
  have h3 : G.dist (p.getVert j.val) a = G.dist a (p.getVert j.val) := SimpleGraph.dist_comm
  rw [h1,h2,hj'] at hbc
  rw [hj',h3,ha] at hca
  omega

theorem perimeter_of_connected_subgraph_budget {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.Connected) (f : H →g G)
    (a b c : W) (m : ℕ) (hm : Fintype.card W ≤ 2*m+1) :
    G.dist (f a) (f b) + G.dist (f b) (f c) + G.dist (f c) (f a) ≤ 4*m := by
  have hW := triameter_le_twice_order hH a b c
  have reflect (i j : W) : G.dist (f i) (f j) ≤ H.dist i j := by
    obtain ⟨p,hp⟩ := hH.exists_walk_length_eq_dist i j
    have h := G.dist_le (p.map f)
    rwa [SimpleGraph.Walk.length_map,hp] at h
  have h1 := reflect a b
  have h2 := reflect b c
  have h3 := reflect c a
  omega

theorem tdom_near_pair {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {S : Finset (Fin n)} (hS : totalDominating G S) (a : Fin n) :
    ∃ P : Finset (Fin n), P ⊆ S ∧ P.card = 2 ∧ ∀ x ∈ P, G.dist a x ≤ 2 := by
  obtain ⟨u,hu,hau⟩ := hS a
  obtain ⟨v,hv,huv⟩ := hS u
  refine ⟨{u,v}, ?_, Finset.card_pair huv.ne, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have d1 := G.dist_eq_one_iff_adj.mpr hau
    have d2 := G.dist_eq_one_iff_adj.mpr huv
    rcases hx with rfl | rfl
    · omega
    · have d : G.dist a x ≤ G.dist a u + G.dist u x := hc.dist_triangle
      omega

theorem tdom_has_six_of_separated_triple {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) {S : Finset (Fin n)} (hS : totalDominating G S)
    (a b c : Fin n) (hab : 4 < G.dist a b) (hbc : 4 < G.dist b c)
    (hca : 4 < G.dist a c) : 6 ≤ S.card := by
  classical
  obtain ⟨P,hP,hPc,hPa⟩ := tdom_near_pair hc hS a
  obtain ⟨Q,hQ,hQc,hQb⟩ := tdom_near_pair hc hS b
  obtain ⟨R,hR,hRc,hRc'⟩ := tdom_near_pair hc hS c
  have dis (i j : Fin n) (U W : Finset (Fin n)) (hd : 4 < G.dist i j)
      (hU : ∀ x ∈ U, G.dist i x ≤ 2) (hW : ∀ x ∈ W, G.dist j x ≤ 2) :
      Disjoint U W := by
    apply Finset.disjoint_left.2
    intro x hx hy
    have d1 := hU x hx
    have d2 := hW x hy
    have dt : G.dist i j ≤ G.dist i x + G.dist x j := hc.dist_triangle
    rw [G.dist_comm (u := x) (v := j)] at dt
    omega
  have hPQ := dis a b P Q hab hPa hQb
  have hQR := dis b c Q R hbc hQb hRc'
  have hPR := dis a c P R hca hPa hRc'
  have hPQR : Disjoint (P ∪ Q) R := by
    apply Finset.disjoint_left.2
    intro x hx hy
    rcases Finset.mem_union.1 hx with hp | hq
    · exact Finset.disjoint_left.1 hPR hp hy
    · exact Finset.disjoint_left.1 hQR hq hy
  have hcard := Finset.card_le_card (Finset.union_subset (Finset.union_subset hP hQ) hR)
  rw [Finset.card_union_of_disjoint hPQR, Finset.card_union_of_disjoint hPQ, hPc, hQc, hRc]
    at hcard
  exact hcard

theorem total_domination_perimeter {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {S : Finset (Fin n)} (hS : totalDominating G S) (a b c : Fin n) :
    G.dist a b + G.dist a c + G.dist b c ≤ 4 * S.card := by
  classical
  obtain ⟨U,ha,hb,hh,hU,hcard⟩ := total_domination_small_connected_core hc S hS a b c
  let incl : G.induce (U : Set (Fin n)) →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  have horder : Fintype.card ↥(U : Set (Fin n)) ≤ 2 * S.card + 1 := by simpa using hcard
  have hp := perimeter_of_connected_subgraph_budget hU incl
    ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hh⟩ S.card horder
  change G.dist a b + G.dist b c + G.dist c a ≤ 4 * S.card at hp
  rw [G.dist_comm (u := c) (v := a)] at hp
  omega

theorem verified : statement := by
  classical
  intro n G hn hc S hS
  have hm := totalDom_card_two hn hS
  obtain ⟨a,ha,b,hb,hab⟩ := diametral_pair G hn
  obtain ⟨x,hx⟩ := far_vertex G hn
  have hxa := hx a ha
  have hxb := hx b hb
  have hp := total_domination_perimeter hc hS x a b
  have hda := dist_le_ecc G x a
  have hD : 0 < peripheryEcc G → peripheryEcc G + 1 ≤ diameter G := by
    intro hr
    have hxnp : x ∉ periphery G := by
      intro hm'
      have hh := hx x hm'
      rw [G.dist_self] at hh
      omega
    have hl : ecc G x < diameter G :=
      lt_of_le_of_ne (ecc_le_diameter G x) (fun e => hxnp (mem_periphery.mpr e))
    omega
  have hlin : 0 < peripheryEcc G → 3 * peripheryEcc G + 1 ≤ 4 * S.card := by
    intro hr
    have hd := hD hr
    omega
  unfold exactConclusion
  by_cases hbp : G.IsBipartite
  · rw [show bipartiteFlag G = 1 by simp [bipartiteFlag,hbp]]
    by_cases hsmall : S.card ≤ 2
    · have htwo := two_dom_bipartite_periphery hn hc hbp hS hsmall
      omega
    · by_contra! hfail
      have hpos : 0 < peripheryEcc G := by omega
      have hh := hlin hpos
      have hmax : peripheryEcc G ≤ 5 := by omega
      have hmin : 4 ≤ peripheryEcc G := by omega
      have hr : peripheryEcc G = 5 := by
        by_contra! hn5
        have he : peripheryEcc G = 4 := by omega
        rw [he] at hh hfail
        omega
      have hk : S.card = 4 := by omega
      have hd := hD hpos
      have hsix := tdom_has_six_of_separated_triple hc hS x a b
        (by omega) (by omega) (by omega)
      omega
  · rw [show bipartiteFlag G = 0 by simp [bipartiteFlag,hbp]]
    by_cases hr : 0 < peripheryEcc G
    · have hh := hlin hr
      omega
    · omega

end Wowii.Proofs.C235
