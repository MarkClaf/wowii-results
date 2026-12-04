import Wowii.Spec.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem mem_neighborsIn {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v w : Fin n) :
    w ∈ neighborsIn G S v ↔ w ∈ S ∧ G.Adj v w := by
  classical
  simp [neighborsIn]

theorem mono_neighborsIn {n : ℕ} (G : SimpleGraph (Fin n))
    {S T : Finset (Fin n)} (h : S ⊆ T) (v : Fin n) :
    neighborsIn G S v ⊆ neighborsIn G T v := by
  intro w hw
  have hw' := (mem_neighborsIn G S v w).mp hw
  exact (mem_neighborsIn G T v w).mpr ⟨h hw'.1, hw'.2⟩

theorem gammaTwo_le_of_witness {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hS : twoDominating G S) :
    gammaTwo G ≤ S.card := by
  unfold gammaTwo
  apply Nat.sInf_le
  exact ⟨S, hS, rfl⟩

theorem gammaTwo_le_completion {n : ℕ} (G : SimpleGraph (Fin n))
    (F C J : Finset (Fin n))
    (hgood : ∀ v, v ∉ F → v ∉ C → v ∉ J →
      2 ≤ (neighborsIn G (F ∪ C) v).card) :
    gammaTwo G ≤ F.card + C.card + J.card := by
  classical
  have hdom : twoDominating G ((F ∪ C) ∪ J) := by
    intro v hv
    have hc := hgood v
      (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      (fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      (fun h => hv (Finset.mem_union_right _ h))
    have hm := Finset.card_le_card (mono_neighborsIn G
      (show (F ∪ C) ⊆ ((F ∪ C) ∪ J) from fun _ hm => Finset.mem_union_left _ hm) v)
    exact hc.trans hm
  exact (gammaTwo_le_of_witness G _ hdom).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

noncomputable def crossesAt {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (col : Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  (neighborsIn G (Finset.univ \ F) v).filter (fun w => col v ≠ col w)

noncomputable def deficits {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (col : Fin n → Bool) : Finset (Fin n) :=
  (Finset.univ \ F).filter (fun v =>
    (neighborsIn G F v).card + (crossesAt G F col v).card < 2)

theorem gammaTwo_le_coloredCover {n : ℕ} (G : SimpleGraph (Fin n))
    (F C : Finset (Fin n)) (col : Fin n → Bool)
    (cover : ∀ v w, v ∉ F → w ∉ F → G.Adj v w → col v ≠ col w → v ∈ C ∨ w ∈ C) :
    gammaTwo G ≤ F.card + C.card + (deficits G F col).card := by
  classical
  apply gammaTwo_le_completion
  intro v hvF hvC hvJ
  have hcnt : 2 ≤ (neighborsIn G F v).card + (crossesAt G F col v).card := by
    by_contra h
    apply hvJ
    simp [deficits, hvF, Nat.lt_of_not_ge h]
  have hdis : Disjoint (neighborsIn G F v) (crossesAt G F col v) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    have h₁ := ((mem_neighborsIn G F v w).mp hw).1
    have h₂ := (mem_neighborsIn G (Finset.univ \ F) v w).mp ((Finset.mem_filter.mp hw').1)
    exact (Finset.mem_sdiff.mp h₂.1).2 h₁
  have hsub : neighborsIn G F v ∪ crossesAt G F col v ⊆ neighborsIn G (F ∪ C) v := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · have h := (mem_neighborsIn G F v w).mp hw
      exact (mem_neighborsIn G (F ∪ C) v w).mpr ⟨Finset.mem_union_left _ h.1, h.2⟩
    · have hz := Finset.mem_filter.mp hw
      have he := (mem_neighborsIn G (Finset.univ \ F) v w).mp hz.1
      have hwF := (Finset.mem_sdiff.mp he.1).2
      have hwC := (cover v w hvF hwF he.2 hz.2).resolve_left hvC
      exact (mem_neighborsIn G (F ∪ C) v w).mpr ⟨Finset.mem_union_right _ hwC, he.2⟩
  rw [← Finset.card_union_of_disjoint hdis] at hcnt
  exact hcnt.trans (Finset.card_le_card hsub)

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem no_deficit_of_half_of_degree {f h c : ℕ}
    (hdeg : 3 ≤ f + h) (hcut : h ≤ 2 * c) : 2 ≤ f + c := by
  omega

theorem no_deficit_degree_two_of_seed_neighbor {f h c : ℕ}
    (hdeg : f + h = 2) (hseed : 0 < f) (hcut : h ≤ 2 * c) :
    2 ≤ f + c := by
  omega

theorem card_le_of_charge {n : ℕ} {D P : Finset (Fin n)}
    (charge : ↥D → ↥P) (hinj : Function.Injective charge) :
    D.card ≤ P.card := by
  simpa using Fintype.card_le_of_injective charge hinj

theorem gammaTwo_le_charged_cover {n : ℕ} (G : SimpleGraph (Fin n))
    (F C P : Finset (Fin n)) (col : Fin n → Bool) (m : ℕ)
    (cover : ∀ v w, v ∉ F → w ∉ F → G.Adj v w → col v ≠ col w → v ∈ C ∨ w ∈ C)
    (hcard : C.card ≤ m) (charge : ↥(deficits G F col) → ↥P)
    (hinj : Function.Injective charge) :
    gammaTwo G ≤ m + F.card + P.card := by
  have hmain := gammaTwo_le_coloredCover G F C col cover
  have hc := card_le_of_charge charge hinj
  omega

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical

noncomputable def imageOn {α β : Type*} (r : α → β → Prop)
    (X : Finset α) (Y : Finset β) : Finset β :=
  Y.filter (fun y => ∃ x ∈ X, r x y)

theorem hallDefect_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : α → β → Prop) (X U S : Finset α) (Y : Finset β)
    (hSU : S ⊆ X \ U)
    (maxdef : ∀ T : Finset α, T ⊆ X →
      (T.card : ℤ) - ((imageOn r T Y).card : ℤ) ≤
        (U.card : ℤ) - ((imageOn r U Y).card : ℤ))
    (hU : U ⊆ X) :
    S.card ≤ (imageOn r S (Y \ imageOn r U Y)).card := by
  classical
  have hdis : Disjoint U S := by
    rw [Finset.disjoint_left]
    exact fun _ hu hs => (Finset.mem_sdiff.mp (hSU hs)).2 hu
  have hUX : U ∪ S ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hU hx
    · exact (Finset.mem_sdiff.mp (hSU hx)).1
  have hsplit : imageOn r (U ∪ S) Y =
      imageOn r U Y ∪ imageOn r S (Y \ imageOn r U Y) := by
    ext y
    simp only [imageOn, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hy, x, hx, hr⟩
      by_cases hu : ∃ x ∈ U, r x y
      · exact Or.inl ⟨hy, hu⟩
      · refine Or.inr ⟨⟨hy, fun h => hu h.2⟩, x, ?_, hr⟩
        exact hx.resolve_left (fun h => hu ⟨x, h, hr⟩)
    · rintro (⟨hy, x, hx, hr⟩ | ⟨⟨hy, _⟩, x, hx, hr⟩)
      · exact ⟨hy, x, Or.inl hx, hr⟩
      · exact ⟨hy, x, Or.inr hx, hr⟩
  have hdis' : Disjoint (imageOn r U Y) (imageOn r S (Y \ imageOn r U Y)) := by
    rw [Finset.disjoint_left]
    intro y hy hz
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hz).1)).2 hy
  have hm := maxdef (U ∪ S) hUX
  rw [Finset.card_union_of_disjoint hdis, hsplit, Finset.card_union_of_disjoint hdis'] at hm
  omega

theorem hallDefect_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : α → β → Prop) (X U : Finset α) (Y T : Finset β)
    (hT : T ⊆ imageOn r U Y)
    (maxdef : ∀ S : Finset α, S ⊆ X →
      (S.card : ℤ) - ((imageOn r S Y).card : ℤ) ≤
        (U.card : ℤ) - ((imageOn r U Y).card : ℤ))
    (hU : U ⊆ X) :
    T.card ≤ (imageOn (fun y x => r x y) T U).card := by
  classical
  let W := imageOn (fun y x => r x y) T U
  have hWU : W ⊆ U := fun x hx => (Finset.mem_filter.mp hx).1
  have hm := maxdef (U \ W) (Finset.sdiff_subset.trans hU)
  have hsub : imageOn r (U \ W) Y ⊆ imageOn r U Y \ T := by
    intro y hy
    obtain ⟨hyY, x, hx, hxy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxU, hxW⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyY, x, hxU, hxy⟩, ?_⟩
    intro hyT
    exact hxW (Finset.mem_filter.mpr ⟨hxU, y, hyT, hxy⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hWU] at hm
  rw [Finset.card_sdiff_of_subset hT] at hcard
  have h₁ := Finset.card_le_card hWU
  have h₂ := Finset.card_le_card hT
  change T.card ≤ W.card
  omega

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical

theorem exists_injective_of_imageOn {α β : Type*}
    (r : α → β → Prop) (X : Finset α) (Y : Finset β)
    (hall : ∀ T, T ⊆ X → T.card ≤ (imageOn r T Y).card) :
    ∃ f : ↥X → ↥Y, Function.Injective f ∧ ∀ a, r a.1 (f a).1 := by
  classical
  let eX : ↥X ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let eY : ↥Y ↪ β := ⟨Subtype.val, Subtype.val_injective⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (a : ↥X) (b : ↥Y) => r a.1 b.1)).mp
  intro A
  let B : Finset ↥Y := Finset.univ.filter (fun b => ∃ a ∈ A, r a.1 b.1)
  have ha : A.map eX ⊆ X := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact x.property
  have himg : B.map eY = imageOn r (A.map eX) Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      have qb : ∃ a ∈ A, r a.1 b.1 := (Finset.mem_filter.mp hb).2
      obtain ⟨a, ha', hr⟩ := qb
      exact Finset.mem_filter.mpr ⟨b.property, _, Finset.mem_map.mpr ⟨a, ha', rfl⟩, hr⟩
    · intro hy
      obtain ⟨hyY, x, hx, hr⟩ := Finset.mem_filter.mp hy
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨⟨y, hyY⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, a, ha', hr⟩, rfl⟩
  have hh := hall (A.map eX) ha
  rw [← himg, Finset.card_map, Finset.card_map] at hh
  exact hh

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical

theorem paired_deficiency_matchings {α β : Type*}
    (r : α → β → Prop) (X : Finset α) (Y : Finset β) :
    ∃ U : Finset α, U ⊆ X ∧
      (∃ f : ↥(X \ U) → ↥(Y \ imageOn r U Y),
        Function.Injective f ∧ ∀ x, r x.1 (f x).1) ∧
      (∃ g : ↥(imageOn r U Y) → ↥U,
        Function.Injective g ∧ ∀ y, r (g y).1 y.1) := by
  classical
  let defic (S : Finset α) : ℤ := (S.card : ℤ) - ((imageOn r S Y).card : ℤ)
  obtain ⟨U, hU, hmax⟩ := X.powerset.exists_max_image defic
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hUX : U ⊆ X := Finset.mem_powerset.mp hU
  have hd : ∀ S : Finset α, S ⊆ X →
      (S.card : ℤ) - ((imageOn r S Y).card : ℤ) ≤
        (U.card : ℤ) - ((imageOn r U Y).card : ℤ) :=
    fun S hS => hmax S (Finset.mem_powerset.mpr hS)
  refine ⟨U, hUX, ?_, ?_⟩
  · apply exists_injective_of_imageOn r
    exact fun S hS => hallDefect_right r X U S Y hS hd hUX
  · apply exists_injective_of_imageOn (fun y x => r x y)
    exact fun T hT => hallDefect_left r X U Y T hT hd hUX

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem matchingNumber_ge_of_inj_mates {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (f : ↥S → V)
    (hf : Function.Injective f) (hout : ∀ x, f x ∉ S)
    (ha : ∀ x, G.Adj x.1 (f x)) :
    S.card ≤ matchingNumber G := by
  classical
  let M : G.Subgraph :=
    { verts := {v | v ∈ S ∨ ∃ a, f a = v}
      Adj := fun v w =>
        (∃ a : ↥S, a.1 = v ∧ f a = w) ∨ (∃ a : ↥S, a.1 = w ∧ f a = v)
      adj_sub := by
        rintro v w (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · exact ha a
        · exact (ha a).symm
      edge_vert := by
        rintro v w (⟨a, rfl, _⟩ | ⟨a, _, hr⟩)
        · exact Or.inl a.property
        · exact Or.inr ⟨a, hr⟩ }
  have hadjM (a : ↥S) : M.Adj a.1 (f a) := Or.inl ⟨a, rfl, rfl⟩
  have hm : M.IsMatching := by
    intro v hv
    change v ∈ S ∨ ∃ a : ↥S, f a = v at hv
    rcases hv with hv | ⟨a, rfl⟩
    · let a : ↥S := ⟨v, hv⟩
      refine ⟨f a, hadjM a, ?_⟩
      rintro w (⟨b, hb, hb'⟩ | ⟨b, _, hb'⟩)
      · have e : b = a := Subtype.ext hb
        subst b
        exact hb'.symm
      · exact False.elim (hout b (hb'.symm ▸ hv))
    · refine ⟨a.1, (M.symm (hadjM a)), ?_⟩
      rintro w (⟨b, hb, _⟩ | ⟨b, hb, hb'⟩)
      · exact False.elim (hout a (hb ▸ b.property))
      · have e : b = a := hf hb'
        subst b
        exact hb.symm
  let e : ↥S → ↥M.edgeSet := fun a =>
    ⟨s(a.1, f a), hadjM a⟩
  have he : Function.Injective e := by
    intro a b hab
    have hab' : s(a.1, f a) = s(b.1, f b) := congrArg Subtype.val hab
    rcases Sym2.eq_iff.mp hab' with h | h
    · exact Subtype.ext h.1
    · exact False.elim (hout b (h.1 ▸ a.property))
  have hc : S.card ≤ M.edgeSet.ncard := by
    have hn := Nat.card_le_card_of_injective e he
    have hs : Nat.card ↥S = S.card := by rw [Nat.card_eq_fintype_card]; simp
    rw [hs, Nat.card_coe_set_eq] at hn
    exact hn
  have hbdd : BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
    refine ⟨Nat.card (Sym2 V), ?_⟩
    rintro k ⟨N, _, rfl⟩
    exact Set.ncard_le_card _
  exact hc.trans (le_csSup hbdd ⟨M, hm, rfl⟩)

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem cutCover_bounded_by_matching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X Y : Finset V) (hXY : Disjoint X Y) :
    ∃ C : Finset V, C.card ≤ matchingNumber G ∧
      ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → x ∈ C ∨ y ∈ C := by
  classical
  obtain ⟨U, hUX, ⟨f, hf, hfa⟩, ⟨g, hg, hga⟩⟩ :=
    paired_deficiency_matchings G.Adj X Y
  let A := X \ U
  let I := imageOn G.Adj U Y
  let C := A ∪ I
  have hAX : A ⊆ X := Finset.sdiff_subset
  have hIY : I ⊆ Y := fun _ h => (Finset.mem_filter.mp h).1
  have hdis : ∀ x ∈ X, x ∉ Y := by
    intro x hx hy
    exact (Finset.disjoint_left.mp hXY) hx hy
  have hAorI (x : ↥C) : x.1 ∈ A ∨ x.1 ∈ I := Finset.mem_union.mp x.property
  let mate (x : ↥C) : V :=
    if hx : x.1 ∈ A then (f ⟨x.1, hx⟩).1 else (g ⟨x.1, (hAorI x).resolve_left hx⟩).1
  have mateA (x : ↥C) (hx : x.1 ∈ A) :
      mate x = (f ⟨x.1, hx⟩).1 := dif_pos hx
  have mateI (x : ↥C) (hx : x.1 ∉ A) :
      mate x = (g ⟨x.1, (hAorI x).resolve_left hx⟩).1 := dif_neg hx
  have mateAN (x : ↥C) (hx : x.1 ∈ A) : mate x ∈ Y \ I := by
    rw [mateA x hx]
    exact (f ⟨x.1, hx⟩).property
  have mateIN (x : ↥C) (hx : x.1 ∉ A) : mate x ∈ U := by
    rw [mateI x hx]
    exact (g ⟨x.1, (hAorI x).resolve_left hx⟩).property
  have hinj : Function.Injective mate := by
    intro a b h
    by_cases ha : a.1 ∈ A <;> by_cases hb : b.1 ∈ A
    · have e : f ⟨a.1, ha⟩ = f ⟨b.1, hb⟩ :=
        Subtype.ext ((mateA a ha).symm.trans (h.trans (mateA b hb)))
      exact Subtype.ext (congrArg (fun x : ↥A => x.1) (hf e))
    · exact False.elim (hdis _ (hUX (mateIN b hb))
        (h ▸ (Finset.mem_sdiff.mp (mateAN a ha)).1))
    · exact False.elim (hdis _ (hUX (mateIN a ha))
        (h.symm ▸ (Finset.mem_sdiff.mp (mateAN b hb)).1))
    · have e : g ⟨a.1, (hAorI a).resolve_left ha⟩ = g ⟨b.1, (hAorI b).resolve_left hb⟩ :=
        Subtype.ext ((mateI a ha).symm.trans (h.trans (mateI b hb)))
      exact Subtype.ext (congrArg (fun x : ↥I => x.1) (hg e))
  have hout (x : ↥C) : mate x ∉ C := by
    intro hxC
    have hx' : mate x ∈ A ∨ mate x ∈ I := Finset.mem_union.mp hxC
    by_cases hx : x.1 ∈ A
    · have hn := Finset.mem_sdiff.mp (mateAN x hx)
      exact hx'.elim (fun ha => hdis _ (hAX ha) hn.1) hn.2
    · have hu := mateIN x hx
      exact hx'.elim (fun ha => (Finset.mem_sdiff.mp ha).2 hu)
        (fun hi => hdis _ (hUX hu) (hIY hi))
  have hadj (x : ↥C) : G.Adj x.1 (mate x) := by
    by_cases hx : x.1 ∈ A
    · rw [mateA x hx]
      exact hfa ⟨x.1, hx⟩
    · rw [mateI x hx]
      exact (hga ⟨x.1, (hAorI x).resolve_left hx⟩).symm
  refine ⟨C, matchingNumber_ge_of_inj_mates G C mate hinj hout hadj, ?_⟩
  intro x hx y hy hxy
  by_cases hu : x ∈ U
  · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, x, hu, hxy⟩))
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hu⟩))

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem induced_colored_cover {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (col : Fin n → Bool) :
    ∃ C : Finset (Fin n), C.card ≤ matchingNumber (G.induce {v | v ∉ F}) ∧
      ∀ v w, v ∉ F → w ∉ F → G.Adj v w → col v ≠ col w → v ∈ C ∨ w ∈ C := by
  classical
  let V := {v : Fin n | v ∉ F}
  let X : Finset ↥V := Finset.univ.filter (fun v => col v.1 = false)
  let Y : Finset ↥V := Finset.univ.filter (fun v => col v.1 = true)
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have a := (Finset.mem_filter.mp hv).2
    have b := (Finset.mem_filter.mp hw).2
    simp_all
  obtain ⟨C, hC, hcover⟩ := cutCover_bounded_by_matching (G.induce V) X Y hXY
  let e : ↥V ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨C.map e, ?_, ?_⟩
  · simpa [Finset.card_map] using hC
  · intro v w hv hw hvw hn
    let v' : ↥V := ⟨v, hv⟩
    let w' : ↥V := ⟨w, hw⟩
    have hf (x : ↥V) (h : x ∈ C) : x.1 ∈ C.map e :=
      Finset.mem_map.mpr ⟨x, h, rfl⟩
    cases hc : col v
    · have hd : col w = true := by cases h : col w <;> simp_all
      have hX : v' ∈ X := by simp [X, v', hc]
      have hY : w' ∈ Y := by simp [Y, w', hd]
      exact (hcover v' hX w' hY hvw).imp (hf v') (hf w')
    · have hd : col w = false := by cases h : col w <;> simp_all
      have hX : w' ∈ X := by simp [X, w', hd]
      have hY : v' ∈ Y := by simp [Y, v', hc]
      exact ((hcover w' hX v' hY hvw.symm).imp (hf w') (hf v')).symm

theorem gammaTwo_le_matching_of_charged_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (F P : Finset (Fin n)) (col : Fin n → Bool)
    (charge : ↥(deficits G F col) → ↥P) (hinj : Function.Injective charge) :
    gammaTwo G ≤ matchingNumber (G.induce {v | v ∉ F}) + F.card + P.card := by
  obtain ⟨C, hC, hcover⟩ := induced_colored_cover G F col
  exact gammaTwo_le_charged_cover G F C P col _ hcover hC charge hinj

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem original_degree_split {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (v : Fin n) :
    (neighborsIn G F v).card + (neighborsIn G (Finset.univ \ F) v).card = G.degree v := by
  classical
  have hdis : Disjoint (neighborsIn G F v) (neighborsIn G (Finset.univ \ F) v) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact (Finset.mem_sdiff.mp ((mem_neighborsIn G _ v w).mp hw').1).2
      ((mem_neighborsIn G F v w).mp hw).1
  have heq : neighborsIn G F v ∪ neighborsIn G (Finset.univ \ F) v = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, mem_neighborsIn, Finset.mem_sdiff, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    tauto
  rw [← Finset.card_union_of_disjoint hdis, heq, SimpleGraph.card_neighborFinset_eq_degree]

theorem not_deficit_if_balanced {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (col : Fin n → Bool) (v : Fin n)
    (hbal : (neighborsIn G (Finset.univ \ F) v).card ≤ 2 * (crossesAt G F col v).card)
    (h : 3 ≤ G.degree v ∨ (2 ≤ G.degree v ∧ 0 < (neighborsIn G F v).card)) :
    v ∉ deficits G F col := by
  classical
  intro hv
  have hl := (Finset.mem_filter.mp hv).2
  have hd := original_degree_split G F v
  rcases h with h | ⟨h, hf⟩ <;> omega

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

noncomputable def cutPairs {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (col : Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ∉ F ∧ p.2 ∉ F ∧ G.Adj p.1 p.2 ∧ col p.1 ≠ col p.2)

def flipAt {n : ℕ} (col : Fin n → Bool) (v : Fin n) : Fin n → Bool :=
  fun w => if w = v then !col w else col w

noncomputable def offPairs {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (col : Fin n → Bool) (v : Fin n) : Finset (Fin n × Fin n) :=
  (cutPairs G F col).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)

theorem cutPairs_count {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Fin n))
    (col : Fin n → Bool) (v : Fin n) (hv : v ∉ F) :
    (cutPairs G F col).card =
      (offPairs G F col v).card + 2 * (crossesAt G F col v).card := by
  classical
  let A := crossesAt G F col v
  let l : Fin n ↪ Fin n × Fin n := ⟨fun w => (v, w), fun _ _ h => congrArg Prod.snd h⟩
  let r : Fin n ↪ Fin n × Fin n := ⟨fun w => (w, v), fun _ _ h => congrArg Prod.fst h⟩
  have memA (w : Fin n) : w ∈ A ↔ w ∉ F ∧ G.Adj v w ∧ col v ≠ col w := by
    simp [A, crossesAt, mem_neighborsIn, and_assoc]
  have meml (p : Fin n × Fin n) : p ∈ A.map l ↔ p.1 = v ∧ p.2 ∈ A := by
    rcases p with ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨w, hw, hpw⟩ := Finset.mem_map.mp hp
      change (v,w) = (x,y) at hpw
      cases hpw
      exact ⟨rfl, hw⟩
    · rintro ⟨rfl, hy⟩
      exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
  have memr (p : Fin n × Fin n) : p ∈ A.map r ↔ p.2 = v ∧ p.1 ∈ A := by
    rcases p with ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨w, hw, hpw⟩ := Finset.mem_map.mp hp
      change (w,v) = (x,y) at hpw
      cases hpw
      exact ⟨rfl, hw⟩
    · rintro ⟨rfl, hx⟩
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hu : cutPairs G F col = offPairs G F col v ∪ (A.map l ∪ A.map r) := by
    ext p
    simp only [offPairs, Finset.mem_filter, Finset.mem_union, meml, memr, memA]
    rcases p with ⟨a,b⟩
    simp only [cutPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst a b
      simp
    · subst a
      simp [hb, hv]
    · subst b
      simp [ha, hv, G.adj_comm a v, ne_comm]
    · simp [ha, hb]
  have hdis1 : Disjoint (A.map l) (A.map r) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨h, hm⟩ := (meml p).mp hp
    obtain ⟨h', _⟩ := (memr p).mp hq
    exact ((memA p.2).mp hm).2.2 (congrArg col h').symm
  have hdis2 : Disjoint (offPairs G F col v) (A.map l ∪ A.map r) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h := (Finset.mem_filter.mp hp).2
    exact (Finset.mem_union.mp hq).elim
      (fun hl => h.1 ((meml p).mp hl).1)
      (fun hr => h.2 ((memr p).mp hr).1)
  rw [hu, Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis1,
      Finset.card_map, Finset.card_map]
  dsimp [A]
  omega

theorem cutFlip_balance {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Fin n))
    (col : Fin n → Bool) (v : Fin n) (hv : v ∉ F)
    (hmax : (cutPairs G F (flipAt col v)).card ≤ (cutPairs G F col).card) :
    (neighborsIn G (Finset.univ \ F) v).card ≤ 2 * (crossesAt G F col v).card := by
  classical
  have hoff : offPairs G F (flipAt col v) v = offPairs G F col v := by
    ext p
    rcases p with ⟨a,b⟩
    by_cases ha : a = v <;> by_cases hb : b = v <;>
      simp [offPairs, cutPairs, flipAt, ha, hb]
  have hc : crossesAt G F (flipAt col v) v =
      neighborsIn G (Finset.univ \ F) v \ crossesAt G F col v := by
    ext w
    by_cases hw : w = v
    · subst w
      simp [crossesAt, mem_neighborsIn, flipAt]
    · cases a : col v <;> cases b : col w <;>
        simp [crossesAt, mem_neighborsIn, flipAt, hw, a, b]
  have hs : crossesAt G F col v ⊆ neighborsIn G (Finset.univ \ F) v :=
    Finset.filter_subset _ _
  rw [cutPairs_count G F (flipAt col v) v hv, cutPairs_count G F col v hv, hoff,
    hc, Finset.card_sdiff_of_subset hs] at hmax
  have hsc := Finset.card_le_card hs
  omega

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem exists_balanced_extension {n : ℕ} (G : SimpleGraph (Fin n))
    (F K : Finset (Fin n)) (prescribed : Fin n → Bool) :
    ∃ col : Fin n → Bool, (∀ v ∈ K, col v = prescribed v) ∧
      ∀ v, v ∉ F → v ∉ K →
        (neighborsIn G (Finset.univ \ F) v).card ≤ 2 * (crossesAt G F col v).card := by
  classical
  let choices : Finset (Fin n → Bool) := Finset.univ.filter
    (fun col => ∀ v ∈ K, col v = prescribed v)
  have hnc : choices.Nonempty := ⟨prescribed, by simp [choices]⟩
  obtain ⟨col, hcol, hmax⟩ := choices.exists_max_image
    (fun c => (cutPairs G F c).card) hnc
  have hfixed : ∀ v ∈ K, col v = prescribed v := (Finset.mem_filter.mp hcol).2
  refine ⟨col, hfixed, ?_⟩
  intro v hv hvK
  have hf : flipAt col v ∈ choices := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro w hw
    have hwv : w ≠ v := fun e => hvK (e ▸ hw)
    simpa [flipAt, hwv] using hfixed w hw
  exact cutFlip_balance G F col v hv (hmax _ hf)

theorem gammaTwo_minDegree_ge_two {n : ℕ} [Nonempty (Fin n)]
    (G : SimpleGraph (Fin n)) (hd : 2 ≤ G.minDegree) :
    gammaTwo G ≤ matchingNumber (G.induce {v | v ∉ minimumVertices G}) +
      (minimumVertices G).card := by
  classical
  let A := minimumVertices G
  obtain ⟨col, _, hbal⟩ := exists_balanced_extension G A ∅ (fun _ => false)
  have hnone : ∀ v, v ∉ deficits G A col := by
    intro v hv
    have hvA := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hbig : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have hn : G.degree v ≠ G.minDegree := by
      simpa [A, minimumVertices] using hvA
    exact not_deficit_if_balanced G A col v (hbal v hvA (by simp)) (Or.inl (by omega)) hv
  let charge : ↥(deficits G A col) → ↥(∅ : Finset (Fin n)) :=
    fun v => False.elim (hnone v.1 v.property)
  have hi : Function.Injective charge :=
    fun v _ _ => False.elim (hnone v.1 v.property)
  simpa [A] using gammaTwo_le_matching_of_charged_coloring G A ∅ col charge hi

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

noncomputable def leafSet {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.degree v = 1)

noncomputable def constrainedVertices {n : ℕ}
    (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  degreeTwoVertices G ∪ (Finset.univ.filter (fun v =>
    3 ≤ G.degree v ∧ 0 < (neighborsIn G (degreeTwoVertices G) v).card))

theorem minimumVertices_eq_leafSet {n : ℕ} (G : SimpleGraph (Fin n))
    (hδ : G.minDegree = 1) :
    minimumVertices G = leafSet G := by
  simp [minimumVertices, leafSet, hδ]

theorem high_deficit_has_one_degreeTwoNeighbor {n : ℕ}
    (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcross : ∀ v w, 3 ≤ G.degree v → w ∈ degreeTwoVertices G →
      G.Adj v w → col v ≠ col w)
    (hbal : ∀ v, v ∉ leafSet G → v ∉ constrainedVertices G →
      (neighborsIn G (Finset.univ \ leafSet G) v).card ≤
        2 * (crossesAt G (leafSet G) col v).card)
    (v : Fin n) (hd : 3 ≤ G.degree v) (hv : v ∈ deficits G (leafSet G) col) :
    v ∈ oneDegreeTwoNeighbor G := by
  classical
  have hnotLeaf := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
  have hvQ : v ∉ degreeTwoVertices G := by
    simp only [degreeTwoVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  let NQ := neighborsIn G (degreeTwoVertices G) v
  have hpos : 0 < NQ.card := by
    by_contra! hzero
    have hfree : v ∉ constrainedVertices G := by
      simp only [constrainedVertices, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, hvQ, false_or, hd]
      exact Nat.not_lt_of_ge hzero
    exact not_deficit_if_balanced G _ col v (hbal v hnotLeaf hfree) (Or.inl hd) hv
  have hsub : NQ ⊆ crossesAt G (leafSet G) col v := by
    intro w hw
    obtain ⟨hwQ, hadj⟩ := (mem_neighborsIn G _ v w).mp hw
    have hwd : G.degree w = 2 := by simpa [degreeTwoVertices] using hwQ
    have hwl : w ∉ leafSet G := by simp [leafSet, hwd]
    exact Finset.mem_filter.mpr ⟨(mem_neighborsIn G _ v w).mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwl⟩, hadj⟩, hcross v w hd hwQ hadj⟩
  have hle := Finset.card_le_card hsub
  have hj : (neighborsIn G (leafSet G) v).card +
      (crossesAt G (leafSet G) col v).card < 2 := (Finset.mem_filter.mp hv).2
  simp only [oneDegreeTwoNeighbor, Finset.mem_filter, Finset.mem_univ, true_and]
  change NQ.card = 1
  omega

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

noncomputable def degreeTwoDeficits {n : ℕ} (G : SimpleGraph (Fin n))
    (col : Fin n → Bool) : Finset (Fin n) :=
  deficits G (leafSet G) col ∩ degreeTwoVertices G

noncomputable def degreeTwoCharges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  oneDegreeTwoNeighbor G ∩ degreeTwoVertices G

theorem leaf_case_of_degreeTwo_certificate {n : ℕ} [Nonempty (Fin n)]
    (G : SimpleGraph (Fin n)) (hδ : G.minDegree = 1)
    (prescribed : Fin n → Bool)
    (hcross : ∀ v w, 3 ≤ G.degree v → w ∈ degreeTwoVertices G →
      G.Adj v w → prescribed v ≠ prescribed w)
    (ch : ↥(degreeTwoDeficits G prescribed) → ↥(degreeTwoCharges G))
    (hch : Function.Injective ch) :
    gammaTwo G ≤ matchingNumber (G.induce {v | v ∉ minimumVertices G}) +
      (minimumVertices G).card + (oneDegreeTwoNeighbor G).card := by
  classical
  let L := leafSet G
  let Q := degreeTwoVertices G
  let K := constrainedVertices G
  let P := oneDegreeTwoNeighbor G
  obtain ⟨col, hK, hbal⟩ := exists_balanced_extension G L K prescribed
  have hqk {v : Fin n} (h : v ∈ Q) : v ∈ K := Finset.mem_union_left _ h
  have hnq {v w : Fin n} (hq : v ∈ Q) (h : G.Adj w v) :
      0 < (neighborsIn G Q w).card := Finset.card_pos.mpr
    ⟨v, (mem_neighborsIn G Q w v).mpr ⟨hq, h⟩⟩
  have hhk {v w : Fin n} (hd : 3 ≤ G.degree w) (hq : v ∈ Q) (ha : G.Adj w v) :
      w ∈ K := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hnq hq ha⟩)
  have heq {v w : Fin n} (hq : v ∈ Q) (hwl : w ∉ L) (ha : G.Adj v w) :
      col w = prescribed w := by
    have hd0 : 1 ≤ G.degree w := by
      simpa [hδ] using (G.minDegree_le_degree w)
    by_cases hwq : w ∈ Q
    · exact hK w (hqk hwq)
    · have h2 : G.degree w ≠ 2 := by simpa [Q, degreeTwoVertices] using hwq
      have h1 : G.degree w ≠ 1 := by simpa [L, leafSet] using hwl
      exact hK w (hhk (by omega) hq ha.symm)
  have hcrossCol : ∀ v w, 3 ≤ G.degree v → w ∈ Q →
      G.Adj v w → col v ≠ col w := by
    intro v w hd hq ha
    rw [hK v (hhk hd hq ha), hK w (hqk hq)]
    exact hcross v w hd hq ha
  have htrans {v : Fin n} (hq : v ∈ Q) :
      crossesAt G L col v = crossesAt G L prescribed v := by
    ext w
    by_cases hw : w ∈ neighborsIn G (Finset.univ \ L) v
    · obtain ⟨hw', ha⟩ := (mem_neighborsIn G _ v w).mp hw
      have hwl := (Finset.mem_sdiff.mp hw').2
      simp [crossesAt, hw, hK v (hqk hq), heq hq hwl ha]
    · simp [crossesAt, hw]
  let J := deficits G L col
  have htransfer {v : Fin n} (hv : v ∈ J) (hq : v ∈ Q) :
      v ∈ degreeTwoDeficits G prescribed := by
    have hbase := Finset.mem_filter.mp hv
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hbase.1, ?_⟩, hq⟩
    rw [← htrans hq]
    exact hbase.2
  have hhigh {v : Fin n} (hv : v ∈ J) (hnq : v ∉ Q) : v ∈ P := by
    have hvL := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hd0 : 1 ≤ G.degree v := by simpa [hδ] using (G.minDegree_le_degree v)
    have hd1 : G.degree v ≠ 1 := by simpa [L, leafSet] using hvL
    have hd2 : G.degree v ≠ 2 := by simpa [Q, degreeTwoVertices] using hnq
    exact high_deficit_has_one_degreeTwoNeighbor G col hcrossCol hbal v (by omega) hv
  let c (v : ↥J) : ↥P :=
    if hv : v.1 ∈ Q then
      ⟨(ch ⟨v.1, htransfer v.property hv⟩).1,
       (Finset.mem_inter.mp (ch ⟨v.1, htransfer v.property hv⟩).property).1⟩
    else ⟨v.1, hhigh v.property hv⟩
  have cQ (v : ↥J) (hv : v.1 ∈ Q) :
      (c v).1 = (ch ⟨v.1, htransfer v.property hv⟩).1 := by simp [c, hv]
  have cN (v : ↥J) (hv : v.1 ∉ Q) : (c v).1 = v.1 := by simp [c, hv]
  have cinj : Function.Injective c := by
    intro v w h
    have h' : (c v).1 = (c w).1 := congrArg Subtype.val h
    by_cases hv : v.1 ∈ Q <;> by_cases hw : w.1 ∈ Q
    · have hh : ch ⟨v.1, htransfer v.property hv⟩ = ch ⟨w.1, htransfer w.property hw⟩ :=
        Subtype.ext ((cQ v hv).symm.trans (h'.trans (cQ w hw)))
      exact Subtype.ext (congrArg (fun x : ↥(degreeTwoDeficits G prescribed) => x.1) (hch hh))
    · have hh := (Finset.mem_inter.mp (ch ⟨v.1, htransfer v.property hv⟩).property).2
      exact False.elim (hw (((cQ v hv).symm.trans (h'.trans (cN w hw))) ▸ hh))
    · have hh := (Finset.mem_inter.mp (ch ⟨w.1, htransfer w.property hw⟩).property).2
      exact False.elim (hv (((cQ w hw).symm.trans (h'.symm.trans (cN v hv))) ▸ hh))
    · exact Subtype.ext ((cN v hv).symm.trans (h'.trans (cN w hw)))
  let rhs (A : Finset (Fin n)) :=
    matchingNumber (G.induce {v | v ∉ A}) + A.card + (oneDegreeTwoNeighbor G).card
  change gammaTwo G ≤ rhs (minimumVertices G)
  rw [minimumVertices_eq_leafSet G hδ]
  exact gammaTwo_le_matching_of_charged_coloring G L P col c cinj

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

def degreeTwoCertificate {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ prescribed : Fin n → Bool,
    (∀ v w, 3 ≤ G.degree v → w ∈ degreeTwoVertices G →
      G.Adj v w → prescribed v ≠ prescribed w) ∧
    ∃ ch : ↥(degreeTwoDeficits G prescribed) → ↥(degreeTwoCharges G),
      Function.Injective ch

theorem statement_of_leaf_certificates
    (hc : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 < n → G.Connected →
      G.minDegree = 1 → degreeTwoCertificate G) :
    Wowii.Spec.C392b.statement := by
  classical
  intro n G hn hG
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hpos : 1 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hG.preconnected v w
    rw [hv]
    cases p with
    | nil => exact False.elim (hw rfl)
    | cons h p =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr h⟩
  by_cases hδ : G.minDegree = 1
  · obtain ⟨col, he, ch, hinj⟩ := hc n G hn hG hδ
    exact leaf_case_of_degreeTwo_certificate G hδ col he ch hinj
  · have htwo := gammaTwo_minDegree_ge_two G (by omega)
    exact htwo.trans (Nat.le_add_right _ _)

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical

theorem pin_two_colors_after_deletion {V : Type*} (G : SimpleGraph V)
    (a b : V) (e : Sym2 V) (col : V → Bool)
    (hproper : ∀ v w, G.Adj v w → col v ≠ col w)
    (hsep : ¬ (G.deleteEdges {e}).Reachable b a) :
    ∃ c : V → Bool, c a = true ∧ c b = true ∧
      ∀ v w, (G.deleteEdges {e}).Adj v w → c v ≠ c w := by
  classical
  let H := G.deleteEdges {e}
  let oriented (v : V) := if col a = true then col v else !col v
  have ha : oriented a = true := by cases h : col a <;> simp [oriented, h]
  have hp : ∀ v w, H.Adj v w → oriented v ≠ oriented w := by
    intro v w hw
    have h := hproper v w (SimpleGraph.deleteEdges_adj.mp hw).1
    by_cases hb : col a = true
    · simpa [oriented, hb] using h
    · simpa [oriented, hb] using h
  by_cases hb : oriented b = true
  · exact ⟨oriented, ha, hb, hp⟩
  · let c (v : V) := if H.Reachable b v then !oriented v else oriented v
    have hbf : oriented b = false := by cases hb' : oriented b <;> simp_all
    refine ⟨c, ?_, ?_, ?_⟩
    · simpa [c, H, hsep] using ha
    · simp [c, hbf]
    · intro v w hvw
      have hr : H.Reachable b v ↔ H.Reachable b w :=
        ⟨fun h => h.trans hvw.reachable, fun h => h.trans hvw.symm.reachable⟩
      by_cases hv : H.Reachable b v
      · simpa [c, hv, hr.mp hv] using hp v w hvw
      · have hnv : ¬ H.Reachable b w := fun hw => hv (hr.mpr hw)
        simpa only [c, if_neg hv, if_neg hnv] using hp v w hvw

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical

theorem cut_boundary_exists {V : Type*} (G : SimpleGraph V)
    (hg : G.Connected) (S : Set V) (a b : V) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ v ∈ S, ∃ w ∉ S, G.Adj v w := by
  classical
  by_contra! h
  have keep {u v : V} (p : G.Walk u v) : u ∈ S → v ∈ S := by
    induction p with
    | nil => exact id
    | @cons u w v he p ih =>
      intro hu
      apply ih
      by_contra hw
      exact h u hu w hw he
  obtain ⟨p⟩ := hg.preconnected a b
  exact hb (keep p ha)

theorem degreeTwo_component_tree {V : Type*} [Fintype V] [Nontrivial V]
    (H : SimpleGraph V) (hH : H.Connected)
    (hd : ∀ v, H.degree v ≤ 2) (e : V) (he : H.degree e = 1) :
    H.IsTree ∧ (Finset.univ.filter (fun v => H.degree v = 1)).card = 2 := by
  classical
  let E : Finset V := Finset.univ.filter (fun v => H.degree v = 1)
  have hE : 0 < E.card := Finset.card_pos.mpr ⟨e, by simp [E, he]⟩
  have hdeg (v : V) : 0 < H.degree v := hH.preconnected.degree_pos_of_nontrivial v
  have hp (v : V) : (H.degree v : ℤ) = 2 - (if H.degree v = 1 then 1 else 0) := by
    have hi := hdeg v
    have hj := hd v
    split <;> omega
  have h1 : (∑ v : V, (H.degree v : ℤ)) =
      2 * (Fintype.card V : ℤ) - (E.card : ℤ) := by
    simp_rw [hp, Finset.sum_sub_distrib]
    have hc : (∑ v : V, if H.degree v = 1 then (1 : ℤ) else 0) = E.card := by
      rw [← Finset.sum_filter]
      simp [E]
    rw [hc]
    simp [mul_comm]
  have h2 : (∑ v : V, (H.degree v : ℤ)) = 2 * (H.edgeFinset.card : ℤ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have h3 : Fintype.card V ≤ H.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] using
      hH.card_vert_le_card_edgeSet_add_one
  have hh : E.card = 2 := by omega
  have hedge : H.edgeFinset.card + 1 = Fintype.card V := by omega
  refine ⟨(SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hH, ?_⟩, hh⟩
  simpa only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] using hedge

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical

theorem tree_proper_bool_coloring {V : Type*} (H : SimpleGraph V)
    (hH : H.IsTree) (r : V) :
    ∃ col : V → Bool, ∀ x y, H.Adj x y → col x ≠ col y := by
  classical
  let p (v : V) : H.Walk r v := (hH.existsUnique_path r v).exists.choose
  have hp (v : V) : (p v).IsPath := (hH.existsUnique_path r v).exists.choose_spec
  have same {u v : V} {a b : H.Walk u v} (ha : a.IsPath) (hb : b.IsPath) : a = b :=
    (hH.existsUnique_path u v).unique ha hb
  let color (v : V) : Bool := decide ((p v).length % 2 = 0)
  refine ⟨color, ?_⟩
  intro x y hxy eq
  have hlen : (p x).length + 1 = (p y).length ∨ (p y).length + 1 = (p x).length := by
    by_cases hy : y ∈ (p x).support
    · have ht : (p x).takeUntil y hy = p y := same ((hp x).takeUntil hy) (hp y)
      have hd : (p x).dropUntil y hy = hxy.symm.toWalk :=
        same ((hp x).dropUntil hy) (SimpleGraph.Walk.IsPath.of_adj hxy.symm)
      have he := congrArg SimpleGraph.Walk.length ((p x).take_spec hy)
      rw [SimpleGraph.Walk.length_append, ht, hd] at he
      exact Or.inr (by simpa [SimpleGraph.Adj.toWalk] using he)
    · have he := same ((hp x).concat hy hxy) (hp y)
      have hl := congrArg SimpleGraph.Walk.length he
      rw [SimpleGraph.Walk.length_concat] at hl
      exact Or.inl hl
  change decide ((p x).length % 2 = 0) = decide ((p y).length % 2 = 0) at eq
  by_cases hx : (p x).length % 2 = 0 <;> by_cases hy : (p y).length % 2 = 0
  · omega
  · simp [hx, hy] at eq
  · simp [hx, hy] at eq
  · omega

theorem tree_exists_separating_edge {V : Type*} (H : SimpleGraph V)
    (hH : H.IsTree) (a b : V) (hab : a ≠ b) :
    ∃ e ∈ H.edgeSet, ¬ (H.deleteEdges {e}).Reachable b a := by
  classical
  obtain ⟨p, hp, huniq⟩ := hH.existsUnique_path b a
  have hsome : ∃ x y, s(x,y) ∈ p.edges := by
    cases p with
    | nil => exact False.elim (hab rfl)
    | @cons u v w h q => exact ⟨b, v, by simp⟩
  obtain ⟨x, y, hmem⟩ := hsome
  refine ⟨s(x,y), p.edges_subset_edgeSet hmem, ?_⟩
  intro h
  obtain ⟨q, hq⟩ := SimpleGraph.reachable_delete_edges_iff_exists_walk.mp h
  have eq : (q.toPath : H.Walk b a) = p := huniq _ q.toPath.property
  exact hq (q.edges_toPath_subset (eq.symm ▸ hmem))

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

noncomputable def QGraph {n : ℕ} (G : SimpleGraph (Fin n)) :=
  G.induce {v | G.degree v = 2}

def originalVertex {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : (QGraph G).ConnectedComponent} (x : C) : Fin n := x.1.1

theorem originalVertex_injective {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : (QGraph G).ConnectedComponent) :
    Function.Injective (originalVertex (C := C)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem component_degree_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (C : (QGraph G).ConnectedComponent) (x : C) :
    C.toSimpleGraph.degree x =
      (neighborsIn G (degreeTwoVertices G) (originalVertex x)).card := by
  classical
  let e : C ↪ Fin n := ⟨originalVertex, originalVertex_injective C⟩
  have h : (C.toSimpleGraph.neighborFinset x).map e =
      neighborsIn G (degreeTwoVertices G) (originalVertex x) := by
    ext w
    constructor
    · intro hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
      have hxy := (C.toSimpleGraph.mem_neighborFinset x y).mp hy
      apply (mem_neighborsIn G _ _ _).mpr
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.property⟩, hxy⟩
    · intro hw
      obtain ⟨hQ, ha⟩ := (mem_neighborsIn G _ _ _).mp hw
      have hwd : G.degree w = 2 := by simpa [degreeTwoVertices] using hQ
      let u : {v : Fin n // G.degree v = 2} := ⟨w, hwd⟩
      have hua : (QGraph G).Adj x.1 u := ha
      have huC := C.mem_supp_of_adj_mem_supp x.property hua
      let y : C := ⟨u, huC⟩
      exact Finset.mem_map.mpr ⟨y, (C.toSimpleGraph.mem_neighborFinset x y).mpr hua, rfl⟩
  rw [← h, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

theorem component_degree_le {n : ℕ} (G : SimpleGraph (Fin n))
    (C : (QGraph G).ConnectedComponent) (v : C) :
    C.toSimpleGraph.degree v ≤ 2 := by
  rw [component_degree_eq]
  have hsub : neighborsIn G (degreeTwoVertices G) (originalVertex v) ⊆
      G.neighborFinset (originalVertex v) := by
    intro w hw
    exact (G.mem_neighborFinset _ _).mpr ((mem_neighborsIn G _ _ _).mp hw).2
  have h := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h
  exact h.trans (Nat.le_of_eq v.1.property)

theorem component_has_endpoint {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (C : (QGraph G).ConnectedComponent) [Nontrivial C]
    (l : Fin n) (hl : G.degree l = 1) :
    ∃ v : C, C.toSimpleGraph.degree v = 1 := by
  classical
  let S : Set (Fin n) := Set.range (originalVertex (C := C))
  let a : C := C.connected_toSimpleGraph.nonempty.some
  have ha : originalVertex a ∈ S := ⟨a, rfl⟩
  have hls : l ∉ S := by
    rintro ⟨x, he⟩
    have hx : G.degree (originalVertex x) = 2 := x.1.property
    rw [he, hl] at hx
    omega
  obtain ⟨v, ⟨x, rfl⟩, w, hw, hxw⟩ := cut_boundary_exists G hG S _ l ha hls
  have hwq : w ∉ degreeTwoVertices G := by
    intro h
    have hd : G.degree w = 2 := by simpa [degreeTwoVertices] using h
    let y : {v : Fin n // G.degree v = 2} := ⟨w, hd⟩
    exact hw ⟨⟨y, C.mem_supp_of_adj_mem_supp x.property hxw⟩, rfl⟩
  have hs : neighborsIn G (degreeTwoVertices G) (originalVertex x) ⊂
      G.neighborFinset (originalVertex x) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (G.mem_neighborFinset _ _).mpr ((mem_neighborsIn G _ _ _).mp hz).2
    · intro h
      have hmem := (G.mem_neighborFinset _ _).mpr hxw
      rw [← h] at hmem
      exact hwq ((mem_neighborsIn G _ _ _).mp hmem).1
  have hc := Finset.card_lt_card hs
  rw [SimpleGraph.card_neighborFinset_eq_degree, show G.degree (originalVertex x) = 2 from x.1.property] at hc
  have hpos := C.connected_toSimpleGraph.preconnected.degree_pos_of_nontrivial x
  rw [component_degree_eq] at hpos
  exact ⟨x, by rw [component_degree_eq]; omega⟩

theorem q_nontrivial_component_tree {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (C : (QGraph G).ConnectedComponent) [Nontrivial C]
    (l : Fin n) (hl : G.degree l = 1) :
    C.toSimpleGraph.IsTree ∧
      (Finset.univ.filter (fun v : C => C.toSimpleGraph.degree v = 1)).card = 2 := by
  obtain ⟨x, hx⟩ := component_has_endpoint G hG C l hl
  exact degreeTwo_component_tree C.toSimpleGraph C.connected_toSimpleGraph
    (component_degree_le G C) x hx

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem q_component_paint {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (l : Fin n) (hl : G.degree l = 1)
    (C : (QGraph G).ConnectedComponent) :
    ∃ (col : C → Bool) (bad : Finset C),
      bad.card ≤ (Finset.univ.filter (fun x : C => C.toSimpleGraph.degree x = 1)).card ∧
      (∀ x, C.toSimpleGraph.degree x ≤ 1 → col x = true) ∧
      ∀ x y, C.toSimpleGraph.Adj x y → x ∉ bad → col x ≠ col y := by
  classical
  rcases subsingleton_or_nontrivial C with h | h
  · refine ⟨fun _ => true, ∅, by simp, fun _ _ => rfl, ?_⟩
    intro x y hxy _
    have e : x = y := @Subsingleton.elim C h x y
    exact False.elim (C.toSimpleGraph.loopless x (e.symm ▸ hxy))
  · letI : Nontrivial C := h
    have hp := q_nontrivial_component_tree G hG C l hl
    let E : Finset C := Finset.univ.filter (fun x => C.toSimpleGraph.degree x = 1)
    have hE : E.card = 2 := hp.2
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hE
    obtain ⟨col₀, hproper⟩ := tree_proper_bool_coloring C.toSimpleGraph hp.1 a
    obtain ⟨e, _, hsep⟩ := tree_exists_separating_edge C.toSimpleGraph hp.1 a b hab
    obtain ⟨col, ha, hb, hcol⟩ :=
      pin_two_colors_after_deletion C.toSimpleGraph a b e col₀ hproper hsep
    obtain ⟨u, v, rfl⟩ : ∃ u v : C, s(u,v) = e := Sym2.inductionOn e (fun u v => ⟨u,v,rfl⟩)
    refine ⟨col, {u,v}, ?_, ?_, ?_⟩
    · change ({u,v} : Finset C).card ≤ E.card
      rw [hE]
      exact (Finset.card_insert_le _ _).trans (by simp)
    · intro x hx
      have hx1 : C.toSimpleGraph.degree x = 1 := by
        have hpos := C.connected_toSimpleGraph.preconnected.degree_pos_of_nontrivial x
        omega
      have hm : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
      rw [he] at hm
      rcases Finset.mem_insert.mp hm with rfl | hh
      · exact ha
      · rw [Finset.mem_singleton.mp hh]
        exact hb
    · intro x y hxy hx
      apply hcol x y
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hxy, ?_⟩
      intro heq
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with h | h
      · exact hx (Finset.mem_insert.mpr (Or.inl h.1))
      · exact hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.1)))

end Wowii.Proofs.C392b

namespace Wowii.Proofs.C392b
open Classical Wowii.Spec.C392b

theorem embed_finsets_of_card {V : Type*} (A B : Finset V) (h : A.card ≤ B.card) :
    Nonempty (↥A ↪ ↥B) := by
  classical
  let a := Fintype.equivFin ↥A
  let b := Fintype.equivFin ↥B
  have hk : Fintype.card ↥A ≤ Fintype.card ↥B := by simpa using h
  refine ⟨⟨fun x => b.symm (Fin.castLE hk (a x)), ?_⟩⟩
  intro u v huv
  apply a.injective
  apply Fin.ext
  exact congrArg (fun z : Fin (Fintype.card ↥B) => z.val) (b.symm.injective huv)

theorem adjacent_high_component_degree_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    (C : (QGraph G).ConnectedComponent) (v : C) (w : Fin n)
    (hd : 3 ≤ G.degree w) (hvw : G.Adj (originalVertex v) w) :
    C.toSimpleGraph.degree v ≤ 1 := by
  classical
  have hs : neighborsIn G (degreeTwoVertices G) (originalVertex v) ⊂
      G.neighborFinset (originalVertex v) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro y hy
      exact (G.mem_neighborFinset _ _).mpr ((mem_neighborsIn G _ _ _).mp hy).2
    · intro e
      have hw := (G.mem_neighborFinset _ _).mpr hvw
      rw [← e] at hw
      have hq := ((mem_neighborsIn G _ _ _).mp hw).1
      have h2 : G.degree w = 2 := by simpa only [degreeTwoVertices,
        Finset.mem_filter, Finset.mem_univ, true_and] using hq
      omega
  have h := Finset.card_lt_card hs
  rw [SimpleGraph.card_neighborFinset_eq_degree,
    show G.degree (originalVertex v) = 2 from v.1.property] at h
  rw [component_degree_eq]
  omega

theorem assemble_degreeTwo_certificate {n : ℕ} [Nonempty (Fin n)] (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hδ : G.minDegree = 1) :
    degreeTwoCertificate G := by
  classical
  obtain ⟨l, hl⟩ := G.exists_minimal_degree_vertex
  have hl1 : G.degree l = 1 := hl.symm.trans hδ
  choose paint Bad cnt pin proper using (q_component_paint G hG l hl1)
  let S := {v : Fin n | G.degree v = 2}
  let H := QGraph G
  let tag (x : ↥S) := H.connectedComponentMk x
  let elem (x : ↥S) : tag x := ⟨x, rfl⟩
  let endpts (C : H.ConnectedComponent) : Finset C :=
    Finset.univ.filter (fun v : C => C.toSimpleGraph.degree v = 1)
  let col (v : Fin n) : Bool :=
    if hv : G.degree v = 2 then paint (tag ⟨v, hv⟩) (elem ⟨v, hv⟩) else false
  have paint_fiber (C : H.ConnectedComponent) (v : C) :
      col (originalVertex v) = paint C v := by
    obtain ⟨⟨v, hv⟩, hC⟩ := v
    change tag ⟨v, hv⟩ = C at hC
    subst C
    have hd : G.degree v = 2 := hv
    simp only [col, originalVertex, dif_pos hd]
    rfl
  have leavePins : ∀ v w, 3 ≤ G.degree v → w ∈ degreeTwoVertices G →
      G.Adj v w → col v ≠ col w := by
    intro v w hv hw hadj
    have hdw : G.degree w = 2 := (Finset.mem_filter.mp hw).2
    let x : ↥S := ⟨w, hdw⟩
    have hdeg := adjacent_high_component_degree_le_one G (tag x) (elem x) v hv hadj.symm
    have he : col w = true := (paint_fiber (tag x) (elem x)).trans (pin (tag x) (elem x) hdeg)
    have hne : G.degree v ≠ 2 := by omega
    simp [col, hne, he]
  have badOfDeficit (v : ↥(degreeTwoDeficits G col)) :
      let x : ↥S := ⟨v.1, (Finset.mem_filter.mp (Finset.mem_inter.mp v.property).2).2⟩
      elem x ∈ Bad (tag x) := by
    dsimp only
    let x : ↥S := ⟨v.1, (Finset.mem_filter.mp (Finset.mem_inter.mp v.property).2).2⟩
    by_contra hbad
    have hcross : crossesAt G (leafSet G) col v.1 =
        neighborsIn G (Finset.univ \ leafSet G) v.1 := by
      ext w
      simp only [crossesAt, Finset.mem_filter, and_iff_left_iff_imp]
      intro hmem
      obtain ⟨hw, hAdj⟩ := (mem_neighborsIn G _ _ _).mp hmem
      have hwL := (Finset.mem_sdiff.mp hw).2
      by_cases hw2 : G.degree w = 2
      · let y : ↥S := ⟨w, hw2⟩
        have hyc : y ∈ (tag x).supp :=
          (tag x).mem_supp_of_adj_mem_supp (elem x).property hAdj
        let y' : tag x := ⟨y, hyc⟩
        have he := proper (tag x) (elem x) y' hAdj hbad
        rw [← paint_fiber (tag x) (elem x), ← paint_fiber (tag x) y'] at he
        exact he
      · have hd1 : 1 ≤ G.degree w := by simpa [hδ] using G.minDegree_le_degree w
        have hne1 : G.degree w ≠ 1 := by simpa [leafSet] using hwL
        exact (leavePins w v.1 (by omega) (Finset.mem_inter.mp v.property).2 hAdj.symm).symm
    have hdef := (Finset.mem_filter.mp (Finset.mem_inter.mp v.property).1).2
    rw [hcross, original_degree_split] at hdef
    have htwo : G.degree v.1 = 2 := x.property
    omega
  let e (C : H.ConnectedComponent) : ↥(Bad C) ↪ ↥(endpts C) :=
    (embed_finsets_of_card _ _ (cnt C)).some
  let tagBad (v : ↥(degreeTwoDeficits G col)) :
      Σ C : H.ConnectedComponent, ↥(Bad C) :=
    let x : ↥S := ⟨v.1, (Finset.mem_filter.mp (Finset.mem_inter.mp v.property).2).2⟩
    ⟨tag x, ⟨elem x, badOfDeficit v⟩⟩
  have injTag : Function.Injective tagBad := by
    intro v w h
    exact Subtype.ext (congrArg (fun p : Σ C : H.ConnectedComponent, ↥(Bad C) =>
      originalVertex p.2.1) h)
  let code (p : Σ C : H.ConnectedComponent, ↥(Bad C)) :
      Σ C : H.ConnectedComponent, ↥(endpts C) :=
    ⟨p.1, e p.1 p.2⟩
  have injCode : Function.Injective code := by
    rintro ⟨C,x⟩ ⟨D,y⟩ h
    have hCD : C = D := congrArg Sigma.fst h
    subst D
    have he : e C x = e C y := by simpa only [code, Sigma.mk.inj_iff, true_and, heq_eq_eq] using h
    rw [(e C).injective he]
  let land (p : Σ C : H.ConnectedComponent, ↥(endpts C)) : ↥(degreeTwoCharges G) :=
    ⟨originalVertex p.2.1, Finset.mem_inter.mpr ⟨by
      have hg := (Finset.mem_filter.mp p.2.property).2
      rw [component_degree_eq] at hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.1.1.property⟩⟩⟩
  have injLand : Function.Injective land := by
    rintro ⟨C,x⟩ ⟨D,y⟩ h
    have hb : originalVertex x.1 = originalVertex y.1 := congrArg (fun z : ↥(degreeTwoCharges G) => z.1) h
    have hh : x.1.1 = y.1.1 := Subtype.ext hb
    have hCD : C = D := x.1.property.symm.trans ((congrArg tag hh).trans y.1.property)
    subst D
    have he : x = y := Subtype.ext (originalVertex_injective C hb)
    rw [he]
  refine ⟨col, leavePins, land ∘ code ∘ tagBad, ?_⟩
  exact injLand.comp (injCode.comp injTag)

theorem verified : Wowii.Spec.C392b.statement := by
  apply statement_of_leaf_certificates
  intro n G hn hG hδ
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact assemble_degreeTwo_certificate G hG hδ

end Wowii.Proofs.C392b
