import Wowii.Spec.C434e

namespace Wowii.Proofs.C434e
open Classical Wowii.Spec.C434e

theorem replace_independent_domination {n : ℕ} (G : SimpleGraph (Fin n))
    (R D I : Finset (Fin n))
    (hD : independentDominatingOn G R D)
    (hI : independentDominatingOn G (R \ D) I) :
    ∃ X, independentDominatingOn G R X ∧
      X.card + (D.filter (fun d => ∃ y ∈ I, G.Adj d y)).card = D.card + I.card := by
  classical
  let J := D.filter fun d => ∃ y ∈ I, G.Adj d y
  have hJD : J ⊆ D := Finset.filter_subset _ _
  have hmemJ (d : Fin n) : d ∈ J ↔ d ∈ D ∧ ∃ y ∈ I, G.Adj d y :=
    Finset.mem_filter
  have hIR : I ⊆ R := hI.1.trans Finset.sdiff_subset
  have hInD (i : Fin n) (hi : i ∈ I) : i ∉ D := (Finset.mem_sdiff.mp (hI.1 hi)).2
  have hdis : Disjoint I (D \ J) := Finset.disjoint_left.mpr fun i hi hdi =>
    hInD i hi (Finset.mem_sdiff.mp hdi).1
  refine ⟨I ∪ (D \ J), ⟨Finset.union_subset hIR (Finset.sdiff_subset.trans hD.1), ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxi | hxd <;>
      rcases Finset.mem_union.mp hy with hyi | hyd
    · exact hI.2.1 x hxi y hyi hxy
    · obtain ⟨hyD, hyJ⟩ := Finset.mem_sdiff.mp hyd
      exact hyJ ((hmemJ y).mpr ⟨hyD, x, hxi, hxy.symm⟩)
    · obtain ⟨hxD, hxJ⟩ := Finset.mem_sdiff.mp hxd
      exact hxJ ((hmemJ x).mpr ⟨hxD, y, hyi, hxy⟩)
    · exact hD.2.1 x (Finset.mem_sdiff.mp hxd).1 y (Finset.mem_sdiff.mp hyd).1 hxy
  · intro x hx
    by_cases hxd : x ∈ D
    · by_cases hxj : x ∈ J
      · obtain ⟨y, hy, ha⟩ := ((hmemJ x).mp hxj).2
        exact Or.inr ⟨y, Finset.mem_union_left _ hy, ha⟩
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxd,hxj⟩))
    · rcases hI.2.2 x (Finset.mem_sdiff.mpr ⟨hx,hxd⟩) with hi | ⟨y, hy, ha⟩
      · exact Or.inl (Finset.mem_union_left _ hi)
      · exact Or.inr ⟨y, Finset.mem_union_left _ hy, ha⟩
  · change (I ∪ (D \ J)).card + J.card = D.card + I.card
    rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hJD]
    have hcard := Finset.card_le_card hJD
    omega

end Wowii.Proofs.C434e

namespace Wowii.Proofs.C434e
open Classical Wowii.Spec.C434e
theorem eccentricity_le_two_of_independent_outside {n : ℕ}
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (v : Fin n)
    (hneighbor : ∀ x, ∃ y, G.Adj x y)
    (hind : ∀ x ∈ outsideClosed G v, ∀ y ∈ outsideClosed G v, ¬G.Adj x y) :
    ecc G v ≤ 2 := by
  classical
  have mem_out (x : Fin n) : x ∈ outsideClosed G v ↔ v ≠ x ∧ ¬ G.Adj v x := by
    simp [outsideClosed, SimpleGraph.compl_adj]
  unfold ecc
  apply Finset.sup_le
  intro x _
  by_cases heq : v = x
  · subst x
    rw [SimpleGraph.dist_self]
    decide
  by_cases ha : G.Adj v x
  · rw [(G.dist_eq_one_iff_adj).2 ha]
    decide
  have hx : x ∈ outsideClosed G v := (mem_out x).2 ⟨heq, ha⟩
  obtain ⟨y, hy⟩ := hneighbor x
  have hny : y ∉ outsideClosed G v := fun hh => hind _ hx _ hh hy
  have hvy : v ≠ y := fun h => ha (h ▸ hy).symm
  have hvyA : G.Adj v y := by
    by_contra hno
    exact hny ((mem_out y).2 ⟨hvy,hno⟩)
  have ht : G.dist v x ≤ G.dist v y + G.dist y x := hG.dist_triangle
  rw [(G.dist_eq_one_iff_adj).2 hvyA, (G.dist_eq_one_iff_adj).2 hy.symm] at ht
  exact ht
end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem minLocalDegree_ge {n k : ℕ} (H : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (hne : W.Nonempty)
    (h : ∀ u ∈ W, k ≤ localDegree H W u) :
    k ≤ minLocalDegree H W := by
  unfold minLocalDegree
  rw [dif_pos hne]
  apply Finset.le_min'
  intro d hd
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hd
  exact h u hu

theorem find_low_degree {n : ℕ} (H : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (hne : W.Nonempty) :
    ∃ u ∈ W, localDegree H W u ≤ szekeresWilf H := by
  classical
  have hW : W ∈ (Finset.univ : Finset (Fin n)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hle : minLocalDegree H W ≤ szekeresWilf H := Finset.le_sup hW
  by_contra! h
  have hlo := minLocalDegree_ge H W hne (fun u hu => Nat.succ_le_of_lt (h u hu))
  omega

theorem clique_extra_degree {n k : ℕ} (H : SimpleGraph (Fin n))
    {J K : Finset (Fin n)} {u w : Fin n}
    (hK : K ⊆ J) (hu : u ∈ K) (hsize : K.card = k + 1)
    (hclique : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b)
    (hwJ : w ∈ J) (hwK : w ∉ K) (huw : H.Adj u w) :
    k + 1 ≤ localDegree H J u := by
  classical
  have hsub : insert w (K.erase u) ⊆ localNeighbors H J u := by
    intro x hx
    unfold localNeighbors
    apply Finset.mem_filter.mpr
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact ⟨hwJ,huw⟩
    · obtain ⟨hxu,hxK⟩ := Finset.mem_erase.mp h
      exact ⟨hK hxK,hclique u hu x hxK hxu.symm⟩
  have hn : w ∉ K.erase u := fun h => hwK (Finset.mem_of_mem_erase h)
  have hs := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hu, hsize] at hs
  unfold localDegree
  omega

/-- The three cover classes in the minimum-degree contradiction. -/
theorem extreme_core_obstruction {n : ℕ} (H : SimpleGraph (Fin n))
    (P Q A : Finset (Fin n)) (x z : Fin n)
    (hxQ : x ∈ Q) (hxP : x ∉ P)
    (hzP : z ∈ P) (hzQ : z ∉ Q)
    (hQcard : Q.card = szekeresWilf H + 1)
    (hQclique : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → H.Adj a b)
    (hPA : ∀ u ∈ P, u ∉ A →
      (∃ K : Finset (Fin n), K ⊆ P ∧ u ∈ K ∧ K.card = szekeresWilf H + 1 ∧
        (∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b)) ∧ H.Adj u x)
    (hAc : ∀ u ∈ A, ∃ (K : Finset (Fin n)) (w : Fin n),
      K ⊆ P ∧ u ∈ K ∧ K.card = szekeresWilf H + 1 ∧
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b) ∧ w ∈ P ∧ w ∉ K ∧ H.Adj u w)
    (hQz : ∀ u ∈ Q, u ∉ P → H.Adj u z) : False := by
  classical
  let J := P ∪ Q
  have hxJ : x ∈ J := Finset.mem_union_right _ hxQ
  have hlarge (u : Fin n) (hu : u ∈ J) : szekeresWilf H + 1 ≤ localDegree H J u := by
    by_cases huP : u ∈ P
    · by_cases huA : u ∈ A
      · obtain ⟨K,w,hKP,huK,hKc,hKcl,hwP,hwK,huw⟩ := hAc u huA
        exact clique_extra_degree H (fun v hv => Finset.mem_union_left _ (hKP hv))
          huK hKc hKcl (Finset.mem_union_left _ hwP) hwK huw
      · obtain ⟨⟨K,hKP,huK,hKc,hKcl⟩,hux⟩ := hPA u huP huA
        exact clique_extra_degree H (fun v hv => Finset.mem_union_left _ (hKP hv))
          huK hKc hKcl hxJ (fun h => hxP (hKP h)) hux
    · have huQ : u ∈ Q := (Finset.mem_union.mp hu).resolve_left huP
      exact clique_extra_degree H (fun v hv => Finset.mem_union_right _ hv)
        huQ hQcard hQclique (Finset.mem_union_left _ hzP) hzQ (hQz u huQ huP)
  obtain ⟨u,hu,hsmall⟩ := find_low_degree H J ⟨x,hxJ⟩
  have := hlarge u hu
  omega

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

def IsCliqueOn {n : ℕ} (H : SimpleGraph (Fin n)) (K : Finset (Fin n)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b

theorem clique_card_bound {n : ℕ} (H : SimpleGraph (Fin n)) (K : Finset (Fin n))
    (hK : IsCliqueOn H K) : K.card ≤ szekeresWilf H + 1 := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨u,hu,hlo⟩ := find_low_degree H K hne
    have hsub : K.erase u ⊆ localNeighbors H K u := by
      intro x hx
      obtain ⟨hne',hx⟩ := Finset.mem_erase.mp hx
      unfold localNeighbors
      exact Finset.mem_filter.mpr ⟨hx,hK u hu x hx hne'.symm⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at h
    change K.card - 1 ≤ localDegree H K u at h
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem full_clique_of_extreme {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hA : IsCliqueOn Gᶜ A) (hsize : indepDomNum G = szekeresWilf Gᶜ + 1) :
    ∃ K : Finset (Fin n), A ⊆ K ∧ IsCliqueOn Gᶜ K ∧ K.card = szekeresWilf Gᶜ + 1 := by
  classical
  let F := (Finset.univ : Finset (Fin n)).powerset.filter (fun K => A ⊆ K ∧ IsCliqueOn Gᶜ K)
  have hAF : A ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),fun _ h => h,hA⟩
  obtain ⟨K,hKF,hEq⟩ := Finset.exists_mem_eq_sup F ⟨A,hAF⟩ Finset.card
  obtain ⟨_,hAK,hK⟩ := Finset.mem_filter.mp hKF
  have hInd : ∀ x ∈ K, ∀ y ∈ K, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact (hK x hx y hy hxy.ne).2 hxy
  have hdom : ∀ x, x ∈ K ∨ ∃ y ∈ K, G.Adj x y := by
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · right
      by_contra! hn
      have hnew : IsCliqueOn Gᶜ (insert x K) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hea | ha
        · subst a
          rcases Finset.mem_insert.mp hb with heb | hb
          · subst b
            exact (hab rfl).elim
          · exact ⟨hab,hn b hb⟩
        · rcases Finset.mem_insert.mp hb with heb | hb
          · subst b
            exact ⟨hab,fun h => hn a ha h.symm⟩
          · exact hK a ha b hb hab
      have hm : insert x K ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),fun a ha => Finset.mem_insert_of_mem (hAK ha),hnew⟩
      have hlt : (insert x K).card ≤ F.sup Finset.card := Finset.le_sup hm
      rw [hEq, Finset.card_insert_of_notMem hx] at hlt
      omega
  have hn : indepDomNum G ≤ K.card := by
    unfold indepDomNum
    exact Nat.sInf_le ⟨K,⟨hInd,hdom⟩,rfl⟩
  have hu := clique_card_bound Gᶜ K hK
  exact ⟨K,hAK,hK,by omega⟩

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem far_ne {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (h : 3 ≤ G.dist a b) : a ≠ b := by
  rintro rfl
  rw [G.dist_self] at h
  omega

theorem far_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (h : 3 ≤ G.dist a b) : ¬ G.Adj a b := by
  intro hab
  have he := G.dist_eq_one_iff_adj.mpr hab
  omega

theorem far_no_common {n : ℕ} (G : SimpleGraph (Fin n)) {a b c : Fin n}
    (h : 3 ≤ G.dist a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  intro hbc
  have he := G.dist_le (SimpleGraph.Walk.cons hac (.cons hbc.symm .nil))
  simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil] at he
  omega

theorem exists_far_of_not_center {n : ℕ} (G : SimpleGraph (Fin n))
    (hr : radius G = 2) {a : Fin n} (ha : a ∉ center G) :
    ∃ z, 3 ≤ G.dist a z := by
  classical
  have hge : radius G ≤ ecc G a := by
    unfold radius
    exact Nat.sInf_le ⟨a,rfl⟩
  have hne : ecc G a ≠ radius G := by simpa [center] using ha
  have h3 : 3 ≤ ecc G a := by omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨a,Finset.mem_univ _⟩ (G.dist a)
  have he : G.dist a z = ecc G a := hz.symm
  exact ⟨z,he.symm ▸ h3⟩

def missesCenter {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  x ∉ center G ∧ ∀ a ∈ center G, ¬ G.Adj x a

theorem center_neighbor_containment {n : ℕ}
    (G : SimpleGraph (Fin n)) (x : Fin n)
    (hx : missesCenter G x)
    (hr : radius G = 2) (hi : indepDomNum G = szekeresWilf Gᶜ + 1)
    (hnbr : ∀ v : Fin n, ∃ w, G.Adj v w)
    {a : Fin n} (hxa : G.Adj x a) {z : Fin n} (haz : 3 ≤ G.dist a z) :
    ∀ y, G.Adj z y → G.Adj x y := by
  classical
  let H := Gᶜ
  let A : Finset (Fin n) := Finset.univ.filter (G.Adj x)
  let P : Finset (Fin n) := Finset.univ.filter fun u => u ∈ A ∨ ∃ a ∈ A, H.Adj a u
  have hAm (u : Fin n) : u ∈ A ↔ G.Adj x u := by simp [A]
  have hPm (u : Fin n) : u ∈ P ↔ u ∈ A ∨ ∃ a ∈ A, H.Adj a u := by simp [P]
  have hAs : A ⊆ P := fun u hu => (hPm u).mpr (Or.inl hu)
  have hnP (u : Fin n) (hu : u ∉ P) (b : Fin n) (hb : b ∈ A) : G.Adj b u := by
    have hna : u ∉ A := fun h => hu (hAs h)
    have hbu : b ≠ u := fun h => hna (h ▸ hb)
    by_contra hnot
    exact hu ((hPm u).mpr (Or.inr ⟨b,hb,⟨hbu,hnot⟩⟩))
  have hxP : x ∉ P := by
    intro h
    rcases (hPm x).mp h with h | ⟨b,hb,hbx⟩
    · exact G.loopless x ((hAm x).mp h)
    · exact hbx.2 ((hAm b).mp hb).symm
  have haA := (hAm a).mpr hxa
  have hzP : z ∈ P := (hPm z).mpr (Or.inr
    ⟨a,haA,⟨far_ne G haz,far_not_adj G haz⟩⟩)
  intro y hzy
  by_contra hxy
  have hyx : y ≠ x := by
    rintro rfl
    exact far_no_common G haz hxa.symm hzy
  have hxyH : H.Adj x y := ⟨hyx.symm,hxy⟩
  have hpair : IsCliqueOn H ({x,y} : Finset (Fin n)) := by
    intro u hu v hv huv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · contradiction
    · exact hxyH
    · exact hxyH.symm
    · contradiction
  obtain ⟨Q,hQp,hQc,hQk⟩ := full_clique_of_extreme G {x,y} hpair hi
  have hxQ : x ∈ Q := hQp (by simp)
  have hyQ : y ∈ Q := hQp (by simp)
  have hzQ : z ∉ Q := fun hz => (hQc z hz y hyQ hzy.ne).2 hzy
  apply extreme_core_obstruction H P Q A x z hxQ hxP hzP hzQ hQk hQc
  · intro u hu hua
    obtain ⟨b,hb,hbu⟩ := ((hPm u).mp hu).resolve_left hua
    have hc : IsCliqueOn H ({b,u} : Finset (Fin n)) := by
      intro s hs t ht hst
      simp only [Finset.mem_insert,Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · contradiction
      · exact hbu
      · exact hbu.symm
      · contradiction
    obtain ⟨K,hp,hc,hk⟩ := full_clique_of_extreme G {b,u} hc hi
    have hbK : b ∈ K := hp (by simp)
    have huK : u ∈ K := hp (by simp)
    refine ⟨⟨K,?_,huK,hk,hc⟩,?_⟩
    · intro t ht
      by_cases hbt : b = t
      · exact hAs (hbt ▸ hb)
      · exact (hPm t).mpr (Or.inr ⟨b,hb,hc b hbK t ht hbt⟩)
    · have hux : u ≠ x := fun h => hxP (h ▸ hu)
      exact ⟨hux,fun hx => hua ((hAm u).mpr hx.symm)⟩
  · intro u hu
    have hNotC : u ∉ center G := fun huC => hx.2 u huC ((hAm u).mp hu)
    obtain ⟨b,hub⟩ := exists_far_of_not_center G hr hNotC
    obtain ⟨t,hbt⟩ := hnbr b
    have hubH : H.Adj u b := ⟨far_ne G hub,far_not_adj G hub⟩
    have hutH : H.Adj u t := by
      refine ⟨?_,?_⟩
      · rintro rfl
        exact far_not_adj G hub hbt.symm
      · exact fun hut => far_no_common G hub hut hbt
    have hs : IsCliqueOn H ({u} : Finset (Fin n)) := by
      intro p hp q hq hh
      simp only [Finset.mem_singleton] at hp hq
      subst p
      subst q
      contradiction
    obtain ⟨K,hp,hc,hk⟩ := full_clique_of_extreme G {u} hs hi
    have huK : u ∈ K := hp (by simp)
    have hKP : K ⊆ P := by
      intro v hv
      by_cases huv : u = v
      · exact hAs (huv ▸ hu)
      · exact (hPm v).mpr (Or.inr ⟨u,hu,hc u huK v hv huv⟩)
    by_cases hb : b ∈ K
    · have ht : t ∉ K := fun ht => (hc b hb t ht hbt.ne).2 hbt
      exact ⟨K,t,hKP,huK,hk,hc,(hPm t).mpr (Or.inr ⟨u,hu,hutH⟩),ht,hutH⟩
    · exact ⟨K,b,hKP,huK,hk,hc,(hPm b).mpr (Or.inr ⟨u,hu,hubH⟩),hb,hubH⟩
  · intro u hu huP
    refine ⟨fun h => huP (h.symm ▸ hzP), ?_⟩
    exact fun huz => far_no_common G haz (hnP u huP a haA) huz.symm

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem center_dominates_of_extreme {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hr : radius G = 2)
    (hi : indepDomNum G = szekeresWilf Gᶜ + 1) :
    ∀ x, x ∈ center G ∨ ∃ a ∈ center G, G.Adj x a := by
  classical
  have hnbr (v : Fin n) : ∃ w, G.Adj v w := by
    have hge : radius G ≤ ecc G v := by
      unfold radius
      exact Nat.sInf_le ⟨v,rfl⟩
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨v,Finset.mem_univ _⟩ (G.dist v)
    have he : G.dist v z = ecc G v := hz.symm
    have hvz : v ≠ z := by
      rintro rfl
      rw [G.dist_self] at he
      omega
    obtain ⟨p⟩ := hG.preconnected v z
    obtain ⟨w,hw,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hvz p
    exact ⟨w,hw⟩
  by_contra! hbad
  let bad : Finset (Fin n) := Finset.univ.filter (missesCenter G)
  obtain ⟨x₀,hx₀,hx₀'⟩ := hbad
  have hm (x : Fin n) : x ∈ bad ↔ missesCenter G x := by simp [bad]
  have hne : bad.Nonempty := ⟨x₀,(hm x₀).mpr ⟨hx₀,hx₀'⟩⟩
  let d : Fin n → ℕ := localDegree G Finset.univ
  obtain ⟨x,hx,hxmin⟩ := Finset.exists_min_image bad d hne
  have hxmiss := (hm x).mp hx
  obtain ⟨a,hxa⟩ := hnbr x
  obtain ⟨z,haz⟩ := exists_far_of_not_center G hr (fun h => hxmiss.2 a h hxa)
  have hzC : z ∉ center G := by
    intro hz
    have hzE : ecc G z = radius G := by simpa [center] using hz
    have hle : G.dist z a ≤ ecc G z :=
      Finset.le_sup (f := G.dist z) (Finset.mem_univ a)
    rw [G.dist_comm] at hle
    omega
  have hinc := center_neighbor_containment G x hxmiss hr hi hnbr hxa haz
  have hzbad : z ∈ bad := (hm z).mpr ⟨hzC,fun b hb hzb => hxmiss.2 b hb (hinc b hzb)⟩
  have hsub : localNeighbors G Finset.univ z ⊂ localNeighbors G Finset.univ x := by
    classical
    rw [ssubset_iff_subset_ne]
    constructor
    · intro v hv
      have h : G.Adj z v := by simpa [localNeighbors] using hv
      simpa [localNeighbors] using hinc v h
    · intro he
      have ha : a ∈ localNeighbors G Finset.univ x := by simpa [localNeighbors] using hxa
      have ha' : a ∈ localNeighbors G Finset.univ z := he.symm ▸ ha
      exact far_not_adj G haz (G.symm (by simpa [localNeighbors] using ha'))
  have hlt : d z < d x := Finset.card_lt_card hsub
  exact (not_lt_of_ge (hxmin z hzbad)) hlt

theorem verified_extreme : extremeStatement := by
  intro n G hG hr hi
  classical
  have hd := center_dominates_of_extreme G hG hr hi
  obtain ⟨x⟩ := hG.nonempty
  have hne : (center G).Nonempty := by
    rcases hd x with h | ⟨a,ha,_⟩
    · exact ⟨x,h⟩
    · exact ⟨a,ha⟩
  unfold setEcc
  rw [dif_pos hne]
  apply Finset.sup_le
  intro v _
  rcases hd v with hv | ⟨a,ha,hva⟩
  · have hb := Finset.min'_le ((center G).image (G.dist v)) (G.dist v v)
      (Finset.mem_image_of_mem _ hv)
    simpa using (hb.trans (show G.dist v v ≤ 1 by rw [G.dist_self]; decide))
  · have hb := Finset.min'_le ((center G).image (G.dist v)) (G.dist v a)
      (Finset.mem_image_of_mem _ ha)
    exact hb.trans (by rw [G.dist_eq_one_iff_adj.mpr hva])

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem local_id_attained {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    ∃ D, independentDominatingOn G R D ∧ D.card = localID G R := by
  classical
  let F := R.powerset.filter fun S => ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b
  have he : (∅ : Finset (Fin n)) ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩
  obtain ⟨S,hSF,hSmax⟩ := Finset.exists_mem_eq_sup F ⟨_,he⟩ Finset.card
  have hSR := Finset.mem_powerset.mp (Finset.mem_filter.mp hSF).1
  have hInd := (Finset.mem_filter.mp hSF).2
  have hS : independentDominatingOn G R S := by
    refine ⟨hSR,hInd,?_⟩
    intro v hv
    by_cases hvS : v ∈ S
    · exact Or.inl hvS
    · right
      by_contra! hn
      have hi : (insert v S) ∈ F := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hSR),?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hea | ha
        · subst a
          rcases Finset.mem_insert.mp hb with heb | hb
          · subst b
            exact G.loopless v hab
          · exact hn b hb hab
        · rcases Finset.mem_insert.mp hb with heb | hb
          · subst b
            exact hn a ha hab.symm
          · exact hInd a ha b hb hab
      have hh : (insert v S).card ≤ F.sup Finset.card := Finset.le_sup hi
      rw [hSmax, Finset.card_insert_of_notMem hvS] at hh
      omega
  unfold localID
  have hn : {k : ℕ | ∃ D, independentDominatingOn G R D ∧ D.card = k}.Nonempty :=
    ⟨S.card,S,hS,rfl⟩
  exact Nat.sInf_mem hn

theorem indep_budget_for_vertex {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) :
    indepDomNum G + ((outsideClosed G v).card - localID G (outsideClosed G v))
      ≤ 1 + localDegree Gᶜ Finset.univ v := by
  classical
  let R := outsideClosed G v
  obtain ⟨D,hD,hcard⟩ := local_id_attained G R
  have hR (w : Fin n) : w ∈ R ↔ Gᶜ.Adj v w := by simp [R,outsideClosed]
  have hvD : v ∉ D := fun hv => Gᶜ.loopless v ((hR v).mp (hD.1 hv))
  have hIns : independentDominating G (insert v D) := by
    constructor
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hea | ha
      · subst a
        rcases Finset.mem_insert.mp hb with heb | hb
        · subst b
          exact G.loopless v hab
        · exact ((hR b).mp (hD.1 hb)).2 hab
      · rcases Finset.mem_insert.mp hb with heb | hb
        · subst b
          exact ((hR a).mp (hD.1 ha)).2 hab.symm
        · exact hD.2.1 a ha b hb hab
    · intro w
      by_cases hw : w ∈ R
      · rcases hD.2.2 w hw with h | ⟨u,hu,he⟩
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩
      · by_cases hwe : w = v
        · subst w
          exact Or.inl (Finset.mem_insert_self _ _)
        · by_cases he : G.Adj v w
          · exact Or.inr ⟨v,Finset.mem_insert_self _ _,he.symm⟩
          · exact (hw ((hR w).mpr ⟨fun h => hwe h.symm,he⟩)).elim
  have hmin : indepDomNum G ≤ (insert v D).card := by
    unfold indepDomNum
    exact Nat.sInf_le ⟨_,hIns,rfl⟩
  rw [Finset.card_insert_of_notMem hvD,hcard] at hmin
  have hle := Finset.card_le_card hD.1
  rw [hcard] at hle
  have hRdeg : localDegree Gᶜ Finset.univ v = R.card := by
    unfold localDegree
    congr 1
    ext x
    simp only [localNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, hR]
  rw [hRdeg]
  change indepDomNum G + (R.card - localID G R) ≤ 1 + R.card
  omega

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem radius_le_ecc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    radius G ≤ ecc G v := by
  unfold radius
  exact Nat.sInf_le ⟨v,rfl⟩

theorem setEcc_centers_le_rad {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) :
    setEcc G (center G) ≤ radius G := by
  classical
  obtain ⟨a⟩ := hG.nonempty
  have hR : (Set.range (ecc G)).Nonempty := ⟨ecc G a,a,rfl⟩
  have hm : radius G ∈ Set.range (ecc G) := Nat.sInf_mem hR
  obtain ⟨c,hc⟩ := hm
  have hc' : c ∈ center G := by simp [center,hc]
  have hne : (center G).Nonempty := ⟨c,hc'⟩
  unfold setEcc
  rw [dif_pos hne]
  apply Finset.sup_le
  intro u _
  have hle := Finset.min'_le ((center G).image (G.dist u)) (G.dist u c)
    (Finset.mem_image_of_mem _ hc')
  have hdc : G.dist u c ≤ ecc G c := by
    rw [G.dist_comm]
    exact Finset.le_sup (f := G.dist c) (Finset.mem_univ u)
  exact hle.trans (hdc.trans_eq hc)

theorem radius_bound_of_zero_slack {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 1 < n) (v : Fin n)
    (hz : (outsideClosed G v).card - localID G (outsideClosed G v) = 0) :
    radius G ≤ 2 := by
  classical
  obtain ⟨D,hD,hDc⟩ := local_id_attained G (outsideClosed G v)
  have hc := Finset.card_le_card hD.1
  have hEq : D = outsideClosed G v := by
    apply Finset.eq_of_subset_of_card_le hD.1
    omega
  have hI : ∀ x ∈ outsideClosed G v, ∀ y ∈ outsideClosed G v, ¬ G.Adj x y := by
    simpa only [hEq] using hD.2.1
  have hnbr (x : Fin n) : ∃ y, G.Adj x y := by
    obtain ⟨z,hz⟩ := Fintype.exists_ne_of_one_lt_card (by simpa using hn : 1 < Fintype.card (Fin n)) x
    obtain ⟨p⟩ := hG.preconnected x z
    obtain ⟨y,hy,_,_⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hz.symm p
    exact ⟨y,hy⟩
  exact (radius_le_ecc G v).trans (eccentricity_le_two_of_independent_outside G hG v hnbr hI)

def positiveSlackOnly : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → G.Connected → ∀ v,
    let R := outsideClosed G v
    let s := R.card - localID G R
    1 ≤ s → setEcc G (center G) ≤ s + 1

theorem main_of_positive_slack (hp : positiveSlackOnly) : statement := by
  intro n G hn hG
  classical
  obtain ⟨a⟩ := hG.nonempty
  obtain ⟨v,_,hv⟩ := find_low_degree Gᶜ Finset.univ ⟨a,Finset.mem_univ _⟩
  let s := (outsideClosed G v).card - localID G (outsideClosed G v)
  have hI : indepDomNum G + s ≤ szekeresWilf Gᶜ + 1 := by
    have h := indep_budget_for_vertex G v
    change indepDomNum G + s ≤ 1 + localDegree Gᶜ Finset.univ v at h
    omega
  by_cases hs : s = 0
  · have hr : radius G ≤ 2 := radius_bound_of_zero_slack G hG (by omega) v hs
    have hq := setEcc_centers_le_rad G hG
    by_cases hi : indepDomNum G = szekeresWilf Gᶜ + 1
    · by_cases hrad : radius G = 2
      · have h := verified_extreme n G hG hrad hi
        omega
      · omega
    · omega
  · have hpp := hp n G (by omega) hG v (show 1 ≤ s by omega)
    change setEcc G (center G) ≤ s + 1 at hpp
    omega

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem predecessor_star {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (v x : Fin n) (hx : x ≠ v) :
    ∃ y, G.Adj x y ∧ G.dist y v < G.dist x v ∧ (G.Adj v x → y = v) := by
  by_cases ha : G.Adj v x
  · refine ⟨v,ha.symm,?_,fun _ => rfl⟩
    rw [G.dist_self, G.dist_eq_one_iff_adj.mpr ha.symm]
    omega
  · obtain ⟨w,hw⟩ := hG.exists_walk_length_eq_dist x v
    obtain ⟨y,hy,p,he⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hx w
    rw [he, SimpleGraph.Walk.length_cons] at hw
    have hb := G.dist_le p
    exact ⟨y,hy,by omega,fun h => (ha h).elim⟩

theorem star_spans {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (v : Fin n) :
    ∃ T : SimpleGraph (Fin n), T ≤ G ∧ T.IsTree ∧ ∀ x, G.Adj v x → T.Adj v x := by
  classical
  let p : Fin n → Fin n := fun x => if hx : x = v then v
    else Classical.choose (predecessor_star G hG v x hx)
  have hp (x : Fin n) (hx : x ≠ v) :
      G.Adj x (p x) ∧ G.dist (p x) v < G.dist x v ∧ (G.Adj v x → p x = v) := by
    unfold p
    rw [dif_neg hx]
    exact Classical.choose_spec (predecessor_star G hG v x hx)
  let T : SimpleGraph (Fin n) := {
    Adj := fun x y => (x ≠ v ∧ p x = y) ∨ (y ≠ v ∧ p y = x)
    symm := fun {_ _} h => h.symm
    loopless := by
      intro x h
      rcases h with ⟨hx,he⟩ | ⟨hx,he⟩ <;>
        exact (hp x hx).1.ne he.symm }
  have htG : T ≤ G := by
    intro x y e
    rcases e with ⟨hx,he⟩ | ⟨hy,he⟩
    · exact he ▸ (hp x hx).1
    · exact (he ▸ (hp y hy).1).symm
  have hreach (k : ℕ) : ∀ x, G.dist x v = k → T.Reachable x v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx
      by_cases he : x = v
      · subst x
        exact SimpleGraph.Reachable.rfl
      · exact (show T.Adj x (p x) from Or.inl ⟨he,rfl⟩).reachable.trans
          (ih (G.dist (p x) v) (hx ▸ (hp x he).2.1) (p x) rfl)
  letI : Nonempty (Fin n) := ⟨v⟩
  have hConn : T.Connected := ⟨fun x y =>
    (hreach _ x rfl).trans (hreach _ y rfl).symm⟩
  have heUpper : T.edgeFinset.card + 1 ≤ n := by
    let X := (Finset.univ : Finset (Fin n)).erase v
    have hsub : T.edgeFinset ⊆ X.image (fun x => s(x,p x)) := by
      intro e
      refine Sym2.inductionOn e ?_
      intro x y he
      have hadj := T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases hadj with ⟨hx,hxy⟩ | ⟨hy,hyx⟩
      · exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩,by rw [hxy]⟩
      · exact Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨hy,Finset.mem_univ _⟩,by rw [hyx, Sym2.eq_swap]⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hx : X.card + 1 = n := by simpa [X] using
      (Finset.card_erase_add_one (Finset.mem_univ v))
    omega
  have heLower := hConn.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,Fintype.card_fin] at heLower
  refine ⟨T,htG,SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hConn,?_⟩,?_⟩
  · simp only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,Fintype.card_fin]
    omega
  · intro x hx
    exact Or.inr ⟨hx.ne.symm,(hp x hx.ne.symm).2.2 hx⟩

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
variable {V : Type*} {G : SimpleGraph V}
theorem prefix_dist (hG : G.Connected) {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) (i : ℕ) (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have ha := G.dist_le (p.take i)
  have hb := G.dist_le (p.drop i)
  rw [SimpleGraph.Walk.take_length, min_eq_left hi] at ha
  rw [SimpleGraph.Walk.drop_length] at hb
  have hc : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b :=
    hG.dist_triangle
  omega


theorem segment_dist_of_geodesic (hG : G.Connected) {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hpi := prefix_dist hG p hp i (hij.trans hj)
  have hpj := prefix_dist hG p hp j hj
  have htri : G.dist a (p.getVert j) ≤
      G.dist a (p.getVert i) + G.dist (p.getVert i) (p.getVert j) := hG.dist_triangle
  let w := (p.drop i).take (j - i)
  have hlen : w.length = j - i := by
    dsimp only [w]
    rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length, min_eq_left (by omega)]
  have he : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [SimpleGraph.Walk.drop_getVert, show i + (j-i) = j by omega]
  have hle := G.dist_le w
  change G.dist (p.getVert i) ((p.drop i).getVert (j - i)) ≤ w.length at hle
  rw [hlen, he] at hle
  omega

theorem star_walk_interval (hT : G.IsTree) (v : V) {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length)
    (hi : p.getVert i = v ∨ G.Adj v (p.getVert i))
    (hj' : p.getVert j = v ∨ G.Adj v (p.getVert j)) :
    j - i ≤ 2 ∧ ∀ k, i ≤ k → k ≤ j → p.getVert k = v ∨ G.Adj v (p.getVert k) := by
  have seg := segment_dist_of_geodesic hT.isConnected p hp i j hij hj
  have hvdist (u : V) (hu : u = v ∨ G.Adj v u) : G.dist v u ≤ 1 := by
    rcases hu with rfl | hu
    · rw [G.dist_self]; omega
    · rw [G.dist_eq_one_iff_adj.mpr hu]
  have hleft := hvdist _ hi
  have hright := hvdist _ hj'
  have htri : G.dist (p.getVert i) (p.getVert j) ≤
      G.dist (p.getVert i) v + G.dist v (p.getVert j) := hT.isConnected.dist_triangle
  have hcomm : G.dist (p.getVert i) v = G.dist v (p.getVert i) := G.dist_comm
  have hbnd : j - i ≤ 2 := by
    rw [hcomm,seg] at htri
    omega
  refine ⟨hbnd,?_⟩
  intro k hik hkj
  by_cases hki : k = i
  · exact hki.symm ▸ hi
  by_cases hkj' : k = j
  · exact hkj'.symm ▸ hj'
  have hk : k = i+1 := by omega
  have hji : j = i+2 := by omega
  have hdi : G.dist (p.getVert i) (p.getVert j) = 2 := by omega
  have hneq : p.getVert i ≠ p.getVert j := by
    intro he
    rw [he,G.dist_self] at hdi
    omega
  have hi' : G.Adj v (p.getVert i) := by
    rcases hi with he | ha
    · rw [he] at hdi
      omega
    · exact ha
  have hj'' : G.Adj v (p.getVert j) := by
    rcases hj' with he | ha
    · rw [he, hcomm] at hdi
      omega
    · exact ha
  have h1 : G.Adj (p.getVert i) (p.getVert k) := by
    rw [hk]
    exact p.adj_getVert_succ (by omega)
  have h2 : G.Adj (p.getVert k) (p.getVert j) := by
    rw [show j = k + 1 by omega]
    exact p.adj_getVert_succ (by omega)
  let p₁ : G.Walk (p.getVert i) (p.getVert j) := .cons h1 (.cons h2 .nil)
  let p₂ : G.Walk (p.getVert i) (p.getVert j) := .cons hi'.symm (.cons hj'' .nil)
  have hp₁ : p₁.IsPath := p₁.isPath_of_length_eq_dist (by simp [p₁,hdi])
  have hp₂ : p₂.IsPath := p₂.isPath_of_length_eq_dist (by simp [p₂,hdi])
  have he := congrArg Subtype.val (hT.IsAcyclic.path_unique ⟨p₁,hp₁⟩ ⟨p₂,hp₂⟩)
  have hv := congrArg (fun w : G.Walk (p.getVert i) (p.getVert j) => w.getVert 1) he
  exact Or.inl (by simpa [p₁,p₂] using hv)

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem cannot_cover_outside_with_extra {n : ℕ} (G : SimpleGraph (Fin n))
    (R D : Finset (Fin n)) (hD : independentDominatingOn G R D)
    (hm : D.card = localID G R)
    (f : Fin n → Fin n) (hfi : Set.InjOn f (↑(R \ D) : Set (Fin n)))
    (hf : ∀ u ∈ R \ D, f u ∈ D ∧ G.Adj (f u) u)
    {u d : Fin n} (hu : u ∈ R \ D) (hd : d ∈ D)
    (hdu : G.Adj d u) (hmiss : ∀ x ∈ R \ D, f x ≠ d) :
    False := by
  classical
  let U := R \ D
  let F := U.powerset.filter fun I => u ∈ I ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b
  have he : ({u} : Finset (Fin n)) ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu),by simp⟩
  obtain ⟨I,hIF,hmax⟩ := Finset.exists_mem_eq_sup F ⟨_,he⟩ Finset.card
  have hIU := Finset.mem_powerset.mp (Finset.mem_filter.mp hIF).1
  obtain ⟨huI,hIind⟩ := (Finset.mem_filter.mp hIF).2
  have hI : independentDominatingOn G U I := by
    refine ⟨hIU,hIind,?_⟩
    intro v hv
    by_cases hvI : v ∈ I
    · exact Or.inl hvI
    · right
      by_contra! hn
      have hi : insert v I ∈ F := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hIU),Finset.mem_insert_of_mem huI,?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hea | ha
        · subst a
          rcases Finset.mem_insert.mp hb with heb | hb
          · subst b
            exact G.loopless v hab
          · exact hn b hb hab
        · rcases Finset.mem_insert.mp hb with heb | hb
          · subst b
            exact hn a ha hab.symm
          · exact hIind a ha b hb hab
      have hh : (insert v I).card ≤ F.sup Finset.card := Finset.le_sup hi
      rw [hmax,Finset.card_insert_of_notMem hvI] at hh
      omega
  let J := D.filter (fun z => ∃ y ∈ I, G.Adj z y)
  have hsub : insert d (I.image f) ⊆ J := by
    intro x hx
    apply Finset.mem_filter.mpr
    rcases Finset.mem_insert.mp hx with he | he
    · subst x
      exact ⟨hd,u,huI,hdu⟩
    · obtain ⟨u',hu',rfl⟩ := Finset.mem_image.mp he
      exact ⟨(hf u' (hIU hu')).1,u',hu',(hf u' (hIU hu')).2⟩
  have hnot : d ∉ I.image f := by
    intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    exact hmiss x (hIU hx) he
  have hb := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn (fun _ hx _ hy => hfi (hIU hx) (hIU hy))] at hb
  obtain ⟨X,hX,hc⟩ := replace_independent_domination G R D I hD hI
  have hmin : localID G R ≤ X.card := by
    unfold localID
    exact Nat.sInf_le ⟨_,hX,rfl⟩
  change X.card + J.card = D.card + I.card at hc
  omega

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e

def noConsecutiveTrue : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => (a = false ∨ b = false) ∧ noConsecutiveTrue (b :: l)

def positiveWord : List Bool → Prop
  | [true] => True
  | true :: false :: l => positiveWord l
  | _ => False

theorem alternating_word_bound (l : List Bool) (h : noConsecutiveTrue l) :
    l.count true ≤ l.count false + 1 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => cases a <;> decide
  | cons_cons a b l ih1 ih2 =>
    have htail := (show (a = false ∨ b = false) ∧ noConsecutiveTrue (b :: l) from h).2
    cases a
    · have hh := ih2 b htail
      simpa [List.count_cons] using Nat.le_succ_of_le hh
    · have hb := (show (true = false ∨ b = false) ∧ noConsecutiveTrue (b :: l) from h).1.resolve_left (by decide)
      subst b
      have ht : noConsecutiveTrue l := by
        cases l with
        | nil => trivial
        | cons c m => exact htail.2
      have hh := ih1 ht
      simpa [List.count_cons] using hh

theorem alternating_word_saturation (l : List Bool) (h : noConsecutiveTrue l)
    (he : l.count true = l.count false + 1) : positiveWord l := by
  induction l using List.twoStepInduction with
  | nil => simp at he
  | singleton a => cases a <;> simp [positiveWord] at *
  | cons_cons a b l ih1 ih2 =>
    have ht := (show (a = false ∨ b = false) ∧ noConsecutiveTrue (b :: l) from h).2
    cases a
    · have hh := alternating_word_bound (b :: l) ht
      have he' : (b :: l).count true = (b :: l).count false + 1 + 1 := by
        simpa [List.count_cons] using he
      omega
    · have hb := (show (true = false ∨ b = false) ∧ noConsecutiveTrue (b :: l) from h).1.resolve_left (by decide)
      subst b
      have htail : noConsecutiveTrue l := by
        cases l with
        | nil => trivial
        | cons c m => exact ht.2
      have he' : l.count true = l.count false + 1 := by
        simp at he
        omega
      exact ih1 htail he'

end Wowii.Proofs.C434e

namespace Wowii.Proofs.C434e

theorem positiveWord_indices (l : List Bool) (h : positiveWord l) :
    l.length % 2 = 1 ∧ ∀ i (hi : i < l.length), l[i] = (i % 2 == 0) := by
  induction l using List.twoStepInduction with
  | nil => contradiction
  | singleton a =>
    cases a
    · contradiction
    · refine ⟨by decide,?_⟩
      intro i hi
      have he : i = 0 := by simpa using hi
      subst i
      rfl
  | cons_cons a b l ih1 ih2 =>
    cases a <;> cases b <;> try contradiction
    have ht : positiveWord l := h
    obtain ⟨hodd,hind⟩ := ih1 ht
    constructor
    · simp only [List.length_cons]
      omega
    · intro i hi
      rcases i with _ | i
      · rfl
      rcases i with _ | i
      · rfl
      simp only [List.length_cons] at hi
      have hi' : i < l.length := by omega
      have hm : (i + 1 + 1) % 2 = i % 2 := by omega
      simpa only [List.getElem_cons_succ, Nat.succ_eq_add_one, hm] using hind i hi'

theorem positiveWord_successor (l : List Bool) (h : positiveWord l)
    (i : ℕ) (hi : i < l.length) (hf : l[i] = false) :
    ∃ hs : i+1 < l.length, l[i+1] = true := by
  obtain ⟨ho,hi'⟩ := positiveWord_indices l h
  have hv := hi' i hi
  rw [hf] at hv
  have hm : i%2 = 1 := by
    by_cases h : i%2 = 0
    · simp [h] at hv
    · omega
  have hs : i+1 < l.length := by omega
  refine ⟨hs,?_⟩
  rw [hi' (i+1) hs]
  have hg : (i+1)%2 = 0 := by omega
  simp [hg]

end Wowii.Proofs.C434e

namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

noncomputable def blockWord {n : ℕ} (D : Finset (Fin n)) (w : ℕ → Fin n)
    (start len : ℕ) : List Bool := by
  classical
  exact List.ofFn (fun i : Fin len => decide (w (start+i.val) ∈ D))

theorem blockWord_length {n : ℕ} (D : Finset (Fin n)) (w : ℕ → Fin n) (j k : ℕ) :
    (blockWord D w j k).length = k := by simp [blockWord]

theorem blockWord_parity {n : ℕ} (D : Finset (Fin n)) (w : ℕ → Fin n) (j k : ℕ)
    (halt : positiveWord (blockWord D w j k)) :
    k % 2 = 1 ∧ ∀ i, i < k → (w (j+i) ∈ D ↔ i % 2 = 0) := by
  classical
  obtain ⟨ho,hh⟩ := positiveWord_indices _ halt
  have hlen := blockWord_length D w j k
  rw [hlen] at ho
  refine ⟨ho,?_⟩
  intro i hi
  have hac := hh i (by rw [hlen]; exact hi)
  have ht : decide (w (j+i) ∈ D) = (i % 2 == 0) := by
    simpa [blockWord] using hac
  constructor
  · intro hm
    simpa [hm] using ht.symm
  · intro hm
    exact of_decide_eq_true (by simpa [hm] using ht)

theorem no_two_saturated_blocks {n : ℕ} (G : SimpleGraph (Fin n))
    (R D : Finset (Fin n)) (hD : independentDominatingOn G R D)
    (hmin : D.card = localID G R) (hnon : 0 < R.card - D.card)
    (w : ℕ → Fin n) (l b r N : ℕ)
    (hlb : l ≤ b) (hbr : b+r ≤ N)
    (hwn : ∀ i j, i < N → j < N → w i = w j → i = j)
    (hR : ∀ i, i < l ∨ (b ≤ i ∧ i < b+r) → w i ∈ R)
    (hA : ∀ i, i+1 < N → G.Adj (w i) (w (i+1)))
    (hall : ∀ x ∈ R \ D, ∃ i, (i < l ∨ (b ≤ i ∧ i < b+r)) ∧ w i = x)
    (hleft : positiveWord (blockWord D w 0 l))
    (hright : positiveWord (blockWord D w b r)) : False := by
  classical
  obtain ⟨hlo,hld⟩ := blockWord_parity D w 0 l hleft
  simp only [Nat.zero_add] at hld
  obtain ⟨hro,hrd⟩ := blockWord_parity D w b r hright
  let U := R \ D
  let j : Fin n → ℕ := fun x => if hx : x ∈ U then Classical.choose (hall x hx) else 0
  have hj (x : Fin n) (hx : x ∈ U) :
      (j x < l ∨ (b ≤ j x ∧ j x < b+r)) ∧ w (j x) = x := by
    dsimp only [j]
    rw [dif_pos hx]
    exact Classical.choose_spec (hall x hx)
  have succ (x : Fin n) (hx : x ∈ U) :
      (j x + 1 < l ∨ (b ≤ j x ∧ j x + 1 < b+r)) ∧ w (j x + 1) ∈ D := by
    obtain ⟨hh,he⟩ := hj x hx
    have hxD := (Finset.mem_sdiff.mp hx).2
    rcases hh with hL | ⟨hB,hR'⟩
    · have hodd : j x % 2 = 1 := by
        by_contra! h
        exact hxD (he ▸ (hld _ hL).mpr (by omega))
      have hb : j x+1<l := by omega
      exact ⟨Or.inl hb,(hld _ hb).mpr (by omega)⟩
    · have hdec : b + (j x-b) = j x := by omega
      have hlt : j x-b < r := by omega
      have hodd : (j x-b)%2 = 1 := by
        by_contra! h
        have hu := (hrd _ hlt).mpr (show (j x-b)%2 = 0 by omega)
        rw [hdec,he] at hu
        exact hxD hu
      have hb : j x-b+1 < r := by omega
      have hu := (hrd _ hb).mpr (show (j x-b+1)%2 = 0 by omega)
      rw [← Nat.add_assoc,hdec] at hu
      exact ⟨Or.inr ⟨hB,by omega⟩,hu⟩
  let f : Fin n → Fin n := fun x => w (j x + 1)
  have hf (x : Fin n) (hx : x ∈ U) : f x ∈ D ∧ G.Adj (f x) x := by
    obtain ⟨hh,hD'⟩ := succ x hx
    have hN : j x + 1 < N := by rcases hh with hh | hh <;> omega
    have hadj := (hA _ hN).symm
    rw [(hj x hx).2] at hadj
    exact ⟨hD',hadj⟩
  have hfi : Set.InjOn f (↑U : Set (Fin n)) := by
    intro x hx y hy he
    obtain ⟨hx',_⟩ := succ x hx
    obtain ⟨hy',_⟩ := succ y hy
    have hi := hwn (j x+1) (j y+1)
      (by rcases hx' with hh | hh <;> omega)
      (by rcases hy' with hh | hh <;> omega) he
    have h : j x = j y := by omega
    exact (hj x hx).2.symm.trans (h ▸ (hj y hy).2)
  have hcard := Finset.card_sdiff_add_card_eq_card hD.1
  have hU : U.Nonempty := Finset.card_pos.mp (by change 0 < (R \ D).card; omega)
  obtain ⟨x,hx⟩ := hU
  obtain ⟨hh,he⟩ := hj x hx
  have hxD := (Finset.mem_sdiff.mp hx).2
  rcases hh with hL | ⟨hB,hR'⟩
  · have hbig : 1 < l := by
      by_contra! h
      have h0 : j x = 0 := by omega
      exact hxD (he ▸ (hld _ hL).mpr (by rw [h0]))
    have h0D := (hld 0 (by omega)).mpr (by decide : 0%2 = 0)
    have h1U : w 1 ∈ U := Finset.mem_sdiff.mpr
      ⟨hR 1 (Or.inl hbig),fun h => (by decide : ¬1%2=0) ((hld _ hbig).mp h)⟩
    refine cannot_cover_outside_with_extra G R D hD hmin f hfi hf h1U h0D ?_ ?_
    · exact hA 0 (by omega)
    · intro y hy he
      have hyN : j y+1<N := by rcases (succ y hy).1 with hy' | hy' <;> omega
      have := hwn (j y+1) 0 hyN (by omega) he
      omega
  · have hbig : 1 < r := by
      by_contra! h
      have hjb : j x = b := by omega
      have h0D := (hrd 0 (by omega)).mpr (by decide : 0%2=0)
      rw [Nat.add_zero,← hjb,he] at h0D
      exact hxD h0D
    have h0D := (hrd 0 (by omega)).mpr (by decide : 0%2=0)
    rw [Nat.add_zero] at h0D
    have h1U : w (b+1) ∈ U := Finset.mem_sdiff.mpr
      ⟨hR (b+1) (Or.inr ⟨by omega,by omega⟩),fun h => (by decide : ¬1%2=0) ((hrd _ hbig).mp h)⟩
    refine cannot_cover_outside_with_extra G R D hD hmin f hfi hf h1U h0D ?_ ?_
    · exact hA b (by omega)
    · intro y hy he
      have hh := (succ y hy).1
      have hyN : j y+1 < N := by rcases hh with hy' | hy' <;> omega
      have heq := hwn (j y+1) b hyN (by omega) he
      rcases hh with hy' | hy' <;> omega

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem noConsecutiveTrue_of_indices (l : List Bool)
    (h : ∀ i (hi : i+1 < l.length), ¬ (l[i]'(by omega) = true ∧ l[i+1] = true)) :
    noConsecutiveTrue l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b l =>
      have he := h 0 (by simp)
      have he' : a = false ∨ b = false := by
        cases a <;> cases b <;> simp
        exact he ⟨rfl,rfl⟩
      refine ⟨he',ih ?_⟩
      intro i hi
      have hlen : i+1+1 < (a::b::l).length := by simpa using hi
      exact h (i+1) hlen

noncomputable def blockList {n : ℕ} (w : ℕ → Fin n) (start len : ℕ) :
    List (Fin n) := List.ofFn (fun i : Fin len => w (start+i.val))

theorem blockList_mem {n : ℕ} (w : ℕ → Fin n) (start len : ℕ) (x : Fin n) :
    x ∈ blockList w start len ↔ ∃ i : ℕ, i < len ∧ w (start+i) = x := by
  unfold blockList
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.isLt,hi⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨⟨i,hi⟩,he⟩

theorem blockWord_false_filter {n : ℕ} (D : Finset (Fin n)) (w : ℕ → Fin n) (j k : ℕ) :
    (blockWord D w j k).count false = ((blockList w j k).filter (fun x => decide (x ∉ D))).length := by
  classical
  have h : blockWord D w j k = (blockList w j k).map (fun x => decide (x ∈ D)) := by
    simp [blockWord,blockList,List.map_ofFn,Function.comp_def]
  rw [h,List.count_eq_length_filter,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro x hx
  by_cases h : x ∈ D <;> simp [h]

theorem blockWord_balance (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b <;> simp <;> omega

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem isPath_len {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {u v : Fin n} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q,hq,hq'⟩ := ht.1.exists_path_of_dist u v
  exact ((ht.existsUnique_path u v).unique hp hq ▸ hq')

theorem dist_split {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {u v w : Fin n} {p : G.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support) :
    G.dist u w + G.dist w v = G.dist u v := by
  obtain ⟨a,b,ha,hb,he⟩ := hp.mem_support_iff_exists_append.mp hw
  rw [← isPath_len ht ha, ← isPath_len ht hb, ← isPath_len ht hp, he,
    SimpleGraph.Walk.length_append]

theorem path_coords {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b u v : Fin n} {p : G.Walk a b} (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    G.dist u v + G.dist a u = G.dist a v ∨
      G.dist u v + G.dist a v = G.dist a u := by
  obtain ⟨q,r,hq,hr,hqr⟩ := hp.mem_support_iff_exists_append.mp hu
  have hmem : v ∈ q.support ∨ v ∈ r.support := by
    rw [hqr, SimpleGraph.Walk.support_append, List.mem_append] at hv
    exact hv.imp id (List.mem_of_mem_tail)
  rcases hmem with hl | hr'
  · right
    have hh := dist_split ht hq hl
    rw [G.dist_comm (u := v) (v := u)] at hh
    omega
  · left
    have ha := dist_split ht hp hu
    have hb := dist_split ht hp hv
    have hc := dist_split ht hr hr'
    omega

theorem path_restrict {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b u v : Fin n} {p : G.Walk a b} (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support ⊆ p.support := by
  classical
  obtain ⟨q,r,hq,hr,hqr⟩ := hp.mem_support_iff_exists_append.mp hu
  have hqsub : q.support ⊆ p.support := by
    intro x hx
    rw [hqr, SimpleGraph.Walk.support_append]
    exact List.mem_append.mpr (Or.inl hx)
  have hrsub : r.support ⊆ p.support := by
    intro x hx
    rw [hqr, SimpleGraph.Walk.support_append]
    by_cases he : x = u
    · exact List.mem_append.mpr (Or.inl (he.symm ▸ q.end_mem_support))
    · exact List.mem_append.mpr (Or.inr (((r.mem_support_iff).mp hx).resolve_left he))
  have hmem : v ∈ q.support ∨ v ∈ r.support := by
    rw [hqr, SimpleGraph.Walk.support_append, List.mem_append] at hv
    exact hv.imp id (List.mem_of_mem_tail)
  rcases hmem with hl | hr'
  · have hv' : v ∈ q.reverse.support := by simpa using hl
    exact ⟨q.reverse.takeUntil v hv', hq.reverse.takeUntil hv',
      fun x hx => hqsub (by
        have hm := SimpleGraph.Walk.support_takeUntil_subset _ _ hx
        rw [SimpleGraph.Walk.support_reverse] at hm
        exact List.mem_reverse.mp hm)⟩
  · exact ⟨r.takeUntil v hr', hr.takeUntil hr',
      fun x hx => hrsub (SimpleGraph.Walk.support_takeUntil_subset _ _ hx)⟩

theorem point_proj {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath) (x : Fin n) :
    ∃ w ∈ p.support, ∀ y ∈ p.support, G.dist x y = G.dist x w + G.dist w y := by
  classical
  have hn : p.support.toFinset.Nonempty := ⟨a, by simp⟩
  obtain ⟨w,hw,hm⟩ := Finset.exists_min_image p.support.toFinset (G.dist x) hn
  have hw' : w ∈ p.support := by simpa using hw
  obtain ⟨q,hq,hqx⟩ := ht.1.exists_path_of_dist x w
  have hinter (y : Fin n) (hy : y ∈ p.support) (hyq : y ∈ q.support) : y = w := by
    by_contra hh
    have hmin := hm y (by simpa using hy)
    have ht' := dist_split ht hq hyq
    have hpos := ht.1.pos_dist_of_ne hh
    omega
  refine ⟨w,hw',?_⟩
  intro y hy
  obtain ⟨r,hr,hrsub⟩ := path_restrict hp hw' hy
  have hdis : q.support.Disjoint r.support.tail := by
    intro z hzq hzr
    have hwz : z = w := hinter z (hrsub (List.mem_of_mem_tail hzr)) hzq
    subst z
    have hnodup := hr.support_nodup
    have hcons : r.support = w :: r.support.tail := by
      cases r <;> rfl
    rw [hcons, List.nodup_cons] at hnodup
    exact hnodup.1 hzr
  have hpath : (q.append r).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    exact ⟨hq.support_nodup,hr.support_nodup.tail,fun a ha b hb he => hdis ha (he.symm ▸ hb)⟩
  rw [← isPath_len ht hpath, SimpleGraph.Walk.length_append, hqx, isPath_len ht hr]

theorem path_at {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath) (i : ℕ)
    (hi : i ≤ G.dist a b) :
    p.getVert i ∈ p.support ∧ G.dist a (p.getVert i) = i := by
  refine ⟨p.getVert_mem_support i, ?_⟩
  have hlen := isPath_len ht hp
  have htake : (p.take i).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.take_support_eq_support_take_succ]
    exact hp.support_nodup.take
  have ht' := isPath_len ht htake
  simpa [SimpleGraph.Walk.take_length, inf_eq_left.mpr (hlen ▸ hi)] using ht'.symm

theorem ecc_biggest {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath)
    (hab : ∀ u v, G.dist u v ≤ G.dist a b) (x : Fin n) :
    ecc G x = max (G.dist x a) (G.dist x b) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro y _
    obtain ⟨u,hu,hproj⟩ := point_proj ht hp x
    obtain ⟨v,hv,hy⟩ := point_proj ht hp y
    have hx1 := hproj a p.start_mem_support
    have hx2 := hproj b p.end_mem_support
    have hy1 := hy a p.start_mem_support
    have hy2 := hy b p.end_mem_support
    have hTa := hab y a
    have hTb := hab y b
    have hSu := dist_split ht hp hu
    have hSv := dist_split ht hp hv
    have h1 : G.dist x y ≤ G.dist x v + G.dist v y := ht.1.dist_triangle
    rw [hproj v hv, G.dist_comm (u := v) (v := y)] at h1
    rw [G.dist_comm (u := u) (v := a)] at hx1
    rw [G.dist_comm (u := v) (v := a)] at hy1
    rcases path_coords ht hp hu hv with hc | hc
    · exact (show G.dist x y ≤ G.dist x b by omega).trans (le_max_right _ _)
    · exact (show G.dist x y ≤ G.dist x a by omega).trans (le_max_left _ _)
  · apply max_le
    · exact Finset.le_sup (f := G.dist x) (Finset.mem_univ a)
    · exact Finset.le_sup (f := G.dist x) (Finset.mem_univ b)

theorem mid_structure {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.IsTree)
    {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath)
    (hab : ∀ u v, G.dist u v ≤ G.dist a b) :
    let h := G.dist a b / 2
    let l := p.getVert h
    let r := p.getVert (G.dist a b - h)
    ecc G l = G.dist a b - h ∧ ecc G r = G.dist a b - h ∧ ∀ u, min (G.dist u l) (G.dist u r) ≤ h := by
  classical
  dsimp only
  let D := G.dist a b
  let h := D / 2
  let l := p.getVert h
  let r := p.getVert (D - h)
  have hD : D = 2*h ∨ D = 2*h + 1 := by dsimp [h]; omega
  have hle : h ≤ D := by dsimp [h]; omega
  have hl : l ∈ p.support ∧ G.dist a l = h := path_at ht hp h (by exact hle)
  have hr : r ∈ p.support ∧ G.dist a r = D-h := path_at ht hp _ (Nat.sub_le _ _)
  have hbL : G.dist l b = D-h := by
    have hs := dist_split ht hp hl.1
    have hl' := hl.2
    change G.dist a l + G.dist l b = D at hs
    omega
  have hbR : G.dist r b = h := by
    have hs := dist_split ht hp hr.1
    have hr' := hr.2
    change G.dist a r + G.dist r b = D at hs
    omega
  have hlef : ecc G l = D-h := by
    rw [ecc_biggest ht hp hab, hbL, G.dist_comm (u := l) (v := a),hl.2]
    omega
  have hrig : ecc G r = D-h := by
    rw [ecc_biggest ht hp hab, hbR, G.dist_comm (u := r) (v := a),hr.2]
    omega
  refine ⟨hlef,hrig,?_⟩
  intro x
  obtain ⟨w,hw,hxw⟩ := point_proj ht hp x
  have hxa := hxw a p.start_mem_support
  have hxb := hxw b p.end_mem_support
  have hxl := hxw l hl.1
  have hxr := hxw r hr.1
  have hs := dist_split ht hp hw
  have hmaxa := hab x a
  have hmaxb := hab x b
  rw [G.dist_comm (u := w) (v := a)] at hxa
  change G.dist a w + G.dist w b = D at hs
  change G.dist x a ≤ D at hmaxa
  change G.dist x b ≤ D at hmaxb
  have hcoL := path_coords ht hp hw hl.1
  have hcoR := path_coords ht hp hw hr.1
  rw [hl.2] at hcoL
  rw [hr.2] at hcoR
  change min (G.dist x l) (G.dist x r) ≤ h
  omega

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem center_slack_of_tree_diameter {n s : ℕ} (G T : SimpleGraph (Fin n))
    (hTG : T ≤ G) (hG : G.Connected) (hT : T.IsTree)
    (hD : ∀ x y, T.dist x y ≤ 2*s+3) :
    setEcc G (center G) ≤ s + 1 := by
  classical
  obtain ⟨z⟩ := hT.isConnected.nonempty
  let e := ecc T
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨z,Finset.mem_univ _⟩ e
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨z,Finset.mem_univ _⟩ (T.dist a)
  have hd : ∀ x y, T.dist x y ≤ T.dist a b := by
    intro x y
    have h1 : T.dist x y ≤ e x := Finset.le_sup (f := T.dist x) (Finset.mem_univ y)
    have h2 : e x ≤ e a := by
      rw [← ha]
      exact Finset.le_sup (Finset.mem_univ x)
    exact h1.trans (h2.trans_eq hb)
  have hmono (x y : Fin n) : G.dist x y ≤ T.dist x y := by
    obtain ⟨w,hw⟩ := hT.isConnected.exists_walk_length_eq_dist x y
    simpa only [SimpleGraph.Walk.length_map, hw] using G.dist_le (w.mapLe hTG)
  have hME (v : Fin n) : ecc G v ≤ ecc T v := by
    apply Finset.sup_le
    intro y _
    exact (hmono v y).trans (Finset.le_sup (f := T.dist v) (Finset.mem_univ y))
  obtain ⟨p,hp,hlength⟩ := hT.isConnected.exists_path_of_dist a b
  obtain ⟨hL,hR,hpair⟩ := mid_structure hT hp hd
  let d := T.dist a b
  let h := d / 2
  let l := p.getVert h
  let r := p.getVert (d-h)
  change ecc T l = d-h at hL
  change ecc T r = d-h at hR
  change ∀ x, min (T.dist x l) (T.dist x r) ≤ h at hpair
  have hrad := (radius_le_ecc G l).trans (hME l)
  have hda : d ≤ 2*s+3 := hD a b
  by_cases hr : radius G ≤ s+1
  · exact (setEcc_centers_le_rad G hG).trans hr
  · have hdl : d = 2*s+3 := by
      dsimp [h] at *
      omega
    have hh : h = s+1 := by dsimp [h]; omega
    have hlc : l ∈ center G := by
      have hm := hME l
      have hl := radius_le_ecc G l
      have hh' : ecc G l = radius G := by omega
      simp [center,hh']
    have hrc : r ∈ center G := by
      have hm := hME r
      have hl := radius_le_ecc G r
      have hh' : ecc G r = radius G := by omega
      simp [center,hh']
    have hne : (center G).Nonempty := ⟨l,hlc⟩
    unfold setEcc
    rw [dif_pos hne]
    apply Finset.sup_le
    intro u _
    have h1 := Finset.min'_le ((center G).image (G.dist u)) (G.dist u l)
      (Finset.mem_image_of_mem _ hlc)
    have h2 := Finset.min'_le ((center G).image (G.dist u)) (G.dist u r)
      (Finset.mem_image_of_mem _ hrc)
    exact (le_min (h1.trans (hmono u l)) (h2.trans (hmono u r))).trans (hh ▸ hpair u)

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem outside_blocks_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (R D : Finset (Fin n)) (hD : independentDominatingOn G R D)
    (hm : D.card = localID G R) (hs : 0 < R.card - D.card)
    (w : ℕ → Fin n) (l b r N : ℕ)
    (hlb : l ≤ b) (hbr : b+r = N) (hgap : b-l ≤ 3)
    (hinj : ∀ i j, i < N → j < N → w i = w j → i=j)
    (hR : ∀ i, i < l ∨ (b ≤ i ∧ i < b+r) → w i ∈ R)
    (hA : ∀ i, i+1 < N → G.Adj (w i) (w (i+1))) :
    N ≤ 2*(R.card-D.card)+4 := by
  classical
  let L := blockList w 0 l
  let K := blockList w b r
  let Lb := blockWord D w 0 l
  let Kb := blockWord D w b r
  have nodup_block (j k : ℕ) (hj : j+k ≤ N) : (blockList w j k).Nodup := by
    unfold blockList
    apply List.nodup_ofFn.mpr
    intro a c h
    have hh := hinj (j+a.val) (j+c.val) (by have := a.isLt; omega)
      (by have := c.isLt; omega) h
    exact Fin.ext (by omega)
  have hnodup : (L++K).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_block 0 l (by omega),nodup_block b r (by omega),?_⟩
    intro x hx y hy he
    obtain ⟨i,hi,hi'⟩ := (blockList_mem w 0 l x).mp hx
    obtain ⟨j,hj,hj'⟩ := (blockList_mem w b r y).mp hy
    have heq : w i = w (b+j) := by simpa only [Nat.zero_add] using hi'.trans (he.trans hj'.symm)
    have := hinj i (b+j) (by omega) (by omega) heq
    omega
  let U := R \ D
  let F := (L++K).filter (fun x => decide (x ∉ D))
  have hf (x : Fin n) : x ∈ F ↔ x ∈ U ∧ (∃ i, (i < l ∨ (b ≤ i ∧ i < b+r)) ∧ w i = x) := by
    simp only [F,List.mem_filter,decide_eq_true_eq,List.mem_append,L,K,blockList_mem,U,Finset.mem_sdiff]
    constructor
    · rintro ⟨h,hno⟩
      rcases h with ⟨i,hi,he⟩ | ⟨i,hi,he⟩
      · simp only [Nat.zero_add] at he
        exact ⟨⟨he ▸ hR i (Or.inl hi),hno⟩,i,Or.inl hi,he⟩
      · exact ⟨⟨he ▸ hR (b+i) (Or.inr ⟨by omega,by omega⟩),hno⟩,b+i,Or.inr ⟨by omega,by omega⟩,he⟩
    · rintro ⟨⟨_,hno⟩,i,hh,he⟩
      refine ⟨?_,hno⟩
      rcases hh with hh | ⟨hh,hhi⟩
      · exact Or.inl ⟨i,hh,by simpa using he⟩
      · exact Or.inr ⟨i-b,by omega,by rwa [show b+(i-b)=i by omega]⟩
  have hFs : F.toFinset ⊆ U := fun x hx => ((hf x).mp (List.mem_toFinset.mp hx)).1
  have hcd : (F.toFinset).card = Lb.count false + Kb.count false := by
    rw [List.toFinset_card_of_nodup (hnodup.filter _)]
    rw [List.filter_append,List.length_append,← blockWord_false_filter D w 0 l,← blockWord_false_filter D w b r]
  have hco : Lb.count false + Kb.count false ≤ U.card := by
    rw [← hcd]
    exact Finset.card_le_card hFs
  have hU : U.card = R.card - D.card := Finset.card_sdiff_of_subset hD.1
  have hnWord (j k : ℕ) (hjk : j+k ≤ N) : noConsecutiveTrue (blockWord D w j k) := by
    apply noConsecutiveTrue_of_indices
    intro i hi hh
    have hlt : i+1 < k := by simpa [blockWord_length] using hi
    have hM : w (j+i) ∈ D ∧ w (j+(i+1)) ∈ D := by
      simpa [blockWord] using hh
    exact hD.2.1 _ hM.1 _ hM.2 (by
      rw [← Nat.add_assoc]
      exact hA _ (by omega))
  have hL := hnWord 0 l (by omega)
  have hK := hnWord b r (by omega)
  have hLc := alternating_word_bound Lb hL
  have hKc := alternating_word_bound Kb hK
  have hxL := blockWord_balance Lb
  have hxK := blockWord_balance Kb
  have llen : Lb.length = l := blockWord_length D w 0 l
  have klen : Kb.length = r := blockWord_length D w b r
  by_contra! hn
  have hls : Lb.count true = Lb.count false+1 := by omega
  have hks : Kb.count true = Kb.count false+1 := by omega
  have hcount : U.card ≤ F.toFinset.card := by omega
  have hEq : F.toFinset = U := Finset.eq_of_subset_of_card_le hFs hcount
  have hAll : ∀ x ∈ R \ D, ∃ i, (i < l ∨ (b ≤ i ∧ i < b+r)) ∧ w i=x := by
    intro x hx
    have hxF : x ∈ F.toFinset := hEq.symm ▸ hx
    exact ((hf x).mp (List.mem_toFinset.mp hxF)).2
  exact no_two_saturated_blocks G R D hD hm hs w l b r N hlb (by omega)
    hinj hR hA hAll (alternating_word_saturation Lb hL hls)
    (alternating_word_saturation Kb hK hks)

end Wowii.Proofs.C434e
namespace Wowii.Proofs.C434e
open Wowii.Spec.C434e

theorem positive_slack : positiveSlackOnly := by
  intro n G hn hG v
  dsimp only
  classical
  let R := outsideClosed G v
  let s := R.card - localID G R
  intro hpos
  change 1 ≤ s at hpos
  change setEcc G (center G) ≤ s+1
  obtain ⟨D,hD,hm⟩ := local_id_attained G R
  have hs : 0 < R.card - D.card := by rwa [hm]
  obtain ⟨T,hTG,hT,hstar⟩ := star_spans G hG v
  refine center_slack_of_tree_diameter G T hTG hG hT ?_
  intro x y
  obtain ⟨p,hp,hpLen⟩ := hT.isConnected.exists_path_of_dist x y
  let N := p.length + 1
  let w := p.getVert
  let B := (Finset.range N).filter (fun i => w i = v ∨ T.Adj v (w i))
  have hinj (i j : ℕ) (hi : i < N) (hj : j < N) (h : w i = w j) : i=j := by
    have hi' : i ≤ p.length := by dsimp [N] at hi; omega
    have hj' : j ≤ p.length := by dsimp [N] at hj; omega
    exact hp.getVert_injOn hi' hj' h
  have hA (i : ℕ) (hi : i+1 < N) : G.Adj (w i) (w (i+1)) := by
    apply hTG
    exact p.adj_getVert_succ (by dsimp [N] at hi; omega)
  have hR (i : ℕ) (hi : i < N) (hiB : i ∉ B) : w i ∈ R := by
    have notStar : ¬ (w i=v ∨ T.Adj v (w i)) := by
      intro h
      exact hiB (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩)
    change w i ∈ outsideClosed G v
    unfold outsideClosed
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨fun he => notStar (Or.inl he.symm),
      fun he => notStar (Or.inr (hstar _ he))⟩⟩
  have hnBound : N ≤ 2*s+4 := by
    by_cases hB : B.Nonempty
    · let l := B.min' hB
      let j := B.max' hB
      have hlB : l ∈ B := Finset.min'_mem B hB
      have hjB : j ∈ B := Finset.max'_mem B hB
      have hlj : l ≤ j := Finset.min'_le B j hjB
      have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hjB).1
      have hjP : j ≤ p.length := by dsimp [N] at hjN; omega
      have gaps := star_walk_interval hT v p hpLen l j hlj hjP
        (Finset.mem_filter.mp hlB).2 (Finset.mem_filter.mp hjB).2
      let b := j+1
      let r := N-b
      have hbN : b ≤ N := by dsimp [b]; omega
      have hbr : b+r=N := by dsimp [r]; omega
      have hgap : b-l ≤ 3 := by
        have hh := gaps.1
        dsimp [b]
        omega
      have hlb : l ≤ b := by dsimp [b]; omega
      have hout (i : ℕ) (hi : i < l ∨ (b ≤ i ∧ i < b+r)) : w i ∈ R := by
        have hN : i < N := by rcases hi with hi | hi <;> omega
        apply hR i hN
        intro hmem
        have hmin : l ≤ i := Finset.min'_le B i hmem
        have hmax : i ≤ j := Finset.le_max' B i hmem
        dsimp [b] at hi
        rcases hi with hi | hi <;> omega
      have hh := outside_blocks_bound G R D hD hm hs w l b r N hlb hbr hgap hinj hout hA
      rwa [hm] at hh
    · have he := Finset.not_nonempty_iff_eq_empty.mp hB
      have hout (i : ℕ) (hi : i < 0 ∨ (0 ≤ i ∧ i < 0 + N)) : w i ∈ R := by
        have hN : i < N := by rcases hi with hi | hi <;> omega
        exact hR i hN (by simp [he])
      have hh := outside_blocks_bound G R D hD hm hs w 0 0 N N (by omega) (by omega)
        (by omega) hinj hout hA
      rwa [hm] at hh
  dsimp [N] at hnBound
  omega

theorem verified : statement :=
  main_of_positive_slack positive_slack

theorem verified_slack : slackStatement := by
  intro n G hn hG v
  dsimp only
  refine ⟨positive_slack n G hn hG v,?_⟩
  intro hz
  by_cases hn' : 1 < n
  · exact radius_bound_of_zero_slack G hG hn' v hz
  · have hcard : Fintype.card (Fin n) = 1 := by simpa using (show n=1 by omega)
    have hv (u : Fin n) : u = v := by
      have hsingle : Subsingleton (Fin n) := (Fintype.card_le_one_iff_subsingleton).mp (by omega)
      exact hsingle.elim _ _
    apply (radius_le_ecc G v).trans
    apply Finset.sup_le
    intro u _
    rw [hv u, G.dist_self]
    omega

end Wowii.Proofs.C434e
