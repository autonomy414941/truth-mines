module

public import TruthMines.Results.GraphReconstruction.Counting

/-!
# Counting placements in the vertex deck

A placement remembers the image set of the retained vertices and only the
images of the anchors individually. This avoids a factorial loss from the
vertices that the anchors do not distinguish. Each remaining position has
a disjoint set of possible images, selected by its adjacency to the anchors.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {V : Type*}

/-- Two graphs agree on edges within D. -/
def Agree (K J : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, K.Adj x y ↔ J.Adj x y

/-- Two graphs agree on every edge incident to an anchor. -/
def Anchored (K J : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y, K.Adj x y ↔ J.Adj x y

/-- The anchor signatures are distinct on C. -/
def Separates (K : SimpleGraph V) (A C : Finset V) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, (∀ a ∈ A, K.Adj a i ↔ K.Adj a j) → i = j

/-- A pattern that can be labelled in the host, with all retained edges and
all signatures prescribed. Edges between unretained vertices are free. -/
def Extends (K J : SimpleGraph V) (A D : Finset V) : Prop :=
  ∃ e : Equiv.Perm V, Agree K (J.comap e) D ∧ Anchored K (J.comap e) A

/-- Averages of products after excluding one point from disjoint sets. -/
private theorem sum_erase_prod {ι : Type*} (U : Finset V) (S : Finset ι) (q : ι → Finset V)
    (hU : ∀ i ∈ S, q i ⊆ U) (hd : (S : Set ι).PairwiseDisjoint q) :
    (∑ v ∈ U, ∏ i ∈ S, (((q i).erase v).card : ℤ)) =
      (U.card - (S.card : ℤ)) * ∏ i ∈ S, ((q i).card : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hsub : S ⊆ insert i S := subset_insert i S
    have hu := hU i (mem_insert_self i S)
    have hsum := ih (fun j hj => hU j (hsub hj))
      (fun _ hx _ hy hne => hd (hsub hx) (hsub hy) hne)
    have hsingle (v : V) :
        (∏ j ∈ insert i S, (((q j).erase v).card : ℤ)) =
          (q i).card * (∏ j ∈ S, (((q j).erase v).card : ℤ)) -
            if v ∈ q i then ∏ j ∈ S, ((q j).card : ℤ) else 0 := by
      rw [prod_insert hi]
      by_cases hv : v ∈ q i
      · have he : (∏ j ∈ S, (((q j).erase v).card : ℤ)) =
            ∏ j ∈ S, ((q j).card : ℤ) := by
          refine prod_congr rfl fun j hj => ?_
          have hij : i ≠ j := by rintro rfl; exact hi hj
          rw [erase_eq_of_notMem (disjoint_left.mp
            (hd (mem_insert_self i S) (hsub hj) hij) hv)]
        rw [ite_eq_left hv, he]
        have hcard : (((q i).erase v).card : ℤ) + 1 = (q i).card := by
          exact_mod_cast card_erase_add_one hv
        rw [← hcard]
        ring
      · rw [ite_eq_right hv, sub_zero, erase_eq_of_notMem hv]
    simp_rw [hsingle]
    rw [sum_sub_distrib, ← mul_sum, hsum, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hu, sum_const, nsmul_eq_mul, card_insert_of_notMem hi, prod_insert hi]
    push_cast
    ring

namespace Placement

variable [Fintype V] {A D : Finset V} {K J L : SimpleGraph V}

/-- Every possible placement is stored once, independently of how many
bijections give the same image set and the same map on A. -/
def all (K J : SimpleGraph V) (A D : Finset V) : Finset (Finset V × (A → V)) :=
  ((univ.powersetCard D.card) ×ˢ univ).filter fun p =>
    ∃ e : Equiv.Perm V, D.map e.toEmbedding = p.1 ∧ (∀ a : A, e a = p.2 a) ∧
      Agree K (J.comap e) D

theorem mem_all {p : Finset V × (A → V)} :
    p ∈ all K J A D ↔ ∃ e : Equiv.Perm V, D.map e.toEmbedding = p.1 ∧
      (∀ a : A, e a = p.2 a) ∧ Agree K (J.comap e) D := by
  rw [all, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨e, he, _⟩ := h
  simp [← he]

theorem card_fst {p : Finset V × (A → V)} (hp : p ∈ all K J A D) : p.1.card = D.card := by
  obtain ⟨_, he, _⟩ := mem_all.mp hp
  rw [← he, card_map]

theorem card_all (K J : SimpleGraph V) (A D : Finset V) :
    (all K J A D).card ≤ (Fintype.card V).choose D.card * (Fintype.card V) ^ A.card := by
  unfold all
  refine le_trans (card_filter_le _ _) ?_
  simp [card_powersetCard]

/-- Images available outside the retained set for a single position. -/
def choices (K J : SimpleGraph V) {A : Finset V} (p : Finset V × (A → V)) (i : V) :
    Finset V :=
  p.1ᶜ.filter fun v => ∀ a : A, K.Adj a i ↔ J.Adj (p.2 a) v

theorem mem_choices {p : Finset V × (A → V)} {i v : V} :
    v ∈ choices K J p i ↔ v ∉ p.1 ∧ ∀ a : A, K.Adj a i ↔ J.Adj (p.2 a) v := by
  simp only [choices, mem_filter, mem_compl]

theorem disjoint {C : Finset V} (h : Separates K A C) (J : SimpleGraph V)
    (p : Finset V × (A → V)) : (C : Set V).PairwiseDisjoint (choices K J p) := by
  intro i hi j hj hij
  refine disjoint_left.mpr fun _ hvi hvj => hij (h i hi j hj fun a ha => ?_)
  exact ((mem_choices.mp hvi).2 ⟨a, ha⟩).trans ((mem_choices.mp hvj).2 ⟨a, ha⟩).symm

theorem sum_choices (h : Separates K A Dᶜ) (p : Finset V × (A → V))
    (hp : p ∈ all K J A D) : ∑ i ∈ Dᶜ, (choices K J p i).card ≤ Dᶜ.card := by
  rw [← card_biUnion (disjoint h J p)]
  refine le_trans (card_le_card (t := p.1ᶜ) ?_) ?_
  · intro v hv
    obtain ⟨_, _, hi⟩ := mem_biUnion.mp hv
    exact mem_compl.mpr (mem_choices.mp hi).1
  · rw [card_compl, card_fst hp, card_compl]

/-- All moments of the possible image counts, including the full product. -/
def count (K J : SimpleGraph V) (A D S : Finset V) : ℤ :=
  moment (all K J A D) (fun p i => (choices K J p i).card) S

/-- The same sum taken in a card of the host. -/
def cardCount (K J : SimpleGraph V) (A D S : Finset V) (v : V) : ℤ :=
  ∑ p ∈ all K J A D with v ∉ p.1, ∏ i ∈ S, (((choices K J p i).erase v).card : ℤ)

theorem sum_cardCount {S : Finset V} (h : Separates K A S) (J : SimpleGraph V) (D : Finset V) :
    ∑ v, cardCount K J A D S v = ((Dᶜ.card : ℤ) - S.card) * count K J A D S := by
  unfold cardCount count moment
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, show univ.filter (fun v => v ∉ p.1) = p.1ᶜ by ext; simp]
  rw [sum_erase_prod _ _ (choices K J p)
    (fun _ _ => filter_subset _ _) (disjoint h J p)]
  rw [card_compl, card_compl, card_fst hp]

/-- Transport the retained image set and the individual anchor images. -/
private def transport (f : Equiv.Perm V) (p : Finset V × (A → V)) : Finset V × (A → V) :=
  (p.1.map f.toEmbedding, fun a => f (p.2 a))

omit [Fintype V] in
private theorem untransport (f : Equiv.Perm V) (p : Finset V × (A → V)) :
    transport f.symm (transport f p) = p := by
  apply Prod.ext
  · ext
    simp only [transport, mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  · funext
    simp [transport]

private theorem transport_mem {v : V} {f : Equiv.Perm V} (hv : f v = v)
    (hf : ∀ x, x ≠ v → ∀ y, y ≠ v → (L.Adj (f x) (f y) ↔ J.Adj x y))
    (p : Finset V × (A → V)) (hp : p ∈ (all K J A D).filter (fun p => v ∉ p.1)) :
    transport f p ∈ (all K L A D).filter (fun p => v ∉ p.1) := by
  obtain ⟨hp, hnot⟩ := mem_filter.mp hp
  have hvs : f.symm v = v := f.symm_apply_eq.mpr hv.symm
  obtain ⟨e, he, ha, hag⟩ := mem_all.mp hp
  have hne (x : V) (hx : x ∈ D) : e x ≠ v := by
    intro h
    apply hnot
    rw [← he, ← h, mem_map_equiv, Equiv.symm_apply_apply]
    exact hx
  refine mem_filter.mpr ⟨mem_all.mpr ⟨e.trans f, ?_, ?_, ?_⟩, ?_⟩
  · simp only [transport, ← he, Finset.map_map]
    rfl
  · intro a
    simp [transport, ha]
  · intro x hx y hy
    exact (hag x hx y hy).trans (hf _ (hne x hx) _ (hne y hy)).symm
  · simpa only [transport, mem_map_equiv, hvs] using hnot

private theorem transport_choices {v : V} {f : Equiv.Perm V} (hv : f v = v)
    (hf : ∀ x, x ≠ v → ∀ y, y ≠ v → (L.Adj (f x) (f y) ↔ J.Adj x y))
    (hAD : A ⊆ D) (p : Finset V × (A → V))
    (hp : p ∈ (all K J A D).filter (fun p => v ∉ p.1)) (i : V) :
    ((choices K J p i).erase v).map f.toEmbedding = (choices K L (transport f p) i).erase v := by
  obtain ⟨hp, hnot⟩ := mem_filter.mp hp
  obtain ⟨e, he, ha, _⟩ := mem_all.mp hp
  have hne (a : A) : p.2 a ≠ v := by
    intro h
    apply hnot
    rw [← he, ← h, ← ha, mem_map_equiv, Equiv.symm_apply_apply]
    exact hAD a.property
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  have heq : f x = v ↔ x = v := by rw [← hv, f.injective.eq_iff, hv]
  simp only [mem_map_equiv, Equiv.symm_apply_apply, mem_erase, Ne, heq, mem_choices, transport]
  by_cases hx : x = v
  · simp [hx]
  simp only [hf _ (hne _) _ hx]

theorem cardCount_eq (hm : Matched J L) (K : SimpleGraph V) (hAD : A ⊆ D)
    (S : Finset V) (v : V) : cardCount K J A D S v = cardCount K L A D S v := by
  obtain ⟨f, hv, hf⟩ := hm v
  have hvs : f.symm v = v := f.symm_apply_eq.mpr hv.symm
  have hfs (x : V) (hx : x ≠ v) (y : V) (hy : y ≠ v) :
      J.Adj (f.symm x) (f.symm y) ↔ L.Adj x y := by
    have hne (z : V) (hz : z ≠ v) : f.symm z ≠ v := by
      rwa [Ne, f.symm_apply_eq, hv]
    simpa only [Equiv.apply_symm_apply] using (hf _ (hne x hx) _ (hne y hy)).symm
  unfold cardCount
  refine sum_bij' (fun p _ => transport f p) (fun p _ => transport f.symm p)
    (transport_mem hv hf) (transport_mem hvs hfs)
    (fun p _ => untransport f p) (fun p _ => untransport f.symm p) ?_
  intro p hp
  refine prod_congr rfl fun i _ => ?_
  rw [← transport_choices hv hf hAD p hp, card_map]

theorem count_eq (hm : Matched J L) (hAD : A ⊆ D) (hs : Separates K A Dᶜ)
    (hsmall : 12 * (1 + A.card * bits (Fintype.card V) + 5 * D.card) ≤ Dᶜ.card) :
    count K J A D Dᶜ = count K L A D Dᶜ := by
  refine moment_eq (sum_choices hs) (sum_choices hs) ?_ ?_
  · rw [card_compl] at *
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (placement_bound (card_le_univ D) hsmall)
    rw [two_mul]
    exact Nat.add_le_add (card_all _ _ _ _) (card_all _ _ _ _)
  · intro S hS
    have hsub : S ⊆ Dᶜ := hS.1
    have hs' : Separates K A S := fun i hi j hj => hs i (hsub hi) j (hsub hj)
    have hlt : (S.card : ℤ) < Dᶜ.card := by exact_mod_cast card_lt_card hS
    have he := sum_congr (s₁ := univ) rfl (fun v _ => cardCount_eq hm K hAD S v)
    rw [sum_cardCount hs', sum_cardCount hs'] at he
    exact mul_left_cancel₀ (sub_ne_zero.mpr hlt.ne') he

/-- A nonzero full product supplies one unused vertex of each prescribed
signature. Pairwise disjointness makes these choices a bijection. -/
theorem extends_iff (hAD : A ⊆ D) (hs : Separates K A Dᶜ) :
    Extends K J A D ↔ 0 < count K J A D Dᶜ := by
  constructor
  · rintro ⟨e, he, ha⟩
    let p : Finset V × (A → V) := (D.map e.toEmbedding, fun a => e a)
    refine sum_pos' (fun _ _ => prod_nonneg fun _ _ => Int.natCast_nonneg _) ?_
    refine ⟨p, mem_all.mpr ⟨e, rfl, fun _ => rfl, he⟩, prod_pos fun i hi => ?_⟩
    have hmem : e i ∈ choices K J p i := by
      refine mem_choices.mpr ⟨?_, fun a => ha a a.property i⟩
      simpa only [p, mem_map_equiv, Equiv.symm_apply_apply] using mem_compl.mp hi
    exact_mod_cast card_pos.mpr ⟨_, hmem⟩
  · intro hn
    obtain ⟨p, hp, hnz⟩ := exists_ne_zero_of_sum_ne_zero hn.ne'
    obtain ⟨e, he, ha, hag⟩ := mem_all.mp hp
    have hx : ∀ i : V, ∃ v, i ∈ Dᶜ → v ∈ choices K J p i := by
      intro i
      by_cases hi : i ∈ Dᶜ
      · have ht := prod_ne_zero_iff.mp hnz i hi
        have hne : (choices K J p i).card ≠ 0 := by exact_mod_cast ht
        obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        exact ⟨v, fun _ => hv⟩
      · exact ⟨i, fun h => (hi h).elim⟩
    choose x hx using hx
    let f : V → V := fun i => if i ∈ D then e i else x i
    have hin (i : V) (hi : i ∈ D) : f i = e i := ite_eq_left hi
    have hout (i : V) (hi : i ∉ D) : f i ∈ choices K J p i := by
      simpa only [f, ite_eq_right hi] using hx i (mem_compl.mpr hi)
    have hmem (i : V) : f i ∈ p.1 ↔ i ∈ D := by
      by_cases hi : i ∈ D
      · rw [hin i hi, ← he, mem_map_equiv, Equiv.symm_apply_apply]
      · exact iff_of_false (mem_choices.mp (hout i hi)).1 hi
    have hf : Function.Injective f := by
      intro i j hij
      have hiff : i ∈ D ↔ j ∈ D := by rw [← hmem i, ← hmem j, hij]
      by_cases hi : i ∈ D
      · rw [hin i hi, hin j (hiff.mp hi)] at hij
        exact e.injective hij
      · by_contra hne
        have hj := mt hiff.mpr hi
        have hd := disjoint hs J p (mem_compl.mpr hi) (mem_compl.mpr hj) hne
        exact disjoint_left.mp hd (hout i hi) (hij.symm ▸ hout j hj : f i ∈ choices K J p j)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_, ?_⟩
    · intro i hi j hj
      change K.Adj i j ↔ J.Adj (f i) (f j)
      rw [hin i hi, hin j hj]
      exact hag i hi j hj
    · intro a ha' i
      change K.Adj a i ↔ J.Adj (f a) (f i)
      rw [hin a (hAD ha')]
      by_cases hi : i ∈ D
      · rw [hin i hi]
        exact hag a (hAD ha') i hi
      · rw [show e a = p.2 ⟨a, ha'⟩ from ha ⟨a, ha'⟩]
        exact (mem_choices.mp (hout i hi)).2 ⟨a, ha'⟩

end Placement

/-- The deck determines whether the retained graph with all its anchor
signatures can be realized on the whole vertex set. -/
theorem Matched.extends_iff [Fintype V] {K J L : SimpleGraph V} {A D : Finset V}
    (hm : Matched J L) (hAD : A ⊆ D) (hs : Separates K A Dᶜ)
    (hsmall : 12 * (1 + A.card * bits (Fintype.card V) + 5 * D.card) ≤ Dᶜ.card) :
    Extends K J A D ↔ Extends K L A D := by
  rw [Placement.extends_iff hAD hs, Placement.extends_iff hAD hs,
    Placement.count_eq hm hAD hs hsmall]

end TruthMines.Results.GraphReconstruction
