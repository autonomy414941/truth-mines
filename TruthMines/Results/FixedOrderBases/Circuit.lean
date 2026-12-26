module

public import TruthMines.Results.FixedOrderBases.Components
public import TruthMines.Results.FixedOrderBases.Rado

/-! # A circuit of linear forms for a critical family -/

@[expose] public section

open Finset Submodule Module
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T I C : Type} [Fintype I] {h : ℕ} (e : I ↪ Fin h) (r : I)

section Forms
variable {G : Type} [AddCommGroup G]

/-- At the root subtract the sum of all indexed coordinates. -/
noncomputable def form (i : I) (x : Fin h → G) : G :=
  x (e i) - if i = r then ∑ j, x (e j) else 0

lemma form_sum (x : Fin h → G) : ∑ i, form e r i x = 0 := by
  simp [form, sum_sub_distrib]

lemma form_add (i : I) (x y : Fin h → G) :
    form e r i (x + y) = form e r i x + form e r i y := by
  unfold form
  simp only [Pi.add_apply, sum_add_distrib]
  split <;> abel

lemma form_smul {K : Type} [Ring K] [Module K G] (i : I) (k : K) (x : Fin h → G) :
    form e r i (k • x) = k • form e r i x := by
  simp only [form, Pi.smul_apply, smul_sub, smul_sum, apply_ite (k • ·), smul_zero]

end Forms

/-- Directions available for label l. -/
def allowed (P : I → Finset T) (l : T) : Submodule ℚ (Fin h → ℚ) where
  carrier := {x | ∀ i, l ∈ P i → form e r i x = 0}
  add_mem' {x y} hx hy i hi := by rw [form_add, hx i hi, hy i hi, add_zero]
  zero_mem' i _ := by simp [form]
  smul_mem' k x hx i hi := by rw [form_smul, hx i hi, smul_zero]

noncomputable def axis (a : Fin h) : Fin h → ℚ := Pi.single a 1

lemma form_axis (i j : I) :
    form e r i (axis (e j)) = (if i = j then 1 else 0) - if i = r then 1 else 0 := by
  simp [form, axis, Pi.single_apply, e.injective.eq_iff]

lemma root_mem (P : I → Finset T) (l : T) : axis (e r) ∈ allowed e r P l := by
  intro i _
  rw [form_axis, sub_self]

lemma extra_mem (P : I → Finset T) (l : T) (a : Fin h) (ha : ∀ i, e i ≠ a) :
    axis a ∈ allowed e r P l := by
  intro i _
  simp [form, axis, ha]

lemma join_mem (P : I → Finset T) (l : T) (i j : I) (hi : l ∉ P i) (hj : l ∉ P j) :
    axis (e i) - axis (e j) ∈ allowed e r P l := by
  intro k hk
  have hki : k ≠ i := fun he => hi (he ▸ hk)
  have hkj : k ≠ j := fun he => hj (he ▸ hk)
  have hf (x y : Fin h → ℚ) : form e r k (x - y) = form e r k x - form e r k y := by
    apply eq_sub_iff_add_eq.mpr
    rw [← form_add, sub_add_cancel]
  rw [hf, form_axis, form_axis, ite_eq_right hki, ite_eq_right hkj, sub_self]

/-- The subspace contains every unused axis and every difference within
a component. Adding one axis per non-root component spans the whole space. -/
theorem component_dim [Fintype C] (W : Submodule ℚ (Fin h → ℚ)) (f : I → C)
    (hs : Function.Surjective f) (hr : axis (e r) ∈ W)
    (ho : ∀ a, (∀ i, e i ≠ a) → axis a ∈ W)
    (he : ∀ i j, f i = f j → axis (e i) - axis (e j) ∈ W) :
    h ≤ finrank ℚ W + (Fintype.card C - 1) := by
  obtain ⟨g, hg⟩ := hs.hasRightInverse
  let S := (univ.erase (f r)).image fun c => axis (e (g c))
  let V := span ℚ (S : Set (Fin h → ℚ))
  have hV : finrank ℚ V ≤ Fintype.card C - 1 := by
    apply (finrank_span_finset_le_card S).trans
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_univ _), card_univ]
  have hw : W ⊔ V = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ (Fin h)).span_eq, span_le]
    rintro _ ⟨a, rfl⟩
    rw [Pi.basisFun_apply]
    change axis a ∈ W ⊔ V
    by_cases ha : ∃ i, e i = a
    · obtain ⟨i, rfl⟩ := ha
      by_cases hi : f i = f r
      · exact (show W ≤ W ⊔ V from le_sup_left) (by simpa using W.add_mem (he i r hi) hr)
      · have hv : axis (e (g (f i))) ∈ V :=
          subset_span (mem_image.mpr ⟨f i, mem_erase.mpr ⟨hi, mem_univ _⟩, rfl⟩)
        have hd := he i (g (f i)) (hg (f i)).symm
        exact mem_sup.mpr ⟨_, hd, _, hv, sub_add_cancel ..⟩
    · exact (show W ≤ W ⊔ V from le_sup_left) (ho a (not_exists.mp ha))
  have hu := finrank_add_le_finrank_add_finrank W V
  rw [hw, finrank_top, finrank_pi, Fintype.card_fin] at hu
  omega

/-- Identify two indices when the difference of their axes is already
available. This can only join more indices than the missing-label rule. -/
theorem circuit_room [Fintype T] {P : I → Finset T} (hp : Critical h P)
    (hstrong : 2 < Fintype.card I ∨ h < (core P univ).card + ∑ i, wt h P i) :
    Room h (allowed e r P) := by
  intro L hL
  rcases L.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
  · simp
  let W := L.sup (allowed e r P)
  let s : Setoid I :=
    { r := fun i j => axis (e i) - axis (e j) ∈ W
      iseqv := ⟨fun i => by simp, fun {i j} h => by simpa using W.neg_mem h,
        fun {i j k} h h' => by simpa using W.add_mem h h'⟩ }
  let f := Quotient.mk s
  have hs : Function.Surjective f := Quotient.mk_surjective
  let _ : Fintype (Quotient s) := Fintype.ofSurjective _ hs
  have ht (a) (ha : a ∈ L) : allowed e r P a ≤ W := Finset.le_sup ha
  have hd := component_dim e r W f hs (ht _ hl (root_mem e r P l))
    (fun a ha => ht _ hl (extra_mem e r P l a ha)) (fun _ _ h => Quotient.exact h)
  change _ ≤ finrank ℚ W
  by_cases hc : 2 ≤ Fintype.card (Quotient s)
  · have hh := component_count hp hstrong L f hc hs fun a ha i j hi hj =>
      Quotient.sound (ht a ha (join_mem e r P a i j hi hj))
    omega
  · omega

end TruthMines.Results.FixedOrderBases
