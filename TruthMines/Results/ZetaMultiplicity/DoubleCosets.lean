module

public import TruthMines.Results.ZetaMultiplicity.Elementary
import all TruthMines.Results.ZetaMultiplicity.Elementary
public import TruthMines.Results.ZetaMultiplicity.TraceZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Four possible off-diagonal products in a proper overgroup

Left and right diagonal multiplication preserve the product of the
off-diagonal entries. The Weyl element acts on that statistic by
x ↦ −1 − x. In a proper overgroup it suffices to compare one matrix
outside the normalizer to each of its translates.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

section

variable {H : Subgroup SL(2,F)} (hD : dihedral F ≤ H)
include hD

variable [Fintype F] (hq : Fintype.card F % 4 = 3)
include hq

private theorem full_of_translation {b : F} (hb : b ≠ 0) (ht : upper 1 b ∈ H) : H = ⊤ := by
  have hs (x : F) : upper 1 (x^2 * b) ∈ H := by
    by_cases hx : x = 0
    · simp [hx, upper_one]
    let a := Units.mk0 x hx
    have hh := H.mul_mem (H.mul_mem (diag_mem hD a) ht) (diag_mem hD a⁻¹)
    rw [upper_mul, upper_mul, mul_one, mul_inv_cancel, inv_inv,
      zero_mul, add_zero, mul_zero, zero_add] at hh
    convert hh using 2
    change x^2 * b = x * b * x
    ring
  apply full_of_translations hD
  intro r
  obtain ⟨x, y, he⟩ := squares hq (r / b)
  have hh := H.mul_mem (hs x) (hs y)
  rw [upper_mul, one_mul, inv_one, Units.val_one, one_mul, mul_one, add_comm, ← add_mul, he,
    div_mul_cancel₀ _ hb] at hh
  exact hh

/-- A proper overgroup has only diagonal upper triangular elements. -/
theorem upper_diagonal (hne : H ≠ ⊤) {g : SL(2,F)} (hg : g ∈ H) (hc : g 1 0 = 0) :
    g 0 1 = 0 := by
  obtain ⟨a, he⟩ := upper_of_zero hc
  by_contra hb
  have hh := H.mul_mem (show upper a (g 0 1) ∈ H by rwa [← he]) (diag_mem hD a⁻¹)
  rw [upper_mul, mul_inv_cancel, inv_inv, mul_zero, zero_add] at hh
  exact hne (full_of_translation hD hq (mul_ne_zero hb a.ne_zero) hh)

end

def off (g : SL(2,F)) : F := g 0 1 * g 1 0

private lemma off_left (u : Fˣ) (g : SL(2,F)) : off (upper u 0 * g) = off g := by
  change ((upper u 0).val * g.val) 0 1 * ((upper u 0).val * g.val) 1 0 = _
  simp [off, upper, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

private lemma off_right (u : Fˣ) (g : SL(2,F)) : off (g * upper u 0) = off g := by
  change (g.val * (upper u 0).val) 0 1 * (g.val * (upper u 0).val) 1 0 = _
  simp [off, upper, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

private lemma off_flip (g : SL(2,F)) : off (J F * g) = -1 - off g := by
  change ((J F).val * g.val) 0 1 * ((J F).val * g.val) 1 0 = _
  simp [off, J, form, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(det_entries g)

variable [Fintype F] {H : Subgroup SL(2,F)} (hD : dihedral F ≤ H)
  (hq : Fintype.card F % 4 = 3) (hne : H ≠ ⊤)

include hD hq hne

private lemma zero_diagonal {g : SL(2,F)} (hg : g ∈ H) (hc : g 1 0 = 0) :
    ∃ a : Fˣ, g = upper a 0 := by
  obtain ⟨a, he⟩ := upper_of_zero hc
  rw [upper_diagonal hD hq hne hg hc] at he
  exact ⟨a, he⟩

private lemma first_column {g : SL(2,F)} (hg : g ∈ H) (ho : g ∉ dihedral F) :
    g 0 0 ≠ 0 ∧ g 1 0 ≠ 0 := by
  constructor
  · intro ha
    have hc : (J F * g) 1 0 = 0 := by
      change ((J F).val * g.val) 1 0 = 0
      simp [J, form, Matrix.mul_apply, Fin.sum_univ_two, ha]
    obtain ⟨a, he⟩ := zero_diagonal hD hq hne (H.mul_mem (hD J_mem) hg) hc
    exact ho (((dihedral F).mul_mem_cancel_left J_mem).mp (.inl ⟨a, he.symm⟩))
  · intro hc
    obtain ⟨a, he⟩ := zero_diagonal hD hq hne hg hc
    exact ho (.inl ⟨a, he.symm⟩)

theorem nonzero_entries {g : SL(2,F)} (hg : g ∈ H) (ho : g ∉ dihedral F) :
    g 0 0 ≠ 0 ∧ off g ≠ 0 := by
  obtain ⟨ha, hc⟩ := first_column hD hq hne hg ho
  have hb := (first_column hD hq hne (H.mul_mem hg (hD J_mem))
    (mt ((dihedral F).mul_mem_cancel_right J_mem).mp ho)).1
  change (g.val * (J F).val) 0 0 ≠ 0 at hb
  simp [J, form, Matrix.mul_apply, Fin.sum_univ_two] at hb
  exact ⟨ha, mul_ne_zero hb hc⟩

private lemma proportional {g w : SL(2,F)} (hg : g ∈ H) (hw : w ∈ H)
    (he : g 0 0 * w 1 0 = g 1 0 * w 0 0) : off w = off g := by
  have hc : (g⁻¹ * w) 1 0 = 0 := by
    rw [SpecialLinearGroup.SL2_inv_expl]
    change (!![g 1 1, -g 0 1; -g 1 0, g 0 0] * w.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, he]
  obtain ⟨a, ha⟩ := zero_diagonal hD hq hne (H.mul_mem (H.inv_mem hg) hw) hc
  rw [inv_mul_eq_iff_eq_mul] at ha
  rw [ha, off_right]

private lemma square_match {g w : SL(2,F)} (hg : g ∈ H) (hw : w ∈ H)
    (ho : g ∉ dihedral F) (hp : w ∉ dihedral F)
    (hs : IsSquare (g 0 0 * g 1 0 / (w 0 0 * w 1 0))) : off w = off g := by
  obtain ⟨ha, hc⟩ := first_column hD hq hne hg ho
  obtain ⟨hb, hd⟩ := first_column hD hq hne hw hp
  obtain ⟨r, hr⟩ := hs
  have hn : r ≠ 0 := by
    intro he
    have hh := div_ne_zero (mul_ne_zero ha hc) (mul_ne_zero hb hd)
    exact hh (by rw [hr, he, mul_zero])
  have he := (div_eq_iff (mul_ne_zero hb hd)).mp hr
  let u := Units.mk0 (r * w 1 0 / g 1 0) (div_ne_zero (mul_ne_zero hn hd) hc)
  rw [← off_left u w]
  apply proportional hD hq hne hg (H.mul_mem (diag_mem hD u) hw)
  change g 0 0 * ((upper u 0).val * w.val) 1 0 = g 1 0 * ((upper u 0).val * w.val) 0 0
  simp [upper, Matrix.mul_apply, Fin.sum_univ_two, u]
  field_simp
  linear_combination he

theorem four_values {g w : SL(2,F)} (hg : g ∈ H) (ho : g ∉ dihedral F) (hw : w ∈ H) :
    off w ∈ ({0, -1, off g, -1 - off g} : Finset F) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hp : w ∈ dihedral F
  · rcases hp with (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact .inl (by simp [off, upper])
    · exact .inr (.inl (by simp [off, anti]))
  right; right
  let z := g 0 0 * g 1 0 / (w 0 0 * w 1 0)
  by_cases hz : IsSquare z
  · exact .inl (square_match hD hq hne hg hw ho hp hz)
  have he : IsSquare (-z) := by
    have hn : z ≠ 0 := by rintro h; exact hz ⟨0, by rw [h, mul_zero]⟩
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hn)).mp
    rw [← neg_one_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr (nonsquare hq),
      quadraticChar_neg_one_iff_not_isSquare.mpr hz]
    norm_num
  have hv : (J F * w) 0 0 * (J F * w) 1 0 = -(w 0 0 * w 1 0) := by
    change ((J F).val * w.val) 0 0 * ((J F).val * w.val) 1 0 = _
    simp [J, form, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hh := square_match hD hq hne hg (H.mul_mem (hD J_mem) hw) ho
    (mt ((dihedral F).mul_mem_cancel_left J_mem).mp hp) (by rwa [hv, div_neg])
  rw [off_flip] at hh
  right
  rw [← hh]
  ring

end TruthMines.ZetaMultiplicity.Odd
