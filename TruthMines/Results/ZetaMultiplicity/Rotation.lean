module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveTorus
public import TruthMines.Results.ZetaMultiplicity.TetrahedralPieces
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Explicit split tetrahedra in PSL₂

For q congruent to one modulo twelve take i² = −1 and use the
projective images of the Weyl matrix J and diag(i,−i). A determinant
one rotation of trace −1 cycles the three involutions.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

private def rotation (a b : F) (hd : 2*a*b = 1) : SL(2,F) :=
  ⟨!![a,b;-a,b], by simp only [det_fin_two_of]; linear_combination hd⟩

private theorem rotation_conj {a b : F} (hd : 2*a*b = 1) (ht : a+b = -1)
    {w : Fˣ} (hw : orderOf w = 3) : IsConj (upper w 0) (rotation a b hd) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hd
  have hw3 : w^3 = 1 := hw ▸ pow_orderOf_eq_one w
  have hw' : (w : F) ≠ ↑w⁻¹ := by
    intro he
    have hh : w^2 = 1 := by rw [sq]; exact Units.ext (by
      change (w : F) * w = 1
      rw [← Units.mul_inv w, ← he])
    have hn := orderOf_dvd_of_pow_eq_one hh
    rw [hw] at hn
    contradiction
  have hp (v : Fˣ) (hv : v^3 = 1) (hn : v ≠ 1) :
      a * ((v : F) - b) + b * (-a) = ((v : F) - b) * v := by
    have he : (v : F)^3 = 1 := congrArg Units.val hv
    have hz : (v : F) ≠ 1 := fun e => hn (Units.ext e)
    have h : (v : F)^2 + v + 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
      linear_combination he
    linear_combination (v : F) * ht - hd - h
  have hn : w ≠ 1 := by rintro rfl; simp at hw
  have h₁ := hp w hw3 hn
  have h₂ := hp w⁻¹ (by rw [inv_pow, hw3, inv_one]) (inv_ne_one.mpr hn)
  let d := a * (↑w⁻¹ - (w : F))
  have hd' : d ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr hw'.symm)
  let g : SL(2,F) := ⟨!![((w : F)-b)*d⁻¹, ↑w⁻¹-b; -a*d⁻¹, -a], by
    simp only [det_fin_two_of]
    have h := mul_inv_cancel₀ hd'
    dsimp [d] at *
    linear_combination h⟩
  refine ⟨toUnits g, ?_⟩
  change g * upper w 0 = rotation a b hd * g
  apply Subtype.ext
  change g.val * (upper w 0).val = (rotation a b hd).val * g.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, rotation, upper]
  · linear_combination -d⁻¹ * h₁
  · simp only [Units.val_inv_eq_inv_val] at h₂; linear_combination -h₂
  · ring
  · ring

private theorem axes {a b : F} (hd : 2*a*b = 1) {i : Fˣ} (hi : (i : F)^2 = -1)
    (hb : b = -(i : F)*a) :
    rotation a b hd * J F = upper i 0 * rotation a b hd ∧
    rotation a b hd * upper i 0 = J F * upper i 0 * rotation a b hd := by
  have he : (i : F)*b = a := by rw [hb, ← mul_assoc, mul_neg, ← sq, hi, neg_neg, one_mul]
  constructor
  · apply Subtype.ext
    change (rotation a b hd).val * (J F).val = (upper i 0).val * (rotation a b hd).val
    ext x y
    fin_cases x <;> fin_cases y <;> simp [J, form, rotation, upper, inv_i hi] <;> grind
  · apply Subtype.ext
    change (rotation a b hd).val * (upper i 0).val =
      (J F).val * (upper i 0).val * (rotation a b hd).val
    ext x y
    fin_cases x <;> fin_cases y <;> simp [J, form, rotation, upper, inv_i hi] <;> grind

variable [Fintype F]

theorem split_frame (hq : Fintype.card F % 12 = 1) :
    ∃ (i : Fˣ) (r : PSL(2,F)), (i : F)^2 = -1 ∧
      Frame (proj F (J F)) (diagHom F i) r ∧ ∃ w ∈ T F, IsConj r w := by
  obtain ⟨u, hu⟩ := FiniteField.isSquare_neg_one_iff (F := F) |>.mpr (by omega)
  have un : u ≠ 0 := by rintro rfl; simp at hu
  let i := Units.mk0 u un
  have hi : (i : F)^2 = -1 := by rw [sq]; exact hu.symm
  have h₂ : (2 : F) ≠ 0 := two_ne (by omega)
  let a := (-1-(i : F))/2
  let b := ((i : F)-1)/2
  have hd : 2*a*b = 1 := by dsimp [a, b]; field_simp; linear_combination -hi
  have ht : a+b = -1 := by dsimp [a, b]; field_simp; ring
  have hb : b = -(i : F) * a := by dsimp [a, b]; field_simp; linear_combination -hi
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 (by rw [Fintype.card_units]; omega)
  have hr := (proj F).map_isConj (rotation_conj hd ht hw)
  have hc : proj F (rotation a b hd) ^ 3 = 1 := by
    have h := hr.pow 3
    change IsConj (diagHom F w ^ 3) _ at h
    rw [← map_pow, ← hw, pow_orderOf_eq_one, map_one, isConj_one_right] at h
    simpa only [hw] using h
  obtain ⟨hx, hy⟩ := axes hd hi hb
  refine ⟨i, proj F (rotation a b hd), hi, ⟨proj_J_ne_one, proj_J_mul, hc, ?_, ?_⟩,
    diagHom F w, ?_, hr.symm⟩
  · simpa only [diagHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul] using congrArg (proj F) hx
  · simpa only [diagHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul] using congrArg (proj F) hy
  · rw [← diag_range]
    exact ⟨w, rfl⟩

end TruthMines.ZetaMultiplicity.Odd
