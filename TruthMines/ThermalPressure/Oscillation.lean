module

public import TruthMines.ThermalPressure.Faces

/-!
# Uniform one-link oscillation of plaquettes and spatial action
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Change of variables for a rotation at one spatial link. -/
def move (e : Edge L) (x : Spin) (U : Slice L) : Slice L := U * Pi.mulSingle e x

omit [NeZero L] in
section

theorem moved (e : Edge L) (x : Spin) (U : Slice L) :
    move e x U e = U e * x := by simp [move]

theorem fixed {e i : Edge L} (h : i ≠ e) (x : Spin) (U : Slice L) :
    move e x U i = U i := by simp [move, h]

theorem chord_move (e i : Edge L) (x : Spin) (U : Slice L) :
    chord (move e x U i) (U i) ≤ chord x 1 := by
  by_cases h : i = e
  · subst i
    rw [moved, ← chord_left (U e) x 1, mul_one]
  rw [fixed h, chord_self]
  exact chord_nonneg _ _

theorem trace_lip (a b : Spin) :
    |halfTrace a - halfTrace b| ≤ 2 * chord a b := by
  have h := chord_sq a 1
  have k := chord_sq b 1
  rw [inv_one, mul_one] at h k
  have h1 : |chord a 1 - chord b 1| ≤ chord a b := by
    rw [abs_le]
    constructor <;> linarith [chord_tri a b 1, chord_tri b a 1, chord_comm a b]
  have h2 : |chord a 1 + chord b 1| ≤ 4 := by
    rw [abs_of_nonneg (add_nonneg (chord_nonneg _ _) (chord_nonneg _ _))]
    linarith [chord_le_two a 1, chord_le_two b 1]
  have hp := mul_le_mul h1 h2 (abs_nonneg _) (chord_nonneg _ _)
  rw [← abs_mul, mul_comm (_ - _), ← sq_sub_sq, h, k,
    show 2 * (1 - halfTrace a) - 2 * (1 - halfTrace b) =
      -2 * (halfTrace a - halfTrace b) by ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    at hp
  linarith

theorem face_move (e : Edge L) (x : Spin) (U : Slice L) (f : Face L) :
    |faceDefect (move e x U) f - faceDefect U f| ≤ 8 * chord x 1 := by
  rw [faceDefect, faceDefect, sub_sub_sub_cancel_left, abs_sub_comm]
  refine (trace_lip _ _).trans ?_
  rw [face_formula, face_formula]
  have he := chord_mul (move e x U (first f)) (U (first f))
    (move e x U (second f)) (U (second f))
  have h1 := chord_mul (move e x U (first f) * move e x U (second f))
    (U (first f) * U (second f)) (move e x U (third f))⁻¹ (U (third f))⁻¹
  rw [chord_inverse] at h1
  apply le_trans (mul_le_mul_of_nonneg_left (chord_mul _ _ _ _) (by norm_num : (0:ℝ) ≤ 2))
  rw [chord_inverse]
  linarith [chord_move e (first f) x U, chord_move e (second f) x U,
    chord_move e (third f) x U, chord_move e (fourth f) x U]

theorem face_unchanged (e : Edge L) (x : Spin) (U : Slice L) (f : Face L) (h : e ∉ sides f) :
    faceDefect (move e x U) f = faceDefect U f := by
  simp only [sides, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp only [faceDefect, face_formula, fixed (Ne.symm h.1), fixed (Ne.symm h.2.1),
    fixed (Ne.symm h.2.2.1), fixed (Ne.symm h.2.2.2)]

end

theorem action_move (e : Edge L) (x : Spin) (U : Slice L) (β : ℝ) :
    |spatialActionOnSlice β (sliceLift (move e x U)) - spatialActionOnSlice β (sliceLift U)| ≤
      |β| * (640 * chord x 1) := by
  rw [spatial_sum, spatial_sum, ← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Finset.sum_subset (Finset.subset_univ (incident e)) (by
    intro f _ hf
    rw [face_unchanged e x U f (mt (mem_incident e f).mpr hf), sub_self])]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun f _ => face_move e x U f)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hn : ((incident e).card : ℝ) ≤ 80 := by exact_mod_cast incident_card e
  nlinarith [mul_le_mul_of_nonneg_right hn (chord_nonneg x 1)]

end TruthMines.ThermalPressure
