module

public import TruthMines.ThermalPressure.Tame

/-!
# Tame spatial factors for both signs of the Wilson action
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Bounded derivative estimate, used for both signs of the boundary weight. -/
theorem exp_difference {x y c : ℝ} (hx : x ≤ c) (hy : y ≤ c) :
    |Real.exp x - Real.exp y| ≤ Real.exp c * |x-y| := by
  have h (a b : ℝ) (ha : a ≤ c) : Real.exp a - Real.exp b ≤ Real.exp c * |a-b| := by
    have ht : (b-a+1) * Real.exp a ≤ Real.exp b := by
      simpa only [← Real.exp_add, sub_add_cancel] using
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    have hu := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg (a-b))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (Real.exp_pos a).le]
  rw [abs_le]
  constructor
  · have hu := h y x hy
    rw [abs_sub_comm y x] at hu
    linarith
  exact h x y hx

def wallLog (u : Finset (Face L)) (β : ℝ) (U : Slice L) : ℝ :=
  -(β * (∑ f ∈ u, faceDefect U f) / 2)

omit [NeZero L] in
theorem face_bounded (f : Face L) (U : Slice L) : |faceDefect U f| ≤ 2 := by
  let a := plaquetteHolonomy (sliceLift U) f.1
  change |1 - halfTrace a| ≤ _
  have h := chord_sq a 1
  rw [inv_one, mul_one] at h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (chord a 1), chord_le_two a 1, chord_nonneg a 1]

omit [NeZero L] in
theorem log_bound (u : Finset (Face L)) (β : ℝ) (U : Slice L) :
    wallLog u β U ≤ |β| * u.card := by
  have hs : |∑ f ∈ u, faceDefect U f| ≤ u.card * (2:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun f _ => face_bounded f U)).trans (by simp)
  refine (le_abs_self _).trans ?_
  rw [wallLog, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (2:ℝ) > 0)]
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg β)]

omit [NeZero L] in
theorem log_move (u : Finset (Face L)) (β : ℝ) (e : Edge L) (x : Spin) (U : Slice L) :
    |wallLog u β (move e x U) - wallLog u β U| ≤
      4 * |β| * u.card * chord x 1 := by
  have hs : |∑ f ∈ u, (faceDefect (move e x U) f - faceDefect U f)| ≤
      (u.card : ℝ) * (8 * chord x 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun f _ => face_move e x U f)).trans (by simp)
  rw [wallLog, wallLog, neg_sub_neg, abs_sub_comm, ← sub_div, ← mul_sub,
    abs_div, abs_mul, abs_of_pos (by norm_num : (2:ℝ) > 0)]
  rw [Finset.sum_sub_distrib] at hs
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg β)]

/-- A common bound for either sign of every weight on at most n faces. -/
def wallBound (b : ℝ) (n : ℕ) : ℝ := 1 + Real.exp (b*n) * (1 + 4 * b * n)

theorem tame_wall {u : Finset (Face L)} {β b : ℝ} {n : ℕ}
    (hb : |β| ≤ b) (hn : u.card ≤ n) :
    Tame (wall u β).M (wallBound b n) := by
  have hb0 := (abs_nonneg _).trans hb
  have ht := mul_le_mul hb (show (u.card : ℝ) ≤ n by exact_mod_cast hn)
    (by positivity) hb0
  have he : Real.exp (b*n) ≤ wallBound b n := by
    unfold wallBound
    nlinarith [mul_nonneg (Real.exp_pos (b*n)).le (show 0 ≤ 4*b*n by positivity)]
  constructor
  · unfold wallBound
    exact le_add_of_nonneg_right (by positivity)
  · apply observable_bound _ ((Real.exp_pos _).le.trans he)
    intro U
    change ‖(↑(Real.exp (wallLog u β U)) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_le_exp.mpr ((log_bound _ _ _).trans ht)).trans he
  intro e q hq
  apply link_commutator e hq _ ((Real.exp_pos _).le.trans he)
  intro x U
  change ‖(↑(Real.exp (wallLog u β (move e x U))) : ℂ) - ↑(Real.exp (wallLog u β U))‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (exp_difference ((log_bound _ _ _).trans ht) ((log_bound _ _ _).trans ht)).trans ?_
  apply (mul_le_mul_of_nonneg_left (log_move _ _ _ _ _) (Real.exp_pos _).le).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (chord_nonneg _ _)
  unfold wallBound
  linarith [mul_le_mul_of_nonneg_left ht (Real.exp_pos (b*n)).le, Real.exp_pos (b*n)]

end TruthMines.ThermalPressure
