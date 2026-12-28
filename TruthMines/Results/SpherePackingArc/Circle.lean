module

public import TruthMines.Results.SpherePackingArc.Cross

/-!
# Cancellation on a unit circle

The two matched widths give the scale factor `2 * (1 - b)` exactly.
-/

public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma cross_estimate [MeasurableSpace E] [BorelSpace E]
    (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2*m)
    {D l : ℝ} (hD : 10 ≤ D) (hl : 0 < l) (hl' : l ≤ 1) :
    ‖∫ w, wave D (diff X) (mid X) (coeff X l) w *
        conj (wave l (fun _ => 0) X (fun _ => 1) w)‖ ≤
    4 * control X m ^ 2 * Fintype.card ι * l⁻¹ ^ m := by
  have hM := control_pos X m
  have hD0 : 0 < D := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 4 * control X m by positivity)
  refine (integral_pair_le (wave_sq_integrable hd hD0 _ _ _)
    (wave_sq_integrable hd hl _ _ _) (wave_pair_integrable hd hD0 hl _ _ _ _ _ _) hM).trans ?_
  refine (add_le_add (diff_wave_bound X hd hD hl hl')
    (mul_le_mul_of_nonneg_left (point_wave_bound X hd hl hl') (by positivity))).trans ?_
  exact le_of_eq (by ring)

/-- The unit-circle estimate obtained by pairing Gaussian wave packets. -/
theorem unit_circle (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2 * m)
    {a b : ℝ} (ha : 0 < a) (hb : 10 * a ≤ b) (hc : a ^ 2 + b ^ 2 = 1) :
    Real.sqrt (2 * (1 - b)) ^ m * ‖theta X (a + b * Complex.I)‖ ≤
      2 * control X m * Fintype.card ι := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let D := b/a
  let l := (1-b)/a
  have hD : 10 ≤ D := (le_div_iff₀ ha).mpr hb
  have hD0 : 0 < D := by linarith
  have hb0 : 0 < b := by linarith
  have hb' : b < 1 := by nlinarith
  have hl : 0 < l := div_pos (by linarith) ha
  have hl' : l ≤ 1 := by
    apply (div_le_iff₀ ha).mpr
    nlinarith
  have eqD : D/2 = b*(2*a)⁻¹ := by dsimp [D]; field_simp
  have eql : l/2 = (1-b)*(2*a)⁻¹ := by dsimp [l]; field_simp
  have eqm : l/2 + (2*a)⁻¹*b*(1-b) = a/2 := by
    dsimp [l]
    field_simp
    nlinarith
  have hM := control_pos X m
  have he : 2*(1-b) = (2*a)*l := by dsimp [l]; field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by linarith : 0 ≤ 2*(1-b)),
    he, mul_pow, mul_comm ((2*a)^m), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (theta_sq_le hd ha hD0 hl eqD eql eqm X)
    (pow_pos hl m).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cross_estimate X hd hD hl hl') (Nat.cast_nonneg _)) (pow_pos hl m).le).trans ?_
  rw [inv_pow]
  apply le_of_eq
  field_simp
  ring

end SpherePackingArc
