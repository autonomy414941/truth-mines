module

public import TruthMines.Results.OptimalMatrixOrbitDimension.ShellChord

/-! # Two-sided angular testing of translations between adjacent shells -/

@[expose] public section

open Real
open scoped InnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem sine_sq_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/16) :
    t^2-2*t^4 ≤ sin t^2 := by
  have ht1 : t^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (show 0 ≤ 1-t by linarith)]
  have hpos : 0 ≤ t-t^3 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hs : t-t^3 ≤ sin t := by nlinarith [sin_ge_sub_cube ht, pow_nonneg ht 3]
  have hsq := (sq_le_sq₀ hpos (hpos.trans hs)).mpr hs
  nlinarith [sq_nonneg (t^3)]

/-- A one-sided probe on the outer shell controls the signed radial derivative
against one projector difference. No differentiability is used. -/
private theorem signed_probe {t r s : ℝ} (ht : 0 < t) (ht' : t ≤ 1/16)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) (a b w : H)
    (hb : ‖b‖ ≤ t^2) (happrox : ‖t • w-a‖ ≤ 65*s*t^2)
    (hlo : s^2*(sin t^2-128*t^6) ≤ ‖a‖^2)
    (hhi : ‖a+b‖^2 ≤ t^4+r*s*t^2) :
    ⟪w,b⟫_ℝ ≤ 140*t^3 := by
  have hs0 := hr.trans hrs
  have hs1 : s^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+s by linarith) (sub_nonneg.mpr hs)]
  have hst : r*s*t^2 ≤ s^2*t^2 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hrs) hs0) (sq_nonneg t)]
  have ht2 : t^2 ≤ 1/256 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/16+t by linarith) (sub_nonneg.mpr ht')]
  have h6 : 128*t^6 ≤ t^4 := by
    nlinarith [mul_nonneg (pow_nonneg ht.le 4) (show 0 ≤ 1-128*t^2 by linarith)]
  have hk : s^2*(2*t^4+128*t^6) ≤ 3*t^4 := by
    have h := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ 2*t^4+128*t^6 by positivity)
    nlinarith
  have hsin := mul_le_mul_of_nonneg_left (sine_sq_lower ht.le ht') (sq_nonneg s)
  rw [norm_add_sq_real] at hhi
  have hip : ⟪a,b⟫_ℝ ≤ 2*t^4 := by nlinarith [sq_nonneg ‖b‖]
  have he := real_inner_le_norm (t • w-a) b
  rw [inner_sub_left, real_inner_smul_left] at he
  have hc := mul_le_mul happrox hb (norm_nonneg b) (by positivity : 0 ≤ 65*s*t^2)
  have harm : ‖t • w-a‖*‖b‖ ≤ 65*t^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (pow_nonneg ht.le 4)]
  apply (mul_le_mul_iff_right₀ ht).mp
  nlinarith [pow_nonneg ht.le 4]

/-- Oppositely rotated points rule out a hidden radial component along the
same trace-free projector difference, for an arbitrary nonlinear map. -/
theorem radial_inner_of_opposite_probes {t r s : ℝ} (ht : 0 < t) (ht' : t ≤ 1/16)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) (pos neg b w : H)
    (hb : ‖b‖ ≤ t^2)
    (hp : ‖t • w-pos‖ ≤ 65*s*t^2) (hn : ‖t • (-w)-neg‖ ≤ 65*s*t^2)
    (hpl : s^2*(sin t^2-128*t^6) ≤ ‖pos‖^2)
    (hnl : s^2*(sin t^2-128*t^6) ≤ ‖neg‖^2)
    (hpu : ‖pos+b‖^2 ≤ t^4+r*s*t^2) (hnu : ‖neg+b‖^2 ≤ t^4+r*s*t^2) :
    |⟪b,w⟫_ℝ| ≤ 140*t^3 := by
  have hp' := signed_probe ht ht' hr hrs hs pos b w hb hp hpl hpu
  have hn' := signed_probe ht ht' hr hrs hs neg b (-w) hb hn hnl hnu
  rw [inner_neg_left] at hn'
  rw [real_inner_comm]; exact abs_le.mpr ⟨by linarith,hp'⟩

end TruthMines.Results.OptimalMatrixOrbitDimension
