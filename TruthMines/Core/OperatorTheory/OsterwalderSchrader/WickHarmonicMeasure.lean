module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Cauchy harmonic measure at a point of the right half-plane

The Cayley image of normalized angular measure is proved equal by change of variables
to Mathlib's translated Cauchy probability. No boundary law is postulated. -/

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure

/-- Angle seen from the translated right-half-plane point `a+it`. -/
def angle (t a u : ℝ) : ℝ := π - 2*arctan ((u-t)/a)

private theorem angle_mem (t a u : ℝ) : angle t a u ∈ Ioo 0 (2*π) := by
  constructor <;> dsimp [angle]
  · linarith [arctan_lt_pi_div_two ((u-t)/a)]
  · linarith [neg_pi_div_two_lt_arctan ((u-t)/a)]

theorem angle_range (t : ℝ) {a : ℝ} (ha : 0<a) : Set.range (angle t a) = Ioo 0 (2*π) := by
  ext θ
  constructor
  · rintro ⟨u,rfl⟩
    exact angle_mem t a u
  · rintro ⟨hl,hr⟩
    refine ⟨t+a*tan ((π-θ)/2),?_⟩
    have hd : (t+a*tan ((π-θ)/2)-t)/a = tan ((π-θ)/2) := by field_simp; ring
    rw [angle,hd,arctan_tan (x:=(π-θ)/2) (by linarith) (by linarith)]
    ring

private theorem angle_inj (t : ℝ) {a : ℝ} (ha : 0<a) : Function.Injective (angle t a) := by
  intro x y h
  unfold angle at h
  have hh : arctan ((x-t)/a) = arctan ((y-t)/a) := by linarith
  have he := congrArg Real.tan hh
  simp only [tan_arctan] at he
  field_simp at he
  linarith

private theorem angle_deriv (t : ℝ) {a : ℝ} (ha : 0<a) (u : ℝ) :
    HasDerivAt (angle t a) (-2*a/((u-t)^2+a^2)) u := by
  have h := ((hasDerivAt_arctan ((u-t)/a)).comp u (((hasDerivAt_id u).sub_const t).div_const a))
  have h' := (hasDerivAt_const (x:=u) π).sub (h.const_mul 2)
  convert h' using 1
  · rfl
  · field_simp [ha.ne']
    ring

private theorem angle_cos (v : ℝ) : cos (π-2*arctan v) = (v^2-1)/(1+v^2) := by
  rw [cos_sub,cos_pi,sin_pi,cos_two_mul,cos_sq_arctan]
  field_simp
  ring

private theorem angle_sin (v : ℝ) : sin (π-2*arctan v) = 2*v/(1+v^2) := by
  have hs : sin (arctan v) = v * cos (arctan v) :=
    (div_eq_iff (cos_arctan_pos v).ne').mp (by rw [← tan_eq_sin_div_cos,tan_arctan])
  rw [sin_sub,sin_pi,cos_pi,sin_two_mul,hs]
  linear_combination (2*v)*(cos_sq_arctan v)

theorem circle_cayley (v : ℝ) :
    let w := circleMap 0 1 (π - 2*arctan v)
    1-w ≠ 0 ∧ (1+w)/(1-w) = (v:ℂ)*Complex.I := by
  let w := circleMap 0 1 (π-2*arctan v)
  have wr : w.re=(v^2-1)/(1+v^2) := by simp only [w,circleMap_zero_re,one_mul,angle_cos]
  have wi : w.im=2*v/(1+v^2) := by simp only [w,circleMap_zero_im,one_mul,angle_sin]
  have hp : 0<1+v^2 := by positivity
  have hn : 1-w≠0 := by
    intro he
    have e := congrArg Complex.re he
    simp only [Complex.sub_re,Complex.one_re,Complex.zero_re,wr] at e
    field_simp at e
    linarith
  change 1-w ≠ 0 ∧ (1+w)/(1-w) = (v:ℂ)*Complex.I
  refine ⟨hn,(div_eq_iff hn).mpr ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.one_im,wr,wi]
    field_simp
    ring
  · simp only [Complex.add_im,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.one_re,wr,wi]
    field_simp
    ring

/-- Pushforward of normalized angle measure: the measure is the genuine Cauchy
distribution, not an assumed boundary functional. -/
theorem angle_integral (t : ℝ) (a : ℝ≥0) (ha : a ≠ 0) (g : ℝ → ℝ) :
    (2*π)⁻¹*(∫ θ in Ioc 0 (2*π), g θ) = ∫ u, g (angle t a u) ∂(cauchyMeasure t a) := by
  have hp : 0<(a:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
  have J := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (angle_deriv t hp u).hasDerivWithinAt) (angle_inj t hp).injOn g
  rw [image_univ,angle_range t hp,Measure.restrict_univ] at J
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ:=volume)).symm,J,← integral_const_mul,
    cauchyMeasure_of_scale_ne_zero t ha,integral_withDensity_eq_integral_toReal_smul₀]
  · apply integral_congr_ae
    filter_upwards [] with u
    have d : 0 < (u-t)^2+(a:ℝ)^2 := by positivity
    rw [cauchyPDF_def,ENNReal.toReal_ofReal (cauchyPDF_pos t ha u).le]
    rw [abs_of_neg (by exact div_neg_of_neg_of_pos (by linarith) d),cauchyPDFReal_def]
    simp only [smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  · exact (measurable_cauchyPDF _ _).aemeasurable
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure
