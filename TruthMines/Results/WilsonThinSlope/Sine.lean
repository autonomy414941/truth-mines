module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.JetRegular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

lemma contDiff_sinc (x : ℝ) : ContDiffAt ℝ 1 Real.sinc x := by
  by_cases hx : x = 0
  · subst x
    rw [Real.sinc_eq_dslope]
    obtain ⟨p,hp⟩ := Real.analyticAt_sin (x := 0)
    exact (show AnalyticAt ℝ _ _ from
      ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩).contDiffAt
  · have he : Real.sinc =ᶠ[𝓝 x] fun t => Real.sin t / t := by
      filter_upwards [eventually_ne_nhds hx] with t ht using Real.sinc_of_ne_zero ht
    exact (show ContDiffAt ℝ 1 (fun t => Real.sin t / t) x by
      fun_prop (disch := exact hx)).congr_of_eventuallyEq he

@[fun_prop]
lemma sinc_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {f : E → ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun y => Real.sinc (f y)) x :=
  (contDiff_sinc _).comp x hf

lemma sin_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases h : x = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h]
    field_simp

lemma two_sin_half (x : ℝ) : 2 * Real.sin (x/2) = x * Real.sinc (x/2) := by
  rw [sin_sinc]
  ring

lemma cos_half (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x/2)^2 := by
  have h := Real.cos_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  linarith [Real.sin_sq_add_cos_sq (x/2)]

lemma phase_norm_sq (x : ℝ) : ‖1 - phase x‖ ^ 2 = (2 * Real.sin (x/2))^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [phase, -Complex.ofReal_cos, -Complex.ofReal_sin]
  nlinarith [cos_half x, Real.sin_sq_add_cos_sq x]

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [phase, -Complex.ofReal_cos, -Complex.ofReal_sin]
  nlinarith [Real.sin_sq_add_cos_sq x]

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, Real.sin_add, Real.cos_add]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma sinc_floor :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x := by
  have h0 : (0 : ℝ) ∈ Icc (-(3*π/4)) (3*π/4) := by
    exact ⟨by simpa using (show 0 ≤ 3*π/4 by positivity), by positivity⟩
  obtain ⟨x,hx,hl⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ Real.continuous_sinc.continuousOn
  have ha := abs_le.mpr hx
  exact ⟨Real.sinc x, Real.sinc_pos (by linarith [Real.pi_pos]), Real.sinc_le_one x,
    fun _ hu => hl (abs_le.mp hu)⟩

end

end TruthMines.Results.WilsonThinSlope
