module

public import TruthMines.ReciprocalIsotropy.Arrangement
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Transferring homogeneous identities to surface measure

The Fourier transform identifies the standard Gaussian with a radial
density. Polar coordinates then transfer any same-degree moment comparison
to the unit sphere, with a common, strictly positive radial factor.
-/

@[expose] public section

open MeasureTheory Set Real Finset ProbabilityTheory GaussianFourier
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def bell (x : E) := exp (-(1 / 2) * ‖x‖ ^ 2)

lemma bell_pos : 0 < ∫ x : E, bell x := by
  unfold bell
  rw [integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2)]
  positivity

lemma bell_dist :
    volume.withDensity (fun x : E => ENNReal.ofReal (bell x)) =
      ENNReal.ofReal (∫ x : E, bell x) • γ := by
  have hp := bell_pos (E := E)
  have := isFiniteMeasure_withDensity_ofReal (Integrable.of_integral_ne_zero hp.ne').2
  have h : 0 < (↑(1 / 2 : ℝ) : ℂ).re := by norm_num
  have hm : Measurable (fun x : E => ENNReal.ofReal (bell x)) := by unfold bell; fun_prop
  have hc : (↑(∫ x : E, bell x) : ℂ) =
      (π / (↑(1 / 2 : ℝ) : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) := by
    rw [← integral_cexp_neg_mul_sq_norm (V := E) h, ← integral_complex_ofReal]
    simp only [bell, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  have : IsFiniteMeasure (ENNReal.ofReal (∫ x : E, bell x) • γ) := ⟨by simp [Measure.smul_apply]⟩
  apply Measure.ext_of_charFun
  ext1 t
  rw [charFun_apply, charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal hp.le,
    Complex.real_smul, hc, ← charFun_apply (μ := γ), charFun_stdGaussian,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ ((integral_cexp_neg_mul_sq_norm_add h Complex.I t).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [bell]
    rw [ENNReal.toReal_ofReal (exp_pos _).le, Complex.real_smul, Complex.ofReal_exp,
      ← Complex.exp_add, real_inner_comm x t]
    push_cast
    ring_nf
  · rw [Complex.I_sq]
    push_cast
    congr 2
    ring

lemma integrable_gaussian_iff {f : E → ℝ} : Integrable f γ ↔
    Integrable (fun x => exp (-(1 / 2) * ‖x‖ ^ 2) * f x) := by
  have hm : Measurable (fun x : E => ENNReal.ofReal (bell x)) := by unfold bell; fun_prop
  rw [← integrable_smul_measure (ENNReal.ofReal_pos.mpr (bell_pos (E := E))).ne'
    ENNReal.ofReal_ne_top, ← bell_dist, integrable_withDensity_iff_integrable_smul'
    hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [bell, ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-- Ordinary surface measure, regarded as a measure on the ambient space. -/
def surface (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  (volume : Measure E).toSphere.map Subtype.val

instance : IsFiniteMeasure (surface E) := by unfold surface; infer_instance

lemma ae_surface_norm : ∀ᵐ x ∂surface E, ‖x‖ = 1 := by
  rw [surface, ae_map_iff (by fun_prop) (by measurability)]
  exact ae_of_all _ fun x => by simp

private def radial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :=
  ∫ r : Set.Ioi (0 : ℝ), exp (-(1 / 2) * (r : ℝ) ^ 2) * (r : ℝ) ^ n
    ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)

private def shell (f : E → ℝ)
    (z : ↑(Metric.sphere (0 : E) 1) × ↑(Set.Ioi (0 : ℝ))) :=
  f ((z.2 : ℝ) • (z.1 : E)) * exp (-(1 / 2) * (z.2 : ℝ) ^ 2)

private lemma polar_general [Nontrivial E] (f : E → ℝ) :
    (∫ x : E, bell x) * (∫ x, f x ∂γ) = ∫ z, shell f z
      ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  let e := homeomorphUnitSphereProd E
  let m := (volume : Measure E)
  let g := shell f
  have hm : Measurable (fun x : E => ENNReal.ofReal (bell x)) := by unfold bell; fun_prop
  have he (z) : g z = bell (e.symm z).1 * f (e.symm z).1 := by
    have hu : ‖(z.1 : E)‖ = 1 := by simp
    have hr : 0 < (z.2 : ℝ) := z.2.2
    dsimp only [g, e, shell, bell]
    rw [homeomorphUnitSphereProd_symm_apply_coe, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, hu, mul_one]
    ring
  have h₀ : (∫ x : E, bell x) * (∫ x, f x ∂γ) = ∫ x : E, bell x * f x := by
    have hbell (x : E) : 0 ≤ bell x := (exp_pos _).le
    have h := congrArg (fun ρ : Measure E => ∫ x, f x ∂ρ) (bell_dist (E := E))
    simp only [integral_smul_measure, ENNReal.toReal_ofReal bell_pos.le, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ENNReal.toReal_ofReal (hbell _)] at h
    exact h.symm
  rw [h₀]
  change _ = ∫ z, g z ∂m.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))
  rw [← m.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding g]
  have hcomp (x : ({(0 : E)}ᶜ : Set E)) : g (e x) = bell x.1 * f x.1 := by
    rw [he, Homeomorph.symm_apply_apply]
  change _ = ∫ x : ({(0 : E)}ᶜ : Set E), g (e x) ∂m.comap Subtype.val
  simp_rw [hcomp]
  rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => bell x * f x),
    restrict_compl_singleton]

private lemma polar [Nontrivial E] {n : ℕ} {f : E → ℝ} (hf : Measurable f)
    (hh : ∀ x : E, ∀ r : ℝ, 0 < r → f (r • x) = r ^ n * f x) :
    (∫ x : E, bell x) * (∫ x, f x ∂γ) = (∫ x, f x ∂surface E) * radial E n := by
  rw [polar_general, surface, integral_map (by fun_prop) hf.aestronglyMeasurable,
    radial, ← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  rw [shell, hh _ _ z.2.2]
  ring

/-- A function averaging to zero on every sphere centered at the origin
also averages to zero against a centered standard Gaussian. -/
theorem gaussian_zero_of_shells {u : E} (hu : u ≠ 0) {f : E → ℝ} (hf : Measurable f)
    (hz : ∀ r : ℝ, 0 < r → (∫ x, f (r • x) ∂surface E) = 0) :
    (∫ x, f x ∂γ) = 0 := by
  have := nontrivial_of_ne u (0 : E) hu
  apply mul_left_cancel₀ (bell_pos (E := E)).ne'
  rw [polar_general, mul_zero]
  by_cases hi : Integrable (shell f)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)))
  swap; · exact integral_undef hi
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun r => ?_
  have h := hz r r.2
  rw [surface, integral_map (by fun_prop)
    (show Measurable (fun x : E => f ((r : ℝ) • x)) by fun_prop).aestronglyMeasurable] at h
  simp only [shell, integral_mul_const, h, zero_mul, Pi.zero_apply]

lemma integrable_norm_power (n : ℕ) : Integrable (fun x : E => ‖x‖ ^ n) γ := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (IsGaussian.memLp_id γ (n : ENNReal) (by finiteness)).integrable_norm_pow hn

private lemma radial_ne {u : E} (hu : u ≠ 0) (n : ℕ) : radial E n ≠ 0 := by
  have hp : (∫ x, ‖x‖ ^ n ∂γ) ≠ 0 := by
    intro he
    have hh := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => pow_nonneg (norm_nonneg x) n)
      (integrable_norm_power n)).mp he
    obtain ⟨x, hx, ht⟩ := (hh.and (ae_inner_ne hu)).exists
    have h : x ≠ 0 := by intro h; exact ht (by simp [h])
    exact (pow_ne_zero n (norm_ne_zero_iff.mpr h)) hx
  have := nontrivial_of_ne u (0 : E) hu
  have he := polar (n := n) (f := fun x : E => ‖x‖ ^ n) (by fun_prop)
    (fun x r hr => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow])
  exact right_ne_zero_of_mul (he ▸ mul_ne_zero bell_pos.ne' hp)

theorem homogeneous_zero {u : E} (hu : u ≠ 0) {n : ℕ} {f : E → ℝ} (hf : Measurable f)
    (hh : ∀ x : E, ∀ r : ℝ, 0 < r → f (r • x) = r ^ n * f x)
    (hz : (∫ x, f x ∂γ) = 0) : (∫ x, f x ∂surface E) = 0 := by
  have := nontrivial_of_ne u (0 : E) hu
  have he := polar hf hh
  rw [hz, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (radial_ne hu n)

theorem homogeneous_eq {u : E} (hu : u ≠ 0) {n : ℕ} {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∀ x : E, ∀ r : ℝ, 0 < r → f (r • x) = r ^ n * f x)
    (h₂ : ∀ x : E, ∀ r : ℝ, 0 < r → g (r • x) = r ^ n * g x)
    (he : (∫ x, f x ∂γ) = ∫ x, g x ∂γ) :
    (∫ x, f x ∂surface E) = ∫ x, g x ∂surface E := by
  have := nontrivial_of_ne u (0 : E) hu
  apply mul_right_cancel₀ (radial_ne hu n)
  rw [← polar hf h₁, ← polar hg h₂, he]

/-- Lebesgue measure has no mass on Gaussian null sets. -/
lemma volume_ac_gaussian : (volume : Measure E) ≪ γ := by
  have hm : Measurable (fun x : E => ENNReal.ofReal (bell x)) := by unfold bell; fun_prop
  have hac := withDensity_absolutelyContinuous' (μ := volume) hm.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
  rw [bell_dist] at hac
  exact hac.trans Measure.smul_absolutelyContinuous

/-- Almost sure homogeneous identities hold almost everywhere for Lebesgue
measure, under either choice of sampling measure. -/
lemma volume_ae_of_conical {u : E} (hu : u ≠ 0) {μ : Measure E}
    (hμ : μ = γ ∨ μ = surface E) {p : E → Prop} (hp : MeasurableSet {x | p x})
    (hh : ∀ x : E, ∀ r : ℝ, 0 < r → (p (r • x) ↔ p x)) (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂(volume : Measure E), p x := by
  have := nontrivial_of_ne u (0 : E) hu
  apply volume_ac_gaussian.ae_le
  rcases hμ with rfl | rfl
  · exact h
  · let s := {x | ¬ p x}
    have hs : MeasurableSet s := hp.compl
    have hzero := polar (n := 0) ((measurable_const (a := (1 : ℝ))).indicator hs)
      (fun x r hr => by
        have hiff : r • x ∈ s ↔ x ∈ s := not_congr (hh x r hr)
        rw [pow_zero, one_mul]
        by_cases hx : x ∈ s
        · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx])
    have hn : (surface E).real s = 0 := by
      rw [measureReal_eq_zero_iff]
      exact ae_iff.mp h
    rw [integral_indicator hs, integral_indicator hs, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, hn,
      zero_mul] at hzero
    have hz := (mul_eq_zero.mp hzero).resolve_left bell_pos.ne'
    rw [measureReal_eq_zero_iff] at hz
    exact ae_iff.mpr hz

lemma ae_surface_inner {u : E} (hu : u ≠ 0) : ∀ᵐ x ∂surface E, ⟪u, x⟫ ≠ 0 := by
  let s := {x : E | ⟪u, x⟫ = 0}
  have hs : MeasurableSet s := by unfold s; measurability
  have hz : (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂γ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_inner_ne hu] with x hx
    exact indicator_of_notMem (show x ∉ s from hx) (fun _ => (1 : ℝ))
  have he := homogeneous_zero hu (n := 0) (measurable_const.indicator hs)
    (fun x r hr => by simp [s, real_inner_smul_right, hr.ne', Set.indicator]) hz
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_eq_zero_iff] at he
  · simpa [ae_iff, s] using he

end TruthMines.ReciprocalIsotropy
