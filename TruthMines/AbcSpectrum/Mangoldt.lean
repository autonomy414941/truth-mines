import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TruthMines.AbcSpectrum.Unsmooth

/-!
# Prime number theorem for the counting windows

At modulus one the regular part of the von Mangoldt Dirichlet series is
continuous up to the boundary. The Fourier transform of the damped error
in the summatory function is obtained by subtracting one more constant
and dividing by the complex argument. We only need a qualitative limit.
-/

open Filter MeasureTheory Set Real Asymptotics
open ArithmeticFunction.vonMangoldt Chebyshev
open scoped FourierTransform Topology ArithmeticFunction

noncomputable section

namespace AbcSpectrum

private lemma mangoldt_integral {s : ℂ} (hs : 1 < s.re) :
    LFunctionResidueClassAux (1 : ZMod 1) s =
      s * (∫ t in Ioi (0 : ℝ), (ψ (exp t) : ℂ) * Complex.exp (-s*t)) - 1 / (s - 1) := by
  have eq (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := Finset.Icc_succ_left_eq_Ioc _ _
  have hO : (fun n => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_of_le' (c := log 4 + 4) _ fun n => ?_
    have hψ := psi_le_const_mul_self (show (0:ℝ) ≤ n by positivity)
    rw [eq, Real.rpow_one, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
    simpa only [psi, Nat.floor_natCast] using hψ
  have hr : residueClass (1 : ZMod 1) = fun n => ArithmeticFunction.vonMangoldt n := by
    ext n
    exact indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod 1) = 1} from Subsingleton.elim _ _) _
  rw [eqOn_LFunctionResidueClassAux (isUnit_one (M := ZMod 1)) (show 1 < s.re from hs)]
  dsimp only
  rw [hr, LSeries_eq_mul_integral_of_nonneg (fun n => ArithmeticFunction.vonMangoldt n) zero_le_one hs hO
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)]
  simp only [Nat.totient_one, Nat.cast_one, inv_one, eq, ← Complex.ofReal_sum]
  congr 2
  have h := integral_comp_exp_Ioi (fun y => (ψ y : ℂ) * (y : ℂ)^(-(s+1))) 0
  rw [Real.exp_zero] at h
  refine h.symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos t).ne'),
    ← Complex.ofReal_log (exp_pos t).le, log_exp, Complex.ofReal_exp, mul_left_comm,
    ← Complex.exp_add]
  congr 2
  ring

private def p (t : ℝ) := ψ (exp t) / exp t

private lemma p_measurable : Measurable p :=
  (psi_mono.measurable.comp measurable_exp).div measurable_exp

private lemma p_bound (t : ℝ) : |p t| ≤ log 4 + 4 := by
  rw [abs_of_nonneg (show 0 ≤ p t from div_nonneg (psi_nonneg _) (exp_pos t).le)]
  exact (div_le_iff₀ (exp_pos t)).mpr (psi_le_const_mul_self (exp_pos t).le)

private def err : ℝ → ℝ := (Ioi 0).indicator fun t => p t - 1

private lemma err_measurable : Measurable err :=
  (p_measurable.sub measurable_const).indicator measurableSet_Ioi

private lemma err_bound (t : ℝ) : |err t| ≤ log 4 + 5 := by
  unfold err
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht)]
    linarith [p_bound t, abs_sub (p t) 1, abs_one (α := ℝ)]
  · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht), abs_zero]
    linarith [(abs_nonneg _).trans (p_bound t)]

private def damp (σ t : ℝ) : ℂ := ↑(err t * exp (-σ*t))

private lemma damp_integrable (σ : ℝ) (hσ : 0 < σ) : Integrable (damp σ) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).integrable_indicator measurableSet_Ioi
  have he : damp σ = fun t =>
      ((err t * ((Ioi 0).indicator (fun u => exp (-σ*u)) t) : ℝ) : ℂ) := by
    ext1 t
    by_cases ht : 0 < t <;> simp [damp,err,indicator,mem_Ioi,ht]
  rw [he]
  exact (hi.bdd_mul err_measurable.aestronglyMeasurable
    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using err_bound t)).ofReal

private lemma damp_bound (σ : ℝ) (hσ : 0 < σ) (t : ℝ) : ‖damp σ t‖ ≤ log 4 + 5 := by
  by_cases ht : 0 < t
  · rw [damp, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) ht.le))).trans (err_bound _)
  · simpa [damp,err,indicator,mem_Ioi,ht] using err_bound t

private def arg (z : ℝ × ℝ) : ℂ := 1 + z.1 + (2 * π * z.2 : ℝ) * Complex.I

@[simp] private lemma arg_re (z : ℝ × ℝ) : (arg z).re = 1 + z.1 := by simp [arg]

private def boundary (z : ℝ × ℝ) : ℂ :=
  (LFunctionResidueClassAux (1 : ZMod 1) (arg z) - 1) / arg z

private lemma boundary_continuous : ContinuousOn boundary (Ici 0 ×ˢ univ) := by
  have hc : Continuous arg := by unfold arg; fun_prop
  have he : ∀ z ∈ Ici (0:ℝ) ×ˢ (univ : Set ℝ), 1 ≤ (arg z).re :=
    fun z hz => by rw [arg_re]; exact le_add_of_nonneg_right hz.1
  refine ((ContinuousOn.comp (continuousOn_LFunctionResidueClassAux (1 : ZMod 1))
    hc.continuousOn he).sub continuousOn_const).div hc.continuousOn ?_
  intro z hz h
  have := he z hz
  norm_num [h] at this

private lemma fourier_damp (σ : ℝ) (hσ : 0 < σ) (y : ℝ) :
    𝓕 (damp σ) y = boundary (σ,y) := by
  let s := arg (σ,y)
  have hs : 1 < s.re := by simp [s,hσ]
  have h₀ : s ≠ 0 := by intro h; norm_num [h] at hs
  have h₁ : s - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; norm_num [h] at hs)
  have hn : (1-s).re < 0 := by simp [hs]
  let e (t : ℝ) := Complex.exp ((1-s)*t)
  have hi : IntegrableOn e (Ioi 0) := integrableOn_exp_mul_complex_Ioi hn _
  have hp : IntegrableOn (fun t => (p t : ℂ) * e t) (Ioi 0) := by
    exact Integrable.bdd_mul hi (Complex.continuous_ofReal.measurable.comp
      p_measurable).aestronglyMeasurable (ae_of_all _ fun t => by simpa using p_bound t)
  have he (t : ℝ) : (p t : ℂ) * e t = (ψ (exp t) : ℂ) * Complex.exp (-s*t) := by
    dsimp only [p,e]
    rw [Complex.ofReal_div, show (1-s)*t = (t:ℂ) + (-s*t) by ring, Complex.exp_add,
      ← Complex.ofReal_exp]
    field_simp [show (exp t : ℂ) ≠ 0 from by exact_mod_cast (exp_pos t).ne']
  have hu (t : ℝ) :
      Complex.exp (↑(-2 * π * t * y) * Complex.I) • damp σ t =
        (Ioi 0).indicator (fun u => (p u : ℂ) * e u - e u) t := by
    by_cases ht : 0 < t
    · simp only [smul_eq_mul, damp, err, indicator_of_mem (mem_Ioi.mpr ht),
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
      rw [mul_left_comm, ← Complex.exp_add]
      have h : ((-2 * π * t * y : ℝ) : ℂ) * Complex.I + ↑(-σ*t) = (1-s)*t := by
        dsimp only [s, arg]
        push_cast
        ring
      simp only [Complex.ofReal_mul] at h
      rw [h, sub_mul, one_mul]
    · simp [damp,err,indicator,mem_Ioi,ht]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [hu]
  rw [integral_indicator measurableSet_Ioi, integral_sub hp hi]
  simp_rw [he]
  change _ - (∫ t in Ioi (0 : ℝ), Complex.exp ((1-s)*t)) =
    (LFunctionResidueClassAux (1 : ZMod 1) s - 1)/s
  rw [integral_exp_mul_complex_Ioi hn, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mangoldt_integral hs, show (1:ℂ)-s = -(s-1) by ring]
  field_simp
  ring

theorem psi_ratio : Tendsto (fun u => ψ u / u) atTop (𝓝 1) := by
  have ht (t : ℝ) : Tendsto (fun σ => damp σ t) (𝓝[>] 0) (𝓝 (damp 0 t)) :=
    (show Continuous (fun σ => damp σ t) by unfold damp; fun_prop).continuousWithinAt
  have he : Tendsto err atTop (𝓝 0) := by
    refine tendsto_of_averages (f := fun t => ψ (exp t)) err_measurable err_bound
      (psi_mono.comp exp_monotone) (fun t ht => indicator_of_mem (mem_Ioi.mpr ht) _) ?_
    intro b hb hbs hbi
    simpa only [damp, neg_zero, zero_mul, exp_zero, mul_one] using
      smoothed_translate damp_integrable damp_bound ht boundary_continuous fourier_damp hb hbs hbi
  have hl := (he.comp tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  simp [err, indicator, p, log_pos hx, exp_log (zero_lt_one.trans hx)]

end AbcSpectrum
