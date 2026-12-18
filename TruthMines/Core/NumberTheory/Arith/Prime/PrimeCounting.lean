-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared Fourier-Tauberian API in Arith.Prime.Tauberian.
module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TruthMines.Core.NumberTheory.Arith.Prime.Tauberian

/-!
# Unconditional Rational Prime Number Theorem Asymptotics

Continuous asymptotic forms of the rational prime number theorem:

* `psi_ratio`: $\psi(x) / x \to 1$ as $x \to \infty$, deduced from the continuity of the regular
  part of the modulus-one von Mangoldt Dirichlet series (`LFunctionResidueClassAux (1 : ZMod 1)`)
  on $\{\operatorname{Re}(s) \ge 1\}$ via the shared Fourier-testing Wiener–Ikehara Tauberian
  criterion `PIT.Tauberian.tendsto_of_slowDecrease`.
* `theta_ratio`: $\theta(x) / x \to 1$ as $x \to \infty$.
* `primes_ratio`: $\pi(\lfloor x \rfloor) / (x / \log x) \to 1$ as $x \to \infty$.
* `tendsto_div_log_atTop`: $x / \log x \to \infty$ as $x \to \infty$.
-/

open Filter MeasureTheory Set Real Asymptotics ArithmeticFunction.vonMangoldt Chebyshev
open scoped Topology ArithmeticFunction

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.Prime

private lemma mangoldt_integral {s : ℂ} (hs : 1 < s.re) :
    LFunctionResidueClassAux (1 : ZMod 1) s =
      s * (∫ t in Ioi (0 : ℝ), (ψ (exp t) : ℂ) * Complex.exp (-s * t)) - 1 / (s - 1) := by
  have eq (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := Finset.Icc_succ_left_eq_Ioc _ _
  have hO : (fun n => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_of_le' (c := log 4 + 4) _ fun n => ?_
    have hψ := psi_le_const_mul_self (show (0 : ℝ) ≤ n by positivity)
    rw [eq, Real.rpow_one, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
    simpa only [psi, Nat.floor_natCast] using hψ
  have hr : residueClass (1 : ZMod 1) = fun n => ArithmeticFunction.vonMangoldt n := by
    ext n
    exact indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod 1) = 1} from Subsingleton.elim _ _) _
  rw [eqOn_LFunctionResidueClassAux (isUnit_one (M := ZMod 1)) (show 1 < s.re from hs)]
  dsimp only
  rw [hr, LSeries_eq_mul_integral_of_nonneg (fun n => ArithmeticFunction.vonMangoldt n)
    zero_le_one hs hO (fun _ => ArithmeticFunction.vonMangoldt_nonneg)]
  simp only [Nat.totient_one, Nat.cast_one, inv_one, eq, ← Complex.ofReal_sum]
  congr 2
  have h := integral_comp_exp_Ioi (fun y => (ψ y : ℂ) * (y : ℂ) ^ (-(s + 1))) 0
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

private def p (t : ℝ) : ℝ := ψ (exp t) * exp (-t)

private lemma p_nonneg (t : ℝ) : 0 ≤ p t :=
  mul_nonneg (psi_nonneg _) (exp_pos _).le

private lemma p_le (t : ℝ) : p t ≤ log 4 + 4 := by
  rw [p, exp_neg, mul_inv_le_iff₀ (exp_pos t)]
  exact psi_le_const_mul_self (exp_pos t).le

private lemma p_measurable : Measurable p :=
  (psi_mono.measurable.comp measurable_exp).mul (measurable_exp.comp measurable_id.neg)

private def err (t : ℝ) : ℝ :=
  p t - (Ici (0 : ℝ)).indicator (fun _ => 1) t

private lemma err_measurable : Measurable err :=
  p_measurable.sub (measurable_const.indicator measurableSet_Ici)

private lemma err_bound (t : ℝ) : |err t| ≤ log 4 + 5 := by
  rw [err, indicator, abs_le]
  split <;> constructor <;> linarith [p_nonneg t, p_le t]

private lemma err_neg (t : ℝ) (ht : t < 0) : err t = 0 := by
  have hψ : ψ (exp t) = 0 :=
    psi_eq_zero_of_lt_two ((exp_lt_one_iff.mpr ht).trans one_lt_two)
  simp [err, p, hψ, ht.not_ge]

private lemma err_slow (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → err x ≤ err y + ε := by
  have hc : ContinuousWithinAt (fun δ => (log 4 + 4) * (exp δ - 1)) (Ioi 0) 0 := by fun_prop
  obtain ⟨δ, hδ, hh⟩ := (eventually_mem_nhdsWithin.and
    (hc.tendsto.eventually (gt_mem_nhds (show (log 4 + 4) * (exp 0 - 1) < ε by simpa)))).exists
  change (log 4 + 4) * (exp δ - 1) < ε at hh
  refine ⟨δ, hδ, fun x y hx hxy hyd => ?_⟩
  have hb : p x ≤ p y * exp δ := by
    rw [p, p, mul_assoc, ← exp_add]
    exact mul_le_mul (psi_mono (exp_le_exp.mpr hxy)) (exp_le_exp.mpr (by linarith))
      (exp_pos _).le (psi_nonneg _)
  simp only [err, indicator_of_mem (mem_Ici.mpr hx),
    indicator_of_mem (mem_Ici.mpr (hx.trans hxy))]
  have hm := mul_le_mul_of_nonneg_right (p_le y)
    (sub_nonneg.mpr (one_le_exp (show 0 < δ from hδ).le))
  linarith

private def laplaceFn (s : ℂ) : ℂ :=
  (LFunctionResidueClassAux (1 : ZMod 1) (s + 1) - 1) / (s + 1)

private lemma laplaceFn_continuousOn : ContinuousOn laplaceFn {s | 0 ≤ s.re} := by
  have hre : ∀ s ∈ {z : ℂ | 0 ≤ z.re}, 1 ≤ (s + 1).re := fun s hs => by
    change 0 ≤ s.re at hs; simp; linarith
  refine ((ContinuousOn.comp (continuousOn_LFunctionResidueClassAux (1 : ZMod 1))
    (continuousOn_id.add continuousOn_const) hre).sub continuousOn_const).div
    (continuousOn_id.add continuousOn_const) ?_
  intro s hs h
  have := hre s hs
  norm_num [h] at this

private lemma err_laplace (s : ℂ) (hs : 0 < s.re) :
    laplaceFn s = ∫ t : ℝ, Complex.exp (-s * t) * err t := by
  have hs₁ : 1 < (s + 1).re := by simp; linarith
  have hs₀ : s ≠ 0 := by rintro rfl; simp at hs
  have hs1_ne : s + 1 ≠ 0 := by intro h; norm_num [h] at hs₁
  have hns : (-s).re < 0 := by simpa using hs
  let e : ℝ → ℂ := fun t => Complex.exp (-s * t)
  have hi : IntegrableOn e (Ioi 0) := integrableOn_exp_mul_complex_Ioi hns 0
  have hp : IntegrableOn (fun t => (p t : ℂ) * e t) (Ioi 0) :=
    Integrable.bdd_mul hi (Complex.continuous_ofReal.measurable.comp p_measurable).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Complex.norm_real, Real.norm_of_nonneg (p_nonneg t)]
        exact p_le t)
  have hind : (fun t : ℝ => Complex.exp (-s * t) * (err t : ℂ)) =
      (Ici (0 : ℝ)).indicator (fun t => (p t : ℂ) * e t - e t) := by
    ext1 t
    by_cases ht : 0 ≤ t
    · simp only [err, indicator_of_mem (mem_Ici.mpr ht), Complex.ofReal_sub, Complex.ofReal_one, e]
      ring
    · simp [err_neg t (lt_of_not_ge ht), ht]
  have he (t : ℝ) : (p t : ℂ) * e t = (ψ (exp t) : ℂ) * Complex.exp (-(s + 1) * t) := by
    dsimp only [p, e]
    rw [Complex.ofReal_mul, exp_neg, Complex.ofReal_inv, Complex.ofReal_exp,
      show -(s + 1) * (t : ℂ) = -s * t - t by ring, Complex.exp_sub]
    field_simp [Complex.exp_ne_zero (t : ℂ)]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_sub hp hi]
  simp_rw [he]
  have hray : (∫ t in Ioi (0 : ℝ), e t) = 1 / s := by
    dsimp only [e]
    rw [integral_exp_mul_complex_Ioi hns 0]
    simp [neg_div_neg_eq]
  have hm := mangoldt_integral hs₁
  rw [add_sub_cancel_right] at hm
  rw [hray, laplaceFn, hm]
  field_simp
  ring

/-- Chebyshev's $\psi(x)$ form of the rational prime number theorem: $\psi(x) / x \to 1$. -/
public theorem psi_ratio : Tendsto (fun u : ℝ => ψ u / u) atTop (𝓝 1) := by
  have he : Tendsto err atTop (𝓝 0) :=
    PIT.Tauberian.tendsto_of_slowDecrease err_measurable err_bound err_neg
      laplaceFn_continuousOn err_laplace err_slow
  have hl := (he.comp tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  simp [err, indicator, p, (log_pos hx).le, exp_neg, exp_log hx₀, div_eq_mul_inv]

/-- Chebyshev's $\theta(x)$ form of the rational prime number theorem: $\theta(x) / x \to 1$. -/
public theorem theta_ratio : Tendsto (fun u : ℝ => θ u / u) atTop (𝓝 1) := by
  have hs : sqrt =o[atTop] (fun u => u) := by
    refine isLittleO_iff_tendsto'
      (Eventually.of_forall fun x h => by change x = 0 at h; simp [h]) |>.mpr ?_
    refine tendsto_sqrt_atTop.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp
    field_simp
    exact (sq_sqrt hx.le).symm
  have hp := psi_ratio.sub (isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).tendsto_div_nhds_zero
  rw [sub_zero] at hp
  exact hp.congr fun _ => by simp [sub_div]

/-- Rational prime number theorem in prime-counting form:
$\pi(\lfloor x \rfloor) / (x / \log x) \to 1$ as $x \to \infty$. -/
public theorem primes_ratio :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / log x)) atTop (𝓝 1) := by
  have h := theta_ratio.add integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hℓ : 0 < log x := log_pos (by linarith)
  have h₀ : 0 < x := by linarith
  rw [primeCounting_eq_theta_div_log_add_integral hx, add_div]
  congr 1
  field_simp

/-- The prime-number-theorem scale $x / \log x$ diverges to $+\infty$ as $x \to \infty$. -/
public theorem tendsto_div_log_atTop : Tendsto (fun X : ℝ => X / log X) atTop atTop := by
  have h : Tendsto (fun X => log X / X) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (log_pos hx) (zero_lt_one.trans hx)
  exact h.inv_tendsto_nhdsGT_zero.congr fun _ => inv_div _ _

end TruthMines.Core.NumberTheory.Arith.Prime
