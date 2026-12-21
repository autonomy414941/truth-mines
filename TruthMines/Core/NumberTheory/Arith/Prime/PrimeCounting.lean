-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared Fourier-Tauberian API in Arith.Prime.Tauberian.
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.ZMod.Basic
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

/-! ### Prime Number Theorem in Arithmetic Progressions -/

/-- Chebyshev's $\psi(x; q, a)$ restricted to a residue class $a \in \mathbb{Z}/q\mathbb{Z}$. -/
@[expose] public def psiResidueClass {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0

/-- Chebyshev's $\theta(x; q, a)$ restricted to primes in $a \in \mathbb{Z}/q\mathbb{Z}$. -/
@[expose] public def thetaResidueClass {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ ⌊x⌋₊.primesLE, if (p : ZMod q) = a then Real.log p else 0

/-- Prime-counting function $\pi(N; q, a)$ for primes $p \le N$ with $(p : \mathrm{ZMod}\, q) = a$. -/
@[expose] public def primeCountingResidueClass {q : ℕ} (a : ZMod q) (N : ℕ) : ℕ :=
  (N.primesLE.filter fun p : ℕ => (p : ZMod q) = a).card

/-- Prime-counting function $\pi(N; q, S)$ for primes $p \le N$ with $(p : \mathrm{ZMod}\, q) \in S$. -/
@[expose] public def primeCountingResidueSet {q : ℕ} (S : Finset (ZMod q)) (N : ℕ) : ℕ :=
  (N.primesLE.filter fun p : ℕ => (p : ZMod q) ∈ S).card

private lemma psiResidueClass_eq_sum_residueClass {q : ℕ} (a : ZMod q) (x : ℝ) :
    psiResidueClass a x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, residueClass a n := by
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : (n : ZMod q) = a <;> simp [residueClass, hn]

private lemma psiResidueClass_nonneg {q : ℕ} (a : ZMod q) (x : ℝ) :
    0 ≤ psiResidueClass a x := by
  rw [psiResidueClass_eq_sum_residueClass]
  exact Finset.sum_nonneg fun n _ => residueClass_nonneg a n

private lemma psiResidueClass_le_psi {q : ℕ} (a : ZMod q) (x : ℝ) :
    psiResidueClass a x ≤ ψ x := by
  rw [psiResidueClass_eq_sum_residueClass, Chebyshev.psi]
  exact Finset.sum_le_sum fun n _ => residueClass_le a n

private lemma psiResidueClass_mono {q : ℕ} (a : ZMod q) : Monotone (psiResidueClass a) := by
  intro x y hxy
  rw [psiResidueClass_eq_sum_residueClass, psiResidueClass_eq_sum_residueClass]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    fun n _ _ => residueClass_nonneg a n

private lemma mangoldt_integral_residueClass {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {s : ℂ} (hs : 1 < s.re) :
    LFunctionResidueClassAux a s =
      s * (∫ t in Ioi (0 : ℝ), (psiResidueClass a (exp t) : ℂ) * Complex.exp (-s * t)) -
        (q.totient : ℂ)⁻¹ / (s - 1) := by
  have eq (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := Finset.Icc_succ_left_eq_Ioc _ _
  have hO : (fun n => ∑ k ∈ Finset.Icc 1 n, residueClass a k) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_of_le' (c := log 4 + 4) _ fun n => ?_
    have hψ := (psiResidueClass_le_psi a n).trans
      (psi_le_const_mul_self (show (0 : ℝ) ≤ n by positivity))
    rw [eq, Real.rpow_one, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)),
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => residueClass_nonneg a k)]
    simpa only [psiResidueClass_eq_sum_residueClass, Nat.floor_natCast] using hψ
  rw [eqOn_LFunctionResidueClassAux ha (show 1 < s.re from hs)]
  dsimp only
  rw [LSeries_eq_mul_integral_of_nonneg (residueClass a) zero_le_one hs hO (residueClass_nonneg a)]
  simp only [eq, ← Complex.ofReal_sum]
  congr 1
  congr 1
  have h := integral_comp_exp_Ioi (fun y => (psiResidueClass a y : ℂ) * (y : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h
  refine (setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_).trans (h.symm.trans ?_)
  · simp only [psiResidueClass_eq_sum_residueClass]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos t).ne'),
      ← Complex.ofReal_log (exp_pos t).le, log_exp, Complex.ofReal_exp, mul_left_comm,
      ← Complex.exp_add]
    congr 2
    ring

private def pRes {q : ℕ} (a : ZMod q) (t : ℝ) : ℝ := psiResidueClass a (exp t) * exp (-t)

private lemma pRes_nonneg {q : ℕ} (a : ZMod q) (t : ℝ) : 0 ≤ pRes a t :=
  mul_nonneg (psiResidueClass_nonneg a _) (exp_pos _).le

private lemma pRes_le {q : ℕ} (a : ZMod q) (t : ℝ) : pRes a t ≤ log 4 + 4 := by
  rw [pRes, exp_neg, mul_inv_le_iff₀ (exp_pos t)]
  exact (psiResidueClass_le_psi a _).trans (psi_le_const_mul_self (exp_pos t).le)

private lemma pRes_measurable {q : ℕ} (a : ZMod q) : Measurable (pRes a) :=
  ((psiResidueClass_mono a).measurable.comp measurable_exp).mul
    (measurable_exp.comp measurable_id.neg)

private def errRes {q : ℕ} (a : ZMod q) (t : ℝ) : ℝ :=
  pRes a t - (Ici (0 : ℝ)).indicator (fun _ => (q.totient : ℝ)⁻¹) t

private lemma errRes_measurable {q : ℕ} (a : ZMod q) : Measurable (errRes a) :=
  (pRes_measurable a).sub (measurable_const.indicator measurableSet_Ici)

private lemma errRes_bound {q : ℕ} [NeZero q] (a : ZMod q) (t : ℝ) : |errRes a t| ≤ log 4 + 5 := by
  have htot0 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  have htot1 : (q.totient : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  rw [errRes, indicator, abs_le]
  split <;> constructor <;> linarith [pRes_nonneg a t, pRes_le a t]

private lemma errRes_neg {q : ℕ} (a : ZMod q) (t : ℝ) (ht : t < 0) : errRes a t = 0 := by
  have hψ : ψ (exp t) = 0 :=
    psi_eq_zero_of_lt_two ((exp_lt_one_iff.mpr ht).trans one_lt_two)
  have ha0 : psiResidueClass a (exp t) = 0 :=
    le_antisymm ((psiResidueClass_le_psi a _).trans_eq hψ) (psiResidueClass_nonneg a _)
  simp [errRes, pRes, ha0, ht.not_ge]

private lemma errRes_slow {q : ℕ} (a : ZMod q) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → errRes a x ≤ errRes a y + ε := by
  have hc : ContinuousWithinAt (fun δ => (log 4 + 4) * (exp δ - 1)) (Ioi 0) 0 := by fun_prop
  obtain ⟨δ, hδ, hh⟩ := (eventually_mem_nhdsWithin.and
    (hc.tendsto.eventually (gt_mem_nhds (show (log 4 + 4) * (exp 0 - 1) < ε by simpa)))).exists
  change (log 4 + 4) * (exp δ - 1) < ε at hh
  refine ⟨δ, hδ, fun x y hx hxy hyd => ?_⟩
  have hb : pRes a x ≤ pRes a y * exp δ := by
    rw [pRes, pRes, mul_assoc, ← exp_add]
    exact mul_le_mul (psiResidueClass_mono a (exp_le_exp.mpr hxy)) (exp_le_exp.mpr (by linarith))
      (exp_pos _).le (psiResidueClass_nonneg a _)
  simp only [errRes, indicator_of_mem (mem_Ici.mpr hx),
    indicator_of_mem (mem_Ici.mpr (hx.trans hxy))]
  have hm := mul_le_mul_of_nonneg_right (pRes_le a y)
    (sub_nonneg.mpr (one_le_exp (show 0 < δ from hδ).le))
  linarith

private def laplaceFnRes {q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  (LFunctionResidueClassAux a (s + 1) - (q.totient : ℂ)⁻¹) / (s + 1)

private lemma laplaceFnRes_continuousOn {q : ℕ} [NeZero q] (a : ZMod q) :
    ContinuousOn (laplaceFnRes a) {s | 0 ≤ s.re} := by
  have hre : ∀ s ∈ {z : ℂ | 0 ≤ z.re}, 1 ≤ (s + 1).re := fun s hs => by
    change 0 ≤ s.re at hs; simp; linarith
  have hadd : ContinuousOn (fun s : ℂ => s + 1) {z : ℂ | 0 ≤ z.re} :=
    continuousOn_id.add continuousOn_const
  exact (((continuousOn_LFunctionResidueClassAux a).comp hadd hre).sub
    (continuousOn_const (c := (q.totient : ℂ)⁻¹))).div hadd fun s hs h => by
      have := hre s hs
      norm_num [h] at this

private lemma errRes_laplace {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (s : ℂ) (hs : 0 < s.re) :
    laplaceFnRes a s = ∫ t : ℝ, Complex.exp (-s * t) * errRes a t := by
  have hs₁ : 1 < (s + 1).re := by simp; linarith
  have hs₀ : s ≠ 0 := by rintro rfl; simp at hs
  have hs1_ne : s + 1 ≠ 0 := by intro h; norm_num [h] at hs₁
  have hns : (-s).re < 0 := by simpa using hs
  let e : ℝ → ℂ := fun t => Complex.exp (-s * t)
  have hi : IntegrableOn e (Ioi 0) := integrableOn_exp_mul_complex_Ioi hns 0
  have hic : IntegrableOn (fun t => (q.totient : ℂ)⁻¹ * e t) (Ioi 0) := hi.const_mul _
  have hp : IntegrableOn (fun t => (pRes a t : ℂ) * e t) (Ioi 0) :=
    Integrable.bdd_mul hi
      (Complex.continuous_ofReal.measurable.comp (pRes_measurable a)).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Complex.norm_real, Real.norm_of_nonneg (pRes_nonneg a t)]
        exact pRes_le a t)
  have hind : (fun t : ℝ => Complex.exp (-s * t) * (errRes a t : ℂ)) =
      (Ici (0 : ℝ)).indicator (fun t => (pRes a t : ℂ) * e t - (q.totient : ℂ)⁻¹ * e t) := by
    ext1 t
    by_cases ht : 0 ≤ t
    · simp only [errRes, indicator_of_mem (mem_Ici.mpr ht), Complex.ofReal_sub,
        Complex.ofReal_inv, Complex.ofReal_natCast, e]
      ring
    · simp [errRes_neg a t (lt_of_not_ge ht), ht]
  have he (t : ℝ) :
      (pRes a t : ℂ) * e t = (psiResidueClass a (exp t) : ℂ) * Complex.exp (-(s + 1) * t) := by
    dsimp only [pRes, e]
    rw [Complex.ofReal_mul, exp_neg, Complex.ofReal_inv, Complex.ofReal_exp,
      show -(s + 1) * (t : ℂ) = -s * t - t by ring, Complex.exp_sub]
    field_simp [Complex.exp_ne_zero (t : ℂ)]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_sub hp hic]
  simp_rw [he]
  have hray : (∫ t in Ioi (0 : ℝ), (q.totient : ℂ)⁻¹ * e t) = (q.totient : ℂ)⁻¹ / s := by
    dsimp only [e]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hns 0]
    simp [div_eq_mul_inv]
  have hm := mangoldt_integral_residueClass ha hs₁
  rw [add_sub_cancel_right] at hm
  rw [hray, laplaceFnRes, hm]
  field_simp
  ring

/-- Chebyshev's $\psi(x; q, a)$ form of the prime number theorem in arithmetic progressions:
$\psi(x; q, a) / x \to 1 / \varphi(q)$ for every invertible residue class $a \in (\mathbb{Z}/q\mathbb{Z})^\times$. -/
public theorem psiResidueClass_ratio {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun u : ℝ => psiResidueClass a u / u) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have he : Tendsto (errRes a) atTop (𝓝 0) :=
    PIT.Tauberian.tendsto_of_slowDecrease (errRes_measurable a) (errRes_bound a) (errRes_neg a)
      (laplaceFnRes_continuousOn a) (errRes_laplace ha) (errRes_slow a)
  have hl := (he.comp tendsto_log_atTop).add_const (q.totient : ℝ)⁻¹
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  simp [errRes, indicator, pRes, (log_pos hx).le, exp_neg, exp_log hx₀, div_eq_mul_inv]

/-- Chebyshev's $\theta(x; q, a)$ form of the prime number theorem in arithmetic progressions:
$\theta(x; q, a) / x \to 1 / \varphi(q)$ for every invertible residue class $a \in (\mathbb{Z}/q\mathbb{Z})^\times$. -/
public theorem thetaResidueClass_ratio {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun u : ℝ => thetaResidueClass a u / u) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hprimes (m : ℕ) : m.primesLE = (Finset.Ioc 0 m).filter Nat.Prime := by
    ext n
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun ⟨hle, hp⟩ => ⟨⟨hp.pos, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩⟩
  have hdiff_bounds (u : ℝ) :
      0 ≤ psiResidueClass a u - thetaResidueClass a u ∧
        psiResidueClass a u - thetaResidueClass a u ≤ ψ u - θ u := by
    rw [psiResidueClass, thetaResidueClass, Chebyshev.psi, Chebyshev.theta_eq_sum_primesLE,
      hprimes ⌊u⌋₊, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    have hterm (n : ℕ) :
        0 ≤ ArithmeticFunction.vonMangoldt n - (if n.Prime then Real.log n else 0) := by
      by_cases hp : n.Prime
      · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [hp, ArithmeticFunction.vonMangoldt_nonneg]
    refine ⟨Finset.sum_nonneg fun n _ => ?_, Finset.sum_le_sum fun n _ => ?_⟩
    · by_cases hn : (n : ZMod q) = a
      · simpa [hn] using hterm n
      · simp [hn]
    · by_cases hn : (n : ZMod q) = a
      · simp [hn]
      · simpa [hn] using hterm n
  have hzero : Tendsto (fun u : ℝ => (ψ u - θ u) / u) atTop (𝓝 0) := by
    simpa [sub_div] using psi_ratio.sub theta_ratio
  have hsub : Tendsto (fun u : ℝ => (psiResidueClass a u - thetaResidueClass a u) / u)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with u hu
      exact div_nonneg (hdiff_bounds u).1 hu.le
    · filter_upwards [eventually_gt_atTop 0] with u hu
      exact div_le_div_of_nonneg_right (hdiff_bounds u).2 hu.le
  simpa [sub_div] using (psiResidueClass_ratio ha).sub hsub

/-- Continuous prime-counting form of the prime number theorem in arithmetic progressions:
$\pi(\lfloor x \rfloor; q, a) / (x / \log x) \to 1 / \varphi(q)$. -/
public theorem primeCountingResidueClass_div_log_ratio {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (primeCountingResidueClass a ⌊x⌋₊ : ℝ) / (x / log x))
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hdiff_bounds {x : ℝ} (hx : 0 ≤ x) :
      0 ≤ (primeCountingResidueClass a ⌊x⌋₊ : ℝ) * log x - thetaResidueClass a x ∧
        (primeCountingResidueClass a ⌊x⌋₊ : ℝ) * log x - thetaResidueClass a x ≤
          (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x - θ x := by
    have h1 : (primeCountingResidueClass a ⌊x⌋₊ : ℝ) * log x - thetaResidueClass a x =
        ∑ p ∈ ⌊x⌋₊.primesLE, if (p : ZMod q) = a then log x - log p else 0 := by
      rw [primeCountingResidueClass, Finset.card_filter, Nat.cast_sum, Finset.sum_mul,
        thetaResidueClass, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : (p : ZMod q) = a <;> simp [hp]
    have h2 : (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x - θ x =
        ∑ p ∈ ⌊x⌋₊.primesLE, (log x - log p) := by
      rw [← Nat.primesLE_card_eq_primeCounting, Chebyshev.theta_eq_sum_primesLE,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hterm {p : ℕ} (hp : p ∈ ⌊x⌋₊.primesLE) : 0 ≤ log x - log p := by
      rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
      exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hpr.pos)
        ((by exact_mod_cast hle : (p : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx)))
    rw [h1, h2]
    refine ⟨Finset.sum_nonneg fun p hp => ?_, Finset.sum_le_sum fun p hp => ?_⟩
    · by_cases hpa : (p : ZMod q) = a <;> simp [hpa, hterm hp]
    · by_cases hpa : (p : ZMod q) = a <;> simp [hpa, hterm hp]
  have hunit : Tendsto (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) * log x - θ x) / x)
      atTop (𝓝 0) := by
    have h := primes_ratio.sub theta_ratio
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
    have hl0 : log x ≠ 0 := (log_pos hx).ne'
    field_simp
  have hgap : Tendsto
      (fun x : ℝ => ((primeCountingResidueClass a ⌊x⌋₊ : ℝ) * log x - thetaResidueClass a x) / x)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hunit ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (hdiff_bounds hx.le).1 hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_le_div_of_nonneg_right (hdiff_bounds hx.le).2 hx.le
  have hsum := (thetaResidueClass_ratio ha).add hgap
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : log x ≠ 0 := (log_pos hx).ne'
  field_simp
  ring

/-- Natural-number prime-counting form $\pi(N; q, a) / (N / \log N) \to 1 / \varphi(q)$. -/
public theorem primeCountingResidueClass_nat_div_log_tendsto {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    Tendsto (fun N : ℕ => (primeCountingResidueClass a N : ℝ) / ((N : ℝ) / log N))
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have h := (primeCountingResidueClass_div_log_ratio ha).comp tendsto_natCast_atTop_atTop
  exact h.congr fun N => by simp [Function.comp_apply, Nat.floor_natCast]

/-- Relative-density prime number theorem in arithmetic progressions:
$\pi(N; q, a) / \pi(N) \to 1 / \varphi(q)$ as $N \to \infty$. -/
public theorem primeCountingResidueClass_ratio {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun N : ℕ => (primeCountingResidueClass a N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hden : Tendsto (fun N : ℕ => (N.primeCounting : ℝ) / ((N : ℝ) / log N)) atTop (𝓝 1) :=
    (primes_ratio.comp tendsto_natCast_atTop_atTop).congr fun N => by
      simp [Function.comp_apply, Nat.floor_natCast]
  have hdiv := (primeCountingResidueClass_nat_div_log_tendsto ha).div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 1,
    tendsto_div_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop 0] with N _ hscale
  dsimp only [Function.comp_apply, Pi.div_apply] at hscale ⊢
  exact div_div_div_cancel_right₀ hscale.ne' _ _

private lemma primeCountingResidueSet_eq_sum {q : ℕ} (S : Finset (ZMod q)) (N : ℕ) :
    primeCountingResidueSet S N = ∑ b ∈ S, primeCountingResidueClass b N := by
  rw [primeCountingResidueSet]
  have hdisj : (S : Set (ZMod q)).PairwiseDisjoint
      (fun b : ZMod q => N.primesLE.filter fun p : ℕ => (p : ZMod q) = b) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hbij : N.primesLE.filter (fun p : ℕ => (p : ZMod q) ∈ S) =
      S.biUnion (fun b => N.primesLE.filter fun p : ℕ => (p : ZMod q) = b) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hp, hs⟩ => ⟨(p : ZMod q), hs, hp, rfl⟩,
      fun ⟨b, hb, hp, heq⟩ => ⟨hp, heq ▸ hb⟩⟩
  rw [hbij, Finset.card_biUnion hdisj]
  rfl

/-- Relative-density prime number theorem for a finite set $S \subseteq (\mathbb{Z}/q\mathbb{Z})^\times$:
$\pi(N; q, S) / \pi(N) \to \#S / \varphi(q)$. -/
public theorem primeCountingResidueSet_ratio {q : ℕ} [NeZero q] {S : Finset (ZMod q)}
    (hS : ∀ b ∈ S, IsUnit b) :
    Tendsto (fun N : ℕ => (primeCountingResidueSet S N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 ((S.card : ℝ) / q.totient)) := by
  have hsum : Tendsto
      (fun N : ℕ => ∑ b ∈ S, (primeCountingResidueClass b N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 (∑ _b ∈ S, (q.totient : ℝ)⁻¹)) :=
    tendsto_finsetSum S fun b hb => primeCountingResidueClass_ratio (hS b hb)
  rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hsum
  refine hsum.congr fun N => ?_
  rw [primeCountingResidueSet_eq_sum, Nat.cast_sum, Finset.sum_div]

end TruthMines.Core.NumberTheory.Arith.Prime
