import TruthMines.RiemannHypothesis.XiCriticalStripAndResolventBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pole-Trace Volterra Duality, Laplace Pole Kernel, and Scalar Free-Model Exponential Obstruction

Establishes two analytic identities and a fixed-exponential impossibility theorem motivated by
Andrews–Connes–La Gatta (`arXiv:2611.13129v1`, Nov 2026) and Suzuki (`arXiv:2606.09096v4`, Nov 2026):

1. **Pole-Sector Quadratic Cancellation & Bijective Volterra Hyperbolic Duality**:
   Summing the even and odd window pole vectors `ρ_ev, ρ_odd` cancels both `sinh^2 a` and `a^2`
   pole terms into `32 * a * sinh a` and reduces the combined autocorrelation to `8 * sinh(a - t/2)`
   with exact improper Laplace transform `8 / (p^2 - 1) * exp(-p * (t / 2))` for `1 < p`.
   Moreover, the Volterra hyperbolic operator
   `volterraHyperbolicTransform g a = -8 * g(2a) - 8 * ∫ u in 0..a, sinh(a - u) * g(2u)` and its
   normalized inverse
   `volterraHyperbolicInverse T t = -(1 / 8) * volterraLinearInverse T (t / 2)` (where
   `volterraLinearInverse T a = T(a) - ∫ v in 0..a, (a - v) * T(v)`) form an exact two-sided
   bijection on `C^0(ℝ, ℝ)`.
2. **Scalar Free-Model Boundary Determinant Collapse & Fixed-Exponential Xi Ratio Impossibility**:
   The scalar free-exponential model expression
   `suzukiRadicalResolventPi μ a z = (-2i * sinh((1 + iz)a) - 2i * sinh((1 - iz)a)) / μ^2`
   (`μ ≠ 0`, `a > 0`) collapses identically to `(-4 * I / μ^2) * sinh(a) * cos(z * a)`, vanishing
   if and only if `cos(z * a) = 0`, with normalized upper-half-plane limit `-I / μ^2`.
   Furthermore, no `a`-independent fixed exponential `C * exp(i * κ * z)` (`C, κ ∈ ℂ`) on the upper
   half-plane `0 < z.im` can satisfy the identity
   `ξ(1/2 - iz) = C * exp(i * κ * z) * (ξ(1/2 - iz) + ξ'(1/2 - iz))`. (Note: Suzuki's
   `arXiv:2606.09096v4`, `(1.11)–(1.12)` and Corollary 1.6 use the full deficiency vectors of the
   shifted operator and allow an `a`-dependent analytic gauge before taking `a → +∞`, so excluding
   a fixed exponential for the scalar free model does not obstruct Corollary 1.6.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.RiemannHypothesis

open Complex Filter Topology

/-! ## Pole-Sector Cancellation and Improper Laplace Kernel Identity -/

/-- Autocorrelation `(ρ_ev * ρ_ev^*)(e^t)` of the Andrews–Connes–La Gatta even pole vector on `[0, 2a]`. -/
noncomputable def poleEvenAutocorr (a t : ℝ) : ℝ :=
  2 * Real.exp (a - t / 2) - 2 * Real.exp (t / 2 - a) +
    (Real.exp (t / 2) + Real.exp (-t / 2)) * (2 * a - t)

/-- Autocorrelation `(ρ_odd * ρ_odd^*)(e^t)` of the Andrews–Connes–La Gatta odd pole vector on `[0, 2a]`. -/
noncomputable def poleOddAutocorr (a t : ℝ) : ℝ :=
  2 * Real.exp (a - t / 2) - 2 * Real.exp (t / 2 - a) -
    (Real.exp (t / 2) + Real.exp (-t / 2)) * (2 * a - t)

/-- Exact cancellation of `(2a - t)` in the combined pole autocorrelation:
`poleEvenAutocorr a t + poleOddAutocorr a t = 8 * Real.sinh (a - t / 2)`. -/
theorem poleAutocorr_sum_eq_sinh (a t : ℝ) :
    poleEvenAutocorr a t + poleOddAutocorr a t = 8 * Real.sinh (a - t / 2) := by
  unfold poleEvenAutocorr poleOddAutocorr
  rw [Real.sinh_eq]
  have hneg : -(a - t / 2) = t / 2 - a := by ring
  rw [hneg]
  ring

/-- Combined squared `L^2` norm `(ρ_ev * ρ_ev^* + ρ_odd * ρ_odd^*)(1) = 8 * Real.sinh a`. -/
theorem poleNormSq_sum_eq_sinh (a : ℝ) :
    poleEvenAutocorr a 0 + poleOddAutocorr a 0 = 8 * Real.sinh a := by
  simpa using poleAutocorr_sum_eq_sinh a 0

/-- Explicit pole contribution `W_{0,2}(ρ_ev * ρ_ev^*) = 2 * (2 * sinh a + 2 * a)^2`. -/
noncomputable def poleTermEven (a : ℝ) : ℝ :=
  2 * (2 * Real.sinh a + 2 * a) ^ 2

/-- Explicit pole contribution `W_{0,2}(ρ_odd * ρ_odd^*) = -2 * (2 * sinh a - 2 * a)^2`. -/
noncomputable def poleTermOdd (a : ℝ) : ℝ :=
  -2 * (2 * Real.sinh a - 2 * a) ^ 2

/-- Miraculous quadratic cancellation in the 2D pole trace: both `sinh^2 a` and `a^2` cancel
identically, leaving `32 * a * Real.sinh a`. -/
theorem poleTerm_sum_cancels_quadratic (a : ℝ) :
    poleTermEven a + poleTermOdd a = 32 * a * Real.sinh a := by
  unfold poleTermEven poleTermOdd
  ring

/-- Explicit antiderivative for the Laplace transform of `a ↦ exp(-p * a) * (8 * sinh(a - t / 2))`. -/
noncomputable def poleLaplaceAntideriv (p t a : ℝ) : ℝ :=
  -(8 / (p ^ 2 - 1)) * Real.exp (-p * a) *
    (p * Real.sinh (a - t / 2) + Real.cosh (a - t / 2))

theorem hasDerivAt_poleLaplaceAntideriv {p : ℝ} (hp : p ^ 2 - 1 ≠ 0) (t a : ℝ) :
    HasDerivAt (poleLaplaceAntideriv p t) (Real.exp (-p * a) * (8 * Real.sinh (a - t / 2))) a := by
  unfold poleLaplaceAntideriv
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-p * x)) (Real.exp (-p * a) * (-p)) a := by
    have hlin : HasDerivAt (fun x : ℝ => -p * x) (-p) a := by
      simpa using (hasDerivAt_id a).const_mul (-p)
    exact hlin.exp
  have hshift : HasDerivAt (fun x : ℝ => x - t / 2) 1 a := by
    simpa using (hasDerivAt_id a).sub_const (t / 2)
  have hsh : HasDerivAt (fun x : ℝ => Real.sinh (x - t / 2)) (Real.cosh (a - t / 2)) a := by
    simpa using hshift.sinh
  have hch : HasDerivAt (fun x : ℝ => Real.cosh (x - t / 2)) (Real.sinh (a - t / 2)) a := by
    simpa using hshift.cosh
  have hcomb : HasDerivAt
      (fun x : ℝ => p * Real.sinh (x - t / 2) + Real.cosh (x - t / 2))
      (p * Real.cosh (a - t / 2) + Real.sinh (a - t / 2)) a :=
    (hsh.const_mul p).add hch
  have hprod := (hexp.const_mul (-(8 / (p ^ 2 - 1)))).mul hcomb
  refine hprod.congr_deriv ?_
  field_simp [hp]
  ring

/-- Finite-horizon Laplace integral identity for the combined pole autocorrelation kernel. -/
theorem poleAutocorr_laplace_interval {p : ℝ} (hp : p ^ 2 - 1 ≠ 0) (t R : ℝ) :
    ∫ a in (t / 2)..R, Real.exp (-p * a) * (8 * Real.sinh (a - t / 2)) =
      poleLaplaceAntideriv p t R + (8 / (p ^ 2 - 1)) * Real.exp (-p * (t / 2)) := by
  have hderiv : ∀ a ∈ Set.uIcc (t / 2) R,
      HasDerivAt (poleLaplaceAntideriv p t)
        (Real.exp (-p * a) * (8 * Real.sinh (a - t / 2))) a :=
    fun a _ => hasDerivAt_poleLaplaceAntideriv hp t a
  have hint : IntervalIntegrable
      (fun a : ℝ => Real.exp (-p * a) * (8 * Real.sinh (a - t / 2)))
      MeasureTheory.volume (t / 2) R := by
    have hc : Continuous (fun a : ℝ => Real.exp (-p * a) * (8 * Real.sinh (a - t / 2))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul (Real.continuous_sinh.comp
          (continuous_id.sub continuous_const)))
    exact hc.intervalIntegrable (t / 2) R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold poleLaplaceAntideriv
  simp [Real.sinh_zero, Real.cosh_zero]

/-- Exact improper Laplace transform of the combined pole autocorrelation kernel for `1 < p`:
`lim_{R → ∞} ∫_{t/2}^R e^{-p a} * 8 sinh(a - t/2) da = (8 / (p^2 - 1)) * e^{-p t / 2}`. -/
theorem poleAutocorr_laplace_tendsto {p : ℝ} (hp : 1 < p) (t : ℝ) :
    Tendsto (fun R : ℝ => ∫ a in (t / 2)..R, Real.exp (-p * a) * (8 * Real.sinh (a - t / 2)))
      atTop (𝓝 ((8 / (p ^ 2 - 1)) * Real.exp (-p * (t / 2)))) := by
  have hne : p ^ 2 - 1 ≠ 0 := by nlinarith
  simp_rw [poleAutocorr_laplace_interval hne t]
  suffices hzero : Tendsto (poleLaplaceAntideriv p t) atTop (𝓝 0) by
    simpa using hzero.add_const ((8 / (p ^ 2 - 1)) * Real.exp (-p * (t / 2)))
  have hrewrite : poleLaplaceAntideriv p t =
      fun R : ℝ => -(4 / (p ^ 2 - 1)) *
        ((p + 1) * Real.exp (-t / 2) * Real.exp (-(p - 1) * R) -
         (p - 1) * Real.exp (t / 2) * Real.exp (-(p + 1) * R)) := by
    ext R
    unfold poleLaplaceAntideriv
    rw [Real.sinh_eq, Real.cosh_eq]
    have e1 : -p * R + (R - t / 2) = -t / 2 + (-(p - 1) * R) := by ring
    have e2 : -p * R + -(R - t / 2) = t / 2 + (-(p + 1) * R) := by ring
    have m1 : Real.exp (-p * R) * Real.exp (R - t / 2) =
        Real.exp (-t / 2) * Real.exp (-(p - 1) * R) := by
      rw [← Real.exp_add, ← Real.exp_add, e1]
    have m2 : Real.exp (-p * R) * Real.exp (-(R - t / 2)) =
        Real.exp (t / 2) * Real.exp (-(p + 1) * R) := by
      rw [← Real.exp_add, ← Real.exp_add, e2]
    linear_combination (-(4 / (p ^ 2 - 1)) * (p + 1)) * m1 +
      ((4 / (p ^ 2 - 1)) * (p - 1)) * m2
  rw [hrewrite]
  have ht1 : Tendsto (fun R : ℝ => Real.exp (-(p - 1) * R)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have ht2 : Tendsto (fun R : ℝ => Real.exp (-(p + 1) * R)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have hsub := ((ht1.const_mul ((p + 1) * Real.exp (-t / 2))).sub
    (ht2.const_mul ((p - 1) * Real.exp (t / 2)))).const_mul (-(4 / (p ^ 2 - 1)))
  simpa using hsub

/-! ## Exact Bijective Volterra Hyperbolic Duality on `C^0(ℝ, ℝ)` -/

/-- The Volterra hyperbolic operator mapping Suzuki's screw function `g` to Connes's pole trace:
`𝒱[g](a) = -8 * g(2a) - 8 * ∫ u in 0..a, sinh(a - u) * g(2u)`. -/
noncomputable def volterraHyperbolicTransform (g : ℝ → ℝ) (a : ℝ) : ℝ :=
  -8 * g (2 * a) - 8 * ∫ u in (0 : ℝ)..a, Real.sinh (a - u) * g (2 * u)

/-- The inverse linear-kernel Volterra operator `ℐ[T](a) = T(a) - ∫ v in 0..a, (a - v) * T(v)`. -/
noncomputable def volterraLinearInverse (T : ℝ → ℝ) (a : ℝ) : ℝ :=
  T a - ∫ v in (0 : ℝ)..a, (a - v) * T v

private lemma real_sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma real_sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Nonpositivity of Suzuki's screw kernel (`g(t) ≤ 0` for `t ≥ 0`) immediately implies
nonnegativity of the pole-sector Volterra trace `0 ≤ 𝒱[g](a)` for all `0 ≤ a`. -/
theorem volterraHyperbolicTransform_nonneg_of_nonpos {g : ℝ → ℝ}
    (hg_nonpos : ∀ t : ℝ, 0 ≤ t → g t ≤ 0) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ volterraHyperbolicTransform g a := by
  unfold volterraHyperbolicTransform
  have hterm : 0 ≤ -8 * g (2 * a) := by
    have := hg_nonpos (2 * a) (by linarith)
    linarith
  have hint_neg : 0 ≤ ∫ u in (0 : ℝ)..a, -(Real.sinh (a - u) * g (2 * u)) := by
    apply intervalIntegral.integral_nonneg ha
    intro u hu
    have hsinh : 0 ≤ Real.sinh (a - u) := real_sinh_nonneg_of_nonneg (by linarith [hu.2])
    have hgu : g (2 * u) ≤ 0 := hg_nonpos (2 * u) (by linarith [hu.1])
    have hmul : Real.sinh (a - u) * g (2 * u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsinh hgu
    linarith
  rw [intervalIntegral.integral_neg] at hint_neg
  linarith

/-- Exact resolvent kernel identity `∫ v in u..a, (a - v) * sinh(v - u) = sinh(a - u) - (a - u)`. -/
theorem volterra_kernel_resolvent_identity (a u : ℝ) :
    ∫ v in u..a, (a - v) * Real.sinh (v - u) = Real.sinh (a - u) - (a - u) := by
  let F : ℝ → ℝ := fun v => (a - v) * Real.cosh (v - u) + Real.sinh (v - u)
  have hderiv : ∀ v ∈ Set.uIcc u a, HasDerivAt F ((a - v) * Real.sinh (v - u)) v := by
    intro v _
    dsimp [F]
    have h1 : HasDerivAt (fun w : ℝ => a - w) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub a
    have hsub : HasDerivAt (fun w : ℝ => w - u) 1 v := by
      simpa using (hasDerivAt_id v).sub_const u
    have h2 : HasDerivAt (fun w : ℝ => Real.cosh (w - u)) (Real.sinh (v - u)) v := by
      simpa using hsub.cosh
    have h3 : HasDerivAt (fun w : ℝ => Real.sinh (w - u)) (Real.cosh (v - u)) v := by
      simpa using hsub.sinh
    refine ((h1.mul h2).add h3).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun v => (a - v) * Real.sinh (v - u)) MeasureTheory.volume u a := by
    have hc : Continuous (fun v : ℝ => (a - v) * Real.sinh (v - u)) :=
      (continuous_const.sub continuous_id).mul
        (Real.continuous_sinh.comp (continuous_id.sub continuous_const))
    exact hc.intervalIntegrable u a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  simp [Real.cosh_zero, Real.sinh_zero]

private lemma sinh_sub_formula (v u : ℝ) :
    Real.sinh (v - u) = Real.sinh v * Real.cosh u - Real.cosh v * Real.sinh u := by
  simp only [Real.sinh_eq, Real.cosh_eq]
  have e1 : v - u = v + (-u) := by ring
  have e2 : -(v + (-u)) = -v + u := by ring
  rw [e1, e2, Real.exp_add, Real.exp_add]
  ring

private lemma cosh_sub_formula (v u : ℝ) :
    Real.cosh (v - u) = Real.cosh v * Real.cosh u - Real.sinh v * Real.sinh u := by
  simp only [Real.sinh_eq, Real.cosh_eq]
  have e1 : v - u = v + (-u) := by ring
  have e2 : -(v + (-u)) = -v + u := by ring
  rw [e1, e2, Real.exp_add, Real.exp_add]
  ring

/-- Separable-primitive Fundamental Theorem of Calculus proof of the triangle Volterra identity:
for every continuous `f : ℝ → ℝ` and every `a : ℝ`,
`∫ v in 0..a, (a - v) * (∫ u in 0..v, sinh(v - u) * f u) = ∫ u in 0..a, (sinh(a - u) - (a - u)) * f u`. -/
theorem volterra_triangle_sinh_identity {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    (∫ v in (0 : ℝ)..a, (a - v) * (∫ u in (0 : ℝ)..v, Real.sinh (v - u) * f u)) =
      ∫ u in (0 : ℝ)..a, (Real.sinh (a - u) - (a - u)) * f u := by
  let C : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, Real.cosh u * f u
  let S : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, Real.sinh u * f u
  let J : ℝ → ℝ := fun v => Real.sinh v * C v - Real.cosh v * S v
  let K : ℝ → ℝ := fun v => Real.cosh v * C v - Real.sinh v * S v
  have hCf_cont : Continuous (fun u => Real.cosh u * f u) := Real.continuous_cosh.mul hf
  have hSf_cont : Continuous (fun u => Real.sinh u * f u) := Real.continuous_sinh.mul hf
  have hC_deriv : ∀ v : ℝ, HasDerivAt C (Real.cosh v * f v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hCf_cont.intervalIntegrable 0 v)
      hCf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hCf_cont.continuousAt
  have hS_deriv : ∀ v : ℝ, HasDerivAt S (Real.sinh v * f v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hSf_cont.intervalIntegrable 0 v)
      hSf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hSf_cont.continuousAt
  have hJ_eq : ∀ v : ℝ, (∫ u in (0 : ℝ)..v, Real.sinh (v - u) * f u) = J v := by
    intro v
    have hcongr : (fun u : ℝ => Real.sinh (v - u) * f u) =
        fun u : ℝ => Real.sinh v * (Real.cosh u * f u) - Real.cosh v * (Real.sinh u * f u) := by
      ext u
      rw [sinh_sub_formula]
      ring
    rw [hcongr, intervalIntegral.integral_sub
      ((hCf_cont.intervalIntegrable 0 v).const_mul (Real.sinh v))
      ((hSf_cont.intervalIntegrable 0 v).const_mul (Real.cosh v)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hJ_deriv : ∀ v : ℝ, HasDerivAt J (K v) v := by
    intro v
    dsimp [J, K]
    refine (((Real.hasDerivAt_sinh v).mul (hC_deriv v)).sub
      ((Real.hasDerivAt_cosh v).mul (hS_deriv v))).congr_deriv ?_
    ring
  have hK_deriv : ∀ v : ℝ, HasDerivAt K (J v + f v) v := by
    intro v
    dsimp [J, K]
    have hcs : Real.cosh v ^ 2 - Real.sinh v ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq v
    refine (((Real.hasDerivAt_cosh v).mul (hC_deriv v)).sub
      ((Real.hasDerivAt_sinh v).mul (hS_deriv v))).congr_deriv ?_
    linear_combination (f v) * hcs
  let Φ : ℝ → ℝ := fun v => (a - v) * K v + J v
  have hΦ_deriv : ∀ v ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt Φ ((a - v) * J v + (a - v) * f v) v := by
    intro v _
    dsimp [Φ]
    have h1 : HasDerivAt (fun w : ℝ => a - w) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub a
    refine (((h1.mul (hK_deriv v)).add (hJ_deriv v))).congr_deriv ?_
    ring
  have hC_cont : Continuous C := continuous_iff_continuousAt.mpr fun v => (hC_deriv v).continuousAt
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun v => (hS_deriv v).continuousAt
  have hJ_cont : Continuous J :=
    (Real.continuous_sinh.mul hC_cont).sub (Real.continuous_cosh.mul hS_cont)
  have hint1 : IntervalIntegrable (fun v => (a - v) * J v) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun v : ℝ => (a - v) * J v) :=
      (continuous_const.sub continuous_id).mul hJ_cont
    exact hc.intervalIntegrable 0 a
  have hint2 : IntervalIntegrable (fun v => (a - v) * f v) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun v : ℝ => (a - v) * f v) :=
      (continuous_const.sub continuous_id).mul hf
    exact hc.intervalIntegrable 0 a
  have hint_sh : IntervalIntegrable (fun u => Real.sinh (a - u) * f u) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun u : ℝ => Real.sinh (a - u) * f u) :=
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id)).mul hf
    exact hc.intervalIntegrable 0 a
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hΦ_vals : Φ a - Φ 0 = J a := by
    dsimp [Φ, J, K, C, S]
    simp [Real.sinh_zero, Real.cosh_zero]
  rw [hΦ_vals] at hftc
  simp_rw [hJ_eq]
  have hJa : J a = ∫ u in (0 : ℝ)..a, Real.sinh (a - u) * f u := (hJ_eq a).symm
  rw [hJa] at hftc
  have hrhs : (∫ u in (0 : ℝ)..a, (Real.sinh (a - u) - (a - u)) * f u) =
      (∫ u in (0 : ℝ)..a, Real.sinh (a - u) * f u) - ∫ u in (0 : ℝ)..a, (a - u) * f u := by
    have hsub_fn : (fun u : ℝ => (Real.sinh (a - u) - (a - u)) * f u) =
        fun u : ℝ => Real.sinh (a - u) * f u - (a - u) * f u := by
      ext u; ring
    rw [hsub_fn, intervalIntegral.integral_sub hint_sh hint2]
  linarith

/-- Continuity of `volterraHyperbolicTransform g` for continuous `g`. -/
theorem continuous_volterraHyperbolicTransform {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (volterraHyperbolicTransform g) := by
  have hf : Continuous (fun u : ℝ => g (2 * u)) := hg.comp (continuous_const.mul continuous_id)
  have hCf : Continuous (fun u : ℝ => Real.cosh u * g (2 * u)) := Real.continuous_cosh.mul hf
  have hSf : Continuous (fun u : ℝ => Real.sinh u * g (2 * u)) := Real.continuous_sinh.mul hf
  have hC : Continuous (fun a : ℝ => ∫ u in (0 : ℝ)..a, Real.cosh u * g (2 * u)) :=
    intervalIntegral.differentiable_integral_of_continuous hCf |>.continuous
  have hS : Continuous (fun a : ℝ => ∫ u in (0 : ℝ)..a, Real.sinh u * g (2 * u)) :=
    intervalIntegral.differentiable_integral_of_continuous hSf |>.continuous
  have heq : volterraHyperbolicTransform g = fun a : ℝ =>
      -8 * g (2 * a) - 8 * (Real.sinh a * (∫ u in (0 : ℝ)..a, Real.cosh u * g (2 * u)) -
        Real.cosh a * (∫ u in (0 : ℝ)..a, Real.sinh u * g (2 * u))) := by
    ext a
    unfold volterraHyperbolicTransform
    have hcongr : (fun u : ℝ => Real.sinh (a - u) * g (2 * u)) =
        fun u : ℝ => Real.sinh a * (Real.cosh u * g (2 * u)) -
          Real.cosh a * (Real.sinh u * g (2 * u)) := by
      ext u; rw [sinh_sub_formula]; ring
    have hiC : IntervalIntegrable (fun u : ℝ => Real.sinh a * (Real.cosh u * g (2 * u)))
        MeasureTheory.volume 0 a := (hCf.intervalIntegrable 0 a).const_mul (Real.sinh a)
    have hiS : IntervalIntegrable (fun u : ℝ => Real.cosh a * (Real.sinh u * g (2 * u)))
        MeasureTheory.volume 0 a := (hSf.intervalIntegrable 0 a).const_mul (Real.cosh a)
    rw [hcongr, intervalIntegral.integral_sub hiC hiS,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq]
  exact (continuous_const.mul (hg.comp (continuous_const.mul continuous_id))).sub
    (continuous_const.mul ((Real.continuous_sinh.mul hC).sub (Real.continuous_cosh.mul hS)))

/-- **Exact Left Inversion of the Pole-Trace / Screw-Function Volterra Transform**:
For *every* continuous function `g : ℝ → ℝ` and *every* `a : ℝ`,
`volterraLinearInverse (volterraHyperbolicTransform g) a = -8 * g (2 * a)`. -/
theorem volterraLinearInverse_comp_hyperbolic {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    volterraLinearInverse (volterraHyperbolicTransform g) a = -8 * g (2 * a) := by
  let f : ℝ → ℝ := fun u => g (2 * u)
  have hf : Continuous f := hg.comp (continuous_const.mul continuous_id)
  unfold volterraLinearInverse
  have hV_cont : Continuous (volterraHyperbolicTransform g) :=
    continuous_volterraHyperbolicTransform hg
  have hJ_cont : Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..v, Real.sinh (v - u) * f u) := by
    have : (fun v : ℝ => ∫ u in (0 : ℝ)..v, Real.sinh (v - u) * f u) =
        fun v : ℝ => (-8 * f v - volterraHyperbolicTransform g v) / 8 := by
      ext v; unfold volterraHyperbolicTransform; dsimp [f]; ring
    rw [this]
    exact ((continuous_const.mul hf).sub hV_cont).div_const 8
  have hexpand : (fun v : ℝ => (a - v) * volterraHyperbolicTransform g v) =
      fun v : ℝ => -8 * ((a - v) * f v) -
        8 * ((a - v) * ∫ u in (0 : ℝ)..v, Real.sinh (v - u) * f u) := by
    ext v
    unfold volterraHyperbolicTransform
    dsimp [f]
    ring
  have hi1 : IntervalIntegrable (fun v => (a - v) * f v) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun v : ℝ => (a - v) * f v) :=
      (continuous_const.sub continuous_id).mul hf
    exact hc.intervalIntegrable 0 a
  have hi2 : IntervalIntegrable
      (fun v => (a - v) * ∫ u in (0 : ℝ)..v, Real.sinh (v - u) * f u)
      MeasureTheory.volume 0 a := by
    have hc : Continuous (fun v : ℝ => (a - v) * ∫ u in (0 : ℝ)..v, Real.sinh (v - u) * f u) :=
      (continuous_const.sub continuous_id).mul hJ_cont
    exact hc.intervalIntegrable 0 a
  have hi_sh : IntervalIntegrable (fun u => Real.sinh (a - u) * f u) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun u : ℝ => Real.sinh (a - u) * f u) :=
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id)).mul hf
    exact hc.intervalIntegrable 0 a
  rw [hexpand, intervalIntegral.integral_sub (hi1.const_mul (-8)) (hi2.const_mul 8),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      volterra_triangle_sinh_identity hf a]
  unfold volterraHyperbolicTransform
  dsimp [f]
  have hrhs : (∫ u in (0 : ℝ)..a, (Real.sinh (a - u) - (a - u)) * f u) =
      (∫ u in (0 : ℝ)..a, Real.sinh (a - u) * f u) - ∫ u in (0 : ℝ)..a, (a - u) * f u := by
    have hsub_fn : (fun u : ℝ => (Real.sinh (a - u) - (a - u)) * f u) =
        fun u : ℝ => Real.sinh (a - u) * f u - (a - u) * f u := by
      ext u; ring
    rw [hsub_fn, intervalIntegral.integral_sub hi_sh hi1]
  dsimp [f] at hrhs
  linarith

/-- Dual triangle identity `∫ u in 0..a, sinh(a - u) * (∫ v in 0..u, (u - v) * T v) =
∫ v in 0..a, (sinh(a - v) - (a - v)) * T v` for continuous `T`. -/
theorem volterra_triangle_linear_identity {T : ℝ → ℝ} (hT : Continuous T) (a : ℝ) :
    (∫ u in (0 : ℝ)..a, Real.sinh (a - u) * (∫ v in (0 : ℝ)..u, (u - v) * T v)) =
      ∫ v in (0 : ℝ)..a, (Real.sinh (a - v) - (a - v)) * T v := by
  let A : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, T v
  let B : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, v * T v
  let L : ℝ → ℝ := fun u => u * A u - B u
  have hvt : Continuous (fun v : ℝ => v * T v) := continuous_id.mul hT
  have hA_deriv : ∀ u : ℝ, HasDerivAt A (T u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hT.intervalIntegrable 0 u)
      hT.aestronglyMeasurable.stronglyMeasurableAtFilter hT.continuousAt
  have hB_deriv : ∀ u : ℝ, HasDerivAt B (u * T u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hvt.intervalIntegrable 0 u)
      hvt.aestronglyMeasurable.stronglyMeasurableAtFilter hvt.continuousAt
  have hL_eq : ∀ u : ℝ, (∫ v in (0 : ℝ)..u, (u - v) * T v) = L u := by
    intro u
    have hcongr : (fun v : ℝ => (u - v) * T v) = fun v : ℝ => u * T v - v * T v := by
      ext v; ring
    rw [hcongr, intervalIntegral.integral_sub
      ((hT.intervalIntegrable 0 u).const_mul u) (hvt.intervalIntegrable 0 u),
      intervalIntegral.integral_const_mul]
  have hL_deriv : ∀ u : ℝ, HasDerivAt L (A u) u := by
    intro u
    dsimp [L]
    refine ((((hasDerivAt_id u).mul (hA_deriv u)).sub (hB_deriv u))).congr_deriv ?_
    dsimp [id]
    ring
  let Ξ : ℝ → ℝ := fun u => -(Real.cosh (a - u) * L u + Real.sinh (a - u) * A u)
  have hΞ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt Ξ (Real.sinh (a - u) * L u - Real.sinh (a - u) * T u) u := by
    intro u _
    dsimp [Ξ]
    have hsub : HasDerivAt (fun w : ℝ => a - w) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub a
    have hch : HasDerivAt (fun w : ℝ => Real.cosh (a - w)) (-Real.sinh (a - u)) u := by
      simpa using hsub.cosh
    have hsh : HasDerivAt (fun w : ℝ => Real.sinh (a - w)) (-Real.cosh (a - u)) u := by
      simpa using hsub.sinh
    refine (((hch.mul (hL_deriv u)).add (hsh.mul (hA_deriv u))).neg).congr_deriv ?_
    ring
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun u => (hA_deriv u).continuousAt
  have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun u => (hB_deriv u).continuousAt
  have hL_cont : Continuous L := (continuous_id.mul hA_cont).sub hB_cont
  have hi1 : IntervalIntegrable (fun u => Real.sinh (a - u) * L u) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun u : ℝ => Real.sinh (a - u) * L u) :=
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id)).mul hL_cont
    exact hc.intervalIntegrable 0 a
  have hi2 : IntervalIntegrable (fun u => Real.sinh (a - u) * T u) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun u : ℝ => Real.sinh (a - u) * T u) :=
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id)).mul hT
    exact hc.intervalIntegrable 0 a
  have hi3 : IntervalIntegrable (fun u => (a - u) * T u) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun u : ℝ => (a - u) * T u) :=
      (continuous_const.sub continuous_id).mul hT
    exact hc.intervalIntegrable 0 a
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΞ_deriv (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2] at hftc
  have hΞ_vals : Ξ a - Ξ 0 = -L a := by
    dsimp [Ξ, L, A, B]
    simp [Real.sinh_zero, Real.cosh_zero]
  rw [hΞ_vals] at hftc
  simp_rw [hL_eq]
  have hLa : L a = ∫ v in (0 : ℝ)..a, (a - v) * T v := (hL_eq a).symm
  rw [hLa] at hftc
  have hrhs : (∫ v in (0 : ℝ)..a, (Real.sinh (a - v) - (a - v)) * T v) =
      (∫ v in (0 : ℝ)..a, Real.sinh (a - v) * T v) - ∫ v in (0 : ℝ)..a, (a - v) * T v := by
    have hsub_fn : (fun v : ℝ => (Real.sinh (a - v) - (a - v)) * T v) =
        fun v : ℝ => Real.sinh (a - v) * T v - (a - v) * T v := by
      ext v; ring
    rw [hsub_fn, intervalIntegral.integral_sub hi2 hi3]
  linarith

/-- **Exact Right Inversion of the Pole-Trace / Screw-Function Volterra Transform**:
For *every* continuous function `T : ℝ → ℝ` and *every* `a : ℝ`,
`volterraHyperbolicTransform (fun t => -(1 / 8) * volterraLinearInverse T (t / 2)) a = T a`. -/
theorem volterraHyperbolicTransform_comp_linearInverse {T : ℝ → ℝ} (hT : Continuous T) (a : ℝ) :
    volterraHyperbolicTransform (fun t : ℝ => -(1 / 8 : ℝ) * volterraLinearInverse T (t / 2)) a =
      T a := by
  unfold volterraHyperbolicTransform volterraLinearInverse
  dsimp only
  have h2a : (2 * a) / 2 = a := by ring
  rw [h2a]
  have hL_cont : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..u, (u - v) * T v) := by
    have hvt : Continuous (fun v : ℝ => v * T v) := continuous_id.mul hT
    have hA : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..u, T v) :=
      intervalIntegral.differentiable_integral_of_continuous hT |>.continuous
    have hB : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..u, v * T v) :=
      intervalIntegral.differentiable_integral_of_continuous hvt |>.continuous
    have heq : (fun u : ℝ => ∫ v in (0 : ℝ)..u, (u - v) * T v) =
        fun u : ℝ => u * (∫ v in (0 : ℝ)..u, T v) - ∫ v in (0 : ℝ)..u, v * T v := by
      ext u
      have hcongr : (fun v : ℝ => (u - v) * T v) = fun v : ℝ => u * T v - v * T v := by
        ext v; ring
      have hiT : IntervalIntegrable (fun v : ℝ => u * T v) MeasureTheory.volume 0 u :=
        (hT.intervalIntegrable 0 u).const_mul u
      rw [hcongr, intervalIntegral.integral_sub hiT (hvt.intervalIntegrable 0 u),
        intervalIntegral.integral_const_mul]
    rw [heq]
    exact (continuous_id.mul hA).sub hB
  have hsimp : (fun u : ℝ => Real.sinh (a - u) *
      (-(1 / 8 : ℝ) * (T (2 * u / 2) - ∫ v in (0 : ℝ)..(2 * u / 2), (2 * u / 2 - v) * T v))) =
      fun u : ℝ => -(1 / 8 : ℝ) * (Real.sinh (a - u) * T u) +
        (1 / 8 : ℝ) * (Real.sinh (a - u) * ∫ v in (0 : ℝ)..u, (u - v) * T v) := by
    ext u
    have hu : 2 * u / 2 = u := by ring
    rw [hu]
    ring
  have hi1 : IntervalIntegrable (fun u => Real.sinh (a - u) * T u) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun u : ℝ => Real.sinh (a - u) * T u) :=
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id)).mul hT
    exact hc.intervalIntegrable 0 a
  have hi2 : IntervalIntegrable
      (fun u => Real.sinh (a - u) * ∫ v in (0 : ℝ)..u, (u - v) * T v)
      MeasureTheory.volume 0 a := by
    have hc : Continuous (fun u : ℝ => Real.sinh (a - u) * ∫ v in (0 : ℝ)..u, (u - v) * T v) :=
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id)).mul hL_cont
    exact hc.intervalIntegrable 0 a
  have hi3 : IntervalIntegrable (fun v => (a - v) * T v) MeasureTheory.volume 0 a := by
    have hc : Continuous (fun v : ℝ => (a - v) * T v) :=
      (continuous_const.sub continuous_id).mul hT
    exact hc.intervalIntegrable 0 a
  rw [hsimp, intervalIntegral.integral_add (hi1.const_mul (-(1 / 8 : ℝ))) (hi2.const_mul (1 / 8 : ℝ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      volterra_triangle_linear_identity hT a]
  have hrhs : (∫ v in (0 : ℝ)..a, (Real.sinh (a - v) - (a - v)) * T v) =
      (∫ v in (0 : ℝ)..a, Real.sinh (a - v) * T v) - ∫ v in (0 : ℝ)..a, (a - v) * T v := by
    have hsub_fn : (fun v : ℝ => (Real.sinh (a - v) - (a - v)) * T v) =
        fun v : ℝ => Real.sinh (a - v) * T v - (a - v) * T v := by
      ext v; ring
    rw [hsub_fn, intervalIntegral.integral_sub hi1 hi3]
  linarith

/-- The normalized two-sided inverse `T ↦ (t ↦ -(1 / 8) * volterraLinearInverse T (t / 2))` of
`volterraHyperbolicTransform` on `C^0(ℝ, ℝ)`. -/
noncomputable def volterraHyperbolicInverse (T : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 8 : ℝ) * volterraLinearInverse T (t / 2)

/-- Exact left-inverse identity `volterraHyperbolicInverse (volterraHyperbolicTransform g) t = g t`
for every continuous `g : ℝ → ℝ`. -/
theorem volterraHyperbolicInverse_comp_hyperbolic {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    volterraHyperbolicInverse (volterraHyperbolicTransform g) t = g t := by
  unfold volterraHyperbolicInverse
  rw [volterraLinearInverse_comp_hyperbolic hg (t / 2)]
  have htwo : 2 * (t / 2) = t := by ring
  rw [htwo]
  ring

/-- Exact right-inverse identity `volterraHyperbolicTransform (volterraHyperbolicInverse T) a = T a`
for every continuous `T : ℝ → ℝ`. -/
theorem volterraHyperbolicTransform_comp_hyperbolicInverse {T : ℝ → ℝ} (hT : Continuous T) (a : ℝ) :
    volterraHyperbolicTransform (volterraHyperbolicInverse T) a = T a :=
  volterraHyperbolicTransform_comp_linearInverse hT a

/-! ## Scalar Free-Model Boundary Determinant Collapse and Fixed-Exponential Impossibility -/

/-- Closed-form evaluation of `(z - i) * ∫ x in -a..a, exp((1 + i z) x)` in Suzuki's resolvent. -/
theorem suzuki_plus_mode_fourier_closed_form (a : ℝ) (z : ℂ) (hz : z ≠ I) :
    (z - I) * ((Complex.exp ((1 + I * z) * (a : ℂ)) - Complex.exp (-(1 + I * z) * (a : ℂ))) /
        (1 + I * z)) =
      -2 * I * Complex.sinh ((1 + I * z) * (a : ℂ)) := by
  have hdenom : (1 + I * z : ℂ) ≠ 0 := by
    intro h
    apply hz
    have hmul : I * (1 + I * z) = 0 := by rw [h, mul_zero]
    have hsimp : I * (1 + I * z) = I - z := by
      calc I * (1 + I * z) = I + (I * I) * z := by ring
        _ = I - z := by rw [I_mul_I]; ring
    rw [hsimp] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hrel : (z - I : ℂ) = -I * (1 + I * z) := by
    calc (z - I : ℂ) = -I - (I * I) * z := by rw [I_mul_I]; ring
      _ = -I * (1 + I * z) := by ring
  rw [Complex.sinh]
  have hneg : -((1 + I * z) * (a : ℂ)) = -(1 + I * z) * (a : ℂ) := by ring
  rw [hneg, hrel]
  field_simp [hdenom]

/-- Closed-form evaluation of `(z + i) * ∫ x in -a..a, exp((-1 + i z) x)` in Suzuki's resolvent. -/
theorem suzuki_minus_mode_fourier_closed_form (a : ℝ) (z : ℂ) (hz : z ≠ -I) :
    (z + I) * ((Complex.exp ((-1 + I * z) * (a : ℂ)) - Complex.exp (-(-1 + I * z) * (a : ℂ))) /
        (-1 + I * z)) =
      2 * I * Complex.sinh ((1 - I * z) * (a : ℂ)) := by
  have hdenom : (-1 + I * z : ℂ) ≠ 0 := by
    intro h
    apply hz
    have hmul : I * (-1 + I * z) = 0 := by rw [h, mul_zero]
    have hsimp : I * (-1 + I * z) = -I - z := by
      calc I * (-1 + I * z) = -I + (I * I) * z := by ring
        _ = -I - z := by rw [I_mul_I]; ring
    rw [hsimp] at hmul
    linear_combination -hmul
  have hrel : (z + I : ℂ) = -I * (-1 + I * z) := by
    calc (z + I : ℂ) = I - (I * I) * z := by rw [I_mul_I]; ring
      _ = -I * (-1 + I * z) := by ring
  rw [Complex.sinh]
  have he1 : (-1 + I * z) * (a : ℂ) = -((1 - I * z) * (a : ℂ)) := by ring
  have he2 : -(-1 + I * z) * (a : ℂ) = (1 - I * z) * (a : ℂ) := by ring
  rw [he1, he2, hrel]
  field_simp [hdenom]
  ring

/-- Scalar free-exponential model expression
`suzukiRadicalResolventPi μ a z = (-2i * sinh((1 + iz)a) - 2i * sinh((1 - iz)a)) / μ^2`
evaluating the two-mode `exp(±x)` boundary combination on `[-a, a]` with parameter `μ`. -/
noncomputable def suzukiRadicalResolventPi (μ a : ℝ) (z : ℂ) : ℂ :=
  (-2 * I * Complex.sinh ((1 + I * z) * (a : ℂ)) -
    2 * I * Complex.sinh ((1 - I * z) * (a : ℂ))) / ((μ : ℂ) ^ 2)

/-- Exact collapse identity for the scalar free-exponential model expression:
`suzukiRadicalResolventPi μ a z = (-4 * I / μ^2) * sinh(a) * cos(z * a)`. -/
theorem suzukiRadicalResolventPi_eq_sinh_mul_cos (μ a : ℝ) (z : ℂ) :
    suzukiRadicalResolventPi μ a z =
      (-4 * I / ((μ : ℂ) ^ 2)) * Complex.sinh (a : ℂ) * Complex.cos (z * (a : ℂ)) := by
  unfold suzukiRadicalResolventPi
  simp only [Complex.sinh, Complex.cos]
  have e1 : (1 + I * z) * (a : ℂ) = (a : ℂ) + z * (a : ℂ) * I := by ring
  have e2 : -((a : ℂ) + z * (a : ℂ) * I) = -(a : ℂ) + -(z * (a : ℂ) * I) := by ring
  have e3 : (1 - I * z) * (a : ℂ) = (a : ℂ) + -(z * (a : ℂ) * I) := by ring
  have e4 : -((a : ℂ) + -(z * (a : ℂ) * I)) = -(a : ℂ) + z * (a : ℂ) * I := by ring
  have e5 : -(z * (a : ℂ)) * I = -(z * (a : ℂ) * I) := by ring
  rw [e1, e2, e3, e4, e5,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  ring

/-- For `a > 0` and `μ ≠ 0`, the zeros of `suzukiRadicalResolventPi μ a` are given exclusively
by `Complex.cos (z * a) = 0` (the free anti-periodic progression `(2k + 1)π / (2a)` of spacing
`π / a → 0`). -/
theorem suzukiRadicalResolventPi_eq_zero_iff {μ a : ℝ} (hμ : μ ≠ 0) (ha : 0 < a) (z : ℂ) :
    suzukiRadicalResolventPi μ a z = 0 ↔ Complex.cos (z * (a : ℂ)) = 0 := by
  rw [suzukiRadicalResolventPi_eq_sinh_mul_cos]
  have hμc : ((μ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hμ)
  have hpref : (-4 * I / ((μ : ℂ) ^ 2)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hμc
  have hsinh_real : Real.sinh a ≠ 0 := ne_of_gt (real_sinh_pos_of_pos ha)
  have hsinh : Complex.sinh (a : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr hsinh_real
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | hcos
    · exfalso
      exact (mul_ne_zero hpref hsinh) h1
    · exact hcos
  · intro hcos
    rw [hcos, mul_zero]

/-- Upper-half-plane limit of the exponentially normalized scalar free-exponential model
expression: for every `μ : ℝ` and every `z` in the open upper half-plane `0 < z.im`,
`exp(-(1 - i z) a) * suzukiRadicalResolventPi μ a z → -I / μ^2` as `a → +∞`. -/
theorem suzukiRadicalResolventPi_uhp_collapse_tendsto {μ : ℝ} {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun a : ℝ =>
        Complex.exp (-((1 - I * z) * (a : ℂ))) * suzukiRadicalResolventPi μ a z)
      atTop (𝓝 ((-I) / ((μ : ℂ) ^ 2))) := by
  have hrewrite : (fun a : ℝ =>
      Complex.exp (-((1 - I * z) * (a : ℂ))) * suzukiRadicalResolventPi μ a z) =
      fun a : ℝ => ((-I) / ((μ : ℂ) ^ 2)) *
        ((1 - Complex.exp (-(2 * (a : ℂ)))) *
          (1 + Complex.exp ((2 * I * z) * (a : ℂ)))) := by
    ext a
    rw [suzukiRadicalResolventPi_eq_sinh_mul_cos]
    simp only [Complex.sinh, Complex.cos]
    have hexp_a : Complex.exp (a : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hexp_iz : Complex.exp (z * (a : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have e1 : -((1 - I * z) * (a : ℂ)) = -(a : ℂ) + z * (a : ℂ) * I := by ring
    have e2 : -(2 * (a : ℂ)) = -(a : ℂ) + -(a : ℂ) := by ring
    have e3 : 2 * I * z * (a : ℂ) = z * (a : ℂ) * I + z * (a : ℂ) * I := by ring
    have e4 : -(z * (a : ℂ)) * I = -(z * (a : ℂ) * I) := by ring
    rw [e1, e2, e3, e4, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        Complex.exp_neg, Complex.exp_neg]
    field_simp [hexp_a, hexp_iz]
    ring
  rw [hrewrite]
  have ht1 : Tendsto (fun a : ℝ => Complex.exp (-(2 * (a : ℂ)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun a : ℝ => ‖Complex.exp (-(2 * (a : ℂ)))‖) =
        fun a : ℝ => Real.exp ((-2) * a) := by
      ext a
      rw [Complex.norm_exp]
      congr 1
      simp [mul_re]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
  have ht2 : Tendsto (fun a : ℝ => Complex.exp ((2 * I * z) * (a : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun a : ℝ => ‖Complex.exp ((2 * I * z) * (a : ℂ))‖) =
        fun a : ℝ => Real.exp ((-2 * z.im) * a) := by
      ext a
      rw [Complex.norm_exp]
      congr 1
      have hre : ((2 * I * z) * (a : ℂ)).re = (-2 * z.im) * a := by
        simp [mul_re, mul_im]
      exact hre
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  have h1 : Tendsto (fun a : ℝ => (1 : ℂ) - Complex.exp (-(2 * (a : ℂ)))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ht1
  have h2 : Tendsto (fun a : ℝ => (1 : ℂ) + Complex.exp ((2 * I * z) * (a : ℂ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ht2
  simpa using (h1.mul h2).const_mul ((-I) / ((μ : ℂ) ^ 2))

/-- **Fixed-Exponential Impossibility for the Shifted Xi / Xi-Plus-Derivative Ratio**:
Proves unconditionally via analytic continuation and functional-equation derivative antisymmetry
that **no** `a`-independent complex parameters `C, κ ∈ ℂ` can satisfy the fixed exponential
identity
`riemannXi (1/2 - I * z) = C * exp(I * κ * z) * (riemannXi (1/2 - I * z) + deriv riemannXi (1/2 - I * z))`
across the open upper half-plane `0 < z.im` (showing that any valid gauge normalization in
`arXiv:2606.09096v4`, `(1.12)` cannot reduce to an `a`-independent exponential factor). -/
theorem suzuki_affine_gauge_exponential_obstruction (C κ : ℂ) :
    ¬(∀ z : ℂ, 0 < z.im →
        riemannXi (1 / 2 - I * z) =
          C * Complex.exp (I * κ * z) *
            (riemannXi (1 / 2 - I * z) + deriv riemannXi (1 / 2 - I * z))) := by
  intro hmatch
  by_cases hC : C = 0
  · subst hC
    have hval := hmatch (I / 2) (by simp)
    have harg : (1 / 2 - I * (I / 2) : ℂ) = 1 := by
      calc (1 / 2 - I * (I / 2) : ℂ) = 1 / 2 - (I * I) / 2 := by ring
        _ = 1 := by rw [I_mul_I]; norm_num
    rw [harg, zero_mul, zero_mul] at hval
    exact riemannXi_one_ne_zero hval
  · -- Consider the entire function `F(s) = ξ(s) - C * exp(κ * (1/2 - s)) * (ξ(s) + ξ'(s))`.
    let E : ℂ → ℂ := fun s => C * Complex.exp (κ * (1 / 2 - s))
    let F : ℂ → ℂ := fun s => riemannXi s - E s * (riemannXi s + deriv riemannXi s)
    have hderiv_diff : Differentiable ℂ (deriv riemannXi) :=
      differentiableOn_univ.mp
        (differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn
    have hE_diff : Differentiable ℂ E := by
      dsimp [E]
      exact (differentiable_const C).mul
        (Complex.differentiable_exp.comp
          ((differentiable_const κ).mul ((differentiable_const (1 / 2 : ℂ)).sub differentiable_id)))
    have hF_analytic : AnalyticOnNhd ℂ F Set.univ :=
      (differentiable_riemannXi.sub
        (hE_diff.mul (differentiable_riemannXi.add hderiv_diff))).differentiableOn.analyticOnNhd
        isOpen_univ
    have hF_right : ∀ s : ℂ, 1 / 2 < s.re → F s = 0 := by
      intro s hs
      let z : ℂ := I * (s - 1 / 2)
      have hz : 0 < z.im := by
        dsimp [z]; simp [mul_im, sub_re]; linarith
      have hsz : 1 / 2 - I * z = s := by
        dsimp [z]; rw [← mul_assoc, I_mul_I]; ring
      have hez : I * κ * z = κ * (1 / 2 - s) := by
        dsimp [z]
        calc I * κ * (I * (s - 1 / 2)) = κ * (I * I) * (s - 1 / 2) := by ring
          _ = κ * (1 / 2 - s) := by rw [I_mul_I]; ring
      have hm := hmatch z hz
      rw [hsz, hez] at hm
      dsimp [F, E]
      exact sub_eq_zero.mpr hm
    have hF_ev : F =ᶠ[𝓝 (1 : ℂ)] 0 := by
      have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)] with s hs
      exact hF_right s hs
    have hF_all : ∀ s : ℂ, F s = 0 := fun s =>
      hF_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ (1 : ℂ)) hF_ev (Set.mem_univ s)
    -- Evaluate at `s = 1 / 2`, where `deriv riemannXi (1 / 2) = 0`, and check `E(1/2)` or `s = 1, 2`.
    have hE_ne : ∀ s : ℂ, E s ≠ 0 := fun s => mul_ne_zero hC (Complex.exp_ne_zero _)
    have hlog : ∀ s : ℂ, riemannXi s ≠ 0 → deriv riemannXi s / riemannXi s = (E s)⁻¹ - 1 := by
      intro s hne
      have h0 : riemannXi s = E s * (riemannXi s + deriv riemannXi s) :=
        sub_eq_zero.mp (hF_all s)
      have hEs := hE_ne s
      field_simp [hne, hEs]
      linear_combination -h0
    -- By `ξ(1 - s) = ξ(s)` and `ξ'(1 - s) = -ξ'(s)`, `(E s)⁻¹ + (E (1 - s))⁻¹ = 2` for all `s` with `1 ≤ s.re`!
    have hsum_two : ∀ s : ℂ, 1 ≤ s.re → (E s)⁻¹ + (E (1 - s))⁻¹ = 2 := by
      intro s hs
      have hxi_s : riemannXi s ≠ 0 := riemannXi_ne_zero_of_one_le_re hs
      have hxi_1s : riemannXi (1 - s) ≠ 0 := by rwa [riemannXi_one_sub]
      have h1 := hlog s hxi_s
      have h2 := hlog (1 - s) hxi_1s
      rw [deriv_riemannXi_one_sub, riemannXi_one_sub] at h2
      have hcancel : deriv riemannXi s / riemannXi s + (-deriv riemannXi s) / riemannXi s = 0 := by
        ring
      linear_combination -h1 - h2 + hcancel
    -- Set `v = C⁻¹ * exp(-κ / 2)` so `(E s)⁻¹ = v * exp(κ * s)` and `(E (1 - s))⁻¹ = v * exp(κ * (1 - s))`.
    let u : ℂ := Complex.exp κ
    let v : ℂ := C⁻¹ * Complex.exp (-(κ / 2))
    have hE_inv : ∀ s : ℂ, (E s)⁻¹ = v * Complex.exp (κ * s) := by
      intro s
      dsimp [E, v]
      rw [mul_inv_rev, ← Complex.exp_neg]
      have he : -(κ * (1 / 2 - s)) = -(κ / 2) + κ * s := by ring
      rw [he, Complex.exp_add]
      ring
    have hs1 := hsum_two 1 (by norm_num)
    rw [hE_inv 1, hE_inv (1 - 1)] at hs1
    have he_1 : v * Complex.exp (κ * 1) + v * Complex.exp (κ * (1 - 1)) = v * (u + 1) := by
      dsimp [u]
      have z0 : κ * (1 - 1 : ℂ) = 0 := by ring
      rw [mul_one, z0, Complex.exp_zero]
      ring
    rw [he_1] at hs1
    -- Differentiate `G(s) = v * exp(κ * s) + v * exp(κ * (1 - s)) = 2` twice at `s = 2`.
    let G : ℂ → ℂ := fun s => v * Complex.exp (κ * s) + v * Complex.exp (κ * (1 - s))
    have hG_const : G =ᶠ[𝓝 (2 : ℂ)] fun _ => (2 : ℂ) := by
      have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
      dsimp [G]
      rw [← hE_inv s, ← hE_inv (1 - s)]
      exact hsum_two s (le_of_lt hs)
    have hG_d1 : ∀ s : ℂ, HasDerivAt G
        (κ * (v * Complex.exp (κ * s) - v * Complex.exp (κ * (1 - s)))) s := by
      intro s
      dsimp [G]
      have d1 : HasDerivAt (fun w : ℂ => Complex.exp (κ * w)) (Complex.exp (κ * s) * κ) s :=
        (((hasDerivAt_id s).const_mul κ).congr_deriv (by ring)).cexp
      have d2 : HasDerivAt (fun w : ℂ => Complex.exp (κ * (1 - w)))
          (Complex.exp (κ * (1 - s)) * (-κ)) s := by
        have hlin : HasDerivAt (fun w : ℂ => κ * (1 - w)) (-κ) s :=
          (((hasDerivAt_id s).const_sub (1 : ℂ)).const_mul κ).congr_deriv (by ring)
        exact hlin.cexp
      refine ((d1.const_mul v).add (d2.const_mul v)).congr_deriv ?_
      ring
    have hG_d1_ev : deriv G =ᶠ[𝓝 (2 : ℂ)] fun _ => (0 : ℂ) := by
      have hd := hG_const.deriv
      simpa using hd
    have hG_d2_zero : deriv (deriv G) 2 = 0 := by
      have hd2 := hG_d1_ev.deriv.self_of_nhds
      simpa using hd2
    have hderivG_eq : deriv G =
        fun s : ℂ => κ * (v * Complex.exp (κ * s) - v * Complex.exp (κ * (1 - s))) :=
      funext fun s => (hG_d1 s).deriv
    have hG_d2 : HasDerivAt (deriv G)
        (κ ^ 2 * G 2) 2 := by
      rw [hderivG_eq]
      have d1 : HasDerivAt (fun w : ℂ => Complex.exp (κ * w)) (Complex.exp (κ * 2) * κ) 2 :=
        (((hasDerivAt_id (2 : ℂ)).const_mul κ).congr_deriv (by ring)).cexp
      have d2 : HasDerivAt (fun w : ℂ => Complex.exp (κ * (1 - w)))
          (Complex.exp (κ * (1 - 2)) * (-κ)) 2 := by
        have hlin : HasDerivAt (fun w : ℂ => κ * (1 - w)) (-κ) 2 :=
          (((hasDerivAt_id (2 : ℂ)).const_sub (1 : ℂ)).const_mul κ).congr_deriv (by ring)
        exact hlin.cexp
      refine (((d1.const_mul v).sub (d2.const_mul v)).const_mul κ).congr_deriv ?_
      dsimp [G]
      ring
    have hκ2 : κ ^ 2 * G 2 = 0 := hG_d2.deriv.symm.trans hG_d2_zero
    have hG2_val : G 2 = 2 := hG_const.self_of_nhds
    rw [hG2_val] at hκ2
    have hκ_zero : κ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hκ2).resolve_right two_ne_zero)
    -- With `κ = 0`, `v * (1 + 1) = 2 => v = 1 => E s = 1 => deriv riemannXi = 0 => riemannXi` is constant!
    subst hκ_zero
    have hv_one : v = 1 := by
      dsimp [u] at hs1
      rw [Complex.exp_zero] at hs1
      linear_combination hs1 / 2
    have hC_one : C = 1 := by
      dsimp [v] at hv_one
      simp only [zero_div, neg_zero, Complex.exp_zero, mul_one] at hv_one
      exact inv_eq_one.mp hv_one
    have hderiv_all_zero : ∀ s : ℂ, deriv riemannXi s = 0 := by
      intro s
      have h0 := sub_eq_zero.mp (hF_all s)
      dsimp [E] at h0
      rw [hC_one, zero_mul, Complex.exp_zero, one_mul] at h0
      linear_combination -h0
    have hconst : riemannXi 2 = riemannXi 1 :=
      is_const_of_deriv_eq_zero differentiable_riemannXi hderiv_all_zero 2 1
    exact riemannXi_two_ne_riemannXi_one hconst

end TruthMines.RiemannHypothesis
