import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.PPWEigenvalueSumConjecture.RayleighRitzAndIsotropicMass

/-!
# Ashbaugh–Benguria Bessel Quotient Calculus and `C¹(ℝ²)` Trial Vector Field

This module develops the exact differential calculus of the planar Ashbaugh–Benguria Bessel
quotient profile in squared-radius coordinates `t = |y|²`:

$$\psi(t) := \begin{cases}
  \displaystyle \frac{j_{1,1}}{2} \, \frac{S_1(j_{1,1}^2 t / 4)}{S_0(j_{0,1}^2 t / 4)} & (t < 1), \\[10pt]
  \displaystyle \frac{\gamma}{\sqrt{t}} & (t \ge 1),
\end{cases}
\qquad
\gamma := -\frac{j_{1,1} J_0(j_{1,1})}{j_{0,1} J_1(j_{0,1})} > 0,$$

where $S_m(u) = \sum_{k=0}^\infty (-u)^k / (k! (k+m)!)$ is `besselReducedSeries m u`. Writing the
trial vector field $F : \mathbb{R}^2 \to \mathbb{R}^2$ as
$F(y) = (\psi(y_1^2 + y_2^2) y_1, \psi(y_1^2 + y_2^2) y_2)$ eliminates the polar-coordinate
singularity at the origin identically and reduces the $r = 1$ jump matching ($g'(1^-) = 0$) to a
1D $C^1$ pasting theorem at $t = 1$ (`contDiff_abProfile`).

We establish:
1. Smoothness and exact first/second-order ODEs of `besselReducedSeries 0`, `besselReducedSeries 1`,
   `realBesselJ 0`, and `realBesselJ 1`.
2. Positivity of `abLimitGamma` ($\gamma > 0$) and `abProfile` ($\psi(t) > 0$ for all $t \in \mathbb{R}$).
3. `ContDiff ℝ 1 abProfile`, `ContDiff ℝ 1 abRadSq` ($B_{\mathrm{rad}}(|y|) = \beta(|y|^2)$),
   `ContDiff ℝ 1 (fun y => (abVec y).1)`, and `ContDiff ℝ 1 (fun y => (abVec y).2)`.
4. Ashbaugh–Benguria's Wronskian monotonicity theorem: $\psi(t) + 2 t \psi'(t) > 0$ on $[0, 1)$
   (equivalently $g'(r) > 0$ on $[0, 1)$), yielding both strict convexity of the Weinberger center
   functional and the pointwise bound $0 \le \beta(t) \le 1$ ($< 1$ on $[0, 1)$).
5. The $C^2(\mathbb{R}^2)$ Weinberger potential `abPotential y = (1 / 2) ∫ s in 0..(|y|²), ψ(s)`
   with `planeGrad abPotential y = abVec y` and linear coercivity at infinity.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter MeasureTheory Set ContinuousLinearMap
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

/-! ### Smoothness and differential identities for `besselReducedSeries` and `realBesselJ` -/

/-- `besselReducedSeries m` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_besselReducedSeries (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (besselReducedSeries m) := by
  have heq : besselReducedSeries m =
      fun y : ℝ => (Complex.regularizedHGFun 0 {((m : ℂ) + 1)} (-(y : ℂ))).re := by
    ext y
    have h := regularizedHGFun_neg_real_eq m y
    exact (congrArg Complex.re h).symm
  rw [heq]
  have han : ContDiff ℂ ⊤ (Complex.regularizedHGFun 0 {((m : ℂ) + 1)}) :=
    Complex.analyticOnNhd_regularizedHGFun_zero.contDiff
  have hreal : ContDiff ℝ ⊤ (Complex.regularizedHGFun 0 {((m : ℂ) + 1)}) :=
    han.restrict_scalars ℝ
  exact (Complex.reCLM.contDiff.comp (hreal.comp Complex.ofRealCLM.contDiff.neg)).of_le le_top

/-- Smoothness (`C^∞`) is preserved by `deriv`. -/
lemma contDiff_top_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr (fun n =>
    (hf.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (n + 1) f).deriv')

theorem hasDerivAt_besselReducedSeries_zero (u : ℝ) :
    HasDerivAt (besselReducedSeries 0) (-besselReducedSeries 1 u) u := by
  let R : ℝ := |u| + 1
  have hR_pos : 0 < R := by positivity
  have hu_mem : u ∈ Ioo (-R) R := ⟨by dsimp [R]; linarith [neg_abs_le u], by dsimp [R]; linarith [le_abs_self u]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR_pos⟩
  let g : ℕ → ℝ → ℝ := fun k z => besselSeriesTerm 0 z k
  let g' : ℕ → ℝ → ℝ := fun k z =>
    if k = 0 then 0 else -besselSeriesTerm 1 z (k - 1)
  let dom : ℕ → ℝ := fun k =>
    if k = 0 then 0 else besselAbsTerm 1 R (k - 1)
  have hdom_sum : Summable dom := by
    have hs1 : Summable (fun j : ℕ => besselAbsTerm 1 R j) := by
      have hs := summable_besselSeriesTerm 1 (-R)
      refine hs.congr (fun j => ?_)
      unfold besselSeriesTerm besselAbsTerm
      simp
    rw [← summable_nat_add_iff 1]
    simpa [dom] using hs1
  have hg_deriv : ∀ k : ℕ, ∀ z ∈ Ioo (-R) R, HasDerivAt (g k) (g' k z) z := by
    intro k z _
    cases k with
    | zero =>
      dsimp only [g, g', besselSeriesTerm]
      simpa using hasDerivAt_const z (1 : ℝ)
    | succ j =>
      dsimp only [g, g']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hterm : (fun w : ℝ => besselSeriesTerm 0 w (j + 1)) =
          fun w : ℝ => ((-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * ((j + 1).factorial : ℝ))) *
            w ^ (j + 1) := by
        ext w
        unfold besselSeriesTerm
        rw [neg_eq_neg_one_mul w, mul_pow]
        ring
      rw [hterm]
      have hd := ((hasDerivAt_pow (j + 1) z).const_mul
        ((-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * ((j + 1).factorial : ℝ))))
      refine hd.congr_deriv ?_
      unfold besselSeriesTerm
      have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hfk : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hfj1 : ((j + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.add_sub_cancel]
      rw [pow_succ (-1 : ℝ), neg_eq_neg_one_mul z, mul_pow]
      nth_rw 1 [hfac]
      field_simp [hfk, hfj1, hj1]
  have hg_bound : ∀ k : ℕ, ∀ z ∈ Ioo (-R) R, ‖g' k z‖ ≤ dom k := by
    intro k z hz
    have hzr : |z| ≤ R := (abs_lt.mpr hz).le
    cases k with
    | zero => simp [g', dom]
    | succ j =>
      simp only [g', dom, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_neg]
      unfold besselSeriesTerm besselAbsTerm
      rw [abs_div, abs_pow, abs_neg]
      have hden_pos : 0 < ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by positivity
      rw [abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hzr j) hden_pos.le
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hdom_sum isOpen_Ioo isPreconnected_Ioo hg_deriv hg_bound h0_mem
    (summable_besselSeriesTerm 0 0) hu_mem
  have hsum_eq : (∑' k : ℕ, g' k u) = -besselReducedSeries 1 u := by
    have hsum_g' : Summable (fun k : ℕ => g' k u) :=
      .of_norm_bounded hdom_sum (fun k => hg_bound k u hu_mem)
    rw [← hsum_g'.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, g', ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    rw [tsum_neg, besselReducedSeries]
  rw [hsum_eq] at hd_tsum
  rw [hasDerivAt_iff_tendsto_slope] at hd_tsum ⊢
  exact hd_tsum

/-- Termwise derivative identity `(u · S₁(u))' = S₀(u)`. -/
theorem hasDerivAt_mul_besselReducedSeries_one (u : ℝ) :
    HasDerivAt (fun z : ℝ => z * besselReducedSeries 1 z) (besselReducedSeries 0 u) u := by
  let R : ℝ := |u| + 1
  have hR_pos : 0 < R := by positivity
  have hu_mem : u ∈ Ioo (-R) R := ⟨by dsimp [R]; linarith [neg_abs_le u], by dsimp [R]; linarith [le_abs_self u]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR_pos⟩
  let g : ℕ → ℝ → ℝ := fun k z => z * besselSeriesTerm 1 z k
  let g' : ℕ → ℝ → ℝ := fun k z => besselSeriesTerm 0 z k
  let dom : ℕ → ℝ := fun k => besselAbsTerm 0 R k
  have hdom_sum : Summable dom := by
    have hs := summable_besselSeriesTerm 0 (-R)
    refine hs.congr (fun k => ?_)
    unfold dom besselSeriesTerm besselAbsTerm
    simp
  have hg_deriv : ∀ k : ℕ, ∀ z ∈ Ioo (-R) R, HasDerivAt (g k) (g' k z) z := by
    intro k z _
    have hterm : g k =
        fun w : ℝ => ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) *
          w ^ (k + 1) := by
      ext w
      dsimp only [g]
      unfold besselSeriesTerm
      rw [neg_eq_neg_one_mul w, mul_pow, pow_succ]
      ring
    rw [hterm]
    have hd := (hasDerivAt_pow (k + 1) z).const_mul
      ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
    refine hd.congr_deriv ?_
    dsimp only [g']
    unfold besselSeriesTerm
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.add_sub_cancel, add_zero]
    rw [hfac, neg_eq_neg_one_mul z, mul_pow]
    field_simp [hfk, hk1]
  have hg_bound : ∀ k : ℕ, ∀ z ∈ Ioo (-R) R, ‖g' k z‖ ≤ dom k := by
    intro k z hz
    have hzr : |z| ≤ R := (abs_lt.mpr hz).le
    simp only [g', dom, Real.norm_eq_abs]
    unfold besselSeriesTerm besselAbsTerm
    rw [abs_div, abs_pow, abs_neg]
    have hden_pos : 0 < ((k.factorial : ℝ) * ((k + 0).factorial : ℝ)) := by positivity
    rw [abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hzr k) hden_pos.le
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hdom_sum isOpen_Ioo isPreconnected_Ioo hg_deriv hg_bound h0_mem
    ((summable_besselSeriesTerm 1 0).mul_left 0) hu_mem
  have hfn_eq : (fun z : ℝ => ∑' k : ℕ, g k z) = fun z : ℝ => z * besselReducedSeries 1 z := by
    ext z
    dsimp only [g, besselReducedSeries]
    rw [tsum_mul_left]
  rw [hfn_eq] at hd_tsum
  rw [hasDerivAt_iff_tendsto_slope] at hd_tsum ⊢
  exact hd_tsum

/-- Explicit derivative formula `u · S₁'(u) = S₀(u) - S₁(u)` (hence `S₁'(u) = (S₀(u) - S₁(u)) / u`
for `u ≠ 0`). -/
theorem hasDerivAt_besselReducedSeries_one {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (besselReducedSeries 1)
      ((besselReducedSeries 0 u - besselReducedSeries 1 u) / u) u := by
  have hmul := hasDerivAt_mul_besselReducedSeries_one u
  have hdiv := hmul.div (hasDerivAt_id u) hu
  have heq : (fun z : ℝ => z * besselReducedSeries 1 z / z) =ᶠ[𝓝 u] besselReducedSeries 1 := by
    filter_upwards [eventually_ne_nhds hu] with z hz
    exact mul_div_cancel_left₀ (besselReducedSeries 1 z) hz
  refine (hdiv.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  dsimp only [id]
  field_simp [hu]

theorem deriv_besselReducedSeries_zero :
    deriv (besselReducedSeries 0) = fun u => -besselReducedSeries 1 u := by
  ext u
  exact (hasDerivAt_besselReducedSeries_zero u).deriv

theorem deriv_besselReducedSeries_one_mul (u : ℝ) :
    u * deriv (besselReducedSeries 1) u = besselReducedSeries 0 u - besselReducedSeries 1 u := by
  have hd : HasDerivAt (fun z : ℝ => z * besselReducedSeries 1 z)
      (1 * besselReducedSeries 1 u + u * deriv (besselReducedSeries 1) u) u :=
    (hasDerivAt_id u).mul
      ((contDiff_besselReducedSeries 1).differentiable (by simp) u).hasDerivAt
  have heq := hd.unique (hasDerivAt_mul_besselReducedSeries_one u)
  linarith

/-- Second-order ODE for `S₁`: `u · S₁''(u) + 2 · S₁'(u) + S₁(u) = 0`. -/
theorem second_deriv_besselReducedSeries_one_ode (u : ℝ) :
    u * deriv (deriv (besselReducedSeries 1)) u + 2 * deriv (besselReducedSeries 1) u +
      besselReducedSeries 1 u = 0 := by
  have hcs1 := contDiff_besselReducedSeries 1
  have hd1 : DifferentiableAt ℝ (besselReducedSeries 1) u :=
    hcs1.differentiable (by simp) u
  have hd2 : DifferentiableAt ℝ (deriv (besselReducedSeries 1)) u :=
    ((contDiff_top_deriv hcs1)).differentiable (by simp) u
  have hlhs : HasDerivAt (fun z : ℝ => z * deriv (besselReducedSeries 1) z)
      (1 * deriv (besselReducedSeries 1) u + u * deriv (deriv (besselReducedSeries 1)) u) u :=
    (hasDerivAt_id u).mul hd2.hasDerivAt
  have hrhs : HasDerivAt (fun z : ℝ => besselReducedSeries 0 z - besselReducedSeries 1 z)
      (-besselReducedSeries 1 u - deriv (besselReducedSeries 1) u) u :=
    (hasDerivAt_besselReducedSeries_zero u).sub hd1.hasDerivAt
  have hfn_eq : (fun z : ℝ => z * deriv (besselReducedSeries 1) z) =
      fun z : ℝ => besselReducedSeries 0 z - besselReducedSeries 1 z := by
    ext z
    exact deriv_besselReducedSeries_one_mul z
  rw [hfn_eq] at hlhs
  linarith [hlhs.unique hrhs]

/-- Real Bessel derivative `(d/dx) J₀(x) = -J₁(x)`. -/
theorem hasDerivAt_realBesselJ_0 (x : ℝ) :
    HasDerivAt (realBesselJ 0) (-realBesselJ 1 x) x := by
  have heq : realBesselJ 0 = fun z : ℝ => besselReducedSeries 0 ((z / 2) ^ 2) :=
    funext realBesselJ_0_eq
  rw [heq]
  have hinner : HasDerivAt (fun z : ℝ => (z / 2) ^ 2) (x / 2) x := by
    have h := ((hasDerivAt_id x).div_const 2).pow 2
    refine h.congr_deriv ?_
    dsimp only [id]; ring
  refine ((hasDerivAt_besselReducedSeries_zero ((x / 2) ^ 2)).comp x hinner).congr_deriv ?_
  rw [realBesselJ_1_eq]
  ring

/-- Real Bessel derivative `(d/dx) (x · J₁(x)) = x · J₀(x)`. -/
theorem hasDerivAt_mul_realBesselJ_1 (x : ℝ) :
    HasDerivAt (fun z : ℝ => z * realBesselJ 1 z) (x * realBesselJ 0 x) x := by
  have heq : (fun z : ℝ => z * realBesselJ 1 z) =
      fun z : ℝ => 2 * ((z / 2) ^ 2 * besselReducedSeries 1 ((z / 2) ^ 2)) := by
    ext z
    rw [realBesselJ_1_eq]
    ring
  rw [heq]
  have hinner : HasDerivAt (fun z : ℝ => (z / 2) ^ 2) (x / 2) x := by
    refine (((hasDerivAt_id x).div_const 2).pow 2).congr_deriv ?_
    dsimp only [id]; ring
  have hcomp :=
    ((hasDerivAt_mul_besselReducedSeries_one ((x / 2) ^ 2)).comp x hinner).const_mul 2
  refine hcomp.congr_deriv ?_
  rw [realBesselJ_0_eq]
  ring

theorem hasDerivAt_realBesselJ_1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (realBesselJ 1) (realBesselJ 0 x - realBesselJ 1 x / x) x := by
  have hdiv := (hasDerivAt_mul_realBesselJ_1 x).div (hasDerivAt_id x) hx
  have heq : (fun z : ℝ => z * realBesselJ 1 z / z) =ᶠ[𝓝 x] realBesselJ 1 := by
    filter_upwards [eventually_ne_nhds hx] with z hz
    exact mul_div_cancel_left₀ (realBesselJ 1 z) hz
  refine (hdiv.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  dsimp only [id]
  field_simp [hx]

/-! ### Positivity on `[0, j_{m,1})` and exact signs at `j_{0,1}` and `j_{1,1}` -/

lemma besselReducedSeries_zero_at_zero (m : ℕ) :
    besselReducedSeries m 0 = 1 / (m.factorial : ℝ) := by
  rw [besselReducedSeries, ← (summable_besselSeriesTerm m 0).sum_add_tsum_nat_add 1]
  have htail : (∑' i : ℕ, besselSeriesTerm m 0 (i + 1)) = 0 := by
    have h0 : (fun i : ℕ => besselSeriesTerm m 0 (i + 1)) = fun _ => 0 := by
      ext i; unfold besselSeriesTerm; simp
    rw [h0, tsum_zero]
  rw [htail, add_zero, Finset.sum_range_one]
  unfold besselSeriesTerm
  simp

lemma besselReducedSeries_pos_of_nonpos (m : ℕ) {u : ℝ} (hu : u ≤ 0) :
    0 < besselReducedSeries m u := by
  have hsum := summable_besselSeriesTerm m u
  rw [besselReducedSeries, ← hsum.sum_add_tsum_nat_add 1]
  have h0 : 0 < ∑ k ∈ Finset.range 1, besselSeriesTerm m u k := by
    rw [Finset.sum_range_one]
    unfold besselSeriesTerm
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
    positivity
  have htail : 0 ≤ ∑' i : ℕ, besselSeriesTerm m u (i + 1) := by
    refine tsum_nonneg (fun i => ?_)
    unfold besselSeriesTerm
    have hnu : 0 ≤ -u := by linarith
    positivity
  linarith

/-- `J₀(x) > 0` for all `x ∈ [0, j_{0,1})`. -/
theorem realBesselJ_0_pos_lt_firstZero {x : ℝ} (hx0 : 0 ≤ x) (hx : x < firstZeroBesselJ0) :
    0 < realBesselJ 0 x := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · exact realBesselJ_0_pos_on_Icc le_rfl (by norm_num)
  · by_contra hle
    push Not at hle
    have h0pos : 0 < realBesselJ 0 0 := realBesselJ_0_pos_on_Icc le_rfl (by norm_num)
    obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc' hx0
      (continuous_realBesselJ 0).continuousOn (⟨hle, h0pos.le⟩ : (0 : ℝ) ∈ Icc (realBesselJ 0 x) (realBesselJ 0 0))
    have hzne0 : z ≠ 0 := by
      intro h; rw [h] at hz0; linarith
    have hzpos : 0 < z := lt_of_le_of_ne hzIcc.1 hzne0.symm
    have hge := firstZeroBesselJ0_mem_and_bounds.2.2.2.2 z hzpos
      ((besselJ_0_eq_zero_iff z).mpr hz0)
    linarith [hzIcc.2]

/-- `J₁(x) > 0` for all `x ∈ (0, j_{1,1})`. -/
theorem realBesselJ_1_pos_lt_firstZero {x : ℝ} (hx0 : 0 < x) (hx : x < firstZeroBesselJ1) :
    0 < realBesselJ 1 x := by
  by_cases hx2 : x ≤ 2
  · exact realBesselJ_1_pos_on_Ioc hx0 hx2
  · push Not at hx2
    by_contra hle
    push Not at hle
    have h2pos : 0 < realBesselJ 1 2 := realBesselJ_1_pos_on_Ioc (by norm_num) le_rfl
    obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc' hx2.le
      (continuous_realBesselJ 1).continuousOn (⟨hle, h2pos.le⟩ : (0 : ℝ) ∈ Icc (realBesselJ 1 x) (realBesselJ 1 2))
    have hzpos : 0 < z := by linarith [hzIcc.1]
    have hge := firstZeroBesselJ1_mem_and_bounds.2.2.2.2 z hzpos
      ((besselJ_1_eq_zero_iff z).mpr hz0)
    linarith [hzIcc.2]

/-- `J₁(x) > 0` for all `x ∈ (0, 3]`, hence `3 < j_{1,1}`. -/
theorem realBesselJ_1_pos_on_Ioc_three {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    0 < realBesselJ 1 x := by
  rw [realBesselJ_1_eq]
  set y : ℝ := (x / 2) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy_le : y ≤ 9 / 4 := by dsimp only [y]; nlinarith
  have hy_bound : y ≤ ((2 * 2 + 1 : ℕ) : ℝ) * ((2 * 2 + 1 + 1 : ℕ) : ℝ) := by
    have h30 : (((2 * 2 + 1 : ℕ) : ℝ) * ((2 * 2 + 1 + 1 : ℕ) : ℝ)) = 30 := by norm_num
    linarith
  have hlow := besselReducedSeries_ge_even_partial 1 2 hy0 hy_bound
  have hsum : ∑ k ∈ Finset.range (2 * 2), besselSeriesTerm 1 y k =
      1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144 := by
    unfold besselSeriesTerm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  have hpoly_pos : 0 < 1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144 := by
    have hid : 1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144 =
        ((4 - y) ^ 3 + 24 * (10 / 3 - y)) / 144 := by ring
    have hcube : 0 < (4 - y) ^ 3 := pow_pos (by linarith) 3
    linarith
  exact mul_pos (by linarith) (by linarith)

theorem three_lt_firstZeroBesselJ1 : 3 < firstZeroBesselJ1 := by
  by_contra hle
  push Not at hle
  obtain ⟨hj1_pos, hj1_zero, _, _, _⟩ := firstZeroBesselJ1_mem_and_bounds
  have hr0 : realBesselJ 1 firstZeroBesselJ1 = 0 :=
    (besselJ_1_eq_zero_iff firstZeroBesselJ1).mp hj1_zero
  linarith [realBesselJ_1_pos_on_Ioc_three hj1_pos hle]

theorem firstZeroBesselJ0_lt_firstZeroBesselJ1 :
    firstZeroBesselJ0 < firstZeroBesselJ1 :=
  firstZeroBesselJ0_mem_and_bounds.2.2.2.1.trans three_lt_firstZeroBesselJ1

theorem one_lt_diff_sq_firstZeros :
    1 < firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2 := by
  have h0_hi := firstZeroBesselJ0_mem_and_bounds.2.2.2.1
  have h0_pos := firstZeroBesselJ0_mem_and_bounds.1
  have h1_lo : (35 / 10 : ℝ) < firstZeroBesselJ1 := by
    by_contra hle
    push Not at hle
    obtain ⟨_, hj1_zero, _, _, _⟩ := firstZeroBesselJ1_mem_and_bounds
    have hr0 : realBesselJ 1 firstZeroBesselJ1 = 0 :=
      (besselJ_1_eq_zero_iff firstZeroBesselJ1).mp hj1_zero
    have hpos3 := three_lt_firstZeroBesselJ1
    rw [realBesselJ_1_eq] at hr0
    set y : ℝ := (firstZeroBesselJ1 / 2) ^ 2
    have hy_lo : 9 / 4 ≤ y := by dsimp only [y]; nlinarith
    have hy_hi : y ≤ (35 / 20) ^ 2 := by dsimp only [y]; nlinarith
    have hy0 : 0 ≤ y := by linarith
    have hy_bd : y ≤ ((2 * 2 + 1 : ℕ) : ℝ) * ((2 * 2 + 1 + 1 : ℕ) : ℝ) := by
      have h30 : (((2 * 2 + 1 : ℕ) : ℝ) * ((2 * 2 + 1 + 1 : ℕ) : ℝ)) = 30 := by norm_num
      linarith
    have hlow := besselReducedSeries_ge_even_partial 1 2 hy0 hy_bd
    have hsum : ∑ k ∈ Finset.range (2 * 2), besselSeriesTerm 1 y k =
        1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144 := by
      unfold besselSeriesTerm
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num; ring
    have hpoly_pos : 0 < 1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144 := by
      have hid : 1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144 =
          ((4 - y) ^ 3 + 24 * (10 / 3 - y)) / 144 := by ring
      have hcube : 0 < (4 - y) ^ 3 := pow_pos (by linarith) 3
      linarith
    have hred_pos : 0 < besselReducedSeries 1 y := by linarith
    have hmul_pos : 0 < (firstZeroBesselJ1 / 2) * besselReducedSeries 1 y :=
      mul_pos (by linarith) hred_pos
    linarith
  nlinarith

theorem realBesselJ_1_pos_at_firstZeroJ0 :
    0 < realBesselJ 1 firstZeroBesselJ0 :=
  realBesselJ_1_pos_lt_firstZero firstZeroBesselJ0_mem_and_bounds.1
    firstZeroBesselJ0_lt_firstZeroBesselJ1

/-- `J₀(j_{1,1}) < 0` via the 5-term (`M = 2`) alternating upper bound on `[3, 4]`. -/
theorem realBesselJ_0_neg_at_firstZeroJ1 :
    realBesselJ 0 firstZeroBesselJ1 < 0 := by
  rw [realBesselJ_0_eq]
  set y : ℝ := (firstZeroBesselJ1 / 2) ^ 2
  have hj1_lo := three_lt_firstZeroBesselJ1
  have hj1_hi := firstZeroBesselJ1_mem_and_bounds.2.2.2.1
  have hy_lo : 9 / 4 ≤ y := by dsimp only [y]; nlinarith
  have hy_hi : y ≤ 4 := by dsimp only [y]; nlinarith
  have hy0 : 0 ≤ y := by linarith
  have hy_bd : y ≤ ((2 * 2 + 2 : ℕ) : ℝ) * ((2 * 2 + 2 + 0 : ℕ) : ℝ) := by
    have h36 : (((2 * 2 + 2 : ℕ) : ℝ) * ((2 * 2 + 2 + 0 : ℕ) : ℝ)) = 36 := by norm_num
    linarith
  have hup := besselReducedSeries_le_odd_partial 0 2 hy0 hy_bd
  have hsum : ∑ k ∈ Finset.range (2 * 2 + 1), besselSeriesTerm 0 y k =
      (576 - 576 * y + 144 * y ^ 2 - 16 * y ^ 3 + y ^ 4) / 576 := by
    unfold besselSeriesTerm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  have hneg : 576 - 576 * y + 144 * y ^ 2 - 16 * y ^ 3 + y ^ 4 < 0 := by
    have hid : 576 - 576 * y + 144 * y ^ 2 - 16 * y ^ 3 + y ^ 4 =
        -(y - 9 / 4) * (4 - y) * ((y - 39 / 8) ^ 2 + 3219 / 64) -
          1623 / 64 * y - 1449 / 16 := by ring
    have hprod : 0 ≤ (y - 9 / 4) * (4 - y) * ((y - 39 / 8) ^ 2 + 3219 / 64) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  linarith

/-- Boundary limit constant $\gamma = -j_{1,1} J_0(j_{1,1}) / (j_{0,1} J_1(j_{0,1})) > 0$. -/
def abLimitGamma : ℝ :=
  -(firstZeroBesselJ1 * realBesselJ 0 firstZeroBesselJ1) /
    (firstZeroBesselJ0 * realBesselJ 1 firstZeroBesselJ0)

theorem abLimitGamma_pos : 0 < abLimitGamma := by
  unfold abLimitGamma
  have hnum : 0 < -(firstZeroBesselJ1 * realBesselJ 0 firstZeroBesselJ1) := by
    have hm : firstZeroBesselJ1 * realBesselJ 0 firstZeroBesselJ1 < 0 :=
      mul_neg_of_pos_of_neg firstZeroBesselJ1_mem_and_bounds.1 realBesselJ_0_neg_at_firstZeroJ1
    linarith
  have hden : 0 < firstZeroBesselJ0 * realBesselJ 1 firstZeroBesselJ0 :=
    mul_pos firstZeroBesselJ0_mem_and_bounds.1 realBesselJ_1_pos_at_firstZeroJ0
  exact div_pos hnum hden

/-! ### Squared-radius profile `abProfile` (`ψ(t)`) and `C¹(ℝ)` pasting at `t = 1` -/

/-- Numerator `(j_{1,1} / 2) S₁((j_{1,1} / 2)² t)` of the interior squared-radius profile. -/
def abNum (t : ℝ) : ℝ :=
  (firstZeroBesselJ1 / 2) * besselReducedSeries 1 ((firstZeroBesselJ1 / 2) ^ 2 * t)

/-- Denominator `S₀((j_{0,1} / 2)² t)` of the interior squared-radius profile. -/
def abDen (t : ℝ) : ℝ :=
  besselReducedSeries 0 ((firstZeroBesselJ0 / 2) ^ 2 * t)

/-- Squared-radius Ashbaugh–Benguria profile `ψ(t)` (`F(y) = ψ(|y|²) y`). -/
def abProfile (t : ℝ) : ℝ :=
  if t < 1 then abNum t / abDen t else abLimitGamma / Real.sqrt t

/-- Explicit first derivative `ψ'(t)` of `abProfile`. -/
def abProfileDeriv (t : ℝ) : ℝ :=
  if t < 1 then
    (deriv abNum t * abDen t - abNum t * deriv abDen t) / (abDen t) ^ 2
  else
    -abLimitGamma / (2 * t * Real.sqrt t)

lemma contDiff_abNum : ContDiff ℝ (⊤ : ℕ∞) abNum := by
  unfold abNum
  exact contDiff_const.mul
    ((contDiff_besselReducedSeries 1).comp (contDiff_const.mul contDiff_id))

lemma contDiff_abDen : ContDiff ℝ (⊤ : ℕ∞) abDen := by
  unfold abDen
  exact (contDiff_besselReducedSeries 0).comp (contDiff_const.mul contDiff_id)

lemma abNum_one : abNum 1 = 0 := by
  unfold abNum
  rw [mul_one]
  have h0 : realBesselJ 1 firstZeroBesselJ1 = 0 :=
    (besselJ_1_eq_zero_iff firstZeroBesselJ1).mp firstZeroBesselJ1_mem_and_bounds.2.1
  rw [realBesselJ_1_eq] at h0
  exact h0

lemma abDen_one : abDen 1 = 0 := by
  unfold abDen
  rw [mul_one]
  have h0 : realBesselJ 0 firstZeroBesselJ0 = 0 :=
    (besselJ_0_eq_zero_iff firstZeroBesselJ0).mp firstZeroBesselJ0_mem_and_bounds.2.1
  rw [realBesselJ_0_eq] at h0
  exact h0

lemma abDen_pos_of_lt_one {t : ℝ} (ht : t < 1) : 0 < abDen t := by
  unfold abDen
  rcases le_or_gt t 0 with ht0 | htpos
  · exact besselReducedSeries_pos_of_nonpos 0 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht0)
  · have harg_eq : (firstZeroBesselJ0 / 2) ^ 2 * t =
        ((firstZeroBesselJ0 * Real.sqrt t) / 2) ^ 2 := by
      have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt htpos.le
      calc
        (firstZeroBesselJ0 / 2) ^ 2 * t = (firstZeroBesselJ0 / 2) ^ 2 * (Real.sqrt t) ^ 2 := by
          rw [hsq]
        _ = ((firstZeroBesselJ0 * Real.sqrt t) / 2) ^ 2 := by ring
    rw [harg_eq, ← realBesselJ_0_eq]
    refine realBesselJ_0_pos_lt_firstZero
      (mul_nonneg firstZeroBesselJ0_mem_and_bounds.1.le (Real.sqrt_nonneg t)) ?_
    have hsqrt_lt : Real.sqrt t < 1 := by
      simpa using Real.sqrt_lt_sqrt htpos.le ht
    nlinarith [firstZeroBesselJ0_mem_and_bounds.1, hsqrt_lt]

lemma abNum_pos_of_lt_one {t : ℝ} (ht : t < 1) : 0 < abNum t := by
  unfold abNum
  have hj1_pos := firstZeroBesselJ1_mem_and_bounds.1
  rcases le_or_gt t 0 with ht0 | htpos
  · exact mul_pos (by linarith)
      (besselReducedSeries_pos_of_nonpos 1 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht0))
  · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
    have hsqrt_lt : Real.sqrt t < 1 := (by simpa using Real.sqrt_lt_sqrt htpos.le ht)
    have harg : (firstZeroBesselJ1 / 2) ^ 2 * t =
        ((firstZeroBesselJ1 * Real.sqrt t) / 2) ^ 2 := by
      have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt htpos.le
      calc
        (firstZeroBesselJ1 / 2) ^ 2 * t = (firstZeroBesselJ1 / 2) ^ 2 * (Real.sqrt t) ^ 2 := by
          rw [hsq]
        _ = ((firstZeroBesselJ1 * Real.sqrt t) / 2) ^ 2 := by ring
    have hj1x := realBesselJ_1_pos_lt_firstZero (mul_pos hj1_pos hsqrt_pos)
      (by nlinarith [hj1_pos, hsqrt_lt])
    rw [realBesselJ_1_eq, ← harg] at hj1x
    have hfac : ((firstZeroBesselJ1 * Real.sqrt t) / 2) *
        besselReducedSeries 1 ((firstZeroBesselJ1 / 2) ^ 2 * t) =
        Real.sqrt t * ((firstZeroBesselJ1 / 2) *
          besselReducedSeries 1 ((firstZeroBesselJ1 / 2) ^ 2 * t)) := by ring
    rw [hfac] at hj1x
    exact pos_of_mul_pos_right hj1x hsqrt_pos.le

theorem abProfile_pos (t : ℝ) : 0 < abProfile t := by
  unfold abProfile
  split_ifs with ht
  · exact div_pos (abNum_pos_of_lt_one ht) (abDen_pos_of_lt_one ht)
  · push Not at ht
    exact div_pos abLimitGamma_pos (Real.sqrt_pos.mpr (by linarith))

lemma deriv_abDen_eq (t : ℝ) :
    deriv abDen t = -((firstZeroBesselJ0 / 2) ^ 2) *
      besselReducedSeries 1 ((firstZeroBesselJ0 / 2) ^ 2 * t) := by
  have hd : HasDerivAt abDen
      (-besselReducedSeries 1 ((firstZeroBesselJ0 / 2) ^ 2 * t) *
        (firstZeroBesselJ0 / 2) ^ 2) t := by
    unfold abDen
    have hin : HasDerivAt (fun s : ℝ => (firstZeroBesselJ0 / 2) ^ 2 * s)
        ((firstZeroBesselJ0 / 2) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((firstZeroBesselJ0 / 2) ^ 2)
    exact (hasDerivAt_besselReducedSeries_zero _).comp t hin
  rw [hd.deriv]
  ring

lemma deriv_abDen_neg_on_Ioo {t : ℝ} (_ : 0 < t) (ht1 : t < 1) :
    deriv abDen t < 0 := by
  rw [deriv_abDen_eq]
  have hj0_pos := firstZeroBesselJ0_mem_and_bounds.1
  have hu_lt : (firstZeroBesselJ0 / 2) ^ 2 * t < (firstZeroBesselJ1 / 2) ^ 2 := by
    have hj01 := firstZeroBesselJ0_lt_firstZeroBesselJ1
    have h1 : (firstZeroBesselJ0 / 2) ^ 2 * t < (firstZeroBesselJ0 / 2) ^ 2 := by
      nlinarith [sq_pos_of_pos (half_pos hj0_pos)]
    have h2 : (firstZeroBesselJ0 / 2) ^ 2 < (firstZeroBesselJ1 / 2) ^ 2 := by nlinarith
    exact h1.trans h2
  have hs_pos : 0 < besselReducedSeries 1 ((firstZeroBesselJ0 / 2) ^ 2 * t) := by
    let r : ℝ := (firstZeroBesselJ0 / firstZeroBesselJ1) ^ 2 * t
    have hr_lt : r < 1 := by
      dsimp only [r]
      have hj1_pos := firstZeroBesselJ1_mem_and_bounds.1
      rw [div_pow, div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos hj1_pos)]
      nlinarith
    have hnum := abNum_pos_of_lt_one hr_lt
    unfold abNum at hnum
    have harg : (firstZeroBesselJ1 / 2) ^ 2 * r = (firstZeroBesselJ0 / 2) ^ 2 * t := by
      dsimp only [r]
      have hj1_ne : firstZeroBesselJ1 ≠ 0 := ne_of_gt firstZeroBesselJ1_mem_and_bounds.1
      field_simp [hj1_ne]
    rw [harg] at hnum
    exact pos_of_mul_pos_right hnum (half_pos firstZeroBesselJ1_mem_and_bounds.1).le
  have hc_neg : -((firstZeroBesselJ0 / 2) ^ 2) < 0 :=
    neg_neg_of_pos (sq_pos_of_pos (half_pos hj0_pos))
  exact mul_neg_of_neg_of_pos hc_neg hs_pos

lemma deriv_abDen_one :
    deriv abDen 1 = -(firstZeroBesselJ0 / 2) * realBesselJ 1 firstZeroBesselJ0 := by
  rw [deriv_abDen_eq, mul_one, realBesselJ_1_eq]
  ring

lemma deriv_abDen_one_ne_zero : deriv abDen 1 ≠ 0 := by
  rw [deriv_abDen_one]
  exact mul_ne_zero
    (neg_ne_zero.mpr (ne_of_gt (half_pos firstZeroBesselJ0_mem_and_bounds.1)))
    (ne_of_gt realBesselJ_1_pos_at_firstZeroJ0)

lemma deriv_abNum_eq (t : ℝ) :
    deriv abNum t = (firstZeroBesselJ1 / 2) * (firstZeroBesselJ1 / 2) ^ 2 *
      deriv (besselReducedSeries 1) ((firstZeroBesselJ1 / 2) ^ 2 * t) := by
  have hd : HasDerivAt abNum
      ((firstZeroBesselJ1 / 2) *
        (deriv (besselReducedSeries 1) ((firstZeroBesselJ1 / 2) ^ 2 * t) *
          (firstZeroBesselJ1 / 2) ^ 2)) t := by
    unfold abNum
    have hin : HasDerivAt (fun s : ℝ => (firstZeroBesselJ1 / 2) ^ 2 * s)
        ((firstZeroBesselJ1 / 2) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((firstZeroBesselJ1 / 2) ^ 2)
    have hcomp := (((contDiff_besselReducedSeries 1).differentiable (by simp) _).hasDerivAt.comp
      t hin).const_mul (firstZeroBesselJ1 / 2)
    exact hcomp
  rw [hd.deriv]
  ring

lemma deriv_abNum_one :
    deriv abNum 1 = (firstZeroBesselJ1 / 2) * realBesselJ 0 firstZeroBesselJ1 := by
  rw [deriv_abNum_eq, mul_one]
  have hm := deriv_besselReducedSeries_one_mul ((firstZeroBesselJ1 / 2) ^ 2)
  have hs1_zero : besselReducedSeries 1 ((firstZeroBesselJ1 / 2) ^ 2) = 0 := by
    have h := abNum_one
    unfold abNum at h
    rw [mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left
      (ne_of_gt (half_pos firstZeroBesselJ1_mem_and_bounds.1))
  rw [hs1_zero, sub_zero, ← realBesselJ_0_eq] at hm
  calc
    (firstZeroBesselJ1 / 2) * (firstZeroBesselJ1 / 2) ^ 2 *
        deriv (besselReducedSeries 1) ((firstZeroBesselJ1 / 2) ^ 2)
      = (firstZeroBesselJ1 / 2) *
          ((firstZeroBesselJ1 / 2) ^ 2 *
            deriv (besselReducedSeries 1) ((firstZeroBesselJ1 / 2) ^ 2)) := by ring
    _ = (firstZeroBesselJ1 / 2) * realBesselJ 0 firstZeroBesselJ1 := by rw [hm]

lemma second_deriv_abDen_one :
    deriv (deriv abDen) 1 = -deriv abDen 1 := by
  have hfn : deriv abDen = fun t : ℝ =>
      -((firstZeroBesselJ0 / 2) ^ 2) *
        besselReducedSeries 1 ((firstZeroBesselJ0 / 2) ^ 2 * t) :=
    funext deriv_abDen_eq
  have hd : HasDerivAt (deriv abDen)
      (-((firstZeroBesselJ0 / 2) ^ 2) *
        (deriv (besselReducedSeries 1) ((firstZeroBesselJ0 / 2) ^ 2 * 1) *
          (firstZeroBesselJ0 / 2) ^ 2)) 1 := by
    rw [hfn]
    have hin : HasDerivAt (fun s : ℝ => (firstZeroBesselJ0 / 2) ^ 2 * s)
        ((firstZeroBesselJ0 / 2) ^ 2) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul ((firstZeroBesselJ0 / 2) ^ 2)
    exact (((contDiff_besselReducedSeries 1).differentiable (by simp) _).hasDerivAt.comp
      1 hin).const_mul (-((firstZeroBesselJ0 / 2) ^ 2))
  rw [hd.deriv, mul_one]
  have hm := deriv_besselReducedSeries_one_mul ((firstZeroBesselJ0 / 2) ^ 2)
  have hs0_zero : besselReducedSeries 0 ((firstZeroBesselJ0 / 2) ^ 2) = 0 := by
    simpa [abDen] using abDen_one
  rw [hs0_zero, zero_sub] at hm
  rw [deriv_abDen_eq, mul_one]
  nlinarith [hm]

lemma second_deriv_abNum_one :
    deriv (deriv abNum) 1 = -2 * deriv abNum 1 := by
  have hfn : deriv abNum = fun t : ℝ =>
      ((firstZeroBesselJ1 / 2) * (firstZeroBesselJ1 / 2) ^ 2) *
        deriv (besselReducedSeries 1) ((firstZeroBesselJ1 / 2) ^ 2 * t) := by
    ext t; rw [deriv_abNum_eq]
  have hd : HasDerivAt (deriv abNum)
      (((firstZeroBesselJ1 / 2) * (firstZeroBesselJ1 / 2) ^ 2) *
        (deriv (deriv (besselReducedSeries 1)) ((firstZeroBesselJ1 / 2) ^ 2 * 1) *
          (firstZeroBesselJ1 / 2) ^ 2)) 1 := by
    rw [hfn]
    have hin : HasDerivAt (fun s : ℝ => (firstZeroBesselJ1 / 2) ^ 2 * s)
        ((firstZeroBesselJ1 / 2) ^ 2) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul ((firstZeroBesselJ1 / 2) ^ 2)
    exact ((((contDiff_top_deriv (contDiff_besselReducedSeries 1))).differentiable
      (by simp) _).hasDerivAt.comp 1 hin).const_mul
      ((firstZeroBesselJ1 / 2) * (firstZeroBesselJ1 / 2) ^ 2)
  rw [hd.deriv, mul_one]
  have hode := second_deriv_besselReducedSeries_one_ode ((firstZeroBesselJ1 / 2) ^ 2)
  have hs1_zero : besselReducedSeries 1 ((firstZeroBesselJ1 / 2) ^ 2) = 0 := by
    have h := abNum_one; unfold abNum at h; rw [mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left
      (ne_of_gt (half_pos firstZeroBesselJ1_mem_and_bounds.1))
  rw [hs1_zero, add_zero] at hode
  rw [deriv_abNum_eq, mul_one]
  linear_combination (firstZeroBesselJ1 / 2) * (firstZeroBesselJ1 / 2) ^ 2 * hode

lemma deriv_abNum_div_deriv_abDen_one :
    deriv abNum 1 / deriv abDen 1 = abLimitGamma := by
  rw [deriv_abNum_one, deriv_abDen_one]
  unfold abLimitGamma
  have hj0_ne : firstZeroBesselJ0 ≠ 0 := ne_of_gt firstZeroBesselJ0_mem_and_bounds.1
  have hj10_ne : realBesselJ 1 firstZeroBesselJ0 ≠ 0 := ne_of_gt realBesselJ_1_pos_at_firstZeroJ0
  field_simp [hj0_ne, hj10_ne]

theorem tendsto_abProfile_nhdsLT_one :
    Tendsto abProfile (𝓝[<] 1) (𝓝 abLimitGamma) := by
  have hev : (fun t : ℝ => abNum t / abDen t) =ᶠ[𝓝[<] 1] abProfile := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : t < 1 := ht
    simp [abProfile, hlt]
  refine (HasDerivAt.lhopital_zero_left_on_Ioc zero_lt_one
    (fun t _ => (contDiff_abNum.differentiable (by simp) t).hasDerivAt)
    (fun t _ => (contDiff_abDen.differentiable (by simp) t).hasDerivAt)
    contDiff_abNum.continuous.continuousOn
    contDiff_abDen.continuous.continuousOn
    (fun t ht => ne_of_lt (deriv_abDen_neg_on_Ioo ht.1 ht.2))
    abNum_one abDen_one ?_).congr' hev
  rw [← deriv_abNum_div_deriv_abDen_one]
  exact tendsto_nhdsWithin_of_tendsto_nhds
    ((((contDiff_top_deriv contDiff_abNum).continuous.continuousAt).div
      ((contDiff_top_deriv contDiff_abDen).continuous.continuousAt)
      deriv_abDen_one_ne_zero))

theorem tendsto_abProfileDeriv_nhdsLT_one :
    Tendsto abProfileDeriv (𝓝[<] 1) (𝓝 (-abLimitGamma / 2)) := by
  let H : ℝ → ℝ := fun t => deriv abNum t * abDen t - abNum t * deriv abDen t
  let H' : ℝ → ℝ := fun t => deriv (deriv abNum) t * abDen t - abNum t * deriv (deriv abDen) t
  let G : ℝ → ℝ := fun t => (abDen t) ^ 2
  let G' : ℝ → ℝ := fun t => 2 * abDen t * deriv abDen t
  have hH_deriv (t : ℝ) : HasDerivAt H (H' t) t := by
    have hdN := (contDiff_abNum.differentiable (by simp) t).hasDerivAt
    have hdN' := ((contDiff_top_deriv contDiff_abNum).differentiable (by simp) t).hasDerivAt
    have hdD := (contDiff_abDen.differentiable (by simp) t).hasDerivAt
    have hdD' := ((contDiff_top_deriv contDiff_abDen).differentiable (by simp) t).hasDerivAt
    refine ((hdN'.mul hdD).sub (hdN.mul hdD')).congr_deriv ?_
    dsimp only [H']
    ring
  have hG_deriv (t : ℝ) : HasDerivAt G (G' t) t := by
    have hdD := (contDiff_abDen.differentiable (by simp) t).hasDerivAt
    refine (hdD.pow 2).congr_deriv ?_
    dsimp only [G']
    ring
  have hH_cont : Continuous H :=
    ((contDiff_top_deriv contDiff_abNum).continuous.mul contDiff_abDen.continuous).sub
      (contDiff_abNum.continuous.mul (contDiff_top_deriv contDiff_abDen).continuous)
  have hG_cont : Continuous G := contDiff_abDen.continuous.pow 2
  have hH1 : H 1 = 0 := by simp [H, abNum_one, abDen_one]
  have hG1 : G 1 = 0 := by simp [G, abDen_one]
  have hG'_ne : ∀ t ∈ Ioo (0 : ℝ) 1, G' t ≠ 0 := by
    intro t ht
    dsimp only [G']
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt (abDen_pos_of_lt_one ht.2)))
      (ne_of_lt (deriv_abDen_neg_on_Ioo ht.1 ht.2))
  -- Factor one `abDen t` out of `H' t / G' t` and apply L'Hôpital to `abNum t / abDen t`!
  have hratio_lim : Tendsto (fun t : ℝ => H' t / G' t) (𝓝[<] 1) (𝓝 (-abLimitGamma / 2)) := by
    have hev_rat :
        (fun t : ℝ =>
          (deriv (deriv abNum) t - (abNum t / abDen t) * deriv (deriv abDen) t) /
            (2 * deriv abDen t)) =ᶠ[𝓝[<] 1]
          fun t : ℝ => H' t / G' t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hD_ne : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
      dsimp only [H', G']
      field_simp [hD_ne]
    have hq_lim : Tendsto (fun t : ℝ => abNum t / abDen t) (𝓝[<] 1) (𝓝 abLimitGamma) := by
      refine tendsto_abProfile_nhdsLT_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hlt : t < 1 := ht
      simp [abProfile, hlt]
    have hN'' : Tendsto (deriv (deriv abNum)) (𝓝[<] 1) (𝓝 (deriv (deriv abNum) 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((contDiff_top_deriv (contDiff_top_deriv contDiff_abNum)).continuous.continuousAt)
    have hD'' : Tendsto (deriv (deriv abDen)) (𝓝[<] 1) (𝓝 (deriv (deriv abDen) 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((contDiff_top_deriv (contDiff_top_deriv contDiff_abDen)).continuous.continuousAt)
    have h2D' : Tendsto (fun t : ℝ => 2 * deriv abDen t) (𝓝[<] 1) (𝓝 (2 * deriv abDen 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.mul (contDiff_top_deriv contDiff_abDen).continuous).continuousAt)
    have hcomb := (hN''.sub (hq_lim.mul hD'')).div h2D'
      (mul_ne_zero two_ne_zero deriv_abDen_one_ne_zero)
    have hval :
        (deriv (deriv abNum) 1 - abLimitGamma * deriv (deriv abDen) 1) /
          (2 * deriv abDen 1) = -abLimitGamma / 2 := by
      rw [second_deriv_abNum_one, second_deriv_abDen_one]
      have hgamma := deriv_abNum_div_deriv_abDen_one
      have hD1_ne := deriv_abDen_one_ne_zero
      have hN1 : deriv abNum 1 = abLimitGamma * deriv abDen 1 := by
        rw [← hgamma, div_mul_cancel₀ _ hD1_ne]
      rw [hN1]
      field_simp [hD1_ne]; try ring
    rw [hval] at hcomb
    exact hcomb.congr' hev_rat
  have hlhop := HasDerivAt.lhopital_zero_left_on_Ioc zero_lt_one
    (fun t _ => hH_deriv t) (fun t _ => hG_deriv t)
    hH_cont.continuousOn hG_cont.continuousOn hG'_ne hH1 hG1 hratio_lim
  refine hlhop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hlt : t < 1 := ht
  simp [abProfileDeriv, H, G, hlt]

lemma continuous_abProfile : Continuous abProfile := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : abProfile =ᶠ[𝓝 t] fun s => abNum s / abDen s := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [abProfile, hs.out]
    exact ((contDiff_abNum.continuous.continuousAt.div
      contDiff_abDen.continuous.continuousAt (ne_of_gt (abDen_pos_of_lt_one ht)))).congr hev.symm
  · rw [continuousAt_iff_continuous_left'_right']
    have hval1 : abProfile 1 = abLimitGamma := by simp [abProfile]
    constructor
    · rw [ContinuousWithinAt, hval1]
      exact tendsto_abProfile_nhdsLT_one
    · rw [ContinuousWithinAt, hval1]
      have hright : Tendsto (fun s : ℝ => abLimitGamma / Real.sqrt s) (𝓝[>] 1) (𝓝 abLimitGamma) := by
        have h1 : abLimitGamma = abLimitGamma / Real.sqrt 1 := by simp
        nth_rw 2 [h1]
        exact tendsto_nhdsWithin_of_tendsto_nhds
          (continuousAt_const.div Real.continuous_sqrt.continuousAt (by simp))
      refine hright.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hnot : ¬ (s < 1) := not_lt.mpr (le_of_lt hs)
      simp [abProfile, hnot]
  · have hev : abProfile =ᶠ[𝓝 t] fun s => abLimitGamma / Real.sqrt s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hnot : ¬ (s < 1) := not_lt.mpr (le_of_lt hs.out)
      simp [abProfile, hnot]
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt
      (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))).congr hev.symm

lemma continuous_abProfileDeriv : Continuous abProfileDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : abProfileDeriv =ᶠ[𝓝 t]
        fun s => (deriv abNum s * abDen s - abNum s * deriv abDen s) / (abDen s) ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [abProfileDeriv, hs.out]
    have hcN' := (contDiff_top_deriv contDiff_abNum).continuous.continuousAt (x := t)
    have hcD' := (contDiff_top_deriv contDiff_abDen).continuous.continuousAt (x := t)
    have hcN := contDiff_abNum.continuous.continuousAt (x := t)
    have hcD := contDiff_abDen.continuous.continuousAt (x := t)
    exact (((hcN'.mul hcD).sub (hcN.mul hcD')).div (hcD.pow 2)
      (pow_ne_zero 2 (ne_of_gt (abDen_pos_of_lt_one ht)))).congr hev.symm
  · rw [continuousAt_iff_continuous_left'_right']
    have hval1 : abProfileDeriv 1 = -abLimitGamma / 2 := by
      simp [abProfileDeriv]
    constructor
    · rw [ContinuousWithinAt, hval1]
      exact tendsto_abProfileDeriv_nhdsLT_one
    · rw [ContinuousWithinAt, hval1]
      have hright :
          Tendsto (fun s : ℝ => -abLimitGamma / (2 * s * Real.sqrt s)) (𝓝[>] 1)
            (𝓝 (-abLimitGamma / 2)) := by
        have hc : ContinuousAt (fun s : ℝ => -abLimitGamma / (2 * s * Real.sqrt s)) 1 :=
          continuousAt_const.div
            (((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousAt)
            (by dsimp; norm_num)
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      refine hright.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hnot : ¬ (s < 1) := not_lt.mpr (le_of_lt hs)
      simp [abProfileDeriv, hnot]
  · have hev : abProfileDeriv =ᶠ[𝓝 t]
        fun s => -abLimitGamma / (2 * s * Real.sqrt s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hnot : ¬ (s < 1) := not_lt.mpr (le_of_lt hs.out)
      simp [abProfileDeriv, hnot]
    exact (continuousAt_const.div
      (((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousAt)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by dsimp; linarith))
        (ne_of_gt (Real.sqrt_pos.mpr (by linarith))))).congr hev.symm

theorem hasDerivAt_abProfile (t : ℝ) : HasDerivAt abProfile (abProfileDeriv t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 1) (fun s hs => ?_)
    continuous_abProfile.continuousAt continuous_abProfileDeriv.continuousAt t
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have hev : abProfile =ᶠ[𝓝 s] fun u => abNum u / abDen u := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      simp [abProfile, hu.out]
    have hd := ((contDiff_abNum.differentiable (by simp) s).hasDerivAt.div
      (contDiff_abDen.differentiable (by simp) s).hasDerivAt
      (ne_of_gt (abDen_pos_of_lt_one hlt))).congr_of_eventuallyEq hev
    simpa [abProfileDeriv, hlt] using hd
  · have hev : abProfile =ᶠ[𝓝 s] fun u => abLimitGamma / Real.sqrt u := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      have hnot : ¬ (u < 1) := not_lt.mpr (le_of_lt hu.out)
      simp [abProfile, hnot]
    have hs_pos : 0 < s := by linarith
    have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
    have hd := ((hasDerivAt_const s abLimitGamma).div
      (Real.hasDerivAt_sqrt (ne_of_gt hs_pos)) hsqrt_ne).congr_of_eventuallyEq hev
    have hnot : ¬ (s < 1) := not_lt.mpr hgt.le
    refine hd.congr_deriv ?_
    simp only [abProfileDeriv, hnot, ↓reduceIte]
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    field_simp [hsqrt_ne, ne_of_gt hs_pos]
    rw [hsq]
    ring

/-- `abProfile` (`ψ : ℝ → ℝ`) is globally `C¹(ℝ)`. -/
theorem contDiff_abProfile : ContDiff ℝ 1 abProfile := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_abProfile t).differentiableAt, ?_⟩
  have hderiv : deriv abProfile = abProfileDeriv := funext (fun t => (hasDerivAt_abProfile t).deriv)
  rw [hderiv]
  exact continuous_abProfileDeriv

/-! ### Ashbaugh–Benguria Wronskian theorem and `0 ≤ B_rad ≤ 1` -/

/-- Radial quotient $g(r) = r \, \psi(r^2) = J_1(j_{1,1} r) / J_0(j_{0,1} r)$ on $[0, 1)$ and
$\gamma$ on $[1, \infty)$. -/
def abRadialG (r : ℝ) : ℝ :=
  r * abProfile (r ^ 2)

lemma abRadialG_eq_quotient {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abRadialG r =
      realBesselJ 1 (firstZeroBesselJ1 * r) / realBesselJ 0 (firstZeroBesselJ0 * r) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  unfold abRadialG abProfile abNum abDen
  simp only [hr2, ↓reduceIte]
  rw [realBesselJ_1_eq, realBesselJ_0_eq]
  have h1 : ((firstZeroBesselJ1 * r) / 2) ^ 2 = (firstZeroBesselJ1 / 2) ^ 2 * r ^ 2 := by ring
  have h0 : ((firstZeroBesselJ0 * r) / 2) ^ 2 = (firstZeroBesselJ0 / 2) ^ 2 * r ^ 2 := by ring
  rw [h1, h0]
  ring

lemma hasDerivAt_abRadialG (r : ℝ) :
    HasDerivAt abRadialG (abProfile (r ^ 2) + 2 * r ^ 2 * abProfileDeriv (r ^ 2)) r := by
  unfold abRadialG
  have hd := (hasDerivAt_id r).mul ((hasDerivAt_abProfile (r ^ 2)).comp r (hasDerivAt_pow 2 r))
  refine hd.congr_deriv ?_
  dsimp only [id, Function.comp_apply]; ring

/-- Ashbaugh–Benguria Wronskian monotonicity theorem: $\psi(t) + 2 t \psi'(t) > 0$ for all
$t \in [0, 1)$ (equivalently $g'(r) > 0$ for all $r \in [0, 1)$). -/
theorem abRadialSlope_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < abProfile t + 2 * t * abProfileDeriv t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [mul_zero, zero_mul, add_zero]
    exact abProfile_pos 0
  · let r : ℝ := Real.sqrt t
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ht_pos
    have hr_lt : r < 1 := (by simpa using Real.sqrt_lt_sqrt ht_pos.le ht1)
    have hr_sq : r ^ 2 = t := Real.sq_sqrt ht_pos.le
    let u : ℝ → ℝ := fun s => realBesselJ 1 (firstZeroBesselJ1 * s)
    let v : ℝ → ℝ := fun s => realBesselJ 0 (firstZeroBesselJ0 * s)
    let u' : ℝ → ℝ := fun s =>
      firstZeroBesselJ1 * realBesselJ 0 (firstZeroBesselJ1 * s) -
        realBesselJ 1 (firstZeroBesselJ1 * s) / s
    let v' : ℝ → ℝ := fun s =>
      -firstZeroBesselJ0 * realBesselJ 1 (firstZeroBesselJ0 * s)
    -- Wronskian `W(s) = (s u(s))' v(s) - u(s) (s v'(s) + v(s))` = `s (u'(s) v(s) - u(s) v'(s))`
    -- written smoothly on `ℝ` via `s * u'(s) = j₁₁ s J₀(j₁₁ s) - J₁(j₁₁ s)`:
    let W : ℝ → ℝ := fun s =>
      (firstZeroBesselJ1 * s * realBesselJ 0 (firstZeroBesselJ1 * s) - u s) * v s -
        s * u s * v' s
    have hW0 : W 0 = 0 := by
      have hu0 : u 0 = 0 := by simp [u, realBesselJ_1_eq]
      simp [W, hu0]
    have hW1 : W 1 = 0 := by
      have hu1 : u 1 = 0 := by
        dsimp only [u]; rw [mul_one]
        exact (besselJ_1_eq_zero_iff _).mp firstZeroBesselJ1_mem_and_bounds.2.1
      have hv1 : v 1 = 0 := by
        dsimp only [v]; rw [mul_one]
        exact (besselJ_0_eq_zero_iff _).mp firstZeroBesselJ0_mem_and_bounds.2.1
      simp [W, hu1, hv1]
    have hW_cont : Continuous W := by
      have hcu : Continuous u := (continuous_realBesselJ 1).comp (continuous_const.mul continuous_id)
      have hcv : Continuous v := (continuous_realBesselJ 0).comp (continuous_const.mul continuous_id)
      have hcv' : Continuous v' :=
        continuous_const.mul ((continuous_realBesselJ 1).comp (continuous_const.mul continuous_id))
      have hc0 : Continuous (fun s : ℝ => realBesselJ 0 (firstZeroBesselJ1 * s)) :=
        (continuous_realBesselJ 0).comp (continuous_const.mul continuous_id)
      exact ((((continuous_const.mul continuous_id).mul hc0).sub hcu).mul hcv).sub
        ((continuous_id.mul hcu).mul hcv')
    have hW_deriv : ∀ s > (0 : ℝ),
        HasDerivAt W ((1 / s - (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) * s) * u s * v s) s := by
      intro s hs
      have hs_ne : s ≠ 0 := ne_of_gt hs
      have hj1_ne : firstZeroBesselJ1 ≠ 0 := ne_of_gt firstZeroBesselJ1_mem_and_bounds.1
      have hj0_ne : firstZeroBesselJ0 ≠ 0 := ne_of_gt firstZeroBesselJ0_mem_and_bounds.1
      have hdu : HasDerivAt u (u' s) s := by
        have hcomp := (hasDerivAt_realBesselJ_1 (mul_ne_zero hj1_ne hs_ne)).comp s
          (by simpa using (hasDerivAt_id s).const_mul firstZeroBesselJ1)
        refine hcomp.congr_deriv ?_
        dsimp only [u']
        field_simp [hj1_ne, hs_ne]
      have hdv : HasDerivAt v (v' s) s := by
        have hcomp := (hasDerivAt_realBesselJ_0 (firstZeroBesselJ0 * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul firstZeroBesselJ0)
        refine hcomp.congr_deriv ?_
        dsimp only [v']
        ring
      have hd_j0 : HasDerivAt (fun x : ℝ => realBesselJ 0 (firstZeroBesselJ1 * x))
          (-firstZeroBesselJ1 * u s) s := by
        have hcomp := (hasDerivAt_realBesselJ_0 (firstZeroBesselJ1 * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul firstZeroBesselJ1)
        refine hcomp.congr_deriv ?_
        dsimp only [u]
        ring
      -- Derivative of `s * v'(s)`: since `s * v'(s) = -(j₀₁ / 1) * (j₀₁ s * J₁(j₀₁ s)) / j₀₁`:
      have hd_sv' : HasDerivAt (fun x : ℝ => x * v' x) (-firstZeroBesselJ0 ^ 2 * s * v s) s := by
        have hfn : (fun x : ℝ => x * v' x) =
            fun x : ℝ => -((firstZeroBesselJ0 * x) * realBesselJ 1 (firstZeroBesselJ0 * x)) := by
          ext x; dsimp only [v']; ring
        rw [hfn]
        have hcomp := ((hasDerivAt_mul_realBesselJ_1 (firstZeroBesselJ0 * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul firstZeroBesselJ0)).neg
        refine hcomp.congr_deriv ?_
        dsimp only [v]
        ring
      have hd_term1 :
          HasDerivAt (fun x : ℝ => firstZeroBesselJ1 * x * realBesselJ 0 (firstZeroBesselJ1 * x) - u x)
            (firstZeroBesselJ1 * realBesselJ 0 (firstZeroBesselJ1 * s) -
              firstZeroBesselJ1 ^ 2 * s * u s - u' s) s := by
        have h1 := ((hasDerivAt_id s).const_mul firstZeroBesselJ1).mul hd_j0
        refine (h1.sub hdu).congr_deriv ?_
        dsimp only [id]; ring
      have hd_prod2 : HasDerivAt (fun x : ℝ => x * u x * v' x)
          (u' s * (s * v' s) + u s * (-firstZeroBesselJ0 ^ 2 * s * v s)) s := by
        have hfn : (fun x : ℝ => x * u x * v' x) = fun x : ℝ => u x * (x * v' x) := by
          ext x; ring
        rw [hfn]
        exact hdu.mul hd_sv'
      refine ((hd_term1.mul hdv).sub hd_prod2).congr_deriv ?_
      dsimp only [u', u, v, v']
      field_simp [hs_ne]
      ring
    have hC_gt1 : 1 < firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2 := one_lt_diff_sq_firstZeros
    let rStar : ℝ := 1 / Real.sqrt (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2)
    have hrStar_pos : 0 < rStar :=
      div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
    have hrStar_lt1 : rStar < 1 := by
      dsimp only [rStar]
      rw [div_lt_one (Real.sqrt_pos.mpr (by linarith))]
      have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) hC_gt1
    have hrStar_sq : (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) * rStar ^ 2 = 1 := by
      dsimp only [rStar]
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      exact mul_div_cancel₀ 1 (by linarith)
    have huv_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < u s * v s := by
      intro s hs
      have hu_p : 0 < u s :=
        realBesselJ_1_pos_lt_firstZero
          (mul_pos firstZeroBesselJ1_mem_and_bounds.1 hs.1)
          (by nlinarith [firstZeroBesselJ1_mem_and_bounds.1, hs.2])
      have hv_p : 0 < v s :=
        realBesselJ_0_pos_lt_firstZero
          (mul_nonneg firstZeroBesselJ0_mem_and_bounds.1.le hs.1.le)
          (by nlinarith [firstZeroBesselJ0_mem_and_bounds.1, hs.2])
      exact mul_pos hu_p hv_p
    have hW_mono : StrictMonoOn W (Icc 0 rStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 rStar) hW_cont.continuousOn (fun s hs => ?_)
      rw [interior_Icc] at hs
      rw [(hW_deriv s hs.1).deriv, mul_assoc]
      have huv := huv_pos s ⟨hs.1, hs.2.trans hrStar_lt1⟩
      have hfac : 0 < 1 / s - (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) * s := by
        rw [sub_pos, lt_div_iff₀ hs.1]
        have hs2 : s ^ 2 < rStar ^ 2 := pow_lt_pow_left₀ hs.2 hs.1.le (by decide)
        have hm : (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) * s ^ 2 <
            (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) * rStar ^ 2 :=
          mul_lt_mul_of_pos_left hs2 (by linarith)
        nlinarith [hrStar_sq, hm]
      exact mul_pos hfac huv
    have hW_anti : StrictAntiOn W (Icc rStar 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc rStar 1) hW_cont.continuousOn (fun s hs => ?_)
      rw [interior_Icc] at hs
      have hs_pos : 0 < s := hrStar_pos.trans hs.1
      rw [(hW_deriv s hs_pos).deriv, mul_assoc]
      have huv := huv_pos s ⟨hs_pos, hs.2⟩
      have hfac : 1 / s - (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) * s < 0 := by
        rw [sub_neg, div_lt_iff₀ hs_pos]
        have hs2 : rStar ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs.1 hrStar_pos.le (by decide)
        have hm : (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) * rStar ^ 2 <
            (firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) * s ^ 2 :=
          mul_lt_mul_of_pos_left hs2 (by linarith)
        nlinarith [hrStar_sq, hm]
      exact mul_neg_of_neg_of_pos hfac huv
    have hWr_pos : 0 < W r := by
      rcases le_or_gt r rStar with hr_le | hr_gt
      · have h0 := hW_mono (left_mem_Icc.mpr hrStar_pos.le) ⟨hr_pos.le, hr_le⟩ hr_pos
        rwa [hW0] at h0
      · have h1 := hW_anti ⟨hr_gt.le, hr_lt.le⟩ (right_mem_Icc.mpr hrStar_lt1.le) hr_lt
        rwa [hW1] at h1
    -- Connect `W r` to `deriv abRadialG r = abProfile t + 2 * t * abProfileDeriv t`:
    have hj1_ne : firstZeroBesselJ1 ≠ 0 := ne_of_gt firstZeroBesselJ1_mem_and_bounds.1
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hvr_pos : 0 < v r :=
      realBesselJ_0_pos_lt_firstZero
        (mul_nonneg firstZeroBesselJ0_mem_and_bounds.1.le hr_pos.le)
        (by nlinarith [firstZeroBesselJ0_mem_and_bounds.1, hr_lt])
    have hdu_r : HasDerivAt u (u' r) r := by
      have hcomp := (hasDerivAt_realBesselJ_1 (mul_ne_zero hj1_ne hr_ne)).comp r
        (by simpa using (hasDerivAt_id r).const_mul firstZeroBesselJ1)
      refine hcomp.congr_deriv ?_
      dsimp only [u']
      field_simp [hj1_ne, hr_ne]
    have hdv_r : HasDerivAt v (v' r) r := by
      have hcomp := (hasDerivAt_realBesselJ_0 (firstZeroBesselJ0 * r)).comp r
        (by simpa using (hasDerivAt_id r).const_mul firstZeroBesselJ0)
      refine hcomp.congr_deriv ?_
      dsimp only [v']
      ring
    have hev_g : abRadialG =ᶠ[𝓝 r] fun s => u s / v s := by
      filter_upwards [Ioo_mem_nhds hr_pos hr_lt] with s hs
      exact abRadialG_eq_quotient hs.1.le hs.2
    have hdg_quot : HasDerivAt abRadialG ((u' r * v r - u r * v' r) / (v r) ^ 2) r :=
      (hdu_r.div hdv_r (ne_of_gt hvr_pos)).congr_of_eventuallyEq hev_g
    have hderiv_eq :
        abProfile (r ^ 2) + 2 * r ^ 2 * abProfileDeriv (r ^ 2) =
          (u' r * v r - u r * v' r) / (v r) ^ 2 :=
      (hasDerivAt_abRadialG r).unique hdg_quot
    have hW_eq : W r = r * (u' r * v r - u r * v' r) := by
      dsimp only [W, u', u]
      field_simp [hr_ne]
    rw [← hr_sq, hderiv_eq]
    have hnum_pos : 0 < u' r * v r - u r * v' r := by
      rw [hW_eq] at hWr_pos
      exact pos_of_mul_pos_right hWr_pos hr_pos.le
    exact div_pos hnum_pos (sq_pos_of_pos hvr_pos)

theorem abRadialSlope_eq_zero_of_ge_one {t : ℝ} (ht : 1 ≤ t) :
    abProfile t + 2 * t * abProfileDeriv t = 0 := by
  have hnot : ¬ (t < 1) := not_lt.mpr ht
  have ht_pos : 0 < t := by linarith
  have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
  unfold abProfile abProfileDeriv
  simp only [hnot, ↓reduceIte]
  field_simp [hsqrt_ne, ne_of_gt ht_pos]
  ring

theorem abRadialSlope_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ abProfile t + 2 * t * abProfileDeriv t := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · exact (abRadialSlope_pos ht ht1).le
  · rw [abRadialSlope_eq_zero_of_ge_one ht1]

theorem strictMonoOn_abRadialG : StrictMonoOn abRadialG (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ (fun r hr => ?_)
  · unfold abRadialG
    exact (continuous_id.mul (continuous_abProfile.comp (continuous_pow 2))).continuousOn
  · rw [interior_Icc] at hr
    rw [(hasDerivAt_abRadialG r).deriv]
    exact abRadialSlope_pos (sq_nonneg r) (by nlinarith [hr.1, hr.2])

lemma abRadialG_zero : abRadialG 0 = 0 := by
  simp [abRadialG]

lemma abRadialG_eq_gamma_of_ge_one {r : ℝ} (hr : 1 ≤ r) :
    abRadialG r = abLimitGamma := by
  have hr_pos : 0 < r := by linarith
  have hnot : ¬ (r ^ 2 < 1) := not_lt.mpr (by nlinarith)
  unfold abRadialG abProfile
  simp only [hnot, ↓reduceIte, Real.sqrt_sq hr_pos.le]
  field_simp [ne_of_gt hr_pos]

theorem abRadialG_lt_gamma {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abRadialG r < abLimitGamma := by
  rw [← abRadialG_eq_gamma_of_ge_one le_rfl]
  exact strictMonoOn_abRadialG ⟨hr0, hr1.le⟩ (right_mem_Icc.mpr zero_le_one) hr1

/-- Normalized squared radial profile $\beta(t) = t \, \psi(t)^2 / \gamma^2$
(so $B_{\mathrm{rad}}(|y|) = \beta(|y|^2) = g(|y|)^2 / \gamma^2$). -/
def abRadSq (t : ℝ) : ℝ :=
  t * (abProfile t) ^ 2 / abLimitGamma ^ 2

theorem contDiff_abRadSq : ContDiff ℝ 1 abRadSq := by
  unfold abRadSq
  exact (contDiff_id.mul (contDiff_abProfile.pow 2)).div_const (abLimitGamma ^ 2)

theorem abRadSq_eq_one_of_ge_one {t : ℝ} (ht : 1 ≤ t) : abRadSq t = 1 := by
  have hnot : ¬ (t < 1) := not_lt.mpr ht
  have ht_pos : 0 < t := by linarith
  have hγ_ne : abLimitGamma ≠ 0 := ne_of_gt abLimitGamma_pos
  unfold abRadSq abProfile
  simp only [hnot, ↓reduceIte, div_pow, Real.sq_sqrt ht_pos.le]
  field_simp [ne_of_gt ht_pos, hγ_ne]

theorem abRadSq_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : abRadSq t < 1 := by
  let r : ℝ := Real.sqrt t
  have hr0 : 0 ≤ r := Real.sqrt_nonneg t
  have hr_sq : r ^ 2 = t := Real.sq_sqrt ht0
  have hr1 : r < 1 := by
    by_contra hge
    push Not at hge
    nlinarith [hr_sq, hge]
  have hg_lt := abRadialG_lt_gamma hr0 hr1
  have hg_nonneg : 0 ≤ abRadialG r := mul_nonneg hr0 (abProfile_pos _).le
  have hγ_pos := abLimitGamma_pos
  have heq : abRadSq t = (abRadialG r / abLimitGamma) ^ 2 := by
    unfold abRadSq abRadialG
    rw [← hr_sq]
    ring
  rw [heq]
  have hdiv_lt : abRadialG r / abLimitGamma < 1 := (div_lt_one hγ_pos).mpr hg_lt
  have hdiv_nn : 0 ≤ abRadialG r / abLimitGamma := div_nonneg hg_nonneg hγ_pos.le
  nlinarith

theorem abRadSq_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ abRadSq t ∧ abRadSq t ≤ 1 := by
  refine ⟨by unfold abRadSq; positivity, ?_⟩
  rcases lt_or_ge t 1 with ht1 | ht1
  · exact (abRadSq_lt_one ht ht1).le
  · rw [abRadSq_eq_one_of_ge_one ht1]

/-! ### 2D `C¹(ℝ²)` trial vector field `abVec` and `C²(ℝ²)` Weinberger potential `abPotential` -/

/-- Planar Ashbaugh–Benguria vector field $F(y) = (\psi(|y|^2) y_1, \psi(|y|^2) y_2)$. -/
def abVec (y : Plane) : Plane :=
  (abProfile (y.1 ^ 2 + y.2 ^ 2) * y.1, abProfile (y.1 ^ 2 + y.2 ^ 2) * y.2)

lemma hasFDerivAt_normSq2 (y : Plane) :
    HasFDerivAt (fun p : Plane => p.1 ^ 2 + p.2 ^ 2)
      ((2 * y.1) • fst ℝ ℝ ℝ + (2 * y.2) • snd ℝ ℝ ℝ) y := by
  have h1 : HasFDerivAt (fun p : Plane => p.1 ^ 2) ((2 * y.1) • fst ℝ ℝ ℝ) y := by
    refine (((fst ℝ ℝ ℝ).hasFDerivAt (x := y)).pow 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp [smul_eq_mul]
  have h2 : HasFDerivAt (fun p : Plane => p.2 ^ 2) ((2 * y.2) • snd ℝ ℝ ℝ) y := by
    refine (((snd ℝ ℝ ℝ).hasFDerivAt (x := y)).pow 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp [smul_eq_mul]
  exact h1.add h2

theorem contDiff_abVec_fst : ContDiff ℝ 1 (fun y : Plane => (abVec y).1) :=
  (contDiff_abProfile.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).mul contDiff_fst

theorem contDiff_abVec_snd : ContDiff ℝ 1 (fun y : Plane => (abVec y).2) :=
  (contDiff_abProfile.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).mul contDiff_snd

theorem planeGrad_abVec_fst (y : Plane) :
    planeGrad (fun p : Plane => (abVec p).1) y =
      (abProfile (y.1 ^ 2 + y.2 ^ 2) + 2 * y.1 ^ 2 * abProfileDeriv (y.1 ^ 2 + y.2 ^ 2),
       2 * y.1 * y.2 * abProfileDeriv (y.1 ^ 2 + y.2 ^ 2)) := by
  have hcomp : HasFDerivAt (fun p : Plane => abProfile (p.1 ^ 2 + p.2 ^ 2))
      (abProfileDeriv (y.1 ^ 2 + y.2 ^ 2) •
        ((2 * y.1) • fst ℝ ℝ ℝ + (2 * y.2) • snd ℝ ℝ ℝ)) y := by
    exact (hasDerivAt_abProfile (y.1 ^ 2 + y.2 ^ 2)).comp_hasFDerivAt y (hasFDerivAt_normSq2 y)
  have hmul := hcomp.mul ((fst ℝ ℝ ℝ).hasFDerivAt (x := y))
  have hfd : fderiv ℝ (fun p : Plane => (abVec p).1) y = _ := hmul.fderiv
  unfold planeGrad
  rw [hfd]
  ext <;> simp [smul_eq_mul] <;> ring

theorem planeGrad_abVec_snd (y : Plane) :
    planeGrad (fun p : Plane => (abVec p).2) y =
      (2 * y.1 * y.2 * abProfileDeriv (y.1 ^ 2 + y.2 ^ 2),
       abProfile (y.1 ^ 2 + y.2 ^ 2) + 2 * y.2 ^ 2 * abProfileDeriv (y.1 ^ 2 + y.2 ^ 2)) := by
  have hcomp : HasFDerivAt (fun p : Plane => abProfile (p.1 ^ 2 + p.2 ^ 2))
      (abProfileDeriv (y.1 ^ 2 + y.2 ^ 2) •
        ((2 * y.1) • fst ℝ ℝ ℝ + (2 * y.2) • snd ℝ ℝ ℝ)) y := by
    exact (hasDerivAt_abProfile (y.1 ^ 2 + y.2 ^ 2)).comp_hasFDerivAt y (hasFDerivAt_normSq2 y)
  have hmul := hcomp.mul ((snd ℝ ℝ ℝ).hasFDerivAt (x := y))
  have hfd : fderiv ℝ (fun p : Plane => (abVec p).2) y = _ := hmul.fderiv
  unfold planeGrad
  rw [hfd]
  ext <;> simp [smul_eq_mul] <;> ring

/-- Exact decomposition of the Jacobian quadratic form $w^\top DF(y) w$:
$$(y_1^2 + y_2^2) \, w^\top DF(y) w =
  \psi(|y|^2) \, (y_1 w_2 - y_2 w_1)^2 +
  \big(\psi(|y|^2) + 2 |y|^2 \psi'(|y|^2)\big) (y_1 w_1 + y_2 w_2)^2,$$
demonstrating both $w^\top DF(y) w \ge 0$ everywhere on $\mathbb{R}^2$ and that
$w^\top DF(y) w = 0 \implies y_1 w_2 - y_2 w_1 = 0$ (collinearity of $y$ and $w$). -/
theorem abVec_jacobian_quad_nonneg (y w : Plane) :
    0 ≤ w.1 * euclidDot w (planeGrad (fun p => (abVec p).1) y) +
        w.2 * euclidDot w (planeGrad (fun p => (abVec p).2) y) ∧
      (w.1 * euclidDot w (planeGrad (fun p => (abVec p).1) y) +
        w.2 * euclidDot w (planeGrad (fun p => (abVec p).2) y) = 0 →
        y.1 * w.2 - y.2 * w.1 = 0) := by
  rw [planeGrad_abVec_fst, planeGrad_abVec_snd]
  dsimp only [euclidDot]
  set t : ℝ := y.1 ^ 2 + y.2 ^ 2
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have hψ_pos : 0 < abProfile t := abProfile_pos t
  have hsl_nn : 0 ≤ abProfile t + 2 * t * abProfileDeriv t := abRadialSlope_nonneg ht_nn
  set Q : ℝ :=
    w.1 * (w.1 * (abProfile t + 2 * y.1 ^ 2 * abProfileDeriv t) +
      w.2 * (2 * y.1 * y.2 * abProfileDeriv t)) +
    w.2 * (w.1 * (2 * y.1 * y.2 * abProfileDeriv t) +
      w.2 * (abProfile t + 2 * y.2 ^ 2 * abProfileDeriv t))
  by_cases hy0 : t = 0
  · have hy1 : y.1 = 0 := by dsimp only [t] at hy0; nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have hy2 : y.2 = 0 := by dsimp only [t] at hy0; nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have hQ : Q = abProfile t * (w.1 ^ 2 + w.2 ^ 2) := by
      dsimp only [Q]; rw [hy1, hy2]; ring
    refine ⟨by rw [hQ]; positivity, fun _ => by simp [hy1, hy2]⟩
  · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm hy0)
    have hid : t * Q =
        abProfile t * (y.1 * w.2 - y.2 * w.1) ^ 2 +
          (abProfile t + 2 * t * abProfileDeriv t) * (y.1 * w.1 + y.2 * w.2) ^ 2 := by
      dsimp only [Q, t]; ring
    have htQ_nn : 0 ≤ t * Q := by
      rw [hid]
      exact add_nonneg (mul_nonneg hψ_pos.le (sq_nonneg _)) (mul_nonneg hsl_nn (sq_nonneg _))
    refine ⟨nonneg_of_mul_nonneg_right htQ_nn ht_pos, fun hQ0 => ?_⟩
    have htQ0 : t * Q = 0 := by rw [hQ0, mul_zero]
    rw [hid] at htQ0
    have hterm2_nn : 0 ≤ (abProfile t + 2 * t * abProfileDeriv t) * (y.1 * w.1 + y.2 * w.2) ^ 2 :=
      mul_nonneg hsl_nn (sq_nonneg _)
    have hterm1_le : abProfile t * (y.1 * w.2 - y.2 * w.1) ^ 2 ≤ 0 := by linarith
    have hsq_le : (y.1 * w.2 - y.2 * w.1) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hterm1_le hψ_pos
    nlinarith [sq_nonneg (y.1 * w.2 - y.2 * w.1)]

/-- Smooth Weinberger potential $\Phi_{\mathrm{AB}}(y) = \frac{1}{2} \int_0^{|y|^2} \psi(s)\,ds$. -/
def abPotential (y : Plane) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(y.1 ^ 2 + y.2 ^ 2), abProfile s

theorem hasFDerivAt_abPotential (y : Plane) :
    HasFDerivAt abPotential
      ((abVec y).1 • fst ℝ ℝ ℝ + (abVec y).2 • snd ℝ ℝ ℝ) y := by
  have hint_1d : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, abProfile s)
      (abProfile (y.1 ^ 2 + y.2 ^ 2)) (y.1 ^ 2 + y.2 ^ 2) :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_abProfile.intervalIntegrable 0 (y.1 ^ 2 + y.2 ^ 2))
      (continuous_abProfile.stronglyMeasurableAtFilter volume _)
      continuous_abProfile.continuousAt
  have hcomp := (hint_1d.comp_hasFDerivAt y (hasFDerivAt_normSq2 y)).const_mul (1 / 2 : ℝ)
  change HasFDerivAt abPotential _ y at hcomp
  refine hcomp.congr_fderiv ?_
  ext <;> simp [abVec, smul_eq_mul] <;> ring

theorem planeGrad_abPotential (y : Plane) :
    planeGrad abPotential y = abVec y := by
  have hfd := (hasFDerivAt_abPotential y).fderiv
  unfold planeGrad
  rw [hfd]
  ext <;> simp [smul_eq_mul]

/-- Linear coercivity of `abPotential`: $\Phi_{\mathrm{AB}}(y) \ge \gamma (|y| - 1)$ for all
$y \in \mathbb{R}^2$, and $\Phi_{\mathrm{AB}}(y) \ge 0$ everywhere. -/
theorem abPotential_nonneg_and_coercive (y : Plane) :
    0 ≤ abPotential y ∧
      abLimitGamma * (Real.sqrt (y.1 ^ 2 + y.2 ^ 2) - 1) ≤ abPotential y := by
  set t : ℝ := y.1 ^ 2 + y.2 ^ 2
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have hnn : 0 ≤ abPotential y := by
    unfold abPotential
    have hi : 0 ≤ ∫ s in (0 : ℝ)..t, abProfile s :=
      intervalIntegral.integral_nonneg ht_nn (fun s _ => (abProfile_pos s).le)
    linarith
  refine ⟨hnn, ?_⟩
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hsqrt_le : Real.sqrt t ≤ 1 := (Real.sqrt_le_one).mpr ht1.le
    have hlhs_np : abLimitGamma * (Real.sqrt t - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos abLimitGamma_pos.le (by linarith)
    exact hlhs_np.trans hnn
  · unfold abPotential
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (continuous_abProfile.intervalIntegrable 0 1)
      (continuous_abProfile.intervalIntegrable 1 t)
    have h01 : 0 ≤ ∫ s in (0 : ℝ)..1, abProfile s :=
      intervalIntegral.integral_nonneg zero_le_one (fun s _ => (abProfile_pos s).le)
    -- On `[1, t]`, `abProfile s = abLimitGamma / √s`, which is the derivative of `2 γ √s`:
    have h1t : (∫ s in (1 : ℝ)..t, abProfile s) = 2 * abLimitGamma * (Real.sqrt t - 1) := by
      have hcongr : EqOn abProfile (fun s : ℝ => abLimitGamma / Real.sqrt s) (uIcc 1 t) := by
        rw [uIcc_of_le ht1]
        intro s hs
        have hnot : ¬ (s < 1) := not_lt.mpr hs.1
        simp [abProfile, hnot]
      rw [intervalIntegral.integral_congr hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s : ℝ => 2 * abLimitGamma * Real.sqrt s) (f' := fun s : ℝ => abLimitGamma / Real.sqrt s) ht1
        ((continuous_const.mul Real.continuous_sqrt).continuousOn)
        (fun s hs => by
          have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_of_lt hs.1)
          have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
          refine ((Real.hasDerivAt_sqrt (ne_of_gt hs_pos)).const_mul (2 * abLimitGamma)).congr_deriv ?_
          field_simp [hsqrt_ne])
        ((continuousOn_const.div Real.continuous_sqrt.continuousOn (fun s hs => by
          rw [uIcc_of_le ht1] at hs
          exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hs.1)))).intervalIntegrable)
      simpa [mul_sub] using hftc
    change abLimitGamma * (Real.sqrt t - 1) ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, abProfile s
    rw [← hsplit, h1t]
    linarith

end

end TruthMines.PPWEigenvalueSumConjecture
