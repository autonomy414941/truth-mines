import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.PPWEigenvalueSumConjecture3D.RayleighRitz3D

/-!
# Three-Dimensional Spherical Bessel Quotient Calculus and `C¹(ℝ³)` Trial Vector Field

Develops the differential calculus of the 3D Ashbaugh–Benguria spherical-Bessel quotient profile in
squared-radius coordinates `t = |y|² = y₁² + y₂² + y₃²`:

$$\psi_3(t) := \begin{cases}
  \displaystyle \frac{(j_{3/2,1} / 2) \, S_1(j_{3/2,1}^2 t / 4)}{-\sin(j_{3/2,1}) \, S_0(\pi^2 t / 4)} & (t < 1), \\[10pt]
  \displaystyle \frac{1}{\sqrt{t}} & (t \ge 1),
\end{cases}$$

where $S_m(u) = \text{besselHalfReducedSeries } m\ u$ from `BesselZeroRatio3D`. Normalized so that
$\psi_3(1) = 1$ (and hence $g(r) = r \psi_3(r^2) = 1$ on $r \ge 1$), the 3D trial vector field
$F(y) = \psi_3(|y|^2) y : \mathbb{R}^3 \to \mathbb{R}^3$ is globally $C^1(\mathbb{R}^3)$, satisfies
$|F(y)|^2 = g(|y|)^2 \in [0, 1]$ with $|F(y)|^2 = 1$ on $|y| \ge 1$, is $O(3)$-equivariant, and is
the gradient of the $C^2(\mathbb{R}^3)$ convex coercive Weinberger potential
$\Phi_3(y) = \frac{1}{2} \int_0^{|y|^2} \psi_3(s)\,ds$.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter MeasureTheory Set ContinuousLinearMap
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.PPWEigenvalueSumConjecture3D

noncomputable section

/-- Squared Euclidean norm `|y|² = y₁² + y₂² + y₃²` on `Space3`. -/
def normSq3 (y : Space3) : ℝ :=
  y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2

lemma normSq3_nonneg (y : Space3) : 0 ≤ normSq3 y := by
  unfold normSq3; positivity

lemma contDiff_normSq3 : ContDiff ℝ (⊤ : ℕ∞) normSq3 := by
  unfold normSq3
  exact ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).add
    ((contDiff_snd.comp contDiff_snd).pow 2)

/-! ### 1. Smoothness, derivative shift, and 3-term recurrence of `besselHalfReducedSeries` -/

/-- `besselHalfReducedSeries m` is `C^∞` on `ℝ` for every `m : ℕ`. -/
theorem contDiff_besselHalfReducedSeries (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (besselHalfReducedSeries m) := by
  have hg : Complex.Gamma (1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have heq : besselHalfReducedSeries m =
      fun y : ℝ =>
        (Complex.Gamma (1 / 2) *
          Complex.regularizedHGFun 0 {((m : ℂ) + 1 / 2) + 1} (-(y : ℂ))).re := by
    ext y
    have h := regularizedHGFun_half_int_neg_real m y
    have hm : Complex.Gamma (1 / 2) *
        Complex.regularizedHGFun 0 {((m : ℂ) + 1 / 2) + 1} (-(y : ℂ)) =
        (besselHalfReducedSeries m y : ℂ) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
    rw [hm, Complex.ofReal_re]
  rw [heq]
  have han : ContDiff ℂ ⊤ (Complex.regularizedHGFun 0 {((m : ℂ) + 1 / 2) + 1}) :=
    Complex.analyticOnNhd_regularizedHGFun_zero.contDiff
  have hreal : ContDiff ℝ ⊤ (Complex.regularizedHGFun 0 {((m : ℂ) + 1 / 2) + 1}) :=
    han.restrict_scalars ℝ
  exact (Complex.reCLM.contDiff.comp
    (contDiff_const.mul (hreal.comp Complex.ofRealCLM.contDiff.neg))).of_le le_top

/-- Smoothness (`C^∞`) is preserved by `deriv`. -/
lemma contDiff_top_deriv3 {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr (fun n =>
    (hf.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (n + 1) f).deriv')

/-- Universal derivative shift `(d/du) S_m(u) = -S_{m+1}(u)` for `besselHalfReducedSeries`. -/
theorem hasDerivAt_besselHalfReducedSeries (m : ℕ) (u : ℝ) :
    HasDerivAt (besselHalfReducedSeries m) (-besselHalfReducedSeries (m + 1) u) u := by
  let R : ℝ := |u| + 1
  have hR_pos : 0 < R := by positivity
  have hu_mem : u ∈ Ioo (-R) R :=
    ⟨by dsimp [R]; linarith [neg_abs_le u], by dsimp [R]; linarith [le_abs_self u]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR_pos⟩
  let g : ℕ → ℝ → ℝ := fun k z => besselHalfSeriesTerm m z k
  let g' : ℕ → ℝ → ℝ := fun k z =>
    if k = 0 then 0 else -besselHalfSeriesTerm (m + 1) z (k - 1)
  let dom : ℕ → ℝ := fun k =>
    if k = 0 then 0 else besselHalfAbsTerm (m + 1) R (k - 1)
  have hdom_sum : Summable dom := by
    have hs1 : Summable (fun j : ℕ => besselHalfAbsTerm (m + 1) R j) := by
      have hs := summable_besselHalfSeriesTerm (m + 1) (-R)
      refine hs.congr (fun j => ?_)
      unfold besselHalfSeriesTerm besselHalfAbsTerm
      have hneg : (-1 : ℝ) ^ j * (-R) ^ j = R ^ j := by
        rw [← mul_pow]; simp
      calc
        (-1 : ℝ) ^ j * ((4 : ℝ) ^ (j + (m + 1) + 1) * (((j + (m + 1) + 1).factorial : ℕ) : ℝ) *
            (-R) ^ j / (((j.factorial : ℕ) : ℝ) * (((2 * (j + (m + 1) + 1)).factorial : ℕ) : ℝ)))
          = (4 : ℝ) ^ (j + (m + 1) + 1) * (((j + (m + 1) + 1).factorial : ℕ) : ℝ) *
              ((-1 : ℝ) ^ j * (-R) ^ j) /
              (((j.factorial : ℕ) : ℝ) * (((2 * (j + (m + 1) + 1)).factorial : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hneg]
    rw [← summable_nat_add_iff 1]
    simpa [dom] using hs1
  have hg_deriv : ∀ k : ℕ, ∀ z ∈ Ioo (-R) R, HasDerivAt (g k) (g' k z) z := by
    intro k z _
    cases k with
    | zero =>
      dsimp only [g, g', besselHalfSeriesTerm, besselHalfAbsTerm]
      simpa using hasDerivAt_const z _
    | succ j =>
      dsimp only [g, g']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      set C : ℝ := (-1 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1 + m + 1) *
        (((j + 1 + m + 1).factorial : ℕ) : ℝ) /
        ((((j + 1).factorial : ℕ) : ℝ) * (((2 * (j + 1 + m + 1)).factorial : ℕ) : ℝ))
      have hterm : (fun w : ℝ => besselHalfSeriesTerm m w (j + 1)) =
          fun w : ℝ => C * w ^ (j + 1) := by
        ext w; dsimp only [C, besselHalfSeriesTerm, besselHalfAbsTerm]; ring
      rw [hterm]
      refine ((hasDerivAt_pow (j + 1) z).const_mul C).congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      dsimp only [C]
      unfold besselHalfSeriesTerm besselHalfAbsTerm
      have hidx : j + 1 + m + 1 = j + (m + 1) + 1 := by omega
      rw [hidx, pow_succ (-1 : ℝ) j]
      have hfac : (((j + 1).factorial : ℕ) : ℝ) =
          ((j + 1 : ℕ) : ℝ) * ((j.factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      rw [hfac]
      have hfk : ((j.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf2 : (((2 * (j + (m + 1) + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfk, hj1, hf2]
  have hg_bound : ∀ k : ℕ, ∀ z ∈ Ioo (-R) R, ‖g' k z‖ ≤ dom k := by
    intro k z hz
    have hzr : |z| ≤ R := (abs_lt.mpr hz).le
    cases k with
    | zero => simp [g', dom]
    | succ j =>
      simp only [g', dom, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_neg]
      unfold besselHalfSeriesTerm besselHalfAbsTerm
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_mul, abs_mul]
      have hc1 : 0 < (4 : ℝ) ^ (j + (m + 1) + 1) := by positivity
      have hc2 : 0 < (((j + (m + 1) + 1).factorial : ℕ) : ℝ) := by positivity
      have hden : 0 < ((j.factorial : ℕ) : ℝ) * (((2 * (j + (m + 1) + 1)).factorial : ℕ) : ℝ) := by
        positivity
      rw [abs_of_pos hc1, abs_of_pos hc2, abs_of_pos hden, abs_pow z j]
      refine div_le_div_of_nonneg_right ?_ hden.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hzr j) (by positivity)
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hdom_sum isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg_bound h0_mem (summable_besselHalfSeriesTerm m 0) hu_mem
  have hsum_eq : (∑' k : ℕ, g' k u) = -besselHalfReducedSeries (m + 1) u := by
    have hsum_g' : Summable (fun k : ℕ => g' k u) :=
      .of_norm_bounded hdom_sum (fun k => hg_bound k u hu_mem)
    rw [← hsum_g'.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, g', ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    rw [tsum_neg, besselHalfReducedSeries]
  rw [hsum_eq] at hd_tsum
  rw [hasDerivAt_iff_tendsto_slope] at hd_tsum ⊢
  exact hd_tsum

/-- Universal 3-term recurrence `S_m(u) - (m + 3/2) S_{m+1}(u) + u S_{m+2}(u) = 0` for
`besselHalfReducedSeries`. -/
theorem besselHalfReducedSeries_recurrence (m : ℕ) (u : ℝ) :
    besselHalfReducedSeries m u -
      ((m : ℝ) + 3 / 2) * besselHalfReducedSeries (m + 1) u +
      u * besselHalfReducedSeries (m + 2) u = 0 := by
  have hs0 := summable_besselHalfSeriesTerm m u
  have hs1 := summable_besselHalfSeriesTerm (m + 1) u
  have hs2 := summable_besselHalfSeriesTerm (m + 2) u
  rw [besselHalfReducedSeries, besselHalfReducedSeries, besselHalfReducedSeries,
    ← hs0.sum_add_tsum_nat_add 1, ← hs1.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  have h0 :
      besselHalfSeriesTerm m u 0 -
        ((m : ℝ) + 3 / 2) * besselHalfSeriesTerm (m + 1) u 0 = 0 := by
    unfold besselHalfSeriesTerm besselHalfAbsTerm
    simp only [zero_add, pow_zero, one_mul, mul_one, Nat.factorial_zero, Nat.cast_one]
    have hidx : m + 1 + 1 = (m + 1) + 1 := rfl
    have h2 : 2 * (m + 1 + 1) = (2 * (m + 1) + 1) + 1 := by omega
    rw [h2, pow_succ (4 : ℝ) (m + 1), Nat.factorial_succ (m + 1),
      Nat.factorial_succ (2 * (m + 1) + 1), Nat.factorial_succ (2 * (m + 1))]
    have hf : (((2 * (m + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hodd : ((2 * (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hev : (((2 * (m + 1) + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hf, hodd, hev]
    ring
  have hstep (j : ℕ) :
      besselHalfSeriesTerm m u (j + 1) -
        ((m : ℝ) + 3 / 2) * besselHalfSeriesTerm (m + 1) u (j + 1) +
        u * besselHalfSeriesTerm (m + 2) u j = 0 := by
    unfold besselHalfSeriesTerm besselHalfAbsTerm
    set N : ℕ := j + m + 2 with hN_def
    have i0 : j + 1 + m + 1 = N := by omega
    have i1 : j + 1 + (m + 1) + 1 = N + 1 := by omega
    have i2 : j + (m + 2) + 1 = N + 1 := by omega
    have i2N : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [i0, i1, i2, i2N, pow_succ (-1 : ℝ) j, pow_succ u j, pow_succ (4 : ℝ) N,
      Nat.factorial_succ j, Nat.factorial_succ N,
      Nat.factorial_succ (2 * N + 1), Nat.factorial_succ (2 * N)]
    have hfj : ((j.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf2N : (((2 * N).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hodd : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hev : (((2 * N + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_cast : (N : ℝ) = (j : ℝ) + (m : ℝ) + 2 := by rw [hN_def]; push_cast; ring
    push_cast
    field_simp [hfj, hj1, hf2N, hodd, hev]
    rw [hN_cast]
    ring
  have hs0_sh : Summable (fun j : ℕ => besselHalfSeriesTerm m u (j + 1)) :=
    hs0.comp_injective (add_left_injective 1)
  have hs1_sh : Summable (fun j : ℕ => besselHalfSeriesTerm (m + 1) u (j + 1)) :=
    hs1.comp_injective (add_left_injective 1)
  have htsum :
      (∑' j : ℕ, besselHalfSeriesTerm m u (j + 1)) -
        ((m : ℝ) + 3 / 2) * (∑' j : ℕ, besselHalfSeriesTerm (m + 1) u (j + 1)) +
        u * (∑' j : ℕ, besselHalfSeriesTerm (m + 2) u j) = 0 := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← hs0_sh.tsum_sub (hs1_sh.mul_left ((m : ℝ) + 3 / 2)),
      ← (hs0_sh.sub (hs1_sh.mul_left ((m : ℝ) + 3 / 2))).tsum_add (hs2.mul_left u)]
    simp only [hstep, tsum_zero]
  linarith [h0, htsum]

lemma deriv_besselHalfReducedSeries (m : ℕ) :
    deriv (besselHalfReducedSeries m) = fun u => -besselHalfReducedSeries (m + 1) u :=
  funext (fun u => (hasDerivAt_besselHalfReducedSeries m u).deriv)

/-- First-order ODE for `S₁ = besselHalfReducedSeries 1`:
`u S₁'(u) + (3 / 2) S₁(u) = S₀(u)`. -/
theorem deriv_besselHalfReducedSeries_one_mul (u : ℝ) :
    u * deriv (besselHalfReducedSeries 1) u +
      (3 / 2 : ℝ) * besselHalfReducedSeries 1 u =
      besselHalfReducedSeries 0 u := by
  rw [deriv_besselHalfReducedSeries 1]
  have hrec := besselHalfReducedSeries_recurrence 0 u
  simp only [Nat.cast_zero, zero_add] at hrec
  linarith

/-- Second-order ODE for `S₁ = besselHalfReducedSeries 1`:
`u S₁''(u) + (5 / 2) S₁'(u) + S₁(u) = 0`. -/
theorem second_deriv_besselHalfReducedSeries_one_ode (u : ℝ) :
    u * deriv (deriv (besselHalfReducedSeries 1)) u +
      (5 / 2 : ℝ) * deriv (besselHalfReducedSeries 1) u +
      besselHalfReducedSeries 1 u = 0 := by
  rw [deriv_besselHalfReducedSeries 1]
  have hd2 : deriv (fun z => -besselHalfReducedSeries 2 z) u =
      besselHalfReducedSeries 3 u := by
    have h := (hasDerivAt_besselHalfReducedSeries 2 u).neg
    simpa using h.deriv
  rw [hd2]
  have hrec := besselHalfReducedSeries_recurrence 1 u
  norm_num at hrec ⊢
  linarith

lemma besselHalfReducedSeries_pos_of_nonpos (m : ℕ) {u : ℝ} (hu : u ≤ 0) :
    0 < besselHalfReducedSeries m u := by
  have hsum := summable_besselHalfSeriesTerm m u
  rw [besselHalfReducedSeries, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h0 : 0 < besselHalfSeriesTerm m u 0 := by
    unfold besselHalfSeriesTerm besselHalfAbsTerm
    simp only [pow_zero, one_mul, mul_one, zero_add, Nat.factorial_zero, Nat.cast_one]
    positivity
  have htail : 0 ≤ ∑' i : ℕ, besselHalfSeriesTerm m u (i + 1) := by
    refine tsum_nonneg (fun i => ?_)
    unfold besselHalfSeriesTerm besselHalfAbsTerm
    have hnu : (-1 : ℝ) ^ (i + 1) * u ^ (i + 1) = (-u) ^ (i + 1) := by
      rw [← mul_pow]; ring_nf
    have hfac :
        (-1 : ℝ) ^ (i + 1) *
          ((4 : ℝ) ^ (i + 1 + m + 1) * (((i + 1 + m + 1).factorial : ℕ) : ℝ) * u ^ (i + 1) /
            ((((i + 1).factorial : ℕ) : ℝ) * (((2 * (i + 1 + m + 1)).factorial : ℕ) : ℝ))) =
          ((4 : ℝ) ^ (i + 1 + m + 1) * (((i + 1 + m + 1).factorial : ℕ) : ℝ) * (-u) ^ (i + 1)) /
            ((((i + 1).factorial : ℕ) : ℝ) * (((2 * (i + 1 + m + 1)).factorial : ℕ) : ℝ)) := by
      rw [← hnu]; ring
    rw [hfac]
    have hnu_nn : 0 ≤ -u := by linarith
    positivity
  linarith

/-! ### 2. 3D Interior Numerator/Denominator, ODEs, and `C¹(ℝ)` Pasting at `t = 1` -/

/-- Numerator `(j_{3/2,1} / 2) S₁((j_{3/2,1} / 2)² t)` of the 3D interior profile. -/
def abNum3 (t : ℝ) : ℝ :=
  (firstZeroBesselJ3Over2 / 2) *
    besselHalfReducedSeries 1 ((firstZeroBesselJ3Over2 / 2) ^ 2 * t)

/-- Denominator `S₀((π / 2)² t)` of the 3D interior profile (`= 2 sin(π √t) / (π √t)` on `t > 0`). -/
def abDen3 (t : ℝ) : ℝ :=
  besselHalfReducedSeries 0 ((Real.pi / 2) ^ 2 * t)

/-- Boundary limit `-sin(j_{3/2, 1}) > 0` of `abNum3 t / abDen3 t` as `t → 1⁻`. -/
def abLimitGamma3 : ℝ :=
  -Real.sin firstZeroBesselJ3Over2

theorem abLimitGamma3_pos : 0 < abLimitGamma3 := by
  unfold abLimitGamma3
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_gt_31415_div_10000_and_lt_31416_div_10000
  obtain ⟨_, _, _, hj_lo, hj_hi, _⟩ := firstZeroBesselJ3Over2_mem_and_bounds
  have hsub_pos : 0 < firstZeroBesselJ3Over2 - Real.pi := by linarith
  have hsub_lt : firstZeroBesselJ3Over2 - Real.pi < Real.pi := by linarith
  have hpos := Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt
  rw [Real.sin_sub_pi] at hpos
  exact hpos

/-- Normalized 3D squared-radius profile `ψ₃(t)` with `ψ₃(1) = 1` (`F(y) = ψ₃(|y|²) y`). -/
def abProfile3 (t : ℝ) : ℝ :=
  if t < 1 then abNum3 t / (abLimitGamma3 * abDen3 t) else 1 / Real.sqrt t

/-- Explicit first derivative `ψ₃'(t)` of `abProfile3`. -/
def abProfileDeriv3 (t : ℝ) : ℝ :=
  if t < 1 then
    (deriv abNum3 t * abDen3 t - abNum3 t * deriv abDen3 t) /
      (abLimitGamma3 * (abDen3 t) ^ 2)
  else
    -1 / (2 * t * Real.sqrt t)

lemma contDiff_abNum3 : ContDiff ℝ (⊤ : ℕ∞) abNum3 := by
  unfold abNum3
  exact contDiff_const.mul
    ((contDiff_besselHalfReducedSeries 1).comp (contDiff_const.mul contDiff_id))

lemma contDiff_abDen3 : ContDiff ℝ (⊤ : ℕ∞) abDen3 := by
  unfold abDen3
  exact (contDiff_besselHalfReducedSeries 0).comp (contDiff_const.mul contDiff_id)

lemma abNum3_one : abNum3 1 = 0 := by
  unfold abNum3
  rw [mul_one]
  obtain ⟨hj_pos, _, hsc, _, _, _⟩ := firstZeroBesselJ3Over2_mem_and_bounds
  have hmul := cube_mul_besselHalfReducedSeries_one firstZeroBesselJ3Over2
  rw [hsc, mul_zero] at hmul
  have hs1 : besselHalfReducedSeries 1 ((firstZeroBesselJ3Over2 / 2) ^ 2) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hj_pos.ne')
  rw [hs1, mul_zero]

lemma abDen3_one : abDen3 1 = 0 := by
  unfold abDen3
  rw [mul_one]
  have hmul := mul_besselHalfReducedSeries_zero Real.pi
  rw [Real.sin_pi, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left Real.pi_pos.ne'

lemma sphericalBessel3Over2Profile_pos_lt_firstZero {x : ℝ}
    (hx0 : 0 < x) (hx : x < firstZeroBesselJ3Over2) :
    0 < sphericalBessel3Over2Profile x := by
  rcases le_or_gt x (44934 / 10000) with hle | hgt
  · exact sphericalBessel3Over2Profile_pos_on_Ioc_cutoff hx0 hle
  · obtain ⟨hpi_lo, hpi_hi⟩ := pi_gt_31415_div_10000_and_lt_31416_div_10000
    obtain ⟨_, _, hsc_j, _, hj_hi, _⟩ := firstZeroBesselJ3Over2_mem_and_bounds
    have hj_zero : sphericalBessel3Over2Profile firstZeroBesselJ3Over2 = 0 := hsc_j
    have hx_mem : x ∈ Icc Real.pi (3 * Real.pi / 2) := ⟨by linarith, by linarith⟩
    have hj_mem : firstZeroBesselJ3Over2 ∈ Icc Real.pi (3 * Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have hlt := sphericalBessel3Over2Profile_strictAntiOn hx_mem hj_mem hx
    linarith

lemma abDen3_pos_of_lt_one {t : ℝ} (ht : t < 1) : 0 < abDen3 t := by
  unfold abDen3
  rcases le_or_gt t 0 with ht0 | htpos
  · exact besselHalfReducedSeries_pos_of_nonpos 0
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht0)
  · set r : ℝ := Real.sqrt t
    have hr_pos : 0 < r := Real.sqrt_pos.mpr htpos
    have hr_lt : r < 1 := by simpa [r] using Real.sqrt_lt_sqrt htpos.le ht
    have hr_sq : r ^ 2 = t := Real.sq_sqrt htpos.le
    have harg : (Real.pi / 2) ^ 2 * t = ((Real.pi * r) / 2) ^ 2 := by
      rw [← hr_sq]; ring
    rw [harg]
    have hmul := mul_besselHalfReducedSeries_zero (Real.pi * r)
    have hpir_pos : 0 < Real.pi * r := mul_pos Real.pi_pos hr_pos
    have hsin_pos : 0 < 2 * Real.sin (Real.pi * r) :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hpir_pos (by nlinarith [Real.pi_pos, hr_lt]))
    rw [← hmul] at hsin_pos
    exact pos_of_mul_pos_right hsin_pos hpir_pos.le

lemma abNum3_pos_of_lt_one {t : ℝ} (ht : t < 1) : 0 < abNum3 t := by
  unfold abNum3
  have hj_pos := firstZeroBesselJ3Over2_mem_and_bounds.1
  rcases le_or_gt t 0 with ht0 | htpos
  · exact mul_pos (half_pos hj_pos)
      (besselHalfReducedSeries_pos_of_nonpos 1
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht0))
  · set r : ℝ := Real.sqrt t
    have hr_pos : 0 < r := Real.sqrt_pos.mpr htpos
    have hr_lt : r < 1 := by simpa [r] using Real.sqrt_lt_sqrt htpos.le ht
    have hr_sq : r ^ 2 = t := Real.sq_sqrt htpos.le
    have harg : (firstZeroBesselJ3Over2 / 2) ^ 2 * t =
        ((firstZeroBesselJ3Over2 * r) / 2) ^ 2 := by
      rw [← hr_sq]; ring
    rw [harg]
    have hmul := cube_mul_besselHalfReducedSeries_one (firstZeroBesselJ3Over2 * r)
    have hjr_pos : 0 < firstZeroBesselJ3Over2 * r := mul_pos hj_pos hr_pos
    have hprof_pos : 0 < 4 * sphericalBessel3Over2Profile (firstZeroBesselJ3Over2 * r) :=
      mul_pos (by norm_num)
        (sphericalBessel3Over2Profile_pos_lt_firstZero hjr_pos (by nlinarith [hj_pos, hr_lt]))
    change 0 < 4 * (Real.sin (firstZeroBesselJ3Over2 * r) -
      (firstZeroBesselJ3Over2 * r) * Real.cos (firstZeroBesselJ3Over2 * r)) at hprof_pos
    rw [← hmul] at hprof_pos
    have hs1_pos : 0 < besselHalfReducedSeries 1 ((firstZeroBesselJ3Over2 * r / 2) ^ 2) :=
      pos_of_mul_pos_right hprof_pos (pow_nonneg hjr_pos.le 3)
    exact mul_pos (half_pos hj_pos) hs1_pos

theorem abProfile3_pos (t : ℝ) : 0 < abProfile3 t := by
  unfold abProfile3
  split_ifs with ht
  · exact div_pos (abNum3_pos_of_lt_one ht)
      (mul_pos abLimitGamma3_pos (abDen3_pos_of_lt_one ht))
  · push Not at ht
    exact div_pos one_pos (Real.sqrt_pos.mpr (by linarith))

lemma deriv_abDen3_eq (t : ℝ) :
    deriv abDen3 t = -((Real.pi / 2) ^ 2) *
      besselHalfReducedSeries 1 ((Real.pi / 2) ^ 2 * t) := by
  have hd : HasDerivAt abDen3
      (-besselHalfReducedSeries 1 ((Real.pi / 2) ^ 2 * t) * (Real.pi / 2) ^ 2) t := by
    unfold abDen3
    have hin : HasDerivAt (fun s : ℝ => (Real.pi / 2) ^ 2 * s) ((Real.pi / 2) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((Real.pi / 2) ^ 2)
    exact (hasDerivAt_besselHalfReducedSeries 0 _).comp t hin
  rw [hd.deriv]; ring

lemma second_deriv_abDen3_eq (t : ℝ) :
    deriv (deriv abDen3) t = ((Real.pi / 2) ^ 2) ^ 2 *
      besselHalfReducedSeries 2 ((Real.pi / 2) ^ 2 * t) := by
  have hfn : deriv abDen3 = fun s : ℝ =>
      -((Real.pi / 2) ^ 2) * besselHalfReducedSeries 1 ((Real.pi / 2) ^ 2 * s) :=
    funext deriv_abDen3_eq
  have hd : HasDerivAt (deriv abDen3)
      (-((Real.pi / 2) ^ 2) *
        (-besselHalfReducedSeries 2 ((Real.pi / 2) ^ 2 * t) * (Real.pi / 2) ^ 2)) t := by
    rw [hfn]
    have hin : HasDerivAt (fun s : ℝ => (Real.pi / 2) ^ 2 * s) ((Real.pi / 2) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((Real.pi / 2) ^ 2)
    exact ((hasDerivAt_besselHalfReducedSeries 1 _).comp t hin).const_mul (-((Real.pi / 2) ^ 2))
  rw [hd.deriv]; ring

/-- 3D ground-state radial ODE in `t = r²`: `4 t D''(t) + 6 D'(t) + π² D(t) = 0`. -/
theorem abDen3_ode (t : ℝ) :
    4 * t * deriv (deriv abDen3) t + 6 * deriv abDen3 t + Real.pi ^ 2 * abDen3 t = 0 := by
  rw [second_deriv_abDen3_eq, deriv_abDen3_eq]
  unfold abDen3
  have hrec := besselHalfReducedSeries_recurrence 0 ((Real.pi / 2) ^ 2 * t)
  simp only [Nat.cast_zero, zero_add] at hrec
  linear_combination Real.pi ^ 2 * hrec

lemma deriv_abNum3_eq (t : ℝ) :
    deriv abNum3 t = -(firstZeroBesselJ3Over2 / 2) * (firstZeroBesselJ3Over2 / 2) ^ 2 *
      besselHalfReducedSeries 2 ((firstZeroBesselJ3Over2 / 2) ^ 2 * t) := by
  have hd : HasDerivAt abNum3
      ((firstZeroBesselJ3Over2 / 2) *
        (-besselHalfReducedSeries 2 ((firstZeroBesselJ3Over2 / 2) ^ 2 * t) *
          (firstZeroBesselJ3Over2 / 2) ^ 2)) t := by
    unfold abNum3
    have hin : HasDerivAt (fun s : ℝ => (firstZeroBesselJ3Over2 / 2) ^ 2 * s)
        ((firstZeroBesselJ3Over2 / 2) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((firstZeroBesselJ3Over2 / 2) ^ 2)
    exact ((hasDerivAt_besselHalfReducedSeries 1 _).comp t hin).const_mul
      (firstZeroBesselJ3Over2 / 2)
  rw [hd.deriv]; ring

lemma second_deriv_abNum3_eq (t : ℝ) :
    deriv (deriv abNum3) t = (firstZeroBesselJ3Over2 / 2) *
      ((firstZeroBesselJ3Over2 / 2) ^ 2) ^ 2 *
      besselHalfReducedSeries 3 ((firstZeroBesselJ3Over2 / 2) ^ 2 * t) := by
  have hfn : deriv abNum3 = fun s : ℝ =>
      (-(firstZeroBesselJ3Over2 / 2) * (firstZeroBesselJ3Over2 / 2) ^ 2) *
        besselHalfReducedSeries 2 ((firstZeroBesselJ3Over2 / 2) ^ 2 * s) :=
    funext deriv_abNum3_eq
  have hd : HasDerivAt (deriv abNum3)
      ((-(firstZeroBesselJ3Over2 / 2) * (firstZeroBesselJ3Over2 / 2) ^ 2) *
        (-besselHalfReducedSeries 3 ((firstZeroBesselJ3Over2 / 2) ^ 2 * t) *
          (firstZeroBesselJ3Over2 / 2) ^ 2)) t := by
    rw [hfn]
    have hin : HasDerivAt (fun s : ℝ => (firstZeroBesselJ3Over2 / 2) ^ 2 * s)
        ((firstZeroBesselJ3Over2 / 2) ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((firstZeroBesselJ3Over2 / 2) ^ 2)
    exact ((hasDerivAt_besselHalfReducedSeries 2 _).comp t hin).const_mul _
  rw [hd.deriv]; ring

/-- 3D dipole radial ODE in `t = r²`: `4 t N''(t) + 10 N'(t) + j_{3/2,1}² N(t) = 0`. -/
theorem abNum3_ode (t : ℝ) :
    4 * t * deriv (deriv abNum3) t + 10 * deriv abNum3 t +
      firstZeroBesselJ3Over2 ^ 2 * abNum3 t = 0 := by
  rw [second_deriv_abNum3_eq, deriv_abNum3_eq]
  unfold abNum3
  have hrec := besselHalfReducedSeries_recurrence 1 ((firstZeroBesselJ3Over2 / 2) ^ 2 * t)
  norm_num at hrec
  linear_combination (firstZeroBesselJ3Over2 ^ 3 / 2) * hrec

lemma deriv_abDen3_neg_on_Ioo {t : ℝ} (_ : 0 < t) (ht1 : t < 1) :
    deriv abDen3 t < 0 := by
  rw [deriv_abDen3_eq]
  obtain ⟨_, hpi_hi⟩ := pi_gt_31415_div_10000_and_lt_31416_div_10000
  obtain ⟨hj_pos, _, _, hj_lo, _, _⟩ := firstZeroBesselJ3Over2_mem_and_bounds
  have hpi_lt_j : Real.pi < firstZeroBesselJ3Over2 := by linarith
  let s : ℝ := (Real.pi / firstZeroBesselJ3Over2) ^ 2 * t
  have hs_lt : s < 1 := by
    dsimp only [s]
    rw [div_pow, div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos hj_pos)]
    nlinarith [Real.pi_pos, hpi_lt_j]
  have hnum := abNum3_pos_of_lt_one hs_lt
  unfold abNum3 at hnum
  have harg : (firstZeroBesselJ3Over2 / 2) ^ 2 * s = (Real.pi / 2) ^ 2 * t := by
    dsimp only [s]
    field_simp [hj_pos.ne']
  rw [harg] at hnum
  have hs1_pos : 0 < besselHalfReducedSeries 1 ((Real.pi / 2) ^ 2 * t) :=
    pos_of_mul_pos_right hnum (half_pos hj_pos).le
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (half_pos Real.pi_pos))) hs1_pos

lemma deriv_abDen3_one : deriv abDen3 1 = -1 := by
  rw [deriv_abDen3_eq, mul_one]
  have hmul := cube_mul_besselHalfReducedSeries_one Real.pi
  rw [Real.sin_pi, Real.cos_pi] at hmul
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs1 : besselHalfReducedSeries 1 ((Real.pi / 2) ^ 2) = 4 / Real.pi ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hpi_ne)]
    apply mul_left_cancel₀ hpi_ne
    linear_combination hmul
  rw [hs1]
  field_simp [hpi_ne]
  ring

lemma deriv_abNum3_one : deriv abNum3 1 = -abLimitGamma3 := by
  rw [deriv_abNum3_eq, mul_one]
  have hj_pos := firstZeroBesselJ3Over2_mem_and_bounds.1
  have hj_ne : firstZeroBesselJ3Over2 ≠ 0 := hj_pos.ne'
  have hs1_zero : besselHalfReducedSeries 1 ((firstZeroBesselJ3Over2 / 2) ^ 2) = 0 := by
    have h := abNum3_one; unfold abNum3 at h; rw [mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left (half_pos hj_pos).ne'
  have hrec := besselHalfReducedSeries_recurrence 0 ((firstZeroBesselJ3Over2 / 2) ^ 2)
  simp only [Nat.cast_zero, zero_add, hs1_zero, mul_zero, sub_zero] at hrec
  have hs0 := mul_besselHalfReducedSeries_zero firstZeroBesselJ3Over2
  unfold abLimitGamma3
  apply mul_left_cancel₀ hj_ne
  linear_combination -(firstZeroBesselJ3Over2 ^ 2 / 2) * hrec + (firstZeroBesselJ3Over2 / 2) * hs0

lemma second_deriv_abDen3_one : deriv (deriv abDen3) 1 = 3 / 2 := by
  have h := abDen3_ode 1
  rw [abDen3_one, deriv_abDen3_one] at h
  linarith

lemma second_deriv_abNum3_one : deriv (deriv abNum3) 1 = (5 / 2 : ℝ) * abLimitGamma3 := by
  have h := abNum3_ode 1
  rw [abNum3_one, deriv_abNum3_one] at h
  linarith

theorem tendsto_abProfile3_nhdsLT_one :
    Tendsto abProfile3 (𝓝[<] 1) (𝓝 1) := by
  have hγ_ne : abLimitGamma3 ≠ 0 := abLimitGamma3_pos.ne'
  let D : ℝ → ℝ := fun t => abLimitGamma3 * abDen3 t
  have hev : (fun t : ℝ => abNum3 t / D t) =ᶠ[𝓝[<] 1] abProfile3 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : t < 1 := ht
    simp [abProfile3, D, hlt]
  have hD_deriv (t : ℝ) : HasDerivAt D (abLimitGamma3 * deriv abDen3 t) t :=
    ((contDiff_abDen3.differentiable (by simp) t).hasDerivAt).const_mul abLimitGamma3
  refine (HasDerivAt.lhopital_zero_left_on_Ioc zero_lt_one
    (fun t _ => (contDiff_abNum3.differentiable (by simp) t).hasDerivAt)
    (fun t _ => hD_deriv t)
    contDiff_abNum3.continuous.continuousOn
    (continuous_const.mul contDiff_abDen3.continuous).continuousOn
    (fun t ht => mul_ne_zero hγ_ne (ne_of_lt (deriv_abDen3_neg_on_Ioo ht.1 ht.2)))
    abNum3_one (by simp [D, abDen3_one]) ?_).congr' hev
  have hval : deriv abNum3 1 / (abLimitGamma3 * deriv abDen3 1) = 1 := by
    rw [deriv_abNum3_one, deriv_abDen3_one]
    field_simp [hγ_ne]
  have hc_quot : ContinuousAt (fun t : ℝ => deriv abNum3 t / (abLimitGamma3 * deriv abDen3 t)) 1 :=
    ((contDiff_top_deriv3 contDiff_abNum3).continuous.continuousAt (x := 1)).div
      ((continuous_const.mul (contDiff_top_deriv3 contDiff_abDen3).continuous).continuousAt (x := 1))
      (by dsimp; rw [deriv_abDen3_one]; simp [hγ_ne])
  have hlim : Tendsto (fun t : ℝ => deriv abNum3 t / (abLimitGamma3 * deriv abDen3 t)) (𝓝[<] 1)
      (𝓝 (deriv abNum3 1 / (abLimitGamma3 * deriv abDen3 1))) :=
    tendsto_nhdsWithin_of_tendsto_nhds hc_quot.tendsto
  rwa [hval] at hlim

theorem tendsto_abProfileDeriv3_nhdsLT_one :
    Tendsto abProfileDeriv3 (𝓝[<] 1) (𝓝 (-1 / 2)) := by
  have hγ_ne : abLimitGamma3 ≠ 0 := abLimitGamma3_pos.ne'
  let H : ℝ → ℝ := fun t => deriv abNum3 t * abDen3 t - abNum3 t * deriv abDen3 t
  let H' : ℝ → ℝ := fun t => deriv (deriv abNum3) t * abDen3 t - abNum3 t * deriv (deriv abDen3) t
  let G : ℝ → ℝ := fun t => abLimitGamma3 * (abDen3 t) ^ 2
  let G' : ℝ → ℝ := fun t => 2 * abLimitGamma3 * abDen3 t * deriv abDen3 t
  have hH_deriv (t : ℝ) : HasDerivAt H (H' t) t := by
    have hdN := (contDiff_abNum3.differentiable (by simp) t).hasDerivAt
    have hdN' := ((contDiff_top_deriv3 contDiff_abNum3).differentiable (by simp) t).hasDerivAt
    have hdD := (contDiff_abDen3.differentiable (by simp) t).hasDerivAt
    have hdD' := ((contDiff_top_deriv3 contDiff_abDen3).differentiable (by simp) t).hasDerivAt
    refine ((hdN'.mul hdD).sub (hdN.mul hdD')).congr_deriv ?_
    dsimp only [H']; ring
  have hG_deriv (t : ℝ) : HasDerivAt G (G' t) t := by
    have hdD := (contDiff_abDen3.differentiable (by simp) t).hasDerivAt
    refine ((hdD.pow 2).const_mul abLimitGamma3).congr_deriv ?_
    dsimp only [G']; ring
  have hH_cont : Continuous H :=
    ((contDiff_top_deriv3 contDiff_abNum3).continuous.mul contDiff_abDen3.continuous).sub
      (contDiff_abNum3.continuous.mul (contDiff_top_deriv3 contDiff_abDen3).continuous)
  have hG_cont : Continuous G := continuous_const.mul (contDiff_abDen3.continuous.pow 2)
  have hH1 : H 1 = 0 := by simp [H, abNum3_one, abDen3_one]
  have hG1 : G 1 = 0 := by simp [G, abDen3_one]
  have hG'_ne : ∀ t ∈ Ioo (0 : ℝ) 1, G' t ≠ 0 := by
    intro t ht
    dsimp only [G']
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hγ_ne) (ne_of_gt (abDen3_pos_of_lt_one ht.2)))
      (ne_of_lt (deriv_abDen3_neg_on_Ioo ht.1 ht.2))
  have hratio_lim : Tendsto (fun t : ℝ => H' t / G' t) (𝓝[<] 1) (𝓝 (-1 / 2)) := by
    have hev_rat :
        (fun t : ℝ =>
          (deriv (deriv abNum3) t / abLimitGamma3 -
            (abNum3 t / (abLimitGamma3 * abDen3 t)) * deriv (deriv abDen3) t) /
            (2 * deriv abDen3 t)) =ᶠ[𝓝[<] 1]
          fun t : ℝ => H' t / G' t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hD_ne : abDen3 t ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one ht)
      dsimp only [H', G']
      field_simp [hD_ne, hγ_ne]
    have hq_lim : Tendsto (fun t : ℝ => abNum3 t / (abLimitGamma3 * abDen3 t)) (𝓝[<] 1) (𝓝 1) := by
      refine tendsto_abProfile3_nhdsLT_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hlt : t < 1 := ht
      simp [abProfile3, hlt]
    have hN'' : Tendsto (fun t => deriv (deriv abNum3) t / abLimitGamma3) (𝓝[<] 1)
        (𝓝 (deriv (deriv abNum3) 1 / abLimitGamma3)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (((contDiff_top_deriv3 (contDiff_top_deriv3 contDiff_abNum3)).continuous.div_const
          abLimitGamma3).continuousAt)
    have hD'' : Tendsto (deriv (deriv abDen3)) (𝓝[<] 1) (𝓝 (deriv (deriv abDen3) 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((contDiff_top_deriv3 (contDiff_top_deriv3 contDiff_abDen3)).continuous.continuousAt)
    have h2D' : Tendsto (fun t : ℝ => 2 * deriv abDen3 t) (𝓝[<] 1) (𝓝 (2 * deriv abDen3 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.mul (contDiff_top_deriv3 contDiff_abDen3).continuous).continuousAt)
    have hcomb := (hN''.sub (hq_lim.mul hD'')).div h2D'
      (by rw [deriv_abDen3_one]; norm_num)
    have hval :
        (deriv (deriv abNum3) 1 / abLimitGamma3 - 1 * deriv (deriv abDen3) 1) /
          (2 * deriv abDen3 1) = -1 / 2 := by
      rw [second_deriv_abNum3_one, second_deriv_abDen3_one, deriv_abDen3_one]
      field_simp [hγ_ne]; ring
    rw [hval] at hcomb
    exact hcomb.congr' hev_rat
  have hlhop := HasDerivAt.lhopital_zero_left_on_Ioc zero_lt_one
    (fun t _ => hH_deriv t) (fun t _ => hG_deriv t)
    hH_cont.continuousOn hG_cont.continuousOn hG'_ne hH1 hG1 hratio_lim
  refine hlhop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hlt : t < 1 := ht
  simp [abProfileDeriv3, H, G, hlt]

lemma continuous_abProfile3 : Continuous abProfile3 := by
  have hγ_ne : abLimitGamma3 ≠ 0 := abLimitGamma3_pos.ne'
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : abProfile3 =ᶠ[𝓝 t] fun s => abNum3 s / (abLimitGamma3 * abDen3 s) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [abProfile3, hs.out]
    exact ((contDiff_abNum3.continuous.continuousAt.div
      (continuousAt_const.mul contDiff_abDen3.continuous.continuousAt)
      (mul_ne_zero hγ_ne (ne_of_gt (abDen3_pos_of_lt_one ht))))).congr hev.symm
  · rw [continuousAt_iff_continuous_left'_right']
    have hval1 : abProfile3 1 = 1 := by simp [abProfile3]
    constructor
    · rw [ContinuousWithinAt, hval1]
      exact tendsto_abProfile3_nhdsLT_one
    · rw [ContinuousWithinAt, hval1]
      have hright : Tendsto (fun s : ℝ => 1 / Real.sqrt s) (𝓝[>] 1) (𝓝 1) := by
        have hc : ContinuousAt (fun s : ℝ => 1 / Real.sqrt s) 1 :=
          continuousAt_const.div (Real.continuous_sqrt.continuousAt (x := 1)) (by simp)
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      refine hright.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hnot : ¬ (s < 1) := not_lt.mpr (le_of_lt hs)
      simp [abProfile3, hnot]
  · have hev : abProfile3 =ᶠ[𝓝 t] fun s => 1 / Real.sqrt s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hnot : ¬ (s < 1) := not_lt.mpr (le_of_lt hs.out)
      simp [abProfile3, hnot]
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt
      (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))).congr hev.symm

lemma continuous_abProfileDeriv3 : Continuous abProfileDeriv3 := by
  have hγ_ne : abLimitGamma3 ≠ 0 := abLimitGamma3_pos.ne'
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : abProfileDeriv3 =ᶠ[𝓝 t]
        fun s => (deriv abNum3 s * abDen3 s - abNum3 s * deriv abDen3 s) /
          (abLimitGamma3 * (abDen3 s) ^ 2) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [abProfileDeriv3, hs.out]
    have hcN' := (contDiff_top_deriv3 contDiff_abNum3).continuous.continuousAt (x := t)
    have hcD' := (contDiff_top_deriv3 contDiff_abDen3).continuous.continuousAt (x := t)
    have hcN := contDiff_abNum3.continuous.continuousAt (x := t)
    have hcD := contDiff_abDen3.continuous.continuousAt (x := t)
    exact (((hcN'.mul hcD).sub (hcN.mul hcD')).div (continuousAt_const.mul (hcD.pow 2))
      (mul_ne_zero hγ_ne (pow_ne_zero 2 (ne_of_gt (abDen3_pos_of_lt_one ht))))).congr hev.symm
  · rw [continuousAt_iff_continuous_left'_right']
    have hval1 : abProfileDeriv3 1 = -1 / 2 := by simp [abProfileDeriv3]
    constructor
    · rw [ContinuousWithinAt, hval1]
      exact tendsto_abProfileDeriv3_nhdsLT_one
    · rw [ContinuousWithinAt, hval1]
      have hright :
          Tendsto (fun s : ℝ => -1 / (2 * s * Real.sqrt s)) (𝓝[>] 1) (𝓝 (-1 / 2)) := by
        have hc : ContinuousAt (fun s : ℝ => -1 / (2 * s * Real.sqrt s)) 1 :=
          continuousAt_const.div
            (((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousAt)
            (by dsimp; norm_num)
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      refine hright.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hnot : ¬ (s < 1) := not_lt.mpr (le_of_lt hs)
      simp [abProfileDeriv3, hnot]
  · have hev : abProfileDeriv3 =ᶠ[𝓝 t] fun s => -1 / (2 * s * Real.sqrt s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hnot : ¬ (s < 1) := not_lt.mpr (le_of_lt hs.out)
      simp [abProfileDeriv3, hnot]
    exact (continuousAt_const.div
      (((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousAt)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by dsimp; linarith))
        (ne_of_gt (Real.sqrt_pos.mpr (by linarith))))).congr hev.symm

theorem hasDerivAt_abProfile3 (t : ℝ) : HasDerivAt abProfile3 (abProfileDeriv3 t) t := by
  have hγ_ne : abLimitGamma3 ≠ 0 := abLimitGamma3_pos.ne'
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 1) (fun s hs => ?_)
    continuous_abProfile3.continuousAt continuous_abProfileDeriv3.continuousAt t
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have hev : abProfile3 =ᶠ[𝓝 s] fun u => abNum3 u / (abLimitGamma3 * abDen3 u) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      simp [abProfile3, hu.out]
    have hd := ((contDiff_abNum3.differentiable (by simp) s).hasDerivAt.div
      (((contDiff_abDen3.differentiable (by simp) s).hasDerivAt).const_mul abLimitGamma3)
      (mul_ne_zero hγ_ne (ne_of_gt (abDen3_pos_of_lt_one hlt)))).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    simp only [abProfileDeriv3, hlt, ↓reduceIte]
    have hD_ne : abDen3 s ≠ 0 := ne_of_gt (abDen3_pos_of_lt_one hlt)
    field_simp [hγ_ne, hD_ne]
  · have hev : abProfile3 =ᶠ[𝓝 s] fun u => 1 / Real.sqrt u := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      have hnot : ¬ (u < 1) := not_lt.mpr (le_of_lt hu.out)
      simp [abProfile3, hnot]
    have hs_pos : 0 < s := by linarith
    have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
    have hd := ((hasDerivAt_const s (1 : ℝ)).div
      (Real.hasDerivAt_sqrt (ne_of_gt hs_pos)) hsqrt_ne).congr_of_eventuallyEq hev
    have hnot : ¬ (s < 1) := not_lt.mpr hgt.le
    refine hd.congr_deriv ?_
    simp only [abProfileDeriv3, hnot, ↓reduceIte]
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    field_simp [hsqrt_ne, ne_of_gt hs_pos]
    try rw [hsq]
    try ring

/-- `abProfile3` (`ψ₃ : ℝ → ℝ`) is globally `C¹(ℝ)`. -/
theorem contDiff_abProfile3 : ContDiff ℝ 1 abProfile3 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_abProfile3 t).differentiableAt, ?_⟩
  have hderiv : deriv abProfile3 = abProfileDeriv3 :=
    funext (fun t => (hasDerivAt_abProfile3 t).deriv)
  rw [hderiv]
  exact continuous_abProfileDeriv3

/-! ### 3. 3D Riccati–Bessel Wronskian Monotonicity and Normalized Squared Profile `abRadSq3` -/

/-- Radial quotient `g₃(r) = r ψ₃(r²)`, equal to `1` on `r ≥ 1`. -/
def abRadialG3 (r : ℝ) : ℝ :=
  r * abProfile3 (r ^ 2)

lemma abRadialG3_eq_trig {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    abRadialG3 r =
      (Real.pi / (abLimitGamma3 * firstZeroBesselJ3Over2 ^ 2)) *
        (((Real.sin (firstZeroBesselJ3Over2 * r) -
            (firstZeroBesselJ3Over2 * r) * Real.cos (firstZeroBesselJ3Over2 * r)) / r) /
          Real.sin (Real.pi * r)) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hr_ne : r ≠ 0 := hr0.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hj_ne : firstZeroBesselJ3Over2 ≠ 0 := firstZeroBesselJ3Over2_mem_and_bounds.1.ne'
  have hγ_ne : abLimitGamma3 ≠ 0 := abLimitGamma3_pos.ne'
  have hsin_ne : Real.sin (Real.pi * r) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr0)
      (by nlinarith [Real.pi_pos, hr1])).ne'
  unfold abRadialG3 abProfile3 abNum3 abDen3
  simp only [hr2, ↓reduceIte]
  have h1 : (firstZeroBesselJ3Over2 / 2) ^ 2 * r ^ 2 = ((firstZeroBesselJ3Over2 * r) / 2) ^ 2 := by
    ring
  have h0 : (Real.pi / 2) ^ 2 * r ^ 2 = ((Real.pi * r) / 2) ^ 2 := by ring
  rw [h1, h0]
  have hs1 := cube_mul_besselHalfReducedSeries_one (firstZeroBesselJ3Over2 * r)
  have hs0 := mul_besselHalfReducedSeries_zero (Real.pi * r)
  have hS1_eq :
      besselHalfReducedSeries 1 ((firstZeroBesselJ3Over2 * r / 2) ^ 2) =
        4 * (Real.sin (firstZeroBesselJ3Over2 * r) -
          (firstZeroBesselJ3Over2 * r) * Real.cos (firstZeroBesselJ3Over2 * r)) /
          (firstZeroBesselJ3Over2 * r) ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 (mul_ne_zero hj_ne hr_ne))]
    linear_combination hs1
  have hS0_eq :
      besselHalfReducedSeries 0 ((Real.pi * r / 2) ^ 2) =
        2 * Real.sin (Real.pi * r) / (Real.pi * r) := by
    rw [eq_div_iff (mul_ne_zero hpi_ne hr_ne)]
    linear_combination hs0
  rw [hS1_eq, hS0_eq]
  field_simp [hr_ne, hpi_ne, hj_ne, hγ_ne, hsin_ne]
  ring

lemma hasDerivAt_abRadialG3 (r : ℝ) :
    HasDerivAt abRadialG3 (abProfile3 (r ^ 2) + 2 * r ^ 2 * abProfileDeriv3 (r ^ 2)) r := by
  unfold abRadialG3
  have hd := (hasDerivAt_id r).mul ((hasDerivAt_abProfile3 (r ^ 2)).comp r (hasDerivAt_pow 2 r))
  refine hd.congr_deriv ?_
  dsimp only [id, Function.comp_apply]; ring

/-- 3D Ashbaugh–Benguria Riccati–Bessel Wronskian monotonicity theorem:
`ψ₃(t) + 2 t ψ₃'(t) > 0` for all `t ∈ [0, 1)` (equivalently `g₃'(r) > 0` on `[0, 1)`). -/
theorem abRadialSlope3_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < abProfile3 t + 2 * t * abProfileDeriv3 t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [mul_zero, zero_mul, add_zero]
    exact abProfile3_pos 0
  · let r : ℝ := Real.sqrt t
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ht_pos
    have hr_lt : r < 1 := by simpa [r] using Real.sqrt_lt_sqrt ht_pos.le ht1
    have hr_sq : r ^ 2 = t := Real.sq_sqrt ht_pos.le
    set j : ℝ := firstZeroBesselJ3Over2
    obtain ⟨hj_pos, _, hj_sc, hj_lo, _, _⟩ := firstZeroBesselJ3Over2_mem_and_bounds
    obtain ⟨_, hpi_hi⟩ := pi_gt_31415_div_10000_and_lt_31416_div_10000
    -- Globally smooth Riccati-Bessel numerator `u(s) = (j³ / 4) s² S₁((j s / 2)²)`
    -- (`= (sin(j s) - j s cos(j s)) / s` on `s ≠ 0`) and `v(s) = sin(π s)`:
    let u : ℝ → ℝ := fun s => (j ^ 3 / 4) * s ^ 2 * besselHalfReducedSeries 1 ((j * s / 2) ^ 2)
    let u' : ℝ → ℝ := fun s =>
      j ^ 2 * Real.sin (j * s) - (j ^ 3 / 4) * s * besselHalfReducedSeries 1 ((j * s / 2) ^ 2)
    let v : ℝ → ℝ := fun s => Real.sin (Real.pi * s)
    let v' : ℝ → ℝ := fun s => Real.pi * Real.cos (Real.pi * s)
    let W : ℝ → ℝ := fun s => u' s * v s - u s * v' s
    have hu_trig : ∀ {s : ℝ}, s ≠ 0 → u s = (Real.sin (j * s) - (j * s) * Real.cos (j * s)) / s := by
      intro s hs
      have hmul := cube_mul_besselHalfReducedSeries_one (j * s)
      dsimp only [u]
      rw [eq_div_iff hs]
      have hj_ne : j ≠ 0 := hj_pos.ne'
      linear_combination (1 / 4 : ℝ) * hmul
    have hu'_trig : ∀ {s : ℝ}, s ≠ 0 →
        u' s = j ^ 2 * Real.sin (j * s) -
          (Real.sin (j * s) - (j * s) * Real.cos (j * s)) / s ^ 2 := by
      intro s hs
      have hmul := cube_mul_besselHalfReducedSeries_one (j * s)
      dsimp only [u']
      have hsub : (j ^ 3 / 4) * s * besselHalfReducedSeries 1 ((j * s / 2) ^ 2) =
          (Real.sin (j * s) - (j * s) * Real.cos (j * s)) / s ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hs)]
        linear_combination (1 / 4 : ℝ) * hmul
      rw [hsub]
    have hdu : ∀ {s : ℝ}, s ≠ 0 → HasDerivAt u (u' s) s := by
      intro s hs
      have hev : (fun x : ℝ => (Real.sin (j * x) - (j * x) * Real.cos (j * x)) / x) =ᶠ[𝓝 s] u := by
        filter_upwards [eventually_ne_nhds hs] with x hx
        exact (hu_trig hx).symm
      have hjx : HasDerivAt (fun x : ℝ => j * x) j s := by
        simpa using (hasDerivAt_id s).const_mul j
      have hnum : HasDerivAt (fun x : ℝ => Real.sin (j * x) - (j * x) * Real.cos (j * x))
          (j ^ 2 * s * Real.sin (j * s)) s := by
        refine ((Real.hasDerivAt_sin (j * s)).comp s hjx |>.sub
          (hjx.mul ((Real.hasDerivAt_cos (j * s)).comp s hjx))).congr_deriv ?_
        dsimp only [Function.comp_apply]; ring
      refine ((hnum.div (hasDerivAt_id s) hs).congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [hu'_trig hs]
      dsimp only [id]
      field_simp [hs]
    have hdv : ∀ s : ℝ, HasDerivAt v (v' s) s := by
      intro s
      have hpis : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi s := by
        simpa using (hasDerivAt_id s).const_mul Real.pi
      refine ((Real.hasDerivAt_sin (Real.pi * s)).comp s hpis).congr_deriv ?_
      dsimp only [v']; ring
    have hW0 : W 0 = 0 := by simp [W, u, u', v]
    have hW1 : W 1 = 0 := by
      have hv1 : v 1 = 0 := by simp [v, Real.sin_pi]
      have hu1 : u 1 = 0 := by rw [hu_trig one_ne_zero, mul_one]; dsimp [j]; rw [hj_sc, zero_div]
      simp [W, hv1, hu1]
    have hcs1 : Continuous (fun s : ℝ => besselHalfReducedSeries 1 ((j * s / 2) ^ 2)) :=
      (contDiff_besselHalfReducedSeries 1).continuous.comp
        (((continuous_const.mul continuous_id).div_const 2).pow 2)
    have hW_cont : Continuous W := by
      have hcu : Continuous u := ((continuous_const.mul (continuous_id.pow 2)).mul hcs1)
      have hcu' : Continuous u' :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
          ((continuous_const.mul continuous_id).mul hcs1)
      have hcv : Continuous v := Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have hcv' : Continuous v' :=
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      exact (hcu'.mul hcv).sub (hcu.mul hcv')
    have hW_deriv : ∀ s > (0 : ℝ),
        HasDerivAt W ((2 / s ^ 2 - (j ^ 2 - Real.pi ^ 2)) * u s * v s) s := by
      intro s hs
      have hs_ne : s ≠ 0 := hs.ne'
      have hjx : HasDerivAt (fun x : ℝ => j * x) j s := by
        simpa using (hasDerivAt_id s).const_mul j
      have hdu' : HasDerivAt u' ((2 / s ^ 2 - j ^ 2) * u s) s := by
        have hev : (fun x : ℝ =>
            j ^ 2 * Real.sin (j * x) -
              (Real.sin (j * x) - (j * x) * Real.cos (j * x)) / x ^ 2) =ᶠ[𝓝 s] u' := by
          filter_upwards [eventually_ne_nhds hs_ne] with x hx
          exact (hu'_trig hx).symm
        have h1 : HasDerivAt (fun x : ℝ => j ^ 2 * Real.sin (j * x))
            (j ^ 3 * Real.cos (j * s)) s := by
          refine (((Real.hasDerivAt_sin (j * s)).comp s hjx).const_mul (j ^ 2)).congr_deriv ?_
          ring
        have hnum : HasDerivAt (fun x : ℝ => Real.sin (j * x) - (j * x) * Real.cos (j * x))
            (j ^ 2 * s * Real.sin (j * s)) s := by
          refine ((Real.hasDerivAt_sin (j * s)).comp s hjx |>.sub
            (hjx.mul ((Real.hasDerivAt_cos (j * s)).comp s hjx))).congr_deriv ?_
          dsimp only [Function.comp_apply]; ring
        have h2 := hnum.div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs_ne)
        refine ((h1.sub h2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
        rw [hu_trig hs_ne]
        field_simp [hs_ne]; ring
      have hdv' : HasDerivAt v' (-Real.pi ^ 2 * v s) s := by
        have hpis : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi s := by
          simpa using (hasDerivAt_id s).const_mul Real.pi
        refine (((Real.hasDerivAt_cos (Real.pi * s)).comp s hpis).const_mul Real.pi).congr_deriv ?_
        dsimp only [v]; ring
      refine (((hdu'.mul (hdv s)).sub ((hdu hs_ne).mul hdv'))).congr_deriv ?_
      ring
    have hΔ_gt2 : 2 < j ^ 2 - Real.pi ^ 2 := by
      dsimp only [j] at hj_lo ⊢
      nlinarith [Real.pi_pos, hpi_hi, hj_lo]
    let rStar : ℝ := Real.sqrt (2 / (j ^ 2 - Real.pi ^ 2))
    have hrStar_pos : 0 < rStar := Real.sqrt_pos.mpr (div_pos two_pos (by linarith))
    have hrStar_lt1 : rStar < 1 := by
      dsimp only [rStar]
      have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [h1]
      exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by linarith)).mpr hΔ_gt2)
    have hrStar_sq : (j ^ 2 - Real.pi ^ 2) * rStar ^ 2 = 2 := by
      dsimp only [rStar]
      rw [Real.sq_sqrt (by positivity)]
      exact mul_div_cancel₀ 2 (by linarith)
    have huv_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < u s * v s := by
      intro s hs
      have hu_p : 0 < u s := by
        rw [hu_trig hs.1.ne']
        exact div_pos
          (sphericalBessel3Over2Profile_pos_lt_firstZero (mul_pos hj_pos hs.1)
            (by dsimp [j]; nlinarith [hj_pos, hs.2]))
          hs.1
      have hv_p : 0 < v s :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
          (by nlinarith [Real.pi_pos, hs.2])
      exact mul_pos hu_p hv_p
    have hW_mono : StrictMonoOn W (Icc 0 rStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 rStar) hW_cont.continuousOn (fun s hs => ?_)
      rw [interior_Icc] at hs
      rw [(hW_deriv s hs.1).deriv, mul_assoc]
      have huv := huv_pos s ⟨hs.1, hs.2.trans hrStar_lt1⟩
      have hfac : 0 < 2 / s ^ 2 - (j ^ 2 - Real.pi ^ 2) := by
        rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hs.1)]
        have hs2 : s ^ 2 < rStar ^ 2 := pow_lt_pow_left₀ hs.2 hs.1.le (by decide)
        nlinarith [hrStar_sq, mul_lt_mul_of_pos_left hs2 (by linarith : 0 < j ^ 2 - Real.pi ^ 2)]
      exact mul_pos hfac huv
    have hW_anti : StrictAntiOn W (Icc rStar 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc rStar 1) hW_cont.continuousOn (fun s hs => ?_)
      rw [interior_Icc] at hs
      have hs_pos : 0 < s := hrStar_pos.trans hs.1
      rw [(hW_deriv s hs_pos).deriv, mul_assoc]
      have huv := huv_pos s ⟨hs_pos, hs.2⟩
      have hfac : 2 / s ^ 2 - (j ^ 2 - Real.pi ^ 2) < 0 := by
        rw [sub_neg, div_lt_iff₀ (sq_pos_of_pos hs_pos)]
        have hs2 : rStar ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs.1 hrStar_pos.le (by decide)
        nlinarith [hrStar_sq, mul_lt_mul_of_pos_left hs2 (by linarith : 0 < j ^ 2 - Real.pi ^ 2)]
      exact mul_neg_of_neg_of_pos hfac huv
    have hWr_pos : 0 < W r := by
      rcases le_or_gt r rStar with hr_le | hr_gt
      · have h0 := hW_mono (left_mem_Icc.mpr hrStar_pos.le) ⟨hr_pos.le, hr_le⟩ hr_pos
        rwa [hW0] at h0
      · have h1 := hW_anti ⟨hr_gt.le, hr_lt.le⟩ (right_mem_Icc.mpr hrStar_lt1.le) hr_lt
        rwa [hW1] at h1
    have hvr_pos : 0 < v r :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr_pos)
        (by nlinarith [Real.pi_pos, hr_lt])
    set C : ℝ := Real.pi / (abLimitGamma3 * j ^ 2)
    have hC_pos : 0 < C :=
      div_pos Real.pi_pos (mul_pos abLimitGamma3_pos (sq_pos_of_pos hj_pos))
    have hev_g : abRadialG3 =ᶠ[𝓝 r] fun s => C * (u s / v s) := by
      filter_upwards [Ioo_mem_nhds hr_pos hr_lt] with s hs
      rw [abRadialG3_eq_trig hs.1 hs.2, hu_trig hs.1.ne']
    have hdg : HasDerivAt abRadialG3 (C * (W r / (v r) ^ 2)) r :=
      (((hdu hr_pos.ne').div (hdv r) hvr_pos.ne').const_mul C).congr_of_eventuallyEq hev_g
    have hderiv_eq :
        abProfile3 (r ^ 2) + 2 * r ^ 2 * abProfileDeriv3 (r ^ 2) = C * (W r / (v r) ^ 2) :=
      (hasDerivAt_abRadialG3 r).unique hdg
    rw [← hr_sq, hderiv_eq]
    exact mul_pos hC_pos (div_pos hWr_pos (sq_pos_of_pos hvr_pos))

theorem abRadialSlope3_eq_zero_of_ge_one {t : ℝ} (ht : 1 ≤ t) :
    abProfile3 t + 2 * t * abProfileDeriv3 t = 0 := by
  have hnot : ¬ (t < 1) := not_lt.mpr ht
  have ht_pos : 0 < t := by linarith
  have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
  unfold abProfile3 abProfileDeriv3
  simp only [hnot, ↓reduceIte]
  field_simp [hsqrt_ne, ht_pos.ne']
  ring

theorem abRadialSlope3_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ abProfile3 t + 2 * t * abProfileDeriv3 t := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · exact (abRadialSlope3_pos ht ht1).le
  · rw [abRadialSlope3_eq_zero_of_ge_one ht1]

theorem strictMonoOn_abRadialG3 : StrictMonoOn abRadialG3 (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ (fun r hr => ?_)
  · unfold abRadialG3
    exact (continuous_id.mul (continuous_abProfile3.comp (continuous_pow 2))).continuousOn
  · rw [interior_Icc] at hr
    rw [(hasDerivAt_abRadialG3 r).deriv]
    exact abRadialSlope3_pos (sq_nonneg r) (by nlinarith [hr.1, hr.2])

lemma abRadialG3_eq_one_of_ge_one {r : ℝ} (hr : 1 ≤ r) :
    abRadialG3 r = 1 := by
  have hr_pos : 0 < r := by linarith
  have hnot : ¬ (r ^ 2 < 1) := not_lt.mpr (by nlinarith)
  unfold abRadialG3 abProfile3
  simp only [hnot, ↓reduceIte, Real.sqrt_sq hr_pos.le]
  field_simp [hr_pos.ne']

theorem abRadialG3_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abRadialG3 r < 1 := by
  rw [← abRadialG3_eq_one_of_ge_one le_rfl]
  exact strictMonoOn_abRadialG3 ⟨hr0, hr1.le⟩ (right_mem_Icc.mpr zero_le_one) hr1

/-- Normalized squared radial profile `β₃(t) = t ψ₃(t)² = g₃(√t)²` (`= 1` for `t ≥ 1`). -/
def abRadSq3 (t : ℝ) : ℝ :=
  t * (abProfile3 t) ^ 2

theorem contDiff_abRadSq3 : ContDiff ℝ 1 abRadSq3 := by
  unfold abRadSq3
  exact contDiff_id.mul (contDiff_abProfile3.pow 2)

theorem hasDerivAt_abRadSq3 (t : ℝ) :
    HasDerivAt abRadSq3 (abProfile3 t * (abProfile3 t + 2 * t * abProfileDeriv3 t)) t := by
  unfold abRadSq3
  refine ((hasDerivAt_id t).mul ((hasDerivAt_abProfile3 t).pow 2)).congr_deriv ?_
  simp only [id_eq, Pi.pow_apply]; ring

theorem abRadSq3_eq_one_of_ge_one {t : ℝ} (ht : 1 ≤ t) : abRadSq3 t = 1 := by
  have hnot : ¬ (t < 1) := not_lt.mpr ht
  have ht_pos : 0 < t := by linarith
  unfold abRadSq3 abProfile3
  simp only [hnot, ↓reduceIte, div_pow, Real.sq_sqrt ht_pos.le]
  field_simp [ht_pos.ne']

theorem abRadSq3_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : abRadSq3 t < 1 := by
  let r : ℝ := Real.sqrt t
  have hr0 : 0 ≤ r := Real.sqrt_nonneg t
  have hr_sq : r ^ 2 = t := Real.sq_sqrt ht0
  have hr1 : r < 1 := by
    by_contra hge; push Not at hge; nlinarith [hr_sq, hge]
  have hg_lt := abRadialG3_lt_one hr0 hr1
  have hg_nn : 0 ≤ abRadialG3 r := mul_nonneg hr0 (abProfile3_pos _).le
  have heq : abRadSq3 t = (abRadialG3 r) ^ 2 := by
    unfold abRadSq3 abRadialG3; rw [← hr_sq]; ring
  rw [heq]
  nlinarith

theorem abRadSq3_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ abRadSq3 t ∧ abRadSq3 t ≤ 1 := by
  refine ⟨by unfold abRadSq3; positivity, ?_⟩
  rcases lt_or_ge t 1 with ht1 | ht1
  · exact (abRadSq3_lt_one ht ht1).le
  · rw [abRadSq3_eq_one_of_ge_one ht1]

/-! ### 4. 3D `C¹(ℝ³)` Trial Vector Field `abVec3` and `C²(ℝ³)` Weinberger Potential `abPotential3` -/

/-- Three-dimensional Ashbaugh–Benguria trial vector field
`F(y) = (ψ₃(|y|²) y₁, ψ₃(|y|²) y₂, ψ₃(|y|²) y₃)`. -/
def abVec3 (y : Space3) : Space3 :=
  (abProfile3 (normSq3 y) * y.1,
   abProfile3 (normSq3 y) * y.2.1,
   abProfile3 (normSq3 y) * y.2.2)

private def proj3_1 : Space3 →L[ℝ] ℝ := fst ℝ ℝ (ℝ × ℝ)
private def proj3_2 : Space3 →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private def proj3_3 : Space3 →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))

lemma hasFDerivAt_normSq3 (y : Space3) :
    HasFDerivAt normSq3
      ((2 * y.1) • proj3_1 + (2 * y.2.1) • proj3_2 + (2 * y.2.2) • proj3_3) y := by
  have h1 : HasFDerivAt (fun p : Space3 => p.1 ^ 2) ((2 * y.1) • proj3_1) y := by
    refine ((proj3_1.hasFDerivAt (x := y)).pow 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp [proj3_1, smul_eq_mul]
  have h2 : HasFDerivAt (fun p : Space3 => p.2.1 ^ 2) ((2 * y.2.1) • proj3_2) y := by
    refine ((proj3_2.hasFDerivAt (x := y)).pow 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp [proj3_2, smul_eq_mul]
  have h3 : HasFDerivAt (fun p : Space3 => p.2.2 ^ 2) ((2 * y.2.2) • proj3_3) y := by
    refine ((proj3_3.hasFDerivAt (x := y)).pow 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext (fun v => ?_)
    simp [proj3_3, smul_eq_mul]
  exact (h1.add h2).add h3

theorem contDiff_abVec3_1 : ContDiff ℝ 1 (fun y : Space3 => (abVec3 y).1) :=
  (contDiff_abProfile3.comp (contDiff_normSq3.of_le (by simp))).mul contDiff_fst

theorem contDiff_abVec3_2 : ContDiff ℝ 1 (fun y : Space3 => (abVec3 y).2.1) :=
  (contDiff_abProfile3.comp (contDiff_normSq3.of_le (by simp))).mul
    (contDiff_fst.comp contDiff_snd)

theorem contDiff_abVec3_3 : ContDiff ℝ 1 (fun y : Space3 => (abVec3 y).2.2) :=
  (contDiff_abProfile3.comp (contDiff_normSq3.of_le (by simp))).mul
    (contDiff_snd.comp contDiff_snd)

theorem spaceGrad_abVec3_1 (y : Space3) :
    spaceGrad (fun p : Space3 => (abVec3 p).1) y =
      (abProfile3 (normSq3 y) + 2 * y.1 ^ 2 * abProfileDeriv3 (normSq3 y),
       2 * y.1 * y.2.1 * abProfileDeriv3 (normSq3 y),
       2 * y.1 * y.2.2 * abProfileDeriv3 (normSq3 y)) := by
  have hcomp := (hasDerivAt_abProfile3 (normSq3 y)).comp_hasFDerivAt y (hasFDerivAt_normSq3 y)
  have hmul := hcomp.mul (proj3_1.hasFDerivAt (x := y))
  have hfd : fderiv ℝ (fun p : Space3 => (abVec3 p).1) y = _ := hmul.fderiv
  unfold spaceGrad
  rw [hfd]
  exact Prod.ext (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring)
    (Prod.ext (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring)
      (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring))

theorem spaceGrad_abVec3_2 (y : Space3) :
    spaceGrad (fun p : Space3 => (abVec3 p).2.1) y =
      (2 * y.2.1 * y.1 * abProfileDeriv3 (normSq3 y),
       abProfile3 (normSq3 y) + 2 * y.2.1 ^ 2 * abProfileDeriv3 (normSq3 y),
       2 * y.2.1 * y.2.2 * abProfileDeriv3 (normSq3 y)) := by
  have hcomp := (hasDerivAt_abProfile3 (normSq3 y)).comp_hasFDerivAt y (hasFDerivAt_normSq3 y)
  have hmul := hcomp.mul (proj3_2.hasFDerivAt (x := y))
  have hfd : fderiv ℝ (fun p : Space3 => (abVec3 p).2.1) y = _ := hmul.fderiv
  unfold spaceGrad
  rw [hfd]
  exact Prod.ext (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring)
    (Prod.ext (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring)
      (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring))

theorem spaceGrad_abVec3_3 (y : Space3) :
    spaceGrad (fun p : Space3 => (abVec3 p).2.2) y =
      (2 * y.2.2 * y.1 * abProfileDeriv3 (normSq3 y),
       2 * y.2.2 * y.2.1 * abProfileDeriv3 (normSq3 y),
       abProfile3 (normSq3 y) + 2 * y.2.2 ^ 2 * abProfileDeriv3 (normSq3 y)) := by
  have hcomp := (hasDerivAt_abProfile3 (normSq3 y)).comp_hasFDerivAt y (hasFDerivAt_normSq3 y)
  have hmul := hcomp.mul (proj3_3.hasFDerivAt (x := y))
  have hfd : fderiv ℝ (fun p : Space3 => (abVec3 p).2.2) y = _ := hmul.fderiv
  unfold spaceGrad
  rw [hfd]
  exact Prod.ext (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring)
    (Prod.ext (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring)
      (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]; ring))

theorem abVec3_normSq_eq (y : Space3) :
    normSq3 (abVec3 y) = abRadSq3 (normSq3 y) := by
  unfold abVec3 abRadSq3 normSq3; ring

theorem abVec3_normSq_le (y : Space3) : normSq3 (abVec3 y) ≤ 1 := by
  rw [abVec3_normSq_eq]
  exact (abRadSq3_bounds (normSq3_nonneg y)).2

/-- 3D Jacobian quadratic form decomposition via Lagrange's cross-product identity:
`|y|² (wᵀ DF(y) w) = ψ₃(|y|²) |y × w|² + (ψ₃(|y|²) + 2 |y|² ψ₃'(|y|²)) ⟨y, w⟩²`,
proving both `wᵀ DF(y) w ≥ 0` everywhere on `ℝ³` and `wᵀ DF(y) w = 0 → y × w = 0`. -/
theorem abVec3_jacobian_quad_nonneg (y w : Space3) :
    0 ≤ w.1 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).1) y) +
        w.2.1 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).2.1) y) +
        w.2.2 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).2.2) y) ∧
      (w.1 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).1) y) +
        w.2.1 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).2.1) y) +
        w.2.2 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).2.2) y) = 0 →
        euclidCross3 y w = zero3) := by
  rw [spaceGrad_abVec3_1, spaceGrad_abVec3_2, spaceGrad_abVec3_3]
  dsimp only [euclidDot3]
  set t : ℝ := normSq3 y
  have ht_nn : 0 ≤ t := normSq3_nonneg y
  have hψ_pos : 0 < abProfile3 t := abProfile3_pos t
  have hsl_nn : 0 ≤ abProfile3 t + 2 * t * abProfileDeriv3 t := abRadialSlope3_nonneg ht_nn
  set Q : ℝ :=
    w.1 * (w.1 * (abProfile3 t + 2 * y.1 ^ 2 * abProfileDeriv3 t) +
      w.2.1 * (2 * y.1 * y.2.1 * abProfileDeriv3 t) +
      w.2.2 * (2 * y.1 * y.2.2 * abProfileDeriv3 t)) +
    w.2.1 * (w.1 * (2 * y.2.1 * y.1 * abProfileDeriv3 t) +
      w.2.1 * (abProfile3 t + 2 * y.2.1 ^ 2 * abProfileDeriv3 t) +
      w.2.2 * (2 * y.2.1 * y.2.2 * abProfileDeriv3 t)) +
    w.2.2 * (w.1 * (2 * y.2.2 * y.1 * abProfileDeriv3 t) +
      w.2.1 * (2 * y.2.2 * y.2.1 * abProfileDeriv3 t) +
      w.2.2 * (abProfile3 t + 2 * y.2.2 ^ 2 * abProfileDeriv3 t))
  by_cases hy0 : t = 0
  · have hy1 : y.1 = 0 := by
      dsimp only [t, normSq3] at hy0; nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
    have hy2 : y.2.1 = 0 := by
      dsimp only [t, normSq3] at hy0; nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
    have hy3 : y.2.2 = 0 := by
      dsimp only [t, normSq3] at hy0; nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
    have hQ : Q = abProfile3 t * normSq3 w := by
      dsimp only [Q, normSq3]; rw [hy1, hy2, hy3]; ring
    refine ⟨by rw [hQ]; exact mul_nonneg hψ_pos.le (normSq3_nonneg w), fun _ => ?_⟩
    unfold euclidCross3 zero3; simp [hy1, hy2, hy3]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm hy0)
    have hid : t * Q =
        abProfile3 t * normSq3 (euclidCross3 y w) +
          (abProfile3 t + 2 * t * abProfileDeriv3 t) * (y.1 * w.1 + y.2.1 * w.2.1 + y.2.2 * w.2.2) ^ 2 := by
      dsimp only [Q, t, normSq3, euclidCross3]; ring
    have htQ_nn : 0 ≤ t * Q := by
      rw [hid]
      exact add_nonneg (mul_nonneg hψ_pos.le (normSq3_nonneg _))
        (mul_nonneg hsl_nn (sq_nonneg _))
    refine ⟨nonneg_of_mul_nonneg_right htQ_nn ht_pos, fun hQ0 => ?_⟩
    have htQ0 : t * Q = 0 := by rw [hQ0, mul_zero]
    rw [hid] at htQ0
    have hterm2_nn : 0 ≤ (abProfile3 t + 2 * t * abProfileDeriv3 t) *
        (y.1 * w.1 + y.2.1 * w.2.1 + y.2.2 * w.2.2) ^ 2 :=
      mul_nonneg hsl_nn (sq_nonneg _)
    have hcr_le : normSq3 (euclidCross3 y w) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hψ_pos
    have hcr_nn := normSq3_nonneg (euclidCross3 y w)
    unfold normSq3 at hcr_le hcr_nn
    set c := euclidCross3 y w
    have hc1 : c.1 = 0 := by nlinarith [sq_nonneg c.1, sq_nonneg c.2.1, sq_nonneg c.2.2]
    have hc2 : c.2.1 = 0 := by nlinarith [sq_nonneg c.1, sq_nonneg c.2.1, sq_nonneg c.2.2]
    have hc3 : c.2.2 = 0 := by nlinarith [sq_nonneg c.1, sq_nonneg c.2.1, sq_nonneg c.2.2]
    exact Prod.ext hc1 (Prod.ext hc2 hc3)

/-- Smooth 3D Weinberger potential `Φ₃(y) = (1 / 2) ∫₀^{|y|²} ψ₃(s) ds`. -/
def abPotential3 (y : Space3) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(normSq3 y), abProfile3 s

theorem hasFDerivAt_abPotential3 (y : Space3) :
    HasFDerivAt abPotential3
      ((abVec3 y).1 • proj3_1 + (abVec3 y).2.1 • proj3_2 + (abVec3 y).2.2 • proj3_3) y := by
  have hint_1d : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, abProfile3 s)
      (abProfile3 (normSq3 y)) (normSq3 y) :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_abProfile3.intervalIntegrable 0 (normSq3 y))
      (continuous_abProfile3.stronglyMeasurableAtFilter volume _)
      continuous_abProfile3.continuousAt
  have hcomp := (hint_1d.comp_hasFDerivAt y (hasFDerivAt_normSq3 y)).const_mul (1 / 2 : ℝ)
  change HasFDerivAt abPotential3 _ y at hcomp
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext (fun v => ?_)
  simp [abVec3, proj3_1, proj3_2, proj3_3, smul_eq_mul]
  ring

theorem spaceGrad_abPotential3 (y : Space3) :
    spaceGrad abPotential3 y = abVec3 y := by
  have hfd := (hasFDerivAt_abPotential3 y).fderiv
  unfold spaceGrad
  rw [hfd]
  exact Prod.ext (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul])
    (Prod.ext (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul])
      (by simp [proj3_1, proj3_2, proj3_3, smul_eq_mul]))

/-- Linear coercivity of `abPotential3`: `0 ≤ Φ₃(y)` and `|y| - 1 ≤ Φ₃(y)` everywhere on `ℝ³`. -/
theorem abPotential3_nonneg_and_coercive (y : Space3) :
    0 ≤ abPotential3 y ∧ Real.sqrt (normSq3 y) - 1 ≤ abPotential3 y := by
  set t : ℝ := normSq3 y
  have ht_nn : 0 ≤ t := normSq3_nonneg y
  have hnn : 0 ≤ abPotential3 y := by
    unfold abPotential3
    have hi : 0 ≤ ∫ s in (0 : ℝ)..t, abProfile3 s :=
      intervalIntegral.integral_nonneg ht_nn (fun s _ => (abProfile3_pos s).le)
    linarith
  refine ⟨hnn, ?_⟩
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1.le
    linarith
  · unfold abPotential3
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (continuous_abProfile3.intervalIntegrable 0 1)
      (continuous_abProfile3.intervalIntegrable 1 t)
    have h01 : 0 ≤ ∫ s in (0 : ℝ)..1, abProfile3 s :=
      intervalIntegral.integral_nonneg zero_le_one (fun s _ => (abProfile3_pos s).le)
    have h1t : (∫ s in (1 : ℝ)..t, abProfile3 s) = 2 * (Real.sqrt t - 1) := by
      have hcongr : EqOn abProfile3 (fun s : ℝ => 1 / Real.sqrt s) (uIcc 1 t) := by
        rw [uIcc_of_le ht1]
        intro s hs
        have hnot : ¬ (s < 1) := not_lt.mpr hs.1
        simp [abProfile3, hnot]
      rw [intervalIntegral.integral_congr hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun s : ℝ => 2 * Real.sqrt s) (f' := fun s : ℝ => 1 / Real.sqrt s) ht1
        ((continuous_const.mul Real.continuous_sqrt).continuousOn)
        (fun s hs => by
          have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_of_lt hs.1)
          have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
          refine ((Real.hasDerivAt_sqrt hs_pos.ne').const_mul 2).congr_deriv ?_
          field_simp [hsqrt_ne])
        ((continuousOn_const.div Real.continuous_sqrt.continuousOn (fun s hs => by
          rw [uIcc_of_le ht1] at hs
          exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hs.1)))).intervalIntegrable)
      simpa [mul_sub] using hftc
    change Real.sqrt t - 1 ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, abProfile3 s
    rw [← hsplit, h1t]
    linarith

end

end TruthMines.PPWEigenvalueSumConjecture3D
