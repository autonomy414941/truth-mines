import Mathlib.Analysis.Calculus.MeanValue
import TruthMines.KrzyzEighthExact.CayleyLaguerre

/-!
# Laguerre Generating Functions, $L^2$ Monotonicity, and Cayley Coefficient Transfer

This module connects holomorphic positive-real-part Herglotz functions `p : 𝔻 → ℂ` directly to the
1D polynomial-completion bounds in `CayleyLaguerre.lean`:

* `pPoly`, `dPoly`, `pPolyRat`, `dPolyRat`: exact recurrences for the Laguerre coefficients of
  `exp(-2 x w / (1 - w))` and its derivative multipliers `(-(1 + w)/(1 - w))^l`, over both `ℝ` and
  `ℚ` (enabling pure-kernel rational table verification).
* `hasDerivAt_exp_neg_mul_dPoly` and `bL2Sq_antitone`: exact polynomial proof that
  `d/dx (e^{-x} d_{k,l}(x)) = e^{-x} d_{k,l+1}(x)` and
  `d/dx ∑_{k=0}^m (e^{-x} d_{k,l}(x))^2 = -2 (∑_{k=0}^m e^{-x} d_{k,l}(x))^2 ≤ 0` (Xie Lemma 5.2).
* `laguerreGen`, `taylorCoeff_laguerreGen`, `taylor_truncation_remainder_ball`, and
  `taylorCoeff_comp_eq_trunc`: ODE/algebraic proof of the Taylor coefficients of `laguerreGen l x`
  and order-`d` truncation invariance under composition with `ω(0) = 0`.
* `cayleyOfHerglotz`, `herglotz_exp_eighth_poly_comp_le`, and
  `herglotz_deriv_mul_eighth_poly_comp_le`: master 1D completion bounds for `exp(-p(z))` and
  `(-h(z))^l exp(-x h(z)) g(z)`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KrzyzEighthExact

/-! ## Laguerre and derivative recurrences (`ℝ` and `ℚ`) and $L^2$ monotonicity -/

/-- Exact three-term Laguerre recurrence for the `w^k`-coefficient `P_k(x)` of
`exp(-2 x w / (1 - w))`. -/
noncomputable def pPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => -2 * x
  | k + 2, x =>
      ((2 * ((k + 1 : ℕ) : ℝ) - 2 * x) * pPoly (k + 1) x -
        (k : ℝ) * pPoly k x) / ((k + 2 : ℕ) : ℝ)

/-- Computable rational counterpart of `pPoly` for pure-kernel certificate evaluation. -/
def pPolyRat : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => -2 * x
  | k + 2, x =>
      ((2 * ((k + 1 : ℕ) : ℚ) - 2 * x) * pPolyRat (k + 1) x -
        (k : ℚ) * pPolyRat k x) / ((k + 2 : ℕ) : ℚ)

lemma pPolyRat_cast (k : ℕ) (q : ℚ) : (pPolyRat k q : ℝ) = pPoly k (q : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | m
    · simp [pPolyRat, pPoly]
    · simp [pPolyRat, pPoly]
    · simp only [pPolyRat, pPoly, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_natCast]
      rw [ih (m + 1) (by omega), ih m (by omega)]

/-- Derivative coefficient polynomial `d_{k,l}(x)`: `w^k`-coefficient of
`(-(1 + w)/(1 - w))^l exp(-2 x w / (1 - w))`. -/
noncomputable def dPoly : ℕ → ℕ → ℝ → ℝ
  | 0, k, x => pPoly k x
  | l + 1, k, x => -dPoly l k x - 2 * ∑ j ∈ Finset.range k, dPoly l j x

/-- Computable rational counterpart of `dPoly`. -/
def dPolyRat : ℕ → ℕ → ℚ → ℚ
  | 0, k, x => pPolyRat k x
  | l + 1, k, x => -dPolyRat l k x - 2 * ∑ j ∈ Finset.range k, dPolyRat l j x

lemma dPolyRat_cast (l k : ℕ) (q : ℚ) : (dPolyRat l k q : ℝ) = dPoly l k (q : ℝ) := by
  induction l generalizing k with
  | zero => exact pPolyRat_cast k q
  | succ l ih =>
    simp only [dPolyRat, dPoly, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_sum]
    rw [ih k]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ih j

lemma pPoly_succ_succ_mul (k : ℕ) (x : ℝ) :
    ((k + 2 : ℕ) : ℝ) * pPoly (k + 2) x =
      (2 * ((k + 1 : ℕ) : ℝ) - 2 * x) * pPoly (k + 1) x - (k : ℝ) * pPoly k x := by
  have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [pPoly]
  exact mul_div_cancel₀ _ hne

/-- Telescoping identity `2 x ∑_{j=0}^m P_j(x) = m P_m(x) - (m + 1) P_{m+1}(x)`. -/
lemma two_mul_x_sum_pPoly (m : ℕ) (x : ℝ) :
    2 * x * (∑ j ∈ Finset.range (m + 1), pPoly j x) =
      (m : ℝ) * pPoly m x - ((m + 1 : ℕ) : ℝ) * pPoly (m + 1) x := by
  induction m with
  | zero =>
    simp [pPoly]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hrec := pPoly_succ_succ_mul m x
    push_cast at hrec ⊢
    linarith

/-- Exact polynomial derivative `P_k'(x) = -2 ∑_{j=0}^{k-1} P_j(x)`. -/
lemma hasDerivAt_pPoly (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => pPoly k t) (-2 * ∑ j ∈ Finset.range k, pPoly j x) x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | m
    · simp only [pPoly, Finset.range_zero, Finset.sum_empty, mul_zero]
      exact hasDerivAt_const x 1
    · have h1 : -2 * ∑ j ∈ Finset.range 1, pPoly j x = -2 := by simp [pPoly]
      rw [h1]
      change HasDerivAt (fun t : ℝ => -2 * t) (-2) x
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hlin : HasDerivAt (fun t : ℝ => 2 * ((m + 1 : ℕ) : ℝ) - 2 * t) (-2 : ℝ) x := by
        have h0 : HasDerivAt ((fun _ : ℝ => 2 * ((m + 1 : ℕ) : ℝ)) - (fun y : ℝ => 2 * y))
            (0 - 2 * 1) x :=
          (hasDerivAt_const x (2 * ((m + 1 : ℕ) : ℝ))).sub ((hasDerivAt_id x).const_mul (2 : ℝ))
        have he : (fun t : ℝ => 2 * ((m + 1 : ℕ) : ℝ) - 2 * t) =
            (fun _ : ℝ => 2 * ((m + 1 : ℕ) : ℝ)) - (fun y : ℝ => 2 * y) := rfl
        rw [he]
        exact h0.congr_deriv (by ring)
      have hnum :
          HasDerivAt
            (fun t : ℝ =>
              (2 * ((m + 1 : ℕ) : ℝ) - 2 * t) * pPoly (m + 1) t - (m : ℝ) * pPoly m t)
            ((-2 : ℝ) * pPoly (m + 1) x +
              (2 * ((m + 1 : ℕ) : ℝ) - 2 * x) * (-2 * ∑ j ∈ Finset.range (m + 1), pPoly j x) -
              (m : ℝ) * (-2 * ∑ j ∈ Finset.range m, pPoly j x)) x :=
        (hlin.mul ih1).sub (ih0.const_mul (m : ℝ))
      have hdiv := hnum.div_const ((m + 2 : ℕ) : ℝ)
      have hfun_eq :
          (fun t : ℝ => pPoly (m + 2) t) =
            fun t : ℝ =>
              ((2 * ((m + 1 : ℕ) : ℝ) - 2 * t) * pPoly (m + 1) t - (m : ℝ) * pPoly m t) /
                ((m + 2 : ℕ) : ℝ) := by
        funext t; rfl
      rw [hfun_eq]
      refine hdiv.congr_deriv ?_
      have htel := two_mul_x_sum_pPoly m x
      have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff hne]
      rw [Finset.sum_range_succ (fun j => pPoly j x) (m + 1),
        Finset.sum_range_succ (fun j => pPoly j x) m]
      rw [Finset.sum_range_succ (fun j => pPoly j x) m] at htel
      push_cast at htel ⊢
      nlinarith

/-- Generating-function `x`-derivative identity `d/dx (e^{-x} d_{k,l}(x)) = e^{-x} d_{k,l+1}(x)`. -/
theorem hasDerivAt_exp_neg_mul_dPoly (l k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t) * dPoly l k t)
      (Real.exp (-x) * dPoly (l + 1) k x) x := by
  induction l generalizing k with
  | zero =>
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hp := hasDerivAt_pPoly k x
    have hmul : HasDerivAt (fun t : ℝ => Real.exp (-t) * pPoly k t)
        ((-Real.exp (-x)) * pPoly k x + Real.exp (-x) * (-2 * ∑ j ∈ Finset.range k, pPoly j x)) x :=
      hexp.mul hp
    change HasDerivAt (fun t : ℝ => Real.exp (-t) * pPoly k t)
      (Real.exp (-x) * (-pPoly k x - 2 * ∑ j ∈ Finset.range k, pPoly j x)) x
    refine hmul.congr_deriv ?_
    ring
  | succ l ih =>
    have hsum :
        HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range k, Real.exp (-t) * dPoly l j t)
          (∑ j ∈ Finset.range k, Real.exp (-x) * dPoly (l + 1) j x) x :=
      HasDerivAt.fun_sum fun j _ => ih j
    have hcomb := (ih k).neg.sub (hsum.const_mul (2 : ℝ))
    have hfun :
        (fun t : ℝ => Real.exp (-t) * dPoly (l + 1) k t) =
          (-fun t : ℝ => Real.exp (-t) * dPoly l k t) -
            (fun t : ℝ => 2 * ∑ j ∈ Finset.range k, Real.exp (-t) * dPoly l j t) := by
      funext t
      show Real.exp (-t) * (-dPoly l k t - 2 * ∑ j ∈ Finset.range k, dPoly l j t) =
        -(Real.exp (-t) * dPoly l k t) - 2 * ∑ j ∈ Finset.range k, Real.exp (-t) * dPoly l j t
      rw [mul_sub, mul_neg, ← mul_assoc, mul_comm (Real.exp (-t)) 2, mul_assoc, Finset.mul_sum]
    rw [hfun]
    refine hcomb.congr_deriv ?_
    have hd2 : dPoly (l + 2) k x = -dPoly (l + 1) k x - 2 * ∑ j ∈ Finset.range k, dPoly (l + 1) j x := rfl
    rw [hd2]
    simp_rw [← Finset.mul_sum]
    ring

/-- Truncated $L^2$ norm squared `B_l(x)^2 = ∑_{k=0}^m (e^{-x} d_{k,l}(x))^2`. -/
noncomputable def bL2Sq (l m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (Real.exp (-x) * dPoly l k x) ^ 2

private lemma sum_two_mul_dPoly_succ (l m : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (m + 1),
        2 * (Real.exp (-x) * dPoly l k x) * (Real.exp (-x) * dPoly (l + 1) k x)) =
      -2 * (∑ k ∈ Finset.range (m + 1), Real.exp (-x) * dPoly l k x) ^ 2 := by
  induction m with
  | zero =>
    simp [dPoly]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hdist : Real.exp (-x) * dPoly (l + 1) (m + 1) x =
        -(Real.exp (-x) * dPoly l (m + 1) x) -
          2 * ∑ j ∈ Finset.range (m + 1), Real.exp (-x) * dPoly l j x := by
      have hd : dPoly (l + 1) (m + 1) x = -dPoly l (m + 1) x - 2 * ∑ j ∈ Finset.range (m + 1), dPoly l j x := rfl
      rw [hd, mul_sub, mul_neg]
      simp_rw [← Finset.mul_sum]
      ring
    rw [hdist]
    ring

lemma hasDerivAt_bL2Sq (l m : ℕ) (x : ℝ) :
    HasDerivAt (bL2Sq l m)
      (-2 * (∑ k ∈ Finset.range (m + 1), Real.exp (-x) * dPoly l k x) ^ 2) x := by
  unfold bL2Sq
  have hterm :
      ∀ k ∈ Finset.range (m + 1),
        HasDerivAt (fun t : ℝ => (Real.exp (-t) * dPoly l k t) ^ 2)
          (2 * (Real.exp (-x) * dPoly l k x) * (Real.exp (-x) * dPoly (l + 1) k x)) x := by
    intro k _
    have hd := (hasDerivAt_exp_neg_mul_dPoly l k x).pow 2
    refine hd.congr_deriv ?_
    simp [pow_one]
  exact (HasDerivAt.fun_sum hterm).congr_deriv (sum_two_mul_dPoly_succ l m x)

/-- **Xie Lemma 5.2 ($L^2$ Monotonicity)**: `x ↦ ∑_{k=0}^m (e^{-x} d_{k,l}(x))^2` is monotone
decreasing (`Antitone`) on all of `ℝ` for every `l, m : ℕ`. -/
theorem bL2Sq_antitone (l m : ℕ) : Antitone (bL2Sq l m) := by
  refine antitone_of_deriv_nonpos (fun x => (hasDerivAt_bL2Sq l m x).differentiableAt) ?_
  intro x
  rw [(hasDerivAt_bL2Sq l m x).deriv]
  have hsq : 0 ≤ (∑ k ∈ Finset.range (m + 1), Real.exp (-x) * dPoly l k x) ^ 2 := sq_nonneg _
  linarith

/-! ## Generating function `laguerreGen` and exact Taylor coefficients -/

lemma taylorCoeff_mul_id_zero (H : ℂ → ℂ) :
    taylorCoeff (fun w => w * H w) 0 = 0 := by
  rw [taylorCoeff_zero]
  simp

lemma taylorCoeff_mul_id
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeff (fun w => w * H w) (k + 1) = taylorCoeff H k := by
  have hwH : DifferentiableOn ℂ (fun w => w * H w) (Metric.ball 0 1) := by
    have he : (fun w => w * H w) = id * H := rfl
    rw [he]; exact differentiableOn_id.mul hH
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [taylorCoeff_eq_circle_integral hwH hr0 hr1 (k + 1),
    taylorCoeff_eq_circle_integral hH hr0 hr1 k]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  unfold circlePt
  have hhalf_ne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  rw [pow_succ', mul_inv]
  have hexp :
      Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
        H (((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        ((((1 / 2 : ℝ) : ℂ)⁻¹ * (((1 / 2 : ℝ) : ℂ) ^ k)⁻¹) *
          Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))
        = H (((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)⁻¹) * (((1 / 2 : ℝ) : ℂ) ^ k)⁻¹ *
              (Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))) := by ring
    _ = H (((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((((1 / 2 : ℝ) : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by
          rw [mul_inv_cancel₀ hhalf_ne, one_mul, hexp]

lemma taylorCoeff_deriv (H : ℂ → ℂ) (k : ℕ) :
    taylorCoeff (deriv H) k = ((k + 1 : ℕ) : ℂ) * taylorCoeff H (k + 1) := by
  unfold taylorCoeff
  have h1 : iteratedDeriv (k + 1) H 0 = iteratedDeriv k (deriv H) 0 :=
    congrFun (iteratedDeriv_succ' (f := H) (n := k)) 0
  rw [← h1, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkf]

lemma taylorCoeff_eq_of_eqOn_ball
    {f g : ℂ → ℂ} (heq : Set.EqOn f g (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeff f k = taylorCoeff g k := by
  unfold taylorCoeff
  have hev : f =ᶠ[nhds (0 : ℂ)] g :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) heq
  rw [hev.iteratedDeriv_eq k]

/-- Generating function `K_l(x, w) = (-(1 + w) / (1 - w))^l * exp(-2 x w / (1 - w))` on `|w| < 1`. -/
noncomputable def laguerreGen (l : ℕ) (x : ℝ) (w : ℂ) : ℂ :=
  (-(1 + w) / (1 - w)) ^ l * Complex.exp (-((2 * x : ℝ) : ℂ) * w / (1 - w))

lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  intro h0
  have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
  rw [Metric.mem_ball, dist_zero_right, hw1, norm_one] at hw
  exact lt_irrefl 1 hw

lemma hasDerivAt_laguerreGen_zero (x : ℝ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (laguerreGen 0 x)
      (laguerreGen 0 x w * (-((2 * x : ℝ) : ℂ) / (1 - w) ^ 2)) w := by
  have hden : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
  have hnum_d : HasDerivAt (fun z : ℂ => -((2 * x : ℝ) : ℂ) * z) (-((2 * x : ℝ) : ℂ)) w := by
    simpa using (hasDerivAt_id w).const_mul (-((2 * x : ℝ) : ℂ))
  have hden_d : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) w := by
    have h0 := (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)
    have he : (fun z : ℂ => 1 - z) = (fun _ : ℂ => (1 : ℂ)) - id := rfl
    rw [he]
    exact h0.congr_deriv (by ring)
  have hquot := hnum_d.div hden_d hden
  have hexp := hquot.cexp
  have hfun : laguerreGen 0 x = fun z : ℂ => Complex.exp (-((2 * x : ℝ) : ℂ) * z / (1 - z)) := by
    funext z; simp [laguerreGen]
  rw [hfun]
  refine hexp.congr_deriv ?_
  dsimp only [laguerreGen, Pi.div_apply]
  congr 1
  field_simp [hden]
  ring

lemma differentiableOn_laguerreGen (l : ℕ) (x : ℝ) :
    DifferentiableOn ℂ (laguerreGen l x) (Metric.ball 0 1) := by
  have h0 : DifferentiableOn ℂ (laguerreGen 0 x) (Metric.ball 0 1) :=
    fun w hw => (hasDerivAt_laguerreGen_zero x hw).differentiableAt.differentiableWithinAt
  have hrat : DifferentiableOn ℂ (fun w : ℂ => -(1 + w) / (1 - w)) (Metric.ball 0 1) := by
    have hn : DifferentiableOn ℂ (fun w : ℂ => -(1 + w)) (Metric.ball 0 1) :=
      ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).neg
    have hd : DifferentiableOn ℂ (fun w : ℂ => 1 - w) (Metric.ball 0 1) :=
      (differentiableOn_const (1 : ℂ)).sub differentiableOn_id
    exact hn.div hd (fun w hw => one_sub_ne_zero_of_mem_ball hw)
  have hfun : laguerreGen l x = ((fun w : ℂ => -(1 + w) / (1 - w)) ^ l) * laguerreGen 0 x := by
    funext w; simp [laguerreGen]
  rw [hfun]
  exact (hrat.pow l).mul h0

/-- The `k`-th Taylor coefficient of `laguerreGen l x` at `0` equals `dPoly l k x`. -/
theorem taylorCoeff_laguerreGen (l k : ℕ) (x : ℝ) :
    taylorCoeff (laguerreGen l x) k = (dPoly l k x : ℂ) := by
  induction l generalizing k with
  | zero =>
    change taylorCoeff (laguerreGen 0 x) k = (pPoly k x : ℂ)
    let G : ℂ → ℂ := laguerreGen 0 x
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := differentiableOn_laguerreGen 0 x
    have hdG_diff : DifferentiableOn ℂ (deriv G) (Metric.ball 0 1) :=
      hG_diff.deriv Metric.isOpen_ball
    have hwdG_diff : DifferentiableOn ℂ (fun w => w * deriv G w) (Metric.ball 0 1) := by
      have he : (fun w => w * deriv G w) = id * deriv G := rfl
      rw [he]; exact differentiableOn_id.mul hdG_diff
    have hw2dG_diff : DifferentiableOn ℂ (fun w => w * (w * deriv G w)) (Metric.ball 0 1) := by
      have he : (fun w => w * (w * deriv G w)) = id * (fun w => w * deriv G w) := rfl
      rw [he]; exact differentiableOn_id.mul hwdG_diff
    have hode_ball :
        Set.EqOn
          (fun w => (deriv G w - (2 : ℂ) * (w * deriv G w)) + w * (w * deriv G w))
          (fun w => (-((2 * x : ℝ) : ℂ)) * G w)
          (Metric.ball 0 1) := by
      intro w hw
      have hd := (hasDerivAt_laguerreGen_zero x hw).deriv
      have hden : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
      dsimp only [G] at hd ⊢
      calc
        (deriv (laguerreGen 0 x) w - 2 * (w * deriv (laguerreGen 0 x) w)) +
            w * (w * deriv (laguerreGen 0 x) w)
            = (1 - w) ^ 2 * deriv (laguerreGen 0 x) w := by ring
        _ = (1 - w) ^ 2 * (laguerreGen 0 x w * (-((2 * x : ℝ) : ℂ) / (1 - w) ^ 2)) := by rw [hd]
        _ = (-((2 * x : ℝ) : ℂ)) * laguerreGen 0 x w := by
            have hsq : (1 - w) ^ 2 ≠ 0 := pow_ne_zero 2 hden
            field_simp [hsq]
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | m
      · rw [taylorCoeff_zero]
        simp [laguerreGen, pPoly]
      · have htc0 := taylorCoeff_eq_of_eqOn_ball hode_ball 0
        have h2wdG : DifferentiableOn ℂ (fun w => (2 : ℂ) * (w * deriv G w)) (Metric.ball 0 1) := by
          have he : (fun w => (2 : ℂ) * (w * deriv G w)) = (fun _ => (2 : ℂ)) * (fun w => w * deriv G w) := rfl
          rw [he]; exact (differentiableOn_const _).mul hwdG_diff
        have hsub1 : DifferentiableOn ℂ (fun w => deriv G w - (2 : ℂ) * (w * deriv G w)) (Metric.ball 0 1) := by
          have he : (fun w => deriv G w - (2 : ℂ) * (w * deriv G w)) = deriv G - (fun w => (2 : ℂ) * (w * deriv G w)) := rfl
          rw [he]; exact hdG_diff.sub h2wdG
        rw [taylorCoeff_add_of_ball zero_lt_one hsub1 hw2dG_diff 0,
          taylorCoeff_sub_of_ball zero_lt_one hdG_diff h2wdG 0,
          taylorCoeff_const_mul_of_ball _ zero_lt_one hwdG_diff 0,
          taylorCoeff_mul_id_zero, taylorCoeff_mul_id_zero,
          taylorCoeff_const_mul_of_ball _ zero_lt_one hG_diff 0,
          taylorCoeff_deriv, taylorCoeff_zero] at htc0
        simp only [G, laguerreGen, pow_zero, one_mul, mul_zero, zero_div,
          Complex.exp_zero, sub_zero, add_zero, Nat.zero_add, Nat.cast_one] at htc0
        rw [htc0]
        simp [pPoly]
      · have htcm := taylorCoeff_eq_of_eqOn_ball hode_ball (m + 1)
        have h2wdG : DifferentiableOn ℂ (fun w => (2 : ℂ) * (w * deriv G w)) (Metric.ball 0 1) := by
          have he : (fun w => (2 : ℂ) * (w * deriv G w)) = (fun _ => (2 : ℂ)) * (fun w => w * deriv G w) := rfl
          rw [he]; exact (differentiableOn_const _).mul hwdG_diff
        have hsub1 : DifferentiableOn ℂ (fun w => deriv G w - (2 : ℂ) * (w * deriv G w)) (Metric.ball 0 1) := by
          have he : (fun w => deriv G w - (2 : ℂ) * (w * deriv G w)) = deriv G - (fun w => (2 : ℂ) * (w * deriv G w)) := rfl
          rw [he]; exact hdG_diff.sub h2wdG
        rw [taylorCoeff_add_of_ball zero_lt_one hsub1 hw2dG_diff (m + 1),
          taylorCoeff_sub_of_ball zero_lt_one hdG_diff h2wdG (m + 1),
          taylorCoeff_const_mul_of_ball _ zero_lt_one hwdG_diff (m + 1),
          taylorCoeff_mul_id hdG_diff m,
          taylorCoeff_mul_id hwdG_diff m,
          taylorCoeff_const_mul_of_ball _ zero_lt_one hG_diff (m + 1),
          taylorCoeff_deriv G (m + 1),
          taylorCoeff_deriv G m] at htcm
        have h_extra :
            taylorCoeff (fun w => w * deriv G w) m = ((m : ℕ) : ℂ) * taylorCoeff G m := by
          rcases m with _ | m'
          · rw [taylorCoeff_mul_id_zero]; simp
          · rw [taylorCoeff_mul_id hdG_diff m', taylorCoeff_deriv G m']
        rw [h_extra] at htcm
        have ih1 : taylorCoeff G (m + 1) = (pPoly (m + 1) x : ℂ) := ih (m + 1) (by omega)
        have ih0 : taylorCoeff G m = (pPoly m x : ℂ) := ih m (by omega)
        rw [ih1, ih0] at htcm
        have hne : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        simp only [pPoly]
        push_cast at htcm ⊢
        rw [eq_div_iff hne]
        linear_combination htcm
  | succ l ih =>
    let K1 : ℂ → ℂ := laguerreGen (l + 1) x
    let K0 : ℂ → ℂ := laguerreGen l x
    have hK1 : DifferentiableOn ℂ K1 (Metric.ball 0 1) := differentiableOn_laguerreGen (l + 1) x
    have hK0 : DifferentiableOn ℂ K0 (Metric.ball 0 1) := differentiableOn_laguerreGen l x
    have hwK1 : DifferentiableOn ℂ (fun w => w * K1 w) (Metric.ball 0 1) := by
      have he : (fun w => w * K1 w) = id * K1 := rfl; rw [he]; exact differentiableOn_id.mul hK1
    have hwK0 : DifferentiableOn ℂ (fun w => w * K0 w) (Metric.ball 0 1) := by
      have he : (fun w => w * K0 w) = id * K0 := rfl; rw [he]; exact differentiableOn_id.mul hK0
    have hrel :
        Set.EqOn (fun w => K1 w - w * K1 w) (fun w => (-1 : ℂ) * K0 w - w * K0 w)
          (Metric.ball 0 1) := by
      intro w hw
      have hden : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
      dsimp [K1, K0, laguerreGen]
      rw [pow_succ']
      field_simp [hden]
      ring
    have hmK0 : DifferentiableOn ℂ (fun w => (-1 : ℂ) * K0 w) (Metric.ball 0 1) := by
      have he : (fun w => (-1 : ℂ) * K0 w) = (fun _ => (-1 : ℂ)) * K0 := rfl
      rw [he]; exact (differentiableOn_const _).mul hK0
    induction k with
    | zero =>
      have htc0 := taylorCoeff_eq_of_eqOn_ball hrel 0
      rw [taylorCoeff_sub_of_ball zero_lt_one hK1 hwK1 0,
        taylorCoeff_sub_of_ball zero_lt_one hmK0 hwK0 0,
        taylorCoeff_const_mul_of_ball _ zero_lt_one hK0 0,
        taylorCoeff_mul_id_zero, taylorCoeff_mul_id_zero, sub_zero, sub_zero, ih 0] at htc0
      rw [htc0]
      simp [dPoly]
    | succ k ihk =>
      have htck := taylorCoeff_eq_of_eqOn_ball hrel (k + 1)
      rw [taylorCoeff_sub_of_ball zero_lt_one hK1 hwK1 (k + 1),
        taylorCoeff_sub_of_ball zero_lt_one hmK0 hwK0 (k + 1),
        taylorCoeff_const_mul_of_ball _ zero_lt_one hK0 (k + 1),
        taylorCoeff_mul_id hK1 k, taylorCoeff_mul_id hK0 k,
        ihk, ih (k + 1), ih k] at htck
      have hsol : taylorCoeff K1 (k + 1) =
          (dPoly (l + 1) k x : ℂ) - (dPoly l (k + 1) x : ℂ) - (dPoly l k x : ℂ) := by
        linear_combination htck
      rw [hsol]
      simp only [dPoly, Finset.sum_range_succ]
      push_cast
      ring

/-! ## Cauchy truncation remainder and Cayley–Laguerre transfer -/

private lemma cauchy_value_eq_circle_integral_half
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    F w =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (circlePt (1 / 2) θ) * (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)) := by
  have hw_ball : w ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hF_cb : DifferentiableOn ℂ F (Metric.closedBall 0 (1 / 2)) :=
    hF.mono (Metric.closedBall_subset_ball (by norm_num))
  have hci := hF_cb.circleIntegral_sub_inv_smul hw_ball
  have hrew :
      (∮ z in C(0, 1 / 2), (z - w)⁻¹ • F z) =
        Complex.I *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            F (circlePt (1 / 2) θ) * (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcm : circleMap 0 (1 / 2) θ = circlePt (1 / 2) θ := by simp [circleMap, circlePt]
    have hdcm : deriv (circleMap 0 (1 / 2)) θ = circlePt (1 / 2) θ * Complex.I := by
      simp [deriv_circleMap, circleMap, circlePt]
    rw [hcm, hdcm]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hrew] at hci
  simp only [smul_eq_mul] at hci
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI_eq :
      Complex.I * ((2 * Real.pi : ℂ) * F w) =
        Complex.I *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            F (circlePt (1 / 2) θ) * (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)) := by
    calc
      Complex.I * ((2 * Real.pi : ℂ) * F w) = (2 * Real.pi * Complex.I) * F w := by ring
      _ = Complex.I *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              F (circlePt (1 / 2) θ) * (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)) :=
          hci.symm
  have hmul_eq := mul_left_cancel₀ Complex.I_ne_zero hI_eq
  calc
    F w = (1 / (2 * Real.pi : ℂ)) * ((2 * Real.pi : ℂ) * F w) := by field_simp [h2pi_ne]
    _ = (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            F (circlePt (1 / 2) θ) * (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)) := by
          rw [hmul_eq]

private lemma geom_trunc_remainder {ζ w : ℂ} (hζ : ζ ≠ 0) (hsub : ζ - w ≠ 0) (d : ℕ) :
    ζ / (ζ - w) - (∑ k ∈ Finset.range (d + 1), (w / ζ) ^ k) =
      (w / ζ) ^ (d + 1) * (ζ / (ζ - w)) := by
  induction d with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one]
    field_simp [hζ, hsub]
    ring
  | succ d ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ]
    simp_rw [div_pow]
    field_simp [hζ, hsub]
    ring

/-- Explicit `O(‖w‖^(d + 1))` Taylor truncation remainder on `‖w‖ ≤ 1 / 4` for any function
holomorphic on `Metric.ball 0 1`. -/
theorem taylor_truncation_remainder_ball
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 / 4 →
        ‖F w - ∑ k ∈ Finset.range (d + 1), taylorCoeff F k * w ^ k‖ ≤
          C * ‖w‖ ^ (d + 1) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hF_cont : Continuous (fun θ : ℝ => F (circlePt (1 / 2) θ)) :=
    hF.continuousOn.comp_continuous (continuous_circlePt (1 / 2))
      (fun θ => circlePt_mem_ball hr0.le hr1 θ)
  let I_norm : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (circlePt (1 / 2) θ)‖
  have hI_nonneg : 0 ≤ I_norm :=
    intervalIntegral.integral_nonneg h2pi.le (fun θ _ => norm_nonneg _)
  let C : ℝ := (1 / (2 * Real.pi)) * I_norm * (2 : ℝ) ^ (d + 2)
  refine ⟨C, by positivity, ?_⟩
  intro w hw
  have hsub_ne : ∀ θ : ℝ, circlePt (1 / 2) θ - w ≠ 0 := by
    intro θ h0
    have heq : circlePt (1 / 2) θ = w := sub_eq_zero.mp h0
    have hn : ‖circlePt (1 / 2) θ‖ = 1 / 2 := norm_circlePt hr0.le θ
    rw [heq] at hn
    linarith
  have hpt_ne : ∀ θ : ℝ, circlePt (1 / 2) θ ≠ 0 := by
    intro θ h0
    have hn : ‖circlePt (1 / 2) θ‖ = 1 / 2 := norm_circlePt hr0.le θ
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hFw := cauchy_value_eq_circle_integral_half hF hw
  have hterm :
      ∀ k : ℕ,
        taylorCoeff F k * w ^ k =
          (1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              F (circlePt (1 / 2) θ) * (w / circlePt (1 / 2) θ) ^ k := by
    intro k
    rw [taylorCoeff_eq_circle_integral hF hr0 hr1 k, mul_assoc,
      ← intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcp : w / circlePt (1 / 2) θ =
        w * (((1 / 2 : ℝ) : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))) := by
      unfold circlePt
      rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
    rw [hcp, mul_pow, mul_pow, inv_pow, ← Complex.exp_nat_mul]
    have hexp_eq :
        Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp ((k : ℂ) * -((θ : ℂ) * Complex.I)) := by
      congr 1; ring
    rw [hexp_eq]
    ring
  have hsum_int :
      (∑ k ∈ Finset.range (d + 1), taylorCoeff F k * w ^ k) =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ k ∈ Finset.range (d + 1),
              F (circlePt (1 / 2) θ) * (w / circlePt (1 / 2) θ) ^ k := by
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    rw [← intervalIntegral.integral_finsetSum]
    intro k _
    have hk_cont : Continuous (fun θ : ℝ => F (circlePt (1 / 2) θ) * (w / circlePt (1 / 2) θ) ^ k) :=
      hF_cont.mul ((continuous_const.div (continuous_circlePt (1 / 2)) hpt_ne).pow k)
    exact hk_cont.intervalIntegrable _ _
  have hrem_int :
      F w - (∑ k ∈ Finset.range (d + 1), taylorCoeff F k * w ^ k) =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            F (circlePt (1 / 2) θ) *
              ((w / circlePt (1 / 2) θ) ^ (d + 1) *
                (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w))) := by
    rw [hFw, hsum_int, ← mul_sub]
    have h1_int : IntervalIntegrable
        (fun θ : ℝ => F (circlePt (1 / 2) θ) * (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hF_cont.mul ((continuous_circlePt (1 / 2)).div
        ((continuous_circlePt (1 / 2)).sub continuous_const) hsub_ne)).intervalIntegrable _ _
    have h2_int : IntervalIntegrable
        (fun θ : ℝ => ∑ k ∈ Finset.range (d + 1),
          F (circlePt (1 / 2) θ) * (w / circlePt (1 / 2) θ) ^ k)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_finsetSum _ fun k _ =>
        hF_cont.mul ((continuous_const.div (continuous_circlePt (1 / 2)) hpt_ne).pow k)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub h1_int h2_int]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Finset.mul_sum, ← mul_sub, geom_trunc_remainder (hpt_ne θ) (hsub_ne θ) d]
  rw [hrem_int, norm_mul]
  have h1 : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg h2pi.le, one_div]
  rw [h1]
  have hnorm_int :=
    intervalIntegral.norm_integral_le_integral_norm
      (f := fun θ : ℝ =>
        F (circlePt (1 / 2) θ) *
          ((w / circlePt (1 / 2) θ) ^ (d + 1) *
            (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w))))
      (μ := MeasureTheory.volume) h2pi.le
  have hpt_bound :
      ∀ θ : ℝ,
        ‖F (circlePt (1 / 2) θ) *
            ((w / circlePt (1 / 2) θ) ^ (d + 1) *
              (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)))‖ ≤
          ((2 : ℝ) ^ (d + 2) * ‖w‖ ^ (d + 1)) * ‖F (circlePt (1 / 2) θ)‖ := by
    intro θ
    rw [norm_mul, norm_mul, norm_pow, norm_div, norm_div, norm_circlePt hr0.le θ]
    have hden_ge : (1 / 4 : ℝ) ≤ ‖circlePt (1 / 2) θ - w‖ := by
      have htri := norm_sub_norm_le (circlePt (1 / 2) θ) w
      rw [norm_circlePt hr0.le θ] at htri
      linarith
    have hquot_le : (1 / 2 : ℝ) / ‖circlePt (1 / 2) θ - w‖ ≤ 2 := by
      have hden_pos : 0 < ‖circlePt (1 / 2) θ - w‖ := lt_of_lt_of_le (by norm_num) hden_ge
      rw [div_le_iff₀ hden_pos]
      linarith
    have hw_div : (‖w‖ / (1 / 2 : ℝ)) ^ (d + 1) = (2 : ℝ) ^ (d + 1) * ‖w‖ ^ (d + 1) := by
      have : ‖w‖ / (1 / 2 : ℝ) = 2 * ‖w‖ := by ring
      rw [this, mul_pow]
    rw [hw_div]
    have hprod_le :
        ((2 : ℝ) ^ (d + 1) * ‖w‖ ^ (d + 1)) * ((1 / 2 : ℝ) / ‖circlePt (1 / 2) θ - w‖) ≤
          (2 : ℝ) ^ (d + 2) * ‖w‖ ^ (d + 1) := by
      calc
        ((2 : ℝ) ^ (d + 1) * ‖w‖ ^ (d + 1)) * ((1 / 2 : ℝ) / ‖circlePt (1 / 2) θ - w‖)
            ≤ ((2 : ℝ) ^ (d + 1) * ‖w‖ ^ (d + 1)) * 2 :=
              mul_le_mul_of_nonneg_left hquot_le (by positivity)
        _ = (2 : ℝ) ^ (d + 2) * ‖w‖ ^ (d + 1) := by rw [pow_succ]; ring
    calc
      ‖F (circlePt (1 / 2) θ)‖ *
          (((2 : ℝ) ^ (d + 1) * ‖w‖ ^ (d + 1)) * ((1 / 2 : ℝ) / ‖circlePt (1 / 2) θ - w‖))
          ≤ ‖F (circlePt (1 / 2) θ)‖ * ((2 : ℝ) ^ (d + 2) * ‖w‖ ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = ((2 : ℝ) ^ (d + 2) * ‖w‖ ^ (d + 1)) * ‖F (circlePt (1 / 2) θ)‖ := mul_comm _ _
  have hrem_cont :
      Continuous (fun θ : ℝ =>
        ‖F (circlePt (1 / 2) θ) *
          ((w / circlePt (1 / 2) θ) ^ (d + 1) *
            (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)))‖) :=
    (hF_cont.mul
      (((continuous_const.div (continuous_circlePt (1 / 2)) hpt_ne).pow (d + 1)).mul
        ((continuous_circlePt (1 / 2)).div
          ((continuous_circlePt (1 / 2)).sub continuous_const) hsub_ne))).norm
  have hint_mono :=
    intervalIntegral.integral_mono (μ := MeasureTheory.volume) h2pi.le
      (hrem_cont.intervalIntegrable _ _)
      ((continuous_const.mul hF_cont.norm).intervalIntegrable _ _) hpt_bound
  dsimp only [Pi.mul_apply] at hint_mono
  rw [intervalIntegral.integral_const_mul] at hint_mono
  calc
    1 / (2 * Real.pi) *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (circlePt (1 / 2) θ) *
            ((w / circlePt (1 / 2) θ) ^ (d + 1) *
              (circlePt (1 / 2) θ / (circlePt (1 / 2) θ - w)))‖
        ≤ 1 / (2 * Real.pi) * (((2 : ℝ) ^ (d + 2) * ‖w‖ ^ (d + 1)) * I_norm) :=
          mul_le_mul_of_nonneg_left (hnorm_int.trans hint_mono) (by positivity)
    _ = C * ‖w‖ ^ (d + 1) := by dsimp [C]; ring

/-- Order-`d` truncation invariance: replacing `F(ω(z))` by its degree-`d` Taylor polynomial
`∑_{k=0}^d taylorCoeff F k * (ω z)^k` leaves `taylorCoeff ((F ∘ ω) * g) d` unchanged whenever
`ω(0) = 0`, `‖ω(z)‖ < 1`, and `‖g(z)‖ ≤ 1` on `𝔻`. -/
theorem taylorCoeff_comp_eq_trunc
    {F ω g : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_lt : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ < 1)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ 1) (d : ℕ) :
    taylorCoeff (fun z => F (ω z) * g z) d =
      taylorCoeff (fun z => (∑ k ∈ Finset.range (d + 1), taylorCoeff F k * (ω z) ^ k) * g z) d := by
  have hmaps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact hω_lt z hz
  have hFω_diff : DifferentiableOn ℂ (fun z => F (ω z)) (Metric.ball 0 1) :=
    hF_diff.comp hω_diff hmaps
  have hlhs_diff : DifferentiableOn ℂ (fun z => F (ω z) * g z) (Metric.ball 0 1) := by
    have he : (fun z => F (ω z) * g z) = (fun z => F (ω z)) * g := rfl
    rw [he]; exact hFω_diff.mul hg_diff
  have hpoly_diff :
      DifferentiableOn ℂ (fun z => ∑ k ∈ Finset.range (d + 1), taylorCoeff F k * (ω z) ^ k)
        (Metric.ball 0 1) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    have he : (fun z => taylorCoeff F k * (ω z) ^ k) = (fun _ => taylorCoeff F k) * (ω ^ k) := rfl
    rw [he]; exact (differentiableOn_const _).mul (hω_diff.pow k)
  have hrhs_diff :
      DifferentiableOn ℂ
        (fun z => (∑ k ∈ Finset.range (d + 1), taylorCoeff F k * (ω z) ^ k) * g z)
        (Metric.ball 0 1) := by
    have he : (fun z => (∑ k ∈ Finset.range (d + 1), taylorCoeff F k * (ω z) ^ k) * g z) =
        (fun z => ∑ k ∈ Finset.range (d + 1), taylorCoeff F k * (ω z) ^ k) * g := rfl
    rw [he]; exact hpoly_diff.mul hg_diff
  obtain ⟨CF, hCF0, hCF⟩ := taylor_truncation_remainder_ball hF_diff d
  obtain ⟨Lω, δω, hLω0, hδω0, hδω1, hlip⟩ := exists_lipschitz_zero_of_holomorphic hω_diff hω0
  let δ : ℝ := min δω (1 / (4 * (Lω + 1)))
  have hδ0 : 0 < δ := lt_min hδω0 (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) hδω1
  have hdiff_zero :
      taylorCoeff
        (fun z => F (ω z) * g z -
          (∑ k ∈ Finset.range (d + 1), taylorCoeff F k * (ω z) ^ k) * g z) d = 0 := by
    refine taylorCoeff_eq_zero_of_norm_le_pow zero_lt_one (hlhs_diff.sub hrhs_diff)
      (C := CF * Lω ^ (d + 1)) (δ := δ) (by positivity) hδ0 hδ1 ?_ (Nat.lt_succ_self d)
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hz hδ1
    have hω_lip : ‖ω z‖ ≤ Lω * ‖z‖ := hlip z (le_trans hz (min_le_left _ _))
    have hω_quarter : ‖ω z‖ ≤ 1 / 4 := by
      have hz_le : ‖z‖ ≤ 1 / (4 * (Lω + 1)) := le_trans hz (min_le_right _ _)
      calc
        ‖ω z‖ ≤ Lω * ‖z‖ := hω_lip
        _ ≤ (Lω + 1) * (1 / (4 * (Lω + 1))) :=
          mul_le_mul (by linarith) hz_le (norm_nonneg z) (by positivity)
        _ = 1 / 4 := by field_simp [show (Lω + 1 : ℝ) ≠ 0 by positivity]
    change ‖F (ω z) * g z - (∑ k ∈ Finset.range (d + 1), taylorCoeff F k * (ω z) ^ k) * g z‖ ≤
      CF * Lω ^ (d + 1) * ‖z‖ ^ (d + 1)
    rw [← sub_mul, norm_mul]
    have hrem := hCF (ω z) hω_quarter
    have hgz : ‖g z‖ ≤ 1 := hg_le z hz_ball
    have hpow : ‖ω z‖ ^ (d + 1) ≤ (Lω * ‖z‖) ^ (d + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hω_lip (d + 1)
    calc
      ‖F (ω z) - ∑ k ∈ Finset.range (d + 1), taylorCoeff F k * (ω z) ^ k‖ * ‖g z‖
          ≤ (CF * ‖ω z‖ ^ (d + 1)) * 1 :=
            mul_le_mul hrem hgz (norm_nonneg _) (by positivity)
      _ ≤ CF * (Lω * ‖z‖) ^ (d + 1) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hpow hCF0
      _ = CF * Lω ^ (d + 1) * ‖z‖ ^ (d + 1) := by rw [mul_pow]; ring
  have hsub := taylorCoeff_sub_of_ball zero_lt_one hlhs_diff hrhs_diff d
  rw [hdiff_zero] at hsub
  exact sub_eq_zero.mp hsub.symm

/-- Cayley transform `ω(z) = (p(z) - t) / (p(z) + t)` of a Herglotz function `p` with `p(0) = t > 0`. -/
noncomputable def cayleyOfHerglotz (t : ℝ) (p : ℂ → ℂ) (z : ℂ) : ℂ :=
  (p z - (t : ℂ)) / (p z + (t : ℂ))

lemma cayleyOfHerglotz_props
    {t : ℝ} (ht : 0 < t) {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = (t : ℂ))
    (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re) :
    DifferentiableOn ℂ (cayleyOfHerglotz t p) (Metric.ball 0 1) ∧
      cayleyOfHerglotz t p 0 = 0 ∧
      (∀ z ∈ Metric.ball 0 1, ‖cayleyOfHerglotz t p z‖ < 1) := by
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z + (t : ℂ) ≠ 0 := by
    intro z hz h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [hp_re z hz]
  refine ⟨?_, ?_, ?_⟩
  · unfold cayleyOfHerglotz
    exact (hp_diff.sub (differentiableOn_const _)).div
      (hp_diff.add (differentiableOn_const _)) hden_ne
  · simp [cayleyOfHerglotz, hp0]
  · intro z hz
    unfold cayleyOfHerglotz
    have hpos_den : 0 < ‖p z + (t : ℂ)‖ := norm_pos_iff.mpr (hden_ne z hz)
    rw [norm_div, div_lt_one hpos_den]
    have hsq_lt : ‖p z - (t : ℂ)‖ ^ 2 < ‖p z + (t : ℂ)‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [hp_re z hz]
    nlinarith [norm_nonneg (p z - (t : ℂ)), norm_nonneg (p z + (t : ℂ))]

/-- **Master 1D Herglotz Exponential Polynomial-Completion Upper Bound (Xie Section 5.2 eq. (19))**:
For any holomorphic `p : 𝔻 → ℂ` with `p(0) = t > 0` and `(p z).re > 0`, and any real factor
arrays `L, M : Fin r → Fin 9 → ℝ`,
`‖taylorCoeff (exp (-p)) 8‖ ≤ ∑_{s, i} (L_{s,i}^2 + M_{s,i}^2) + √(∑_{k=1}^8 (e^{-t} P_k(t) - D_k)^2)`. -/
theorem herglotz_exp_eighth_poly_comp_le
    {t : ℝ} (ht : 0 < t) {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = (t : ℂ))
    (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re)
    {r : ℕ} (L M : Fin r → Fin 9 → ℝ) :
    ‖taylorCoeff (fun z => Complex.exp (-p z)) 8‖ ≤
      (∑ s : Fin r, ∑ i : Fin 9, ((L s i) ^ 2 + (M s i) ^ 2)) +
        Real.sqrt (∑ k ∈ Finset.Icc 1 8, (Real.exp (-t) * pPoly k t - sqDiffCoeff L M k) ^ 2) := by
  obtain ⟨hω_diff, hω0, hω_lt⟩ := cayleyOfHerglotz_props ht hp_diff hp0 hp_re
  let ω := cayleyOfHerglotz t p
  have heq_ball :
      Set.EqOn (fun z => Complex.exp (-p z))
        (fun z => ((Real.exp (-t) : ℂ) * laguerreGen 0 t (ω z)) * 1) (Metric.ball 0 1) := by
    intro z hz
    have hden : p z + (t : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith [hp_re z hz]
    have h1sub : 1 - ω z ≠ 0 := one_sub_ne_zero_of_mem_ball (by
      rw [Metric.mem_ball, dist_zero_right]; exact hω_lt z hz)
    dsimp [ω, cayleyOfHerglotz, laguerreGen]
    rw [pow_zero, one_mul, mul_one, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
    congr 1
    have h1 : 1 - (p z - (t : ℂ)) / (p z + (t : ℂ)) = (2 * (t : ℂ)) / (p z + (t : ℂ)) := by
      field_simp [hden]; ring
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [h1]
    push_cast
    field_simp [hden, ht_ne]
    ring
  rw [taylorCoeff_eq_of_eqOn_ball heq_ball 8]
  let F : ℂ → ℂ := fun w => (Real.exp (-t) : ℂ) * laguerreGen 0 t w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (differentiableOn_const _).mul (differentiableOn_laguerreGen 0 t)
  have hcomp := taylorCoeff_comp_eq_trunc hF_diff hω_diff hω0 hω_lt
    (differentiableOn_const (1 : ℂ)) (fun _ _ => by simp) 8
  change ‖taylorCoeff (fun z => F (ω z) * 1) 8‖ ≤ _
  rw [hcomp]
  have hF_tc : ∀ k : ℕ, taylorCoeff F k = ((Real.exp (-t) * pPoly k t : ℝ) : ℂ) := by
    intro k
    dsimp [F]
    rw [taylorCoeff_const_mul_of_ball _ zero_lt_one (differentiableOn_laguerreGen 0 t) k,
      taylorCoeff_laguerreGen 0 k t]
    simp [dPoly]
  simp_rw [hF_tc, mul_one]
  exact poly_completion_one_bound hω_diff hω0 (fun z hz => (hω_lt z hz).le)
    (fun k => Real.exp (-t) * pPoly k t) L M

/-- Free `B_0(t)` corollary (`r = 0` in `herglotz_exp_eighth_poly_comp_le`):
`‖taylorCoeff (exp (-p)) 8‖ ≤ √(bL2Sq 0 8 t)`. -/
theorem herglotz_exp_eighth_le_bL2
    {t : ℝ} (ht : 0 < t) {p : ℂ → ℂ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = (t : ℂ))
    (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re) :
    ‖taylorCoeff (fun z => Complex.exp (-p z)) 8‖ ≤ Real.sqrt (bL2Sq 0 8 t) := by
  have hb := herglotz_exp_eighth_poly_comp_le ht hp_diff hp0 hp_re
    (r := 0) Fin.elim0 Fin.elim0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, sqDiffCoeff, sub_zero] at hb
  refine hb.trans (Real.sqrt_le_sqrt ?_)
  unfold bL2Sq
  have hsub : Finset.Icc 1 8 ⊆ Finset.range 9 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  simp only [dPoly]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- **Master 1D Herglotz Derivative Polynomial-Completion Upper Bound (Xie Lemma 5.1 & Section 6.1)**:
For `x > 0`, `h : 𝔻 → ℂ` holomorphic with `h(0) = 1` and `(h z).re > 0`, `g : 𝔻 → ℂ` holomorphic
with `‖g(z)‖ ≤ 1`, and any real factor arrays `L, M : Fin r → Fin 9 → ℝ`,
`‖taylorCoeff ((-h)^l * exp(-x h) * g) 8‖ ≤ ∑_{s, i} (L_{s,i}^2 + M_{s,i}^2) + √(∑_{k=0}^8 (e^{-x} d_{k,l}(x) - D_k)^2)`. -/
theorem herglotz_deriv_mul_eighth_poly_comp_le
    (x : ℝ) (l : ℕ) {h g : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh0 : h 0 = 1)
    (hh_re : ∀ z ∈ Metric.ball 0 1, 0 < (h z).re)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ 1)
    {r : ℕ} (L M : Fin r → Fin 9 → ℝ) :
    ‖taylorCoeff (fun z => (-h z) ^ l * Complex.exp (-(x : ℂ) * h z) * g z) 8‖ ≤
      (∑ s : Fin r, ∑ i : Fin 9, ((L s i) ^ 2 + (M s i) ^ 2)) +
        Real.sqrt (∑ k ∈ Finset.range 9, (Real.exp (-x) * dPoly l k x - sqDiffCoeff L M k) ^ 2) := by
  have hh0' : h 0 = ((1 : ℝ) : ℂ) := by simpa using hh0
  obtain ⟨hω_diff, hω0, hω_lt⟩ := cayleyOfHerglotz_props zero_lt_one hh_diff hh0' hh_re
  let ω := cayleyOfHerglotz 1 h
  have heq_ball :
      Set.EqOn (fun z => (-h z) ^ l * Complex.exp (-(x : ℂ) * h z) * g z)
        (fun z => ((Real.exp (-x) : ℂ) * laguerreGen l x (ω z)) * g z) (Metric.ball 0 1) := by
    intro z hz
    have hden : h z + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith [hh_re z hz]
    dsimp [ω, cayleyOfHerglotz, laguerreGen]
    have h1 : 1 - (h z - 1) / (h z + 1) = (2 : ℂ) / (h z + 1) := by
      field_simp [hden]; ring
    have h2 : -(1 + (h z - 1) / (h z + 1)) / (1 - (h z - 1) / (h z + 1)) = -h z := by
      rw [h1]; field_simp [hden]; ring
    have h3 : -((2 * x : ℝ) : ℂ) * ((h z - 1) / (h z + 1)) / (1 - (h z - 1) / (h z + 1)) =
        -(x : ℂ) * h z + (x : ℂ) := by
      rw [h1]; push_cast; field_simp [hden]; ring
    rw [h2, h3, Complex.ofReal_exp, Complex.ofReal_neg]
    have hexp_split :
        Complex.exp (-(x : ℂ)) * ((-h z) ^ l * Complex.exp (-(x : ℂ) * h z + (x : ℂ))) =
          (-h z) ^ l * Complex.exp (-(x : ℂ) * h z) := by
      calc
        Complex.exp (-(x : ℂ)) * ((-h z) ^ l * Complex.exp (-(x : ℂ) * h z + (x : ℂ)))
            = (-h z) ^ l * (Complex.exp (-(x : ℂ)) * Complex.exp (-(x : ℂ) * h z + (x : ℂ))) := by ring
        _ = (-h z) ^ l * Complex.exp (-(x : ℂ) + (-(x : ℂ) * h z + (x : ℂ))) := by
              rw [← Complex.exp_add]
        _ = (-h z) ^ l * Complex.exp (-(x : ℂ) * h z) := by congr 2; ring
    rw [hexp_split]
  rw [taylorCoeff_eq_of_eqOn_ball heq_ball 8]
  let F : ℂ → ℂ := fun w => (Real.exp (-x) : ℂ) * laguerreGen l x w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (differentiableOn_const _).mul (differentiableOn_laguerreGen l x)
  have hcomp := taylorCoeff_comp_eq_trunc hF_diff hω_diff hω0 hω_lt hg_diff hg_le 8
  change ‖taylorCoeff (fun z => F (ω z) * g z) 8‖ ≤ _
  rw [hcomp]
  have hF_tc : ∀ k : ℕ, taylorCoeff F k = ((Real.exp (-x) * dPoly l k x : ℝ) : ℂ) := by
    intro k
    dsimp [F]
    rw [taylorCoeff_const_mul_of_ball _ zero_lt_one (differentiableOn_laguerreGen l x) k,
      taylorCoeff_laguerreGen l k x]
    push_cast; rfl
  simp_rw [hF_tc]
  exact poly_completion_mul_bound hω_diff hω0 (fun z hz => (hω_lt z hz).le) hg_diff hg_le
    (fun k => Real.exp (-x) * dPoly l k x) L M

end TruthMines.KrzyzEighthExact
