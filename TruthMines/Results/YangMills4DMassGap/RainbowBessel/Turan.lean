module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Analytic

/-!
# Integer-order modified Bessel Turán inequality

For positive integer order, the derivative of (x I_{n+1}(x)/I_n(x))
is strictly between zero and one on the positive real axis, with its
removable extension having derivative zero at the origin. This is the
integer-order case of the inequality in Yang and Tian, *Convexity of
ratios of the modified Bessel functions of the first kind with applications*
(2022), Eq. (4.3) and Section 4.2, equivalently the Turán inequality there
attributed to Baricz, arXiv:1202.4853, Eqs. (3.5)–(3.6).
The derivative agrees with Yang–Tian's shifted ratio because the three-term recurrence gives
`x I_(m−1)/I_m = x I_(m+1)/I_m + 2m`. We use the existing integer-order
Bessel integral and its actual moment recurrences; no special-function
inequality is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RainbowBessel

open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

noncomputable section

open _root_.MeasureTheory Set Filter Topology

private def diffMoment (n k : ℕ) (x : ℝ) : ℝ :=
  angularMoment n k x - angularMoment n (k+1) x

private theorem diffMoment_pos (n : ℕ) (x : ℝ) : 0 < diffMoment n 0 x := by
  exact sub_pos.mpr (angularMoment_first_lt_zeroth n x)

private theorem hasDerivAt_diffMoment (n k : ℕ) (x : ℝ) :
    HasDerivAt (diffMoment n k) (diffMoment n (k+1) x) x :=
  (hasDerivAt_angularMoment n k x).sub (hasDerivAt_angularMoment n (k+1) x)

private theorem diffMoment_sum_eq (n : ℕ) (x : ℝ) :
    diffMoment n 0 x + diffMoment n 1 x = angularMoment (n+1) 0 x := by
  unfold diffMoment
  linarith [angularMoment_sq_add_succ n x]

private theorem diffMoment_sum_deriv_eq (n : ℕ) (x : ℝ) :
    diffMoment n 1 x + diffMoment n 2 x = angularMoment (n+1) 1 x := by
  have h := (hasDerivAt_diffMoment n 0 x).add (hasDerivAt_diffMoment n 1 x)
  have he : (fun t => diffMoment n 0 t + diffMoment n 1 t) =
      angularMoment (n+1) 0 := funext (diffMoment_sum_eq n)
  change HasDerivAt (fun t => diffMoment n 0 t+diffMoment n 1 t) _ x at h
  rw [he] at h
  exact h.unique (hasDerivAt_angularMoment (n+1) 0 x)

private theorem diffMoment_integral (n k : ℕ) (x : ℝ) :
    diffMoment n k x =
      ∫ θ in (0 : ℝ)..Real.pi,
        angularWeight n x θ * (1 - Real.cos θ) * Real.cos θ ^ k := by
  unfold diffMoment angularMoment
  rw [← intervalIntegral.integral_sub
    ((continuous_momentIntegrand n k x).intervalIntegrable _ _)
    ((continuous_momentIntegrand n (k+1) x).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [pow_succ]
  ring

/-- Strict variance for the tilted angular measure with additional
nonnegative weight (1-\cos\theta). -/
private theorem diffMoment_variance_pos (n : ℕ) (x t : ℝ) :
    0 < diffMoment n 2 x - 2*t*diffMoment n 1 x + t^2 * diffMoment n 0 x := by
  let W (θ : ℝ) := angularWeight n x θ * (1 - Real.cos θ)
  let a (θ : ℝ) := W θ * Real.cos θ ^ (2 : ℕ)
  let b (θ : ℝ) := (2*t) * (W θ * Real.cos θ ^ (1 : ℕ))
  let c (θ : ℝ) := t^2 * (W θ * Real.cos θ ^ (0 : ℕ))
  have hW : Continuous W :=
    (continuous_angularWeight n x).mul (continuous_const.sub Real.continuous_cos)
  have ha : Continuous a := hW.mul (Real.continuous_cos.pow _)
  have hb : Continuous b := (hW.mul (Real.continuous_cos.pow _)).const_mul _
  have hc : Continuous c := (hW.mul (Real.continuous_cos.pow _)).const_mul _
  have he : (∫ θ in (0 : ℝ)..Real.pi, W θ * (Real.cos θ - t)^2) =
      ∫ θ in (0 : ℝ)..Real.pi, a θ - b θ + c θ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [a,b,c,pow_zero,pow_one,mul_one]
    ring
  have hp : 0 < ∫ θ in (0 : ℝ)..Real.pi, W θ * (Real.cos θ - t)^2 := by
    apply intervalIntegral.integral_pos Real.pi_pos
      (hW.mul ((Real.continuous_cos.sub continuous_const).pow _)).continuousOn
    · intro θ _
      exact mul_nonneg
        (mul_nonneg (angularWeight_nonneg n x θ) (sub_nonneg.mpr (Real.cos_le_one θ)))
        (sq_nonneg _)
    · by_cases ht : t = 0
      · refine ⟨Real.pi/3, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
        have hsin : 0 < Real.sin (Real.pi/3) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        subst t
        change 0 < angularWeight n x (Real.pi/3) * (1-Real.cos (Real.pi/3)) *
          (Real.cos (Real.pi/3)-0)^2
        unfold angularWeight
        rw [Real.cos_pi_div_three]
        positivity
      · refine ⟨Real.pi/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
        simpa [W, angularWeight, Real.sin_pi_div_two, Real.cos_pi_div_two]
          using (sq_pos_of_ne_zero (neg_ne_zero.mpr ht))
  rw [he] at hp
  change 0 < ∫ θ in (0 : ℝ)..Real.pi, (a - b) θ + c θ at hp
  rw [intervalIntegral.integral_add ((ha.sub hb).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)] at hp
  simp only [Pi.sub_apply] at hp
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _)] at hp
  simpa only [a,b,c,W,intervalIntegral.integral_const_mul,← diffMoment_integral] using hp

private theorem diffMoment_determinant_pos (n : ℕ) (x : ℝ) :
    0 < diffMoment n 2 x * diffMoment n 0 x - (diffMoment n 1 x)^2 := by
  have h0 := diffMoment_pos n x
  have hp := diffMoment_variance_pos n x (diffMoment n 1 x / diffMoment n 0 x)
  have he : (diffMoment n 2 x * diffMoment n 0 x - (diffMoment n 1 x)^2) /
      diffMoment n 0 x =
      diffMoment n 2 x - 2*(diffMoment n 1 x / diffMoment n 0 x)*diffMoment n 1 x +
        (diffMoment n 1 x / diffMoment n 0 x)^2 * diffMoment n 0 x := by
    field_simp [h0.ne']
    ring
  exact (div_pos_iff_of_pos_right h0).mp (by rw [he]; exact hp)

private theorem weighted_ratio_identity (n : ℕ) (x : ℝ) :
    x * (1 - adjacentRatio (n+1) x) =
      2 * ((n+1 : ℕ) : ℝ) -
        (2 * (n : ℝ) + 1) * (diffMoment n 0 x / angularMoment (n+1) 0 x) := by
  have h1 := angularMoment_first_recurrence n x
  have h2 := angularMoment_second_recurrence n x
  unfold diffMoment adjacentRatio
  field_simp [(angularMoment_zero_pos (n+1) x).ne']
  nlinarith only [h1,h2]

private theorem hasDerivAt_weighted_ratio (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => diffMoment n 0 t / angularMoment (n+1) 0 t)
      ((diffMoment n 1 x * angularMoment (n+1) 0 x -
        diffMoment n 0 x * angularMoment (n+1) 1 x) /
        (angularMoment (n+1) 0 x)^2) x :=
  (hasDerivAt_diffMoment n 0 x).div (hasDerivAt_angularMoment (n+1) 0 x)
    (angularMoment_zero_pos (n+1) x).ne'

private theorem weighted_ratio_derivative_neg (n : ℕ) (x : ℝ) :
    deriv (fun t => diffMoment n 0 t / angularMoment (n+1) 0 t) x < 0 := by
  rw [(hasDerivAt_weighted_ratio n x).deriv]
  apply div_neg_of_neg_of_pos
  · rw [← diffMoment_sum_eq n x, ← diffMoment_sum_deriv_eq n x]
    nlinarith only [diffMoment_determinant_pos n x]
  · exact sq_pos_of_pos (angularMoment_zero_pos (n+1) x)

/-- The analytic extension of the adjacent Bessel ratio is differentiable
through the origin. -/
theorem hasDerivAt_adjacentRatio (n : ℕ) (x : ℝ) :
    HasDerivAt (adjacentRatio n)
      ((angularMoment n 2 x * angularMoment n 0 x - (angularMoment n 1 x)^2) /
        (angularMoment n 0 x)^2) x := by
  unfold adjacentRatio
  change HasDerivAt (angularMoment n 1 / angularMoment n 0) _ x
  simpa only [Nat.reduceAdd,pow_two] using
    (hasDerivAt_angularMoment n 1 x).div (hasDerivAt_angularMoment n 0 x)
      (angularMoment_zero_pos n x).ne'

theorem deriv_adjacentRatio_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ deriv (adjacentRatio n) x := by
  rw [(hasDerivAt_adjacentRatio n x).deriv]
  apply div_nonneg _ (sq_nonneg _)
  let t := adjacentRatio n x
  have hp : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, angularWeight n x θ * (Real.cos θ - t)^2 :=
    intervalIntegral.integral_nonneg Real.pi_pos.le
      (fun θ _ => mul_nonneg (angularWeight_nonneg n x θ) (sq_nonneg _))
  rw [angularMoment_variance_identity] at hp
  have hm := angularMoment_zero_pos n x
  have he : (angularMoment n 2 x * angularMoment n 0 x - (angularMoment n 1 x)^2) /
      angularMoment n 0 x =
      angularMoment n 2 x - 2*t*angularMoment n 1 x + t^2*angularMoment n 0 x := by
    dsimp [t,adjacentRatio]
    field_simp [hm.ne']
    ring
  have hq : 0 ≤ (angularMoment n 2 x * angularMoment n 0 x - (angularMoment n 1 x)^2) /
      angularMoment n 0 x := by rw [he]; exact hp
  have hh := mul_nonneg hq hm.le
  rwa [div_mul_cancel₀ _ hm.ne'] at hh

/-- Positive integer order: the derivative of (x I_{n+2}(x)/I_{n+1}(x)),
using its regular extension to zero, is nonnegative and strictly less
than one at every nonnegative argument. -/
theorem deriv_mul_adjacentRatio_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ deriv (fun t => t * adjacentRatio (n+1) t) x ∧
    deriv (fun t => t * adjacentRatio (n+1) t) x < 1 := by
  have ha := hasDerivAt_adjacentRatio (n+1) x
  have hp := (hasDerivAt_id' x).mul ha
  change HasDerivAt (fun t=>t*adjacentRatio (n+1) t) _ x at hp
  have he : deriv (fun t => t * adjacentRatio (n+1) t) x =
      adjacentRatio (n+1) x + x * deriv (adjacentRatio (n+1)) x := by
    rw [hp.deriv, ha.deriv]
    ring
  constructor
  · rw [he]
    exact add_nonneg (adjacentRatio_nonneg _ hx)
      (mul_nonneg hx (deriv_adjacentRatio_nonneg _ _))
  · have hL := (hasDerivAt_id' x).sub hp
    have hR := (hasDerivAt_weighted_ratio n x).const_mul (2 * (n : ℝ) + 1)
    have hR := (hasDerivAt_const x (2 * ((n+1 : ℕ) : ℝ))).sub hR
    have hf : (fun t => t - t * adjacentRatio (n+1) t) =
        (fun t => 2 * ((n+1 : ℕ) : ℝ) -
          (2 * (n : ℝ) + 1) * (diffMoment n 0 t / angularMoment (n+1) 0 t)) := by
      funext t
      rw [← weighted_ratio_identity n t]
      ring
    change HasDerivAt (fun t=>t-t*adjacentRatio (n+1) t) _ x at hL
    change HasDerivAt (fun t=>2*((n+1:ℕ):ℝ)-(2*(n:ℝ)+1)*
      (diffMoment n 0 t/angularMoment (n+1) 0 t)) _ x at hR
    rw [hf] at hL
    have hd := hL.unique hR
    have hneg := weighted_ratio_derivative_neg n x
    rw [(hasDerivAt_weighted_ratio n x).deriv] at hneg
    have hc : 0 < 2 * (n : ℝ) + 1 := by positivity
    rw [hp.deriv]
    linarith [mul_neg_of_pos_of_neg hc hneg]

/-- The derivative has a strict lower bound on the positive axis. -/
theorem deriv_mul_adjacentRatio_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun t => t * adjacentRatio (n+1) t) x := by
  have ha := hasDerivAt_adjacentRatio (n+1) x
  have hp : HasDerivAt (fun t => t * adjacentRatio (n+1) t)
      (1 * adjacentRatio (n+1) x + x * _) x :=
    (hasDerivAt_id' x).mul ha
  rw [hp.deriv, ← ha.deriv,one_mul]
  exact add_pos_of_pos_of_nonneg (adjacentRatio_pos _ hx)
    (mul_nonneg hx.le (deriv_adjacentRatio_nonneg _ _))

/-- The regular extension has derivative zero at the origin. -/
theorem deriv_mul_adjacentRatio_zero (n : ℕ) :
    deriv (fun t => t * adjacentRatio (n+1) t) 0 = 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_adjacentRatio (n+1) 0)
  change HasDerivAt (fun t=>t*adjacentRatio (n+1) t) _ 0 at h
  simpa using h.deriv

/-- The actual integer-order adjacent ratio in the Bessel integral
convention, on the positive axis. -/
theorem adjacentRatio_eq_bessel_div (n : ℕ) {x : ℝ} (hx : 0 < x) :
    adjacentRatio n x = modifiedBesselI (n+1) x / modifiedBesselI n x := by
  exact (eq_div_iff (modifiedBesselI_pos n hx).ne').mpr
    (modifiedBesselI_succ_eq_adjacent n hx).symm

/-- The standard Turán upper and lower bounds at every positive argument
for every positive integer order (Baricz, arXiv:1202.4853, Eq. (3.5), as cited in
Yang–Tian, Section 4.2). -/
theorem modifiedBesselI_turan_bounds (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (modifiedBesselI (n+1) x)^2 -
      modifiedBesselI n x * modifiedBesselI (n+2) x ∧
    (modifiedBesselI (n+1) x)^2 -
      modifiedBesselI n x * modifiedBesselI (n+2) x <
      (modifiedBesselI (n+1) x)^2 / x := by
  let a := adjacentRatio (n+1) x
  let d := deriv (fun t => t * adjacentRatio (n+1) t) x
  have hM := angularMoment_zero_pos (n+1) x
  have hD := hasDerivAt_adjacentRatio (n+1) x
  have hprod := (hasDerivAt_id' x).mul hD
  change HasDerivAt (fun t=>t*adjacentRatio (n+1) t) _ x at hprod
  have hR := angularMoment_first_recurrence (n+1) x
  have hS := angularMoment_sq_add_succ (n+1) x
  have he : d = x * (1 - a^2) - 2 * ((n+1 : ℕ) : ℝ) * a := by
    dsimp [d,a]
    rw [hprod.deriv]
    unfold adjacentRatio
    field_simp [hM.ne']
    push_cast at *
    linear_combination angularMoment (n+1) 0 x * hR +
      x * angularMoment (n+1) 0 x * hS
  have hdpos : 0 < d := deriv_mul_adjacentRatio_pos n hx
  have hdlt := (deriv_mul_adjacentRatio_bounds n hx.le).2
  have hI := modifiedBesselI_pos (n+1) hx
  have hrec := modifiedBesselI_three_term n x
  have hquot : a = modifiedBesselI (n+2) x / modifiedBesselI (n+1) x :=
    adjacentRatio_eq_bessel_div (n+1) hx
  have hdEq : d = x * ((modifiedBesselI (n+1) x)^2 -
      modifiedBesselI n x * modifiedBesselI (n+2) x) / (modifiedBesselI (n+1) x)^2 := by
    rw [he,hquot]
    field_simp [hI.ne']
    linear_combination (modifiedBesselI (n+2) x) * hrec
  have hi2 := sq_pos_of_pos hI
  rw [hdEq] at hdpos
  change d < 1 at hdlt
  rw [hdEq] at hdlt
  constructor
  · exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hi2).mp hdpos) hx.le
  · apply (lt_div_iff₀ hx).2
    simpa [mul_comm] using (div_lt_iff₀ hi2).mp hdlt

end
end TruthMines.Results.YangMills4DMassGap.RainbowBessel
