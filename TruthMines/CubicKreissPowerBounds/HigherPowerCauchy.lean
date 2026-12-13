import Mathlib.Analysis.Complex.CauchyIntegral
import TruthMines.CubicKreissPowerBounds.Defs

/-!
# All-Dimension Higher-Power Cauchy and Hilbert Möbius–Cauchy Kreiss Bounds

Derivative-free circle-integral proofs of the sharp all-dimension higher-power bounds for
Kreiss-bounded operators (`1 ≤ K`, `1 ≤ k`):

- **Banach higher-power Cauchy theorem (`norm_pow_le_cauchy_banach`)**: on every complex Banach
  space `E`,
  `‖A ^ k‖ ≤ ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K`,
  giving at `k = 2` the sharp second-power bound `‖A ^ 2‖ ≤ (27 / 4) * K`.
- **Hilbert higher-power Möbius–Cauchy theorem (`norm_pow_le_mobius_cauchy_hilbert`)**: on every
  complex Hilbert space `H`,
  `‖A ^ k‖ ≤ ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * (1 - 1 / (((k + 1 : ℝ) * K) ^ 2)) ^ k * K`,
  which is strictly less than `((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K` for every `1 ≤ K`
  (including `K = 1`), giving `‖A ^ 2‖ < (27 / 4) * K`.
-/

set_option autoImplicit false

open scoped BigOperators InnerProductSpace Real
open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section AlgebraicCircleIntegral

/-- Finite geometric telescoping in any ring: `(∑_{j < k + 1} B ^ j) * (1 - B) = 1 - B ^ (k + 1)`. -/
private theorem geom_sum_mul_one_sub {R : Type*} [Ring R] (B : R) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), B ^ j) * (1 - B) = 1 - B ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    simp only [mul_sub, mul_one, ← pow_succ]
    abel

/-- If `1 - B` is a unit, then `(1 - B)⁻¹ʳ = ∑_{j = 0}^k B ^ j + B ^ (k + 1) * (1 - B)⁻¹ʳ`. -/
private theorem ringInverse_one_sub_eq_sum_add {R : Type*} [Ring R] {B : R}
    (hu : IsUnit (1 - B)) (k : ℕ) :
    Ring.inverse (1 - B) =
      (∑ j ∈ Finset.range (k + 1), B ^ j) + B ^ (k + 1) * Ring.inverse (1 - B) := by
  have hmul := congrArg (· * Ring.inverse (1 - B)) (geom_sum_mul_one_sub B k)
  rw [mul_assoc, Ring.mul_inverse_cancel (1 - B) hu, mul_one, sub_mul, one_mul] at hmul
  rw [hmul]
  abel

private theorem algebra_smul_pow {R : Type*} [Ring R] [Algebra ℂ R]
    (w : ℂ) (T : R) (n : ℕ) : (w • T) ^ n = (w ^ n) • (T ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, map_mul]
    have hcomm := Algebra.commutes w (T ^ n)
    calc algebraMap ℂ R (w ^ n) * T ^ n * (algebraMap ℂ R w * T)
        = algebraMap ℂ R (w ^ n) * (T ^ n * algebraMap ℂ R w) * T := by simp [mul_assoc]
      _ = algebraMap ℂ R (w ^ n) * (algebraMap ℂ R w * T ^ n) * T := by rw [hcomm]
      _ = (algebraMap ℂ R (w ^ n) * algebraMap ℂ R w) * (T ^ n * T) := by simp [mul_assoc]

/-- Circle-integral extraction of `T ^ k` from `w ↦ (1 - w • T)⁻¹ʳ` when `1 - w • T` is a unit on
the closed unit disk `‖w‖ ≤ 1`. Uses no `iteratedDeriv` or power-series machinery. -/
theorem pow_eq_circleIntegral_ringInverse_one_sub_smul
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (T : R) (hunit : ∀ w : ℂ, ‖w‖ ≤ 1 → IsUnit (1 - w • T)) (k : ℕ) :
    (2 * ↑π * Complex.I)⁻¹ •
        (∮ w in C((0 : ℂ), 1), ((w ^ (k + 1))⁻¹ : ℂ) • Ring.inverse (1 - w • T)) =
      T ^ k := by
  let f : ℂ → R := fun w => Ring.inverse (1 - w • T)
  have hf_diff : ∀ w : ℂ, ‖w‖ ≤ 1 → DifferentiableAt ℂ f w := fun w hw =>
    TruthMines.Core.differentiableAt_ringInverse_one_sub_smul T (hunit w hw)
  have hf_cont_ball : ContinuousOn f (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact (hf_diff w hw).continuousAt.continuousWithinAt
  have htail_zero : (∮ w in C((0 : ℂ), 1), T ^ (k + 1) * f w) = 0 := by
    have hcont : ContinuousOn (fun w => T ^ (k + 1) * f w) (Metric.closedBall (0 : ℂ) 1) :=
      continuousOn_const.mul hf_cont_ball
    have hdiff : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ (∅ : Set ℂ),
        DifferentiableAt ℂ (fun z => T ^ (k + 1) * f z) w := by
      intro w hw
      have hwle : ‖w‖ ≤ 1 := by
        have hlt : w ∈ Metric.ball (0 : ℂ) 1 := hw.1
        rw [Metric.mem_ball, dist_zero_right] at hlt
        exact hlt.le
      exact (hf_diff w hwle).const_mul (T ^ (k + 1))
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      zero_le_one Set.countable_empty hcont hdiff
  have hsum_int : ∀ m : ℕ, m ≤ k + 1 →
      CircleIntegrable (fun w : ℂ => ∑ j ∈ Finset.range m,
        (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) 0 1 := by
    intro m _
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact continuousOn_const.circleIntegrable zero_le_one
    | succ m ihm =>
      have hterm : CircleIntegrable
          (fun w : ℂ => (w - 0) ^ ((m : ℤ) - (k : ℤ) - 1) • T ^ m) 0 1 := by
        have hcont_z : ContinuousOn (fun w : ℂ => (w - 0) ^ ((m : ℤ) - (k : ℤ) - 1))
            (Metric.sphere (0 : ℂ) 1) := by
          refine (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz => Or.inl ?_
          rw [Metric.mem_sphere, dist_zero_right] at hz
          intro h0
          simp only [Pi.sub_apply, id_eq, sub_zero] at h0
          rw [h0, norm_zero] at hz
          norm_num at hz
        exact (hcont_z.smul continuousOn_const).circleIntegrable zero_le_one
      have heq : (fun w : ℂ => ∑ j ∈ Finset.range (m + 1),
          (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) =
        (fun w : ℂ => (∑ j ∈ Finset.range m,
          (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) +
          (w - 0) ^ ((m : ℤ) - (k : ℤ) - 1) • T ^ m) := by
        ext w
        exact Finset.sum_range_succ _ m
      rw [heq]
      exact (ihm (by omega)).add hterm
  have hsum_eval : ∀ m : ℕ, m ≤ k →
      (∮ w in C((0 : ℂ), 1), ∑ j ∈ Finset.range m,
        (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) = 0 := by
    intro m hmk
    induction m with
    | zero =>
      have heq : (fun _w : ℂ => ∑ j ∈ Finset.range 0,
          (_w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) = fun _ => (0 : R) := by
        ext w; simp
      rw [heq]
      simp [circleIntegral]
    | succ m ihm =>
      have hm_lt : m < k := Nat.lt_of_succ_le hmk
      have hterm_int : CircleIntegrable
          (fun w : ℂ => (w - 0) ^ ((m : ℤ) - (k : ℤ) - 1) • T ^ m) 0 1 := by
        have hcont_z : ContinuousOn (fun w : ℂ => (w - 0) ^ ((m : ℤ) - (k : ℤ) - 1))
            (Metric.sphere (0 : ℂ) 1) := by
          refine (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz => Or.inl ?_
          rw [Metric.mem_sphere, dist_zero_right] at hz
          intro h0
          simp only [Pi.sub_apply, id_eq, sub_zero] at h0
          rw [h0, norm_zero] at hz
          norm_num at hz
        exact (hcont_z.smul continuousOn_const).circleIntegrable zero_le_one
      have heq : (fun w : ℂ => ∑ j ∈ Finset.range (m + 1),
          (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) =
        (fun w : ℂ => (∑ j ∈ Finset.range m,
          (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) +
          (w - 0) ^ ((m : ℤ) - (k : ℤ) - 1) • T ^ m) := by
        ext w; exact Finset.sum_range_succ _ m
      rw [heq, circleIntegral.integral_add (hsum_int m (by omega)) hterm_int,
        ihm (by omega), zero_add, circleIntegral.integral_smul_const,
        circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 1, zero_smul]
  have hcongr : Set.EqOn
      (fun w : ℂ => ((w ^ (k + 1))⁻¹ : ℂ) • f w)
      (fun w : ℂ => ((∑ j ∈ Finset.range k, (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) +
        (w - 0)⁻¹ • T ^ k) + (T ^ (k + 1) * f w))
      (Metric.sphere (0 : ℂ) 1) := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; norm_num at hw
    have hwle : ‖w‖ ≤ 1 := hw.le
    change ((w ^ (k + 1))⁻¹ : ℂ) • Ring.inverse (1 - w • T) =
      ((∑ j ∈ Finset.range k, (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) +
        (w - 0)⁻¹ • T ^ k) + (T ^ (k + 1) * f w)
    rw [ringInverse_one_sub_eq_sum_add (hunit w hwle) k, smul_add]
    congr 1
    · rw [Finset.sum_range_succ, smul_add, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [algebra_smul_pow, smul_smul, sub_zero]
        congr 1
        rw [zpow_sub₀ hw0, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, zpow_one]
        field_simp [hw0]
        rw [← pow_succ]
      · rw [algebra_smul_pow w T k, smul_smul, sub_zero]
        congr 1
        rw [pow_succ, mul_inv, mul_comm (w ^ k)⁻¹ w⁻¹, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero k hw0), mul_one]
    · rw [algebra_smul_pow w T (k + 1), smul_mul_assoc, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero (k + 1) hw0), one_smul]
  have htop_int : CircleIntegrable (fun w : ℂ => (w - 0)⁻¹ • T ^ k) 0 1 := by
    have hc : ContinuousOn (fun w : ℂ => (w - 0)⁻¹) (Metric.sphere (0 : ℂ) 1) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      intro h0
      simp only [Pi.sub_apply, id_eq, sub_zero] at h0
      rw [h0, norm_zero] at hz; norm_num at hz
    exact (hc.smul continuousOn_const).circleIntegrable zero_le_one
  have htail_int : CircleIntegrable (fun w : ℂ => T ^ (k + 1) * f w) 0 1 :=
    ((continuousOn_const.mul hf_cont_ball).mono Metric.sphere_subset_closedBall).circleIntegrable
      zero_le_one
  have hsum_top_int : CircleIntegrable
      (fun w : ℂ => (∑ j ∈ Finset.range k, (w - 0) ^ ((j : ℤ) - (k : ℤ) - 1) • T ^ j) +
        (w - 0)⁻¹ • T ^ k) 0 1 :=
    (hsum_int k (by omega)).add htop_int
  have hmain : (∮ w in C((0 : ℂ), 1), ((w ^ (k + 1))⁻¹ : ℂ) • f w) =
      (2 * ↑π * Complex.I : ℂ) • T ^ k := by
    rw [circleIntegral.integral_congr zero_le_one hcongr,
      circleIntegral.integral_add hsum_top_int htail_int, htail_zero, add_zero,
      circleIntegral.integral_add (hsum_int k (by omega)) htop_int,
      hsum_eval k le_rfl, zero_add, circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self zero_lt_one)]
  rw [hmain, inv_smul_smul₀ Complex.two_pi_I_ne_zero]

end AlgebraicCircleIntegral

section BanachHigherPower

/-- Parametric Banach Cauchy power bound: for every `r ∈ (0, 1)` and `k : ℕ`,
`‖A ^ k‖ ≤ K / (r ^ k * (1 - r))`. -/
theorem norm_pow_le_of_banach_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K r : ℝ}
    (_hK : 1 ≤ K) (hA : IsKreissBounded A K) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    ‖A ^ k‖ ≤ K / (r ^ k * (1 - r)) := by
  let T : E →L[ℂ] E := (r : ℂ) • A
  have hunit : ∀ w : ℂ, ‖w‖ ≤ 1 → IsUnit (1 - w • T) := by
    intro w hw
    dsimp only [T]
    rw [smul_smul, mul_comm w (r : ℂ)]
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hrw_ne : (r : ℂ) * w ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hrw_pos : 0 < r * ‖w‖ := mul_pos hr0 hwpos
      have hrw_lt : r * ‖w‖ < 1 := by nlinarith
      have hinv_norm : ‖((r : ℂ) * w)⁻¹‖ = (r * ‖w‖)⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hgt : 1 < ‖((r : ℂ) * w)⁻¹‖ := by
        rw [hinv_norm]
        exact (one_lt_inv₀ hrw_pos).mpr hrw_lt
      exact (TruthMines.Core.isUnit_one_sub_smul_iff hrw_ne).mpr (hA _ hgt).1
  have hrep := pow_eq_circleIntegral_ringInverse_one_sub_smul T hunit k
  have h1r_pos : 0 < 1 - r := by linarith
  have hcircle : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      ‖((w ^ (k + 1))⁻¹ : ℂ) • Ring.inverse (1 - w • T)‖ ≤ K / (1 - r) := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; norm_num at hw
    have hrw_ne : (r : ℂ) * w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
    have hinv_norm : ‖((r : ℂ) * w)⁻¹‖ = r⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hw, mul_one]
    have hgt : 1 < ‖((r : ℂ) * w)⁻¹‖ := by
      rw [hinv_norm]
      exact (one_lt_inv₀ hr0).mpr hr1
    obtain ⟨hres, hbound⟩ := hA _ hgt
    rw [hinv_norm] at hbound
    have hinv_eq : Ring.inverse (1 - w • T) =
        ((r : ℂ) * w)⁻¹ • resolvent A ((r : ℂ) * w)⁻¹ := by
      dsimp only [T]
      rw [smul_smul, mul_comm w (r : ℂ)]
      exact TruthMines.Core.ringInverse_one_sub_smul hrw_ne hres
    rw [norm_smul, norm_inv, norm_pow, hw, one_pow, inv_one, one_mul, hinv_eq,
      norm_smul, hinv_norm, le_div_iff₀ h1r_pos]
    have hrew : r⁻¹ * ‖resolvent A ((r : ℂ) * w)⁻¹‖ * (1 - r) =
        (r⁻¹ - 1) * ‖resolvent A ((r : ℂ) * w)⁻¹‖ := by
      field_simp [hr0.ne']
    linarith
  have hT_norm : ‖T ^ k‖ ≤ K / (1 - r) := by
    rw [← hrep]
    simpa using circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      zero_le_one hcircle
  have hTk : ‖T ^ k‖ = r ^ k * ‖A ^ k‖ := by
    dsimp only [T]
    rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  rw [hTk] at hT_norm
  have hrk_pos : 0 < r ^ k := pow_pos hr0 k
  rw [le_div_iff₀ (mul_pos hrk_pos h1r_pos)]
  have hmul := (le_div_iff₀ h1r_pos).mp hT_norm
  linarith

/-- **All-dimension Banach higher-power Cauchy theorem**: for every `1 ≤ K`, every operator `A` on
a complex Banach space with `IsKreissBounded A K`, and every `1 ≤ k`,
`‖A ^ k‖ ≤ ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K`. -/
theorem norm_pow_le_cauchy_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) {k : ℕ} (hk : 1 ≤ k) :
    ‖A ^ k‖ ≤ ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  let r : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  have hr0 : 0 < r := div_pos hk_pos hk1_pos
  have hr1 : r < 1 := (div_lt_one hk1_pos).mpr (by linarith)
  have hbound := norm_pow_le_of_banach_param hK hA hr0 hr1 k
  have hrhs : K / (r ^ k * (1 - r)) = ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K := by
    dsimp only [r]
    have h1r : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1_pos.ne']
      ring
    rw [h1r, div_pow, pow_succ ((k : ℝ) + 1) k]
    field_simp [hk_pos.ne', hk1_pos.ne']
  linarith

/-- **Sharp all-dimension Banach second-power Kreiss bound**: `‖A ^ 2‖ ≤ (27 / 4) * K`. -/
theorem norm_sq_le_twentySeven_div_four_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) :
    ‖A ^ 2‖ ≤ (27 / 4) * K := by
  have h := norm_pow_le_cauchy_banach hK hA (k := 2) (by norm_num)
  norm_num at h
  exact h

end BanachHigherPower

section HilbertHigherPower

/-- Contractive identity for the operator Möbius transform on a complex Hilbert space. -/
private theorem norm_mobius_le_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H →L[ℂ] H} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hF : ‖F‖ ≤ 1) (y : H) :
    ‖F y - (t : ℂ) • y‖ ≤ ‖y - (t : ℂ) • F y‖ := by
  have h1 : ‖y - (t : ℂ) • F y‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (t * RCLike.re ⟪y, F y⟫_ℂ) + (t * ‖F y‖) ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht0, RCLike.re_to_complex, Complex.re_ofReal_mul]
    rfl
  have h2 : ‖F y - (t : ℂ) • y‖ ^ 2 =
      ‖F y‖ ^ 2 - 2 * (t * RCLike.re ⟪y, F y⟫_ℂ) + (t * ‖y‖) ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht0, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, inner_re_symm]
  have hdiff : ‖y - (t : ℂ) • F y‖ ^ 2 - ‖F y - (t : ℂ) • y‖ ^ 2 =
      (1 - t ^ 2) * (‖y‖ ^ 2 - ‖F y‖ ^ 2) := by
    rw [h1, h2]; ring
  have hFy : ‖F y‖ ≤ ‖y‖ :=
    (F.le_opNorm y).trans (by simpa using mul_le_mul_of_nonneg_right hF (norm_nonneg y))
  have hle : ‖F y - (t : ℂ) • y‖ ^ 2 ≤ ‖y - (t : ℂ) • F y‖ ^ 2 := by
    have hsq1 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have hsq2 : 0 ≤ ‖y‖ ^ 2 - ‖F y‖ ^ 2 := by nlinarith [norm_nonneg (F y), norm_nonneg y]
    linarith [mul_nonneg hsq1 hsq2]
  nlinarith [norm_nonneg (F y - (t : ℂ) • y), norm_nonneg (y - (t : ℂ) • F y)]

/-- Parametric Hilbert Möbius–Cauchy power bound: for every `r ∈ (0, 1)` with `t = (1 - r) / K`
and every `1 ≤ k`, `‖A ^ k‖ ≤ (1 - t ^ 2) ^ k / (t * r ^ k)`. -/
theorem norm_pow_le_of_hilbert_param
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {K r : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) (hr0 : 0 < r) (hr1 : r < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖A ^ k‖ ≤ (1 - ((1 - r) / K) ^ 2) ^ k / (((1 - r) / K) * r ^ k) := by
  let t : ℝ := (1 - r) / K
  have hKpos : 0 < K := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hKpos
  have ht1 : t < 1 := (div_lt_one hKpos).mpr (by linarith)
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have h1t2_ne : ((1 - t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t2_pos.ne'
  let r_tilde : ℝ := r / (1 - t ^ 2)
  have hrt_pos : 0 < r_tilde := div_pos hr0 h1t2_pos
  let T : H →L[ℂ] H := (r_tilde : ℂ) • A
  let F : ℂ → (H →L[ℂ] H) := fun w => (t : ℂ) • Ring.inverse (1 - ((r : ℂ) * w) • A)
  let G : ℂ → (H →L[ℂ] H) := fun w =>
    (F w - (t : ℂ) • (1 : H →L[ℂ] H)) * Ring.inverse (1 - (t : ℂ) • F w)
  have hunit1 : ∀ w : ℂ, ‖w‖ ≤ 1 → IsUnit (1 - ((r : ℂ) * w) • A) := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hrw_ne : (r : ℂ) * w ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hrw_pos : 0 < r * ‖w‖ := mul_pos hr0 hwpos
      have hrw_lt : r * ‖w‖ < 1 := by nlinarith
      have hinv_norm : ‖((r : ℂ) * w)⁻¹‖ = (r * ‖w‖)⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hgt : 1 < ‖((r : ℂ) * w)⁻¹‖ := by
        rw [hinv_norm]; exact (one_lt_inv₀ hrw_pos).mpr hrw_lt
      exact (TruthMines.Core.isUnit_one_sub_smul_iff hrw_ne).mpr (hA _ hgt).1
  have hF_norm : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖F w‖ ≤ 1 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp only [F, hw0, mul_zero, zero_smul, sub_zero, Ring.inverse_one, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hid : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      nlinarith
    · have hrw_ne : (r : ℂ) * w ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hrw_pos : 0 < r * ‖w‖ := mul_pos hr0 hwpos
      have hrw_lt : r * ‖w‖ < 1 := by nlinarith
      have hinv_norm : ‖((r : ℂ) * w)⁻¹‖ = (r * ‖w‖)⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hgt : 1 < ‖((r : ℂ) * w)⁻¹‖ := by
        rw [hinv_norm]; exact (one_lt_inv₀ hrw_pos).mpr hrw_lt
      obtain ⟨hres, hbound⟩ := hA _ hgt
      rw [hinv_norm] at hbound
      have hFw : F w = (t : ℂ) • (((r : ℂ) * w)⁻¹ • resolvent A ((r : ℂ) * w)⁻¹) := by
        simp only [F, TruthMines.Core.ringInverse_one_sub_smul hrw_ne hres]
      rw [hFw, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hinv_norm]
      have h1r_le : 1 - r ≤ 1 - r * ‖w‖ := by nlinarith
      have hstep : (1 - r) * ((r * ‖w‖)⁻¹ * ‖resolvent A ((r : ℂ) * w)⁻¹‖) ≤ K := by
        calc (1 - r) * ((r * ‖w‖)⁻¹ * ‖resolvent A ((r : ℂ) * w)⁻¹‖)
            ≤ (1 - r * ‖w‖) * ((r * ‖w‖)⁻¹ * ‖resolvent A ((r : ℂ) * w)⁻¹‖) :=
              mul_le_mul_of_nonneg_right h1r_le
                (mul_nonneg (inv_nonneg.mpr hrw_pos.le) (norm_nonneg _))
          _ = ((r * ‖w‖)⁻¹ - 1) * ‖resolvent A ((r : ℂ) * w)⁻¹‖ := by
              field_simp [hrw_pos.ne']
          _ ≤ K := hbound
      calc t * ((r * ‖w‖)⁻¹ * ‖resolvent A ((r : ℂ) * w)⁻¹‖)
          = (1 - r) * ((r * ‖w‖)⁻¹ * ‖resolvent A ((r : ℂ) * w)⁻¹‖) / K := by
            simp only [t]; ring
        _ ≤ K / K := div_le_div_of_nonneg_right hstep hKpos.le
        _ = 1 := div_self hKpos.ne'
  have hunit2 : ∀ w : ℂ, ‖w‖ ≤ 1 → IsUnit (1 - (t : ℂ) • F w) := by
    intro w hw
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    nlinarith [hF_norm w hw]
  have hG_norm : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖G w‖ ≤ 1 := by
    intro w hw
    refine ContinuousLinearMap.opNorm_le_bound (G w) zero_le_one fun u => ?_
    rw [one_mul]
    let y : H := Ring.inverse (1 - (t : ℂ) • F w) u
    have hu : y - (t : ℂ) • F w y = u := by
      have hmul := Ring.mul_inverse_cancel (1 - (t : ℂ) • F w) (hunit2 w hw)
      have happ := congrArg (fun (L : H →L[ℂ] H) => L u) hmul
      simpa [y, mul_apply_eq_comp, one_apply_eq_self] using happ
    have hGu : G w u = F w y - (t : ℂ) • y := by
      simp [G, y, mul_apply_eq_comp, one_apply_eq_self]
    rw [hGu, ← hu]
    exact norm_mobius_le_hilbert ht0.le ht1.le (hF_norm w hw) y
  have hfac_T : ∀ w : ℂ, ‖w‖ ≤ 1 →
      (1 - (t : ℂ) • F w) * (1 - ((r : ℂ) * w) • A) =
        ((1 - t ^ 2 : ℝ) : ℂ) • (1 - w • T) := by
    intro w hw
    have hFinv : F w * (1 - ((r : ℂ) * w) • A) = (t : ℂ) • (1 : H →L[ℂ] H) := by
      dsimp only [F]
      rw [smul_mul_assoc, Ring.inverse_mul_cancel _ (hunit1 w hw)]
    rw [sub_mul, one_mul, smul_mul_assoc, hFinv, smul_smul, smul_sub]
    dsimp only [T, r_tilde]
    rw [smul_smul, smul_smul]
    have hc1 : (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hne : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by simpa using h1t2_ne
    have hc2 : ((1 - t ^ 2 : ℝ) : ℂ) * w * ((r / (1 - t ^ 2) : ℝ) : ℂ) = (r : ℂ) * w := by
      push_cast
      field_simp [hne]
    rw [hc1, hc2]
    have hc3 : ((1 - t ^ 2 : ℝ) : ℂ) = 1 - ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc3, sub_smul, one_smul]
    abel
  have hunitT : ∀ w : ℂ, ‖w‖ ≤ 1 → IsUnit (1 - w • T) := by
    intro w hw
    have hprod : IsUnit ((1 - (t : ℂ) • F w) * (1 - ((r : ℂ) * w) • A)) :=
      (hunit2 w hw).mul (hunit1 w hw)
    rw [hfac_T w hw, Algebra.smul_def] at hprod
    exact (IsUnit.mul_left_iff
      (Units.isUnit (Units.mk0 ((1 - t ^ 2 : ℝ) : ℂ) h1t2_ne) |>.map
        (algebraMap ℂ (H →L[ℂ] H)))).mp hprod
  have hG_ident : ∀ w : ℂ, ‖w‖ ≤ 1 →
      (t : ℂ) • Ring.inverse (1 - w • T) = (t : ℂ) • (1 : H →L[ℂ] H) + G w := by
    intro w hw
    have hG_mul : G w * (((1 - t ^ 2 : ℝ) : ℂ) • (1 - w • T)) =
        (((1 - t ^ 2 : ℝ) : ℂ) * (t : ℂ)) • (w • T) := by
      have hFinv : F w * (1 - ((r : ℂ) * w) • A) = (t : ℂ) • (1 : H →L[ℂ] H) := by
        dsimp only [F]
        rw [smul_mul_assoc, Ring.inverse_mul_cancel _ (hunit1 w hw)]
      have hne : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by simpa using h1t2_ne
      rw [← hfac_T w hw]
      dsimp only [G]
      rw [mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ (hunit2 w hw),
        one_mul, sub_mul, hFinv, smul_mul_assoc, one_mul, smul_sub, sub_sub_cancel]
      dsimp only [T, r_tilde]
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp [hne]
    have hG_mul' : G w * (1 - w • T) = (t : ℂ) • (w • T) := by
      have h1 := congrArg (((1 - t ^ 2 : ℝ) : ℂ)⁻¹ • ·) hG_mul
      rw [mul_smul_comm, smul_smul (((1 - t ^ 2 : ℝ) : ℂ)⁻¹), inv_mul_cancel₀ h1t2_ne, one_smul,
        smul_smul (((1 - t ^ 2 : ℝ) : ℂ)⁻¹), ← mul_assoc, inv_mul_cancel₀ h1t2_ne, one_mul] at h1
      exact h1
    have hadd : ((t : ℂ) • (1 : H →L[ℂ] H) + G w) * (1 - w • T) = (t : ℂ) • (1 : H →L[ℂ] H) := by
      rw [add_mul, smul_mul_assoc, one_mul, hG_mul', smul_sub]
      abel
    have hmul_inv := congrArg (· * Ring.inverse (1 - w • T)) hadd
    rw [mul_assoc, Ring.mul_inverse_cancel _ (hunitT w hw), mul_one, smul_mul_assoc,
      one_mul] at hmul_inv
    exact hmul_inv.symm
  have hrep := pow_eq_circleIntegral_ringInverse_one_sub_smul T hunitT k
  have hconst_zero :
      (∮ w in C((0 : ℂ), 1), ((w ^ (k + 1))⁻¹ : ℂ) • ((t : ℂ) • (1 : H →L[ℂ] H))) = 0 := by
    have hcongr_c : Set.EqOn
        (fun w : ℂ => ((w ^ (k + 1))⁻¹ : ℂ) • ((t : ℂ) • (1 : H →L[ℂ] H)))
        (fun w : ℂ => (w - 0) ^ (-(k : ℤ) - 1) • ((t : ℂ) • (1 : H →L[ℂ] H)))
        (Metric.sphere (0 : ℂ) 1) := by
      intro w hw
      rw [Metric.mem_sphere, dist_zero_right] at hw
      dsimp only
      congr 1
      rw [sub_zero, show (-(k : ℤ) - 1 : ℤ) = -(((k + 1 : ℕ) : ℤ)) by omega,
        zpow_neg, zpow_natCast]
    rw [circleIntegral.integral_congr zero_le_one hcongr_c,
      circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 1, zero_smul]
  have hconst_int : CircleIntegrable
      (fun w : ℂ => ((w ^ (k + 1))⁻¹ : ℂ) • ((t : ℂ) • (1 : H →L[ℂ] H))) 0 1 := by
    have hc : ContinuousOn (fun w : ℂ => ((w ^ (k + 1))⁻¹ : ℂ)) (Metric.sphere (0 : ℂ) 1) := by
      refine (continuousOn_id.pow (k + 1)).inv₀ fun z hz => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      refine pow_ne_zero (k + 1) ?_
      intro h0
      simp only [id_eq] at h0
      rw [h0, norm_zero] at hz; norm_num at hz
    exact (hc.smul continuousOn_const).circleIntegrable zero_le_one
  have hG2_diff : ∀ w : ℂ, ‖w‖ ≤ 1 →
      DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 - (t : ℂ) • F z)) w := by
    intro w hwle
    have hinv := TruthMines.Core.differentiableAt_ringInverse_one_sub_smul A (hunit1 w hwle)
    have hFd : DifferentiableAt ℂ F w :=
      (hinv.comp w (differentiableAt_id.const_mul (r : ℂ))).const_smul (t : ℂ)
    have hsub : DifferentiableAt ℂ (fun z : ℂ => (1 : H →L[ℂ] H) - (t : ℂ) • F z) w :=
      (differentiableAt_const _).sub (hFd.const_smul (t : ℂ))
    exact (differentiableAt_inverse (hunit2 w hwle)).comp w hsub
  have hG_cont : ContinuousOn G (Metric.sphere (0 : ℂ) 1) := by
    intro w hw
    have hwle : ‖w‖ ≤ 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hw; exact hw.le
    have hinv := TruthMines.Core.differentiableAt_ringInverse_one_sub_smul A (hunit1 w hwle)
    have hFd : DifferentiableAt ℂ F w :=
      (hinv.comp w (differentiableAt_id.const_mul (r : ℂ))).const_smul (t : ℂ)
    have hGd : DifferentiableAt ℂ G w :=
      (hFd.sub (differentiableAt_const _)).mul (hG2_diff w hwle)
    exact hGd.continuousAt.continuousWithinAt
  have hG_int : CircleIntegrable (fun w : ℂ => ((w ^ (k + 1))⁻¹ : ℂ) • G w) 0 1 := by
    have hc : ContinuousOn (fun w : ℂ => ((w ^ (k + 1))⁻¹ : ℂ)) (Metric.sphere (0 : ℂ) 1) := by
      refine (continuousOn_id.pow (k + 1)).inv₀ fun z hz => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      refine pow_ne_zero (k + 1) ?_
      intro h0
      simp only [id_eq] at h0
      rw [h0, norm_zero] at hz; norm_num at hz
    exact (hc.smul hG_cont).circleIntegrable zero_le_one
  have htTk : (t : ℂ) • T ^ k =
      (2 * ↑π * Complex.I)⁻¹ • (∮ w in C((0 : ℂ), 1), ((w ^ (k + 1))⁻¹ : ℂ) • G w) := by
    rw [← hrep, smul_comm (t : ℂ) (2 * ↑π * Complex.I)⁻¹, ← circleIntegral.integral_smul]
    congr 1
    have hcongr_G : Set.EqOn
        (fun w : ℂ => (t : ℂ) • (((w ^ (k + 1))⁻¹ : ℂ) • Ring.inverse (1 - w • T)))
        (fun w : ℂ => ((w ^ (k + 1))⁻¹ : ℂ) • ((t : ℂ) • (1 : H →L[ℂ] H)) +
          ((w ^ (k + 1))⁻¹ : ℂ) • G w)
        (Metric.sphere (0 : ℂ) 1) := by
      intro w hw
      have hwle : ‖w‖ ≤ 1 := by rw [Metric.mem_sphere, dist_zero_right] at hw; exact hw.le
      dsimp only
      rw [smul_comm (t : ℂ), hG_ident w hwle, smul_add]
    rw [circleIntegral.integral_congr zero_le_one hcongr_G,
      circleIntegral.integral_add hconst_int hG_int, hconst_zero, zero_add]
  have hcircle_G : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      ‖((w ^ (k + 1))⁻¹ : ℂ) • G w‖ ≤ 1 := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    rw [norm_smul, norm_inv, norm_pow, hw, one_pow, inv_one, one_mul]
    exact hG_norm w hw.le
  have htTk_norm : ‖(t : ℂ) • T ^ k‖ ≤ 1 := by
    rw [htTk]
    simpa using circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      zero_le_one hcircle_G
  have hnorm_eq : ‖(t : ℂ) • T ^ k‖ = t * r_tilde ^ k * ‖A ^ k‖ := by
    dsimp only [T]
    rw [smul_pow, norm_smul, norm_smul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg hrt_pos.le, mul_assoc]
  rw [hnorm_eq] at htTk_norm
  have hden_pos : 0 < t * r ^ k := mul_pos ht0 (pow_pos hr0 k)
  rw [le_div_iff₀ hden_pos]
  have hrew : t * r_tilde ^ k * ‖A ^ k‖ * (1 - t ^ 2) ^ k = ‖A ^ k‖ * (t * r ^ k) := by
    dsimp only [r_tilde]
    rw [div_pow]
    field_simp [h1t2_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right htTk_norm (pow_nonneg h1t2_pos.le k)
  linarith

/-- **All-dimension Hilbert higher-power Möbius–Cauchy theorem**: for every `1 ≤ K`, every operator
`A` on a complex Hilbert space with `IsKreissBounded A K`, and every `1 ≤ k`,
`‖A ^ k‖ ≤ ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * (1 - 1 / (((k + 1 : ℝ) * K) ^ 2)) ^ k * K`. -/
theorem norm_pow_le_mobius_cauchy_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) {k : ℕ} (hk : 1 ≤ k) :
    ‖A ^ k‖ ≤ ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) *
      (1 - 1 / (((k + 1 : ℝ) * K) ^ 2)) ^ k * K := by
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  let r : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  have hr0 : 0 < r := div_pos hk_pos hk1_pos
  have hr1 : r < 1 := (div_lt_one hk1_pos).mpr (by linarith)
  have hbound := norm_pow_le_of_hilbert_param hK hA hr0 hr1 hk
  have hrhs : (1 - ((1 - r) / K) ^ 2) ^ k / (((1 - r) / K) * r ^ k) =
      ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) *
        (1 - 1 / (((k + 1 : ℝ) * K) ^ 2)) ^ k * K := by
    dsimp only [r]
    have h1r : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1_pos.ne']; ring
    rw [h1r]
    have ht_eq : (1 / ((k : ℝ) + 1) / K) ^ 2 = 1 / (((k : ℝ) + 1) * K) ^ 2 := by
      field_simp [hk1_pos.ne', hKpos.ne']
    rw [ht_eq, div_pow, pow_succ ((k : ℝ) + 1) k]
    field_simp [hk_pos.ne', hk1_pos.ne', hKpos.ne']
  linarith

/-- **Strict all-dimension Hilbert higher-power Cauchy inequality**: on any complex Hilbert space,
`‖A ^ k‖ < ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K` for every `1 ≤ K` and `1 ≤ k`. -/
theorem norm_pow_lt_cauchy_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) {k : ℕ} (hk : 1 ≤ k) :
    ‖A ^ k‖ < ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K := by
  have hle := norm_pow_le_mobius_cauchy_hilbert hK hA hk
  have hKpos : 0 < K := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_ge2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hden_ge4 : (4 : ℝ) ≤ (((k : ℝ) + 1) * K) ^ 2 := by
    have hprod : 2 ≤ ((k : ℝ) + 1) * K := by nlinarith
    nlinarith
  have hfrac_pos : 0 < 1 / (((k : ℝ) + 1) * K) ^ 2 := by positivity
  have hfrac_lt1 : 1 / (((k : ℝ) + 1) * K) ^ 2 < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hbase_nn : 0 ≤ 1 - 1 / (((k : ℝ) + 1) * K) ^ 2 := by linarith
  have hbase_lt1 : 1 - 1 / (((k : ℝ) + 1) * K) ^ 2 < 1 := by linarith
  have hpow_lt1 : (1 - 1 / (((k : ℝ) + 1) * K) ^ 2) ^ k < 1 :=
    pow_lt_one₀ hbase_nn hbase_lt1 (by omega)
  have hcoef_pos : 0 < ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K := by positivity
  have hstrict : ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) *
      (1 - 1 / (((k + 1 : ℝ) * K) ^ 2)) ^ k * K <
      ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) * K := by
    have := mul_lt_mul_of_pos_left hpow_lt1 hcoef_pos
    linarith
  exact hle.trans_lt hstrict

/-- **Strict all-dimension Hilbert second-power Kreiss bound**: on any complex Hilbert space,
`‖A ^ 2‖ ≤ (27 / 4) * (1 - 1 / (9 * K ^ 2)) ^ 2 * K < (27 / 4) * K` for every `1 ≤ K`. -/
theorem norm_sq_lt_twentySeven_div_four_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) :
    ‖A ^ 2‖ < (27 / 4) * K := by
  have h := norm_pow_lt_cauchy_hilbert hK hA (k := 2) (by norm_num)
  norm_num at h
  exact h

end HilbertHigherPower

end TruthMines.CubicKreissPowerBounds
