import Mathlib.Analysis.Complex.CauchyIntegral
import TruthMines.CubicKreissPowerBounds.CubicOperatorIdentities

/-!
# Rational Contour Interpolation, Szegő–Poisson, Newton–Blaschke, and Takenaka–Malmquist Bounds

Circle-integral interpolation theorems on `|z| = R > 1` for operators annihilated by a cubic
polynomial `(A - a₁ • 1)(A - a₂ • 1)(A - a₃ • 1) = 0` on any complex Banach space:

1. **`pow_eq_circleIntegral_resolvent`**: `(2πi)⁻¹ ∮_{|z|=R} z^k (zI - A)⁻¹ dz = A^k`.
2. **`norm_pow_le_of_cubic_contour_interpolant`**: replacing `z^k` by any `Φ(z)` congruent to
   `z^k` modulo `(z - a₁)(z - a₂)(z - a₃)` up to a cofactor `Ψ(z)` holomorphic on `|z| ≤ R` bounds
   `‖A^k‖` by `(R K / (2π (R - 1))) ∫_0^{2π} |Φ(R e^{iθ})| dθ`.
3. **`poisson_kernel_circle_integral`** & **`takenaka_malmquist_l2_integral`**: pure
   `circleIntegral` evaluations (zero trigonometric antiderivatives) of the Poisson kernel and the
   three-dimensional Takenaka–Malmquist `L²` norm on `|z| = R`.
4. **`norm_pow_le_szego_poisson_banach`**, **`norm_pow_le_newton_blaschke_banach`**, and
   **`norm_pow_le_takenaka_malmquist_sq_banach`**: closed-form Banach power bounds valid across all
   `k ∈ ℕ`.
-/

set_option autoImplicit false

open scoped BigOperators Real
open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section MasterContourTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Cauchy resolvent representation of `A ^ k` on any exterior circle `|z| = R > 1`. -/
theorem pow_eq_circleIntegral_resolvent
    {A : E →L[ℂ] E} {K R : ℝ} (hA : IsKreissBounded A K) (hR : 1 < R) (k : ℕ) :
    (2 * ↑π * Complex.I)⁻¹ •
        (∮ z in C((0 : ℂ), R), (z ^ k : ℂ) • resolvent A z) = A ^ k := by
  have hR0 : 0 < R := by linarith
  have hRc_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  let r : ℝ := R⁻¹
  have hr0 : 0 < r := inv_pos.mpr hR0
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
      have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hR
      have hrw_lt : r * ‖w‖ < 1 := by nlinarith
      have hinv_norm : ‖((r : ℂ) * w)⁻¹‖ = (r * ‖w‖)⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hgt : 1 < ‖((r : ℂ) * w)⁻¹‖ := by
        rw [hinv_norm]; exact (one_lt_inv₀ hrw_pos).mpr hrw_lt
      exact (TruthMines.Core.isUnit_one_sub_smul_iff hrw_ne).mpr (hA _ hgt).1
  have hrep := pow_eq_circleIntegral_ringInverse_one_sub_smul T hunit k
  let g : ℝ → (E →L[ℂ] E) := fun φ =>
    deriv (circleMap (0 : ℂ) 1) φ •
      (((circleMap (0 : ℂ) 1 φ ^ (k + 1))⁻¹ : ℂ) •
        Ring.inverse (1 - circleMap (0 : ℂ) 1 φ • T))
  have hcomp : (∫ θ in (0 : ℝ)..(2 * π), g (2 * π - θ)) =
      ∮ w in C((0 : ℂ), 1), ((w ^ (k + 1))⁻¹ : ℂ) • Ring.inverse (1 - w • T) := by
    change (∫ θ in (0 : ℝ)..(2 * π), g (2 * π - θ)) = ∫ φ in (0 : ℝ)..(2 * π), g φ
    rw [intervalIntegral.integral_comp_sub_left g (2 * π)]
    simp
  have hpt : ∀ θ : ℝ, ((R : ℂ) ^ k) • g (2 * π - θ) =
      deriv (circleMap (0 : ℂ) R) θ •
        (((circleMap (0 : ℂ) R θ) ^ k : ℂ) • resolvent A (circleMap (0 : ℂ) R θ)) := by
    intro θ
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      exact Complex.norm_exp_ofReal_mul_I θ
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hcm1 : circleMap (0 : ℂ) 1 (2 * π - θ) = u⁻¹ := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub,
        Complex.exp_two_pi_mul_I, one_div]
      rfl
    have hcmR : circleMap (0 : ℂ) R θ = (R : ℂ) * u := by
      simp [circleMap, u]
    have hd1 : deriv (circleMap (0 : ℂ) 1) (2 * π - θ) = u⁻¹ * Complex.I := by
      rw [deriv_circleMap, hcm1]
    have hdR : deriv (circleMap (0 : ℂ) R) θ = ((R : ℂ) * u) * Complex.I := by
      rw [deriv_circleMap, hcmR]
    have hz_norm : 1 < ‖(R : ℂ) * u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hu_norm, mul_one]
      exact hR
    have hru_ne : (r : ℂ) * u⁻¹ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (inv_ne_zero hu_ne)
    have hru_inv : ((r : ℂ) * u⁻¹)⁻¹ = (R : ℂ) * u := by
      dsimp [r]
      rw [Complex.ofReal_inv, mul_inv, inv_inv, inv_inv]
    have hres_z : ((r : ℂ) * u⁻¹)⁻¹ ∈ resolventSet ℂ A := by
      rw [hru_inv]; exact (hA _ hz_norm).1
    have hrinv : Ring.inverse (1 - u⁻¹ • T) =
        ((R : ℂ) * u) • resolvent A ((R : ℂ) * u) := by
      dsimp only [T]
      rw [smul_smul, mul_comm u⁻¹ (r : ℂ), TruthMines.Core.ringInverse_one_sub_smul hru_ne hres_z,
        hru_inv]
    dsimp only [g]
    rw [hd1, hcm1, hrinv, hdR, hcmR, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [inv_pow, inv_inv, mul_pow]
    field_simp [hu_ne, hRc_ne]
    ring
  have hint_eq : ∮ z in C((0 : ℂ), R), (z ^ k : ℂ) • resolvent A z =
      ((R : ℂ) ^ k) • (∮ w in C((0 : ℂ), 1),
        ((w ^ (k + 1))⁻¹ : ℂ) • Ring.inverse (1 - w • T)) := by
    change (∫ θ in (0 : ℝ)..(2 * π),
        deriv (circleMap (0 : ℂ) R) θ •
          (((circleMap (0 : ℂ) R θ) ^ k : ℂ) • resolvent A (circleMap (0 : ℂ) R θ))) = _
    simp_rw [← hpt]
    rw [intervalIntegral.integral_smul, hcomp]
  rw [hint_eq, smul_comm _ ((R : ℂ) ^ k), hrep]
  dsimp only [T, r]
  rw [smul_pow, smul_smul, Complex.ofReal_inv, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hRc_ne),
    one_smul]

/-- Master contour interpolation bound for cubic-annihilated Kreiss-bounded Banach operators. -/
theorem norm_pow_le_of_cubic_contour_interpolant
    {A : E →L[ℂ] E} {K R : ℝ} (_hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (hR : 1 < R) (k : ℕ) {Φ Ψ : ℂ → ℂ}
    (hΦ_cont : ContinuousOn Φ (Metric.sphere (0 : ℂ) R))
    (hΨ_diff : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ Ψ z)
    (hinterp : ∀ z : ℂ, ‖z‖ = R → z ^ k - Φ z = (z - a₁) * (z - a₂) * (z - a₃) * Ψ z) :
    ‖A ^ k‖ ≤ (R * K / (2 * π * (R - 1))) *
      ∫ θ in (0 : ℝ)..(2 * π), ‖Φ (circleMap (0 : ℂ) R θ)‖ := by
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  let N₁ : E →L[ℂ] E := A - a₁ • (1 : E →L[ℂ] E)
  let N₂ : E →L[ℂ] E := (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))
  let Q : ℂ → (E →L[ℂ] E) := fun z =>
    N₂ + (z - a₃) • N₁ + ((z - a₂) * (z - a₃)) • (1 : E →L[ℂ] E)
  have hQ_diff : ∀ z : ℂ, DifferentiableAt ℂ Q z := by
    intro z
    dsimp [Q]
    refine ((differentiableAt_const N₂).add
      ((differentiableAt_id.sub (differentiableAt_const a₃)).smul_const N₁)).add ?_
    exact ((differentiableAt_id.sub (differentiableAt_const a₂)).mul
      (differentiableAt_id.sub (differentiableAt_const a₃))).smul_const (1 : E →L[ℂ] E)
  have hΨQ_diff : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ (fun w => Ψ w • Q w) z :=
    fun z hz => (hΨ_diff z hz).smul (hQ_diff z)
  have hΨQ_cont : ContinuousOn (fun w => Ψ w • Q w) (Metric.closedBall (0 : ℂ) R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (hΨQ_diff z hz).continuousAt.continuousWithinAt
  have hΨQ_zero : (∮ z in C((0 : ℂ), R), Ψ z • Q z) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hR0.le Set.countable_empty hΨQ_cont fun z hz => ?_
    have hzle : ‖z‖ ≤ R := by
      have hlt : z ∈ Metric.ball (0 : ℂ) R := hz.1
      rw [Metric.mem_ball, dist_zero_right] at hlt
      exact hlt.le
    exact hΨQ_diff z hzle
  have hres_cont : ContinuousOn (fun z : ℂ => resolvent A z) (Metric.sphere (0 : ℂ) R) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz; linarith
    have hgt : 1 < ‖z‖ := by linarith
    have hunit_z : IsUnit ((1 : E →L[ℂ] E) - z⁻¹ • A) :=
      (TruthMines.Core.isUnit_one_sub_smul_iff (inv_ne_zero hz_ne)).mpr
        (by simpa using (hA z hgt).1)
    have hd_inv : DifferentiableAt ℂ
        (fun w : ℂ => w⁻¹ • Ring.inverse ((1 : E →L[ℂ] E) - w⁻¹ • A)) z := by
      have hd1 := TruthMines.Core.differentiableAt_ringInverse_one_sub_smul A hunit_z
      exact (differentiableAt_inv hz_ne).smul (hd1.comp z (differentiableAt_inv hz_ne))
    have heq_nbhd : (fun w : ℂ => w⁻¹ • Ring.inverse ((1 : E →L[ℂ] E) - w⁻¹ • A)) =ᶠ[nhds z]
        (fun w : ℂ => resolvent A w) := by
      have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hgt] with w hw
      have hw_ne : w ≠ 0 := by
        intro h0; simp [h0] at hw; linarith
      have hrw := TruthMines.Core.ringInverse_one_sub_smul (a := A) (w := w⁻¹)
        (inv_ne_zero hw_ne) (by simpa using (hA w hw).1)
      rw [inv_inv] at hrw
      rw [hrw, smul_smul, inv_mul_cancel₀ hw_ne, one_smul]
    exact (hd_inv.congr_of_eventuallyEq heq_nbhd.symm).continuousAt.continuousWithinAt
  have hΦ_int : CircleIntegrable (fun z : ℂ => Φ z • resolvent A z) 0 R :=
    (hΦ_cont.smul hres_cont).circleIntegrable hR0.le
  have hΨQ_int : CircleIntegrable (fun z : ℂ => Ψ z • Q z) 0 R :=
    (hΨQ_cont.mono Metric.sphere_subset_closedBall).circleIntegrable hR0.le
  have hcongr : Set.EqOn
      (fun z : ℂ => (z ^ k : ℂ) • resolvent A z)
      (fun z : ℂ => Φ z • resolvent A z + Ψ z • Q z)
      (Metric.sphere (0 : ℂ) R) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hgt : 1 < ‖z‖ := by linarith
    have hQz : Q z = ((z - a₁) * (z - a₂) * (z - a₃)) • resolvent A z :=
      (cubic_resolvent_newton_eq hfac (hA z hgt).1).symm
    dsimp only
    rw [hQz, smul_smul, ← add_smul]
    congr 1
    have hi := hinterp z hz
    calc z ^ k = Φ z + (z ^ k - Φ z) := by ring
      _ = Φ z + (z - a₁) * (z - a₂) * (z - a₃) * Ψ z := by rw [hi]
      _ = Φ z + Ψ z * ((z - a₁) * (z - a₂) * (z - a₃)) := by ring
  have hAk : A ^ k =
      (2 * ↑π * Complex.I)⁻¹ • (∮ z in C((0 : ℂ), R), Φ z • resolvent A z) := by
    rw [← pow_eq_circleIntegral_resolvent hA hR k,
      circleIntegral.integral_congr hR0.le hcongr,
      circleIntegral.integral_add hΦ_int hΨQ_int, hΨQ_zero, add_zero]
  have hΦ_cm_cont : Continuous (fun θ : ℝ => ‖Φ (circleMap (0 : ℂ) R θ)‖) := by
    refine continuous_norm.comp (hΦ_cont.comp_continuous (continuous_circleMap 0 R) fun θ => ?_)
    simp [norm_circleMap_zero, abs_of_pos hR0]
  have hint_norm : IntervalIntegrable
      (fun θ : ℝ => (R * K / (R - 1)) * ‖Φ (circleMap (0 : ℂ) R θ)‖) MeasureTheory.volume
      0 (2 * π) :=
    (hΦ_cm_cont.const_mul _).intervalIntegrable 0 (2 * π)
  have hpt_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      ‖deriv (circleMap (0 : ℂ) R) θ •
          (Φ (circleMap (0 : ℂ) R θ) • resolvent A (circleMap (0 : ℂ) R θ))‖ ≤
        (R * K / (R - 1)) * ‖Φ (circleMap (0 : ℂ) R θ)‖ := by
    intro θ _
    have hcm_norm : ‖circleMap (0 : ℂ) R θ‖ = R := by
      rw [norm_circleMap_zero, abs_of_pos hR0]
    have hgt : 1 < ‖circleMap (0 : ℂ) R θ‖ := by linarith
    have hres_le : ‖resolvent A (circleMap (0 : ℂ) R θ)‖ ≤ K / (R - 1) := by
      have hb := (hA _ hgt).2
      rw [hcm_norm] at hb
      exact (le_div_iff₀' hR1).mpr hb
    have hd_norm : ‖deriv (circleMap (0 : ℂ) R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, hcm_norm, Complex.norm_I, mul_one]
    rw [norm_smul, norm_smul, hd_norm]
    calc R * (‖Φ (circleMap (0 : ℂ) R θ)‖ * ‖resolvent A (circleMap (0 : ℂ) R θ)‖)
        ≤ R * (‖Φ (circleMap (0 : ℂ) R θ)‖ * (K / (R - 1))) := by gcongr
      _ = (R * K / (R - 1)) * ‖Φ (circleMap (0 : ℂ) R θ)‖ := by ring
  have hcirc_le : ‖∮ z in C((0 : ℂ), R), Φ z • resolvent A z‖ ≤
      (R * K / (R - 1)) * ∫ θ in (0 : ℝ)..(2 * π), ‖Φ (circleMap (0 : ℂ) R θ)‖ := by
    change ‖∫ θ in (0 : ℝ)..(2 * π), deriv (circleMap (0 : ℂ) R) θ •
        (Φ (circleMap (0 : ℂ) R θ) • resolvent A (circleMap (0 : ℂ) R θ))‖ ≤ _
    calc ‖∫ θ in (0 : ℝ)..(2 * π), deriv (circleMap (0 : ℂ) R) θ •
            (Φ (circleMap (0 : ℂ) R θ) • resolvent A (circleMap (0 : ℂ) R θ))‖
        ≤ ∫ θ in (0 : ℝ)..(2 * π),
            (R * K / (R - 1)) * ‖Φ (circleMap (0 : ℂ) R θ)‖ :=
          intervalIntegral.norm_integral_le_of_norm_le (by positivity)
            (Filter.Eventually.of_forall fun θ hθ => hpt_le θ (Set.Ioc_subset_Icc_self hθ)) hint_norm
      _ = (R * K / (R - 1)) * ∫ θ in (0 : ℝ)..(2 * π), ‖Φ (circleMap (0 : ℂ) R θ)‖ :=
          intervalIntegral.integral_const_mul _ _
  have h2pi_pos : 0 < 2 * π := by positivity
  have h2pi_norm : ‖(2 * ↑π * Complex.I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hAk, norm_smul, h2pi_norm]
  calc (2 * π)⁻¹ * ‖∮ z in C((0 : ℂ), R), Φ z • resolvent A z‖
      ≤ (2 * π)⁻¹ * ((R * K / (R - 1)) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖Φ (circleMap (0 : ℂ) R θ)‖) :=
        mul_le_mul_of_nonneg_left hcirc_le (inv_nonneg.mpr h2pi_pos.le)
    _ = (R * K / (2 * π * (R - 1))) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖Φ (circleMap (0 : ℂ) R θ)‖ := by
        field_simp [h2pi_pos.ne', hR1.ne']

/-- Polynomial-quotient specialization of `norm_pow_le_of_cubic_contour_interpolant`. -/
theorem norm_pow_le_of_poly_div_contour
    {A : E →L[ℂ] E} {K R : ℝ} (hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (hR : 1 < R) (k : ℕ) {N D : Polynomial ℂ}
    (hD : ∀ z : ℂ, ‖z‖ ≤ R → D.eval z ≠ 0)
    (hdvd : ((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃)) ∣ (Polynomial.X ^ k * D - N)) :
    ‖A ^ k‖ ≤ (R * K / (2 * π * (R - 1))) *
      ∫ θ in (0 : ℝ)..(2 * π),
        ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖ := by
  obtain ⟨G, hG⟩ := hdvd
  let Φ : ℂ → ℂ := fun z => N.eval z / D.eval z
  let Ψ : ℂ → ℂ := fun z => G.eval z / D.eval z
  have hΦ_diff : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ Φ z := fun z hz =>
    N.differentiableAt.div D.differentiableAt (hD z hz)
  have hΨ_diff : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ Ψ z := fun z hz =>
    G.differentiableAt.div D.differentiableAt (hD z hz)
  have hΦ_cont : ContinuousOn Φ (Metric.sphere (0 : ℂ) R) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact (hΦ_diff z hz.le).continuousAt.continuousWithinAt
  have hinterp : ∀ z : ℂ, ‖z‖ = R → z ^ k - Φ z = (z - a₁) * (z - a₂) * (z - a₃) * Ψ z := by
    intro z hz
    have hDz : D.eval z ≠ 0 := hD z hz.le
    have hev := congrArg (Polynomial.eval z) hG
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hev
    dsimp [Φ, Ψ]
    rw [sub_div' hDz, hev, mul_div_assoc]
  exact norm_pow_le_of_cubic_contour_interpolant hK hA hfac hR k hΦ_cont hΨ_diff hinterp

/-- Three distinct roots of `P : Polynomial ℂ` imply `(X - C a₁)(X - C a₂)(X - C a₃) ∣ P`. -/
theorem cubic_linear_factors_dvd_of_distinct {P : Polynomial ℂ} {a₁ a₂ a₃ : ℂ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hr1 : P.eval a₁ = 0) (hr2 : P.eval a₂ = 0) (hr3 : P.eval a₃ = 0) :
    ((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃)) ∣ P := by
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr1
  have hr2' : Q₁.eval a₂ = 0 := by
    have h := hr2
    rw [hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr2'
  have hr3' : Q₂.eval a₃ = 0 := by
    have h := hr3
    rw [hQ₁, hQ₂, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact False.elim ((sub_ne_zero.mpr h13.symm) h0)
    · exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h23.symm)
  obtain ⟨Q₃, hQ₃⟩ := Polynomial.dvd_iff_isRoot.mpr hr3'
  refine ⟨Q₃, ?_⟩
  rw [hQ₁, hQ₂, hQ₃]
  ring

end MasterContourTheorem

section PoissonAndTakenakaMalmquist

/-- For `0 < R`, `‖circleMap 0 R θ‖ ≤ R`. -/
private theorem norm_circleMap_zero_le {R : ℝ} (hR0 : 0 < R) (θ : ℝ) :
    ‖circleMap (0 : ℂ) R θ‖ ≤ R := by
  rw [norm_circleMap_zero, abs_of_pos hR0]

private theorem poisson_pt_alg {z b cb R2 w cw : ℂ}
    (hzb : z - b ≠ 0) (hw : w ≠ 0) (hcw : cw ≠ 0)
    (hw_def : w = R2 - cb * z) (hrel : R2 * (z - b) = z * cw) :
    z * Complex.I * ((z - b)⁻¹ + cb * w⁻¹) =
      R2 * ((R2 - b * cb) / (w * cw)) * Complex.I := by
  calc z * Complex.I * ((z - b)⁻¹ + cb * w⁻¹)
      = (z * Complex.I * (w + cb * (z - b))) / ((z - b) * w) := by
          rw [inv_eq_one_div, inv_eq_one_div]
          field_simp [hzb, hw]
    _ = (z * Complex.I * (R2 - b * cb)) / ((z - b) * w) := by
          congr 1
          rw [hw_def]
          ring
    _ = ((z * cw) * Complex.I * (R2 - b * cb)) / ((z - b) * w * cw) := by
          field_simp [hzb, hw, hcw]
    _ = ((R2 * (z - b)) * Complex.I * (R2 - b * cb)) / ((z - b) * w * cw) := by
          rw [← hrel]
    _ = R2 * ((R2 - b * cb) / (w * cw)) * Complex.I := by
          field_simp [hzb, hw, hcw]

private theorem tm_quot_alg {A₁ A₂ A₃ x₁ x₂ e₁ e₂ e₃ R_c s₁ s₂ s₃ : ℂ}
    (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0) (h3 : e₃ ≠ 0) :
    ((A₁ * R_c * s₁) * e₂ * e₃ + (A₂ * R_c ^ 2 * s₂) * x₁ * e₃ +
        (A₃ * R_c ^ 3 * s₃) * x₁ * x₂) / (e₁ * e₂ * e₃) =
      A₁ * ((R_c * s₁) / e₁) +
        A₂ * (((R_c * x₁) / e₁) * ((R_c * s₂) / e₂)) +
        A₃ * (((R_c * x₁) / e₁) * ((R_c * x₂) / e₂) * ((R_c * s₃) / e₃)) := by
  field_simp [h1, h2, h3]

private theorem tm_cross23_alg {cα₂ α₃ cb₁ b₁ b₂ cq₂ s₂ rs₃ e₃ : ℂ}
    (hb : cb₁ * b₁ = 1) :
    (cα₂ * (cb₁ * (cq₂ * s₂))) * (α₃ * ((b₁ * b₂) * (rs₃ / e₃))) =
      cq₂ * b₂ * ((cα₂ * α₃ * s₂ * rs₃) / e₃) := by
  have h1 : (cα₂ * (cb₁ * (cq₂ * s₂))) * (α₃ * ((b₁ * b₂) * (rs₃ / e₃))) =
      ((cα₂ * (cb₁ * (cq₂ * s₂))) * (α₃ * (b₁ * b₂) * rs₃)) / e₃ := by
    ring
  have h2 : cq₂ * b₂ * ((cα₂ * α₃ * s₂ * rs₃) / e₃) =
      (cq₂ * b₂ * (cα₂ * α₃ * s₂ * rs₃)) / e₃ := by
    ring
  rw [h1, h2]
  congr 1
  linear_combination (cα₂ * α₃ * cq₂ * s₂ * b₂ * rs₃) * hb


/-- For `‖b‖ < R` and `‖z‖ ≤ R`, `(R : ℂ) ^ 2 - starRingEnd ℂ b * z ≠ 0`. -/
theorem sq_sub_conj_mul_ne_zero {R : ℝ} {b z : ℂ} (hR0 : 0 < R) (hb : ‖b‖ < R) (hz : ‖z‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ b * z ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ b * z := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le, norm_mul,
    Complex.norm_conj] at hn
  have hlt : ‖b‖ * ‖z‖ < R ^ 2 := by
    calc ‖b‖ * ‖z‖ ≤ ‖b‖ * R := mul_le_mul_of_nonneg_left hz (norm_nonneg b)
      _ < R * R := mul_lt_mul_of_pos_right hb hR0
      _ = R ^ 2 := by ring
  linarith

/-- On the circle `‖z‖ = R`, `‖(R : ℂ) * (z - a)‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖`. -/
theorem norm_blaschke_num_eq_den {R : ℝ} (hR0 : 0 ≤ R) {a z : ℂ} (hz : ‖z‖ = R) :
    ‖(R : ℂ) * (z - a)‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := by
  have hsq : ‖(R : ℂ) * (z - a)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ^ 2 := by
    have hzz : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by
      have h := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at h
      linarith
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    have hR2_re : ((R : ℂ) ^ 2).re = R ^ 2 := by
      rw [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hR2_im : ((R : ℂ) ^ 2).im = 0 := by
      rw [sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hR2_re, hR2_im]
    linear_combination (R ^ 2 - a.re ^ 2 - a.im ^ 2) * hzz
  have hnn1 : 0 ≤ ‖(R : ℂ) * (z - a)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := norm_nonneg _
  have _ := hR0
  nlinarith

/-- Pure `circleIntegral` evaluation of the Poisson kernel on `|z| = R`:
`∫_0^{2π} (R^2 - ‖b‖^2) / ‖R^2 - conj(b) R e^{iθ}‖^2 dθ = 2π / R^2`. -/
theorem poisson_kernel_circle_integral {R : ℝ} {b : ℂ} (hR0 : 0 < R) (hb : ‖b‖ < R) :
    (∫ θ in (0 : ℝ)..(2 * π),
        (R ^ 2 - ‖b‖ ^ 2) /
          ‖(R : ℂ) ^ 2 - starRingEnd ℂ b * circleMap (0 : ℂ) R θ‖ ^ 2) =
      2 * π / R ^ 2 := by
  let f₁ : ℂ → ℂ := fun z => (z - b)⁻¹
  let f₂ : ℂ → ℂ := fun z => starRingEnd ℂ b * ((R : ℂ) ^ 2 - starRingEnd ℂ b * z)⁻¹
  have hb_ball : b ∈ Metric.ball (0 : ℂ) R := by
    rwa [Metric.mem_ball, dist_zero_right]
  have hint₁ : (∮ z in C((0 : ℂ), R), f₁ z) = 2 * ↑π * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball hb_ball
  have hf₂_diff : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f₂ z := by
    intro z hz
    dsimp [f₂]
    refine differentiableAt_const _ |>.mul (DifferentiableAt.inv ?_ (sq_sub_conj_mul_ne_zero hR0 hb hz))
    exact (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  have hf₂_cont : ContinuousOn f₂ (Metric.closedBall (0 : ℂ) R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (hf₂_diff z hz).continuousAt.continuousWithinAt
  have hint₂ : (∮ z in C((0 : ℂ), R), f₂ z) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hR0.le Set.countable_empty hf₂_cont fun z hz => ?_
    have hzle : ‖z‖ ≤ R := by
      have hlt : z ∈ Metric.ball (0 : ℂ) R := hz.1
      rw [Metric.mem_ball, dist_zero_right] at hlt
      exact hlt.le
    exact hf₂_diff z hzle
  have hf₁_int : CircleIntegrable f₁ 0 R := by
    refine ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_).circleIntegrable hR0.le
    rw [Metric.mem_sphere, dist_zero_right] at hz
    intro h0
    have heq : z = b := sub_eq_zero.mp h0
    rw [heq] at hz
    linarith
  have hf₂_int : CircleIntegrable f₂ 0 R :=
    (hf₂_cont.mono Metric.sphere_subset_closedBall).circleIntegrable hR0.le
  have hsum_int : (∮ z in C((0 : ℂ), R), (f₁ z + f₂ z)) = 2 * ↑π * Complex.I := by
    rw [circleIntegral.integral_add hf₁_int hf₂_int, hint₁, hint₂, add_zero]
  let P : ℝ → ℝ := fun θ =>
    (R ^ 2 - ‖b‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ b * circleMap (0 : ℂ) R θ‖ ^ 2
  have hpt : ∀ θ : ℝ,
      deriv (circleMap (0 : ℂ) R) θ • (f₁ (circleMap (0 : ℂ) R θ) + f₂ (circleMap (0 : ℂ) R θ)) =
        (((R ^ 2 * P θ : ℝ) : ℂ) * Complex.I) := by
    intro θ
    let z : ℂ := circleMap (0 : ℂ) R θ
    have hz_norm : ‖z‖ = R := by
      dsimp [z]; rw [norm_circleMap_zero, abs_of_pos hR0]
    have hzz : z * starRingEnd ℂ z = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm, Complex.ofReal_pow]
    have hbb : (‖b‖ : ℂ) ^ 2 = b * starRingEnd ℂ b := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    let w : ℂ := (R : ℂ) ^ 2 - starRingEnd ℂ b * z
    have hw_ne : w ≠ 0 := sq_sub_conj_mul_ne_zero hR0 hb hz_norm.le
    have hww : (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hw_conj : starRingEnd ℂ w = (R : ℂ) ^ 2 - b * starRingEnd ℂ z := by
      dsimp [w]
      simp only [map_sub, map_pow, Complex.conj_ofReal, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
    have hzb_ne : z - b ≠ 0 := by
      intro h0
      have heq : z = b := sub_eq_zero.mp h0
      rw [heq] at hz_norm
      linarith
    have hzb_rel : (R : ℂ) ^ 2 * (z - b) = z * starRingEnd ℂ w := by
      rw [hw_conj, ← hzz]
      ring
    have hd : deriv (circleMap (0 : ℂ) R) θ = z * Complex.I := deriv_circleMap 0 R θ
    change deriv (circleMap (0 : ℂ) R) θ * (f₁ z + f₂ z) =
      (((R ^ 2 * ((R ^ 2 - ‖b‖ ^ 2) / ‖w‖ ^ 2) : ℝ) : ℂ) * Complex.I)
    rw [hd]
    dsimp [f₁, f₂]
    have hcw_ne : starRingEnd ℂ w ≠ 0 :=
      fun h0 => hw_ne ((starRingEnd ℂ).injective (by simpa using h0))
    change z * Complex.I * ((z - b)⁻¹ + starRingEnd ℂ b * w⁻¹) =
      (((R ^ 2 * ((R ^ 2 - ‖b‖ ^ 2) / ‖w‖ ^ 2) : ℝ) : ℂ) * Complex.I)
    push_cast
    rw [hww, hbb]
    exact poisson_pt_alg hzb_ne hw_ne hcw_ne rfl hzb_rel
  have hP_cont : Continuous P := by
    dsimp [P]
    refine continuous_const.div ?_ fun θ => ?_
    · exact (continuous_norm.comp
        (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R)))).pow 2
    · exact pow_ne_zero 2
        (norm_pos_iff.mpr (sq_sub_conj_mul_ne_zero hR0 hb (norm_circleMap_zero_le hR0 θ))).ne'
  have hreal_eq : (2 * π : ℝ) = R ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), P θ := by
    have hc : (∮ z in C((0 : ℂ), R), (f₁ z + f₂ z)) =
        (((R ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), P θ : ℝ) : ℂ) * Complex.I) := by
      change (∫ θ in (0 : ℝ)..(2 * π),
          deriv (circleMap (0 : ℂ) R) θ •
            (f₁ (circleMap (0 : ℂ) R θ) + f₂ (circleMap (0 : ℂ) R θ))) = _
      simp_rw [hpt]
      have hmul_I : (∫ θ in (0 : ℝ)..(2 * π), (((R ^ 2 * P θ : ℝ) : ℂ) * Complex.I)) =
          (∫ θ in (0 : ℝ)..(2 * π), ((R ^ 2 * P θ : ℝ) : ℂ)) * Complex.I :=
        intervalIntegral.integral_mul_const _ _
      rw [hmul_I, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    rw [hsum_int] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      Complex.ofReal_re, Complex.ofReal_im] at him
    have h2pi_re : ((2 : ℂ) * ↑π).re = 2 * π := by simp
    have h2pi_im : ((2 : ℂ) * ↑π).im = 0 := by simp
    simpa [h2pi_re, h2pi_im] using him
  dsimp [P] at hreal_eq
  field_simp [hR0.ne']
  linarith

private theorem szego_poisson_term_norm_alg {κ z a_l a_m e_l e_m e_j : ℂ} {R r_j s_j u_l u_m : ℝ}
    {k : ℕ}
    (hR0 : 0 < R) (he_j : e_j ≠ 0) (he_l : e_l ≠ 0) (he_m : e_m ≠ 0)
    (hbl_l : ‖z - a_l‖ / ‖e_l‖ = R⁻¹) (hbl_m : ‖z - a_m‖ / ‖e_m‖ = R⁻¹)
    (hκ : ‖κ‖ = r_j ^ k * s_j ^ 2 * u_l * u_m) :
    ‖(κ * (z - a_l) * (z - a_m) * e_l * e_m) / (e_j ^ 2 * e_l ^ 2 * e_m ^ 2)‖ =
      (r_j ^ k * s_j * (u_l / R) * (u_m / R)) * (s_j / ‖e_j‖ ^ 2) := by
  have halg : (κ * (z - a_l) * (z - a_m) * e_l * e_m) / (e_j ^ 2 * e_l ^ 2 * e_m ^ 2) =
      κ * ((z - a_l) / e_l) * ((z - a_m) / e_m) / (e_j ^ 2) := by
    field_simp [he_j, he_l, he_m]
  rw [halg, norm_div, norm_mul, norm_mul, norm_div, norm_div, hbl_l, hbl_m, norm_pow, hκ]
  field_simp [hR0.ne']

private theorem szego_poisson_dvd {a₁ a₂ a₃ : ℂ} {R : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (k : ℕ) :
    let d₁ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₁) * Polynomial.X
    let d₂ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₂) * Polynomial.X
    let d₃ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₃) * Polynomial.X
    let s₁ : ℂ := ((R ^ 2 - ‖a₁‖ ^ 2 : ℝ) : ℂ)
    let s₂ : ℂ := ((R ^ 2 - ‖a₂‖ ^ 2 : ℝ) : ℂ)
    let s₃ : ℂ := ((R ^ 2 - ‖a₃‖ ^ 2 : ℝ) : ℂ)
    let κ₁ : ℂ := a₁ ^ k * s₁ ^ 2 *
      (((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₁) / (a₁ - a₂)) *
      (((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₁) / (a₁ - a₃))
    let κ₂ : ℂ := a₂ ^ k * s₂ ^ 2 *
      (((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₂) / (a₂ - a₁)) *
      (((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₂) / (a₂ - a₃))
    let κ₃ : ℂ := a₃ ^ k * s₃ ^ 2 *
      (((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₃) / (a₃ - a₁)) *
      (((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₃) / (a₃ - a₂))
    let N : Polynomial ℂ :=
      Polynomial.C κ₁ * (Polynomial.X - Polynomial.C a₂) * (Polynomial.X - Polynomial.C a₃) *
          d₂ * d₃ +
        Polynomial.C κ₂ * (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₃) *
          d₁ * d₃ +
        Polynomial.C κ₃ * (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
          d₁ * d₂
    ((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃)) ∣
      (Polynomial.X ^ k * (d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2) - N) := by
  intro d₁ d₂ d₃ s₁ s₂ s₃ κ₁ κ₂ κ₃ N
  have hs_eq : ∀ b : ℂ,
      (Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ b) * Polynomial.X).eval b =
        ((R ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) := by
    intro b
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm (starRingEnd ℂ b) b, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hs1_eq : d₁.eval a₁ = s₁ := hs_eq a₁
  have hs2_eq : d₂.eval a₂ = s₂ := hs_eq a₂
  have hs3_eq : d₃.eval a₃ = s₃ := hs_eq a₃
  refine cubic_linear_factors_dvd_of_distinct h12 h13 h23 ?_ ?_ ?_
  · simp only [N, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul,
      add_zero]
    rw [hs1_eq]
    have hd2_a1 : d₂.eval a₁ = (R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₁ := by
      simp only [d₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hd3_a1 : d₃.eval a₁ = (R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₁ := by
      simp only [d₃, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hd2_a1, hd3_a1]
    dsimp only [κ₁]
    field_simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h13]
    ring
  · simp only [N, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul,
      zero_add, add_zero]
    rw [hs2_eq]
    have hd1_a2 : d₁.eval a₂ = (R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₂ := by
      simp only [d₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hd3_a2 : d₃.eval a₂ = (R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₂ := by
      simp only [d₃, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hd1_a2, hd3_a2]
    dsimp only [κ₂]
    field_simp [sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr h23]
    ring
  · simp only [N, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul,
      zero_add]
    rw [hs3_eq]
    have hd1_a3 : d₁.eval a₃ = (R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₃ := by
      simp only [d₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hd2_a3 : d₂.eval a₃ = (R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₃ := by
      simp only [d₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hd1_a3, hd2_a3]
    dsimp only [κ₃]
    field_simp [sub_ne_zero.mpr h13.symm, sub_ne_zero.mpr h23.symm]
    ring

private theorem blaschke_eval_div_norm {R : ℝ} {a z : ℂ}
    (hR0 : 0 < R) (hb : ‖a‖ < R) (hz_norm : ‖z‖ = R) :
    ‖z - a‖ /
        ‖(Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).eval z‖ =
      R⁻¹ := by
  have hne : (R : ℂ) ^ 2 - starRingEnd ℂ a * z ≠ 0 :=
    sq_sub_conj_mul_ne_zero hR0 hb hz_norm.le
  have hdn :
      ‖(Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a) * Polynomial.X).eval z‖ =
        ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hbl := norm_blaschke_num_eq_den hR0.le (a := a) hz_norm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le] at hbl
  have hdpos : 0 < ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr hne
  rw [hdn, div_eq_iff hdpos.ne', ← hbl]
  field_simp [hR0.ne']

private theorem poisson_term_intervalIntegrable {R C : ℝ} {b : ℂ}
    (hR0 : 0 < R) (hb : ‖b‖ < R) :
    IntervalIntegrable
      (fun θ => C * ((R ^ 2 - ‖b‖ ^ 2) /
        ‖(R : ℂ) ^ 2 - starRingEnd ℂ b * circleMap (0 : ℂ) R θ‖ ^ 2))
      MeasureTheory.volume 0 (2 * π) := by
  refine (continuous_const.mul (continuous_const.div ((continuous_norm.comp
    (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R)))).pow 2) fun θ => ?_)).intervalIntegrable 0 (2 * π)
  exact pow_ne_zero 2 (norm_pos_iff.mpr (sq_sub_conj_mul_ne_zero hR0 hb
    (norm_circleMap_zero_le hR0 θ))).ne'

private theorem szego_poisson_single_eval_norm {R : ℝ} {a_j a_l a_m z : ℂ} {k : ℕ}
    (hR0 : 0 < R) (hb_j : ‖a_j‖ < R) (hb_l : ‖a_l‖ < R) (hb_m : ‖a_m‖ < R)
    (hz_norm : ‖z‖ = R) :
    let d_j : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a_j) * Polynomial.X
    let d_l : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a_l) * Polynomial.X
    let d_m : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a_m) * Polynomial.X
    let s_j : ℂ := ((R ^ 2 - ‖a_j‖ ^ 2 : ℝ) : ℂ)
    let κ : ℂ := a_j ^ k * s_j ^ 2 *
      (((R : ℂ) ^ 2 - starRingEnd ℂ a_l * a_j) / (a_j - a_l)) *
      (((R : ℂ) ^ 2 - starRingEnd ℂ a_m * a_j) / (a_j - a_m))
    let N_j : Polynomial ℂ :=
      Polynomial.C κ * (Polynomial.X - Polynomial.C a_l) * (Polynomial.X - Polynomial.C a_m) *
        d_l * d_m
    ‖N_j.eval z / (d_j.eval z ^ 2 * d_l.eval z ^ 2 * d_m.eval z ^ 2)‖ =
      (‖a_j‖ ^ k * (R ^ 2 - ‖a_j‖ ^ 2) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ a_l * a_j‖ / (R * ‖a_j - a_l‖)) *
        (‖(R : ℂ) ^ 2 - starRingEnd ℂ a_m * a_j‖ / (R * ‖a_j - a_m‖))) *
      ((R ^ 2 - ‖a_j‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a_j * z‖ ^ 2) := by
  intro d_j d_l d_m s_j κ N_j
  have hdj_ev : d_j.eval z = (R : ℂ) ^ 2 - starRingEnd ℂ a_j * z := by
    simp only [d_j, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hdl_ev : d_l.eval z = (R : ℂ) ^ 2 - starRingEnd ℂ a_l * z := by
    simp only [d_l, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hdm_ev : d_m.eval z = (R : ℂ) ^ 2 - starRingEnd ℂ a_m * z := by
    simp only [d_m, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hd_j : d_j.eval z ≠ 0 := by rw [hdj_ev]; exact sq_sub_conj_mul_ne_zero hR0 hb_j hz_norm.le
  have hd_l : d_l.eval z ≠ 0 := by rw [hdl_ev]; exact sq_sub_conj_mul_ne_zero hR0 hb_l hz_norm.le
  have hd_m : d_m.eval z ≠ 0 := by rw [hdm_ev]; exact sq_sub_conj_mul_ne_zero hR0 hb_m hz_norm.le
  have hbl_l : ‖z - a_l‖ / ‖d_l.eval z‖ = R⁻¹ := blaschke_eval_div_norm hR0 hb_l hz_norm
  have hbl_m : ‖z - a_m‖ / ‖d_m.eval z‖ = R⁻¹ := blaschke_eval_div_norm hR0 hb_m hz_norm
  have hs_nn : 0 ≤ R ^ 2 - ‖a_j‖ ^ 2 := by nlinarith [norm_nonneg a_j]
  have hs_norm : ‖s_j‖ = R ^ 2 - ‖a_j‖ ^ 2 := by
    dsimp [s_j]; rw [Complex.norm_real, Real.norm_of_nonneg hs_nn]
  have hN_ev : N_j.eval z = κ * (z - a_l) * (z - a_m) * d_l.eval z * d_m.eval z := by
    simp only [N_j, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hκ : ‖κ‖ = ‖a_j‖ ^ k * (R ^ 2 - ‖a_j‖ ^ 2) ^ 2 *
      (‖(R : ℂ) ^ 2 - starRingEnd ℂ a_l * a_j‖ / ‖a_j - a_l‖) *
      (‖(R : ℂ) ^ 2 - starRingEnd ℂ a_m * a_j‖ / ‖a_j - a_m‖) := by
    simp only [κ, norm_mul, norm_div, norm_pow, hs_norm]
  rw [hN_ev, szego_poisson_term_norm_alg hR0 hd_j hd_l hd_m hbl_l hbl_m hκ, hdj_ev]
  field_simp [hR0.ne']

/-- Szegő–Poisson `1 + 1 + 1` single-circle Banach power bound for distinct roots
`a₁, a₂, a₃` in the closed unit disk and any exterior radius `R > 1`. -/
theorem norm_pow_le_szego_poisson_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K R : ℝ} (hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (ha₃ : ‖a₃‖ ≤ 1)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hR : 1 < R) (k : ℕ) :
    ‖A ^ k‖ ≤
      (K / (R * (R - 1))) *
        (‖a₁‖ ^ k * (R ^ 2 - ‖a₁‖ ^ 2) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₁‖ / (R * ‖a₁ - a₂‖)) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₁‖ / (R * ‖a₁ - a₃‖)) +
          ‖a₂‖ ^ k * (R ^ 2 - ‖a₂‖ ^ 2) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₂‖ / (R * ‖a₂ - a₁‖)) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₂‖ / (R * ‖a₂ - a₃‖)) +
          ‖a₃‖ ^ k * (R ^ 2 - ‖a₃‖ ^ 2) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₃‖ / (R * ‖a₃ - a₁‖)) *
            (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₃‖ / (R * ‖a₃ - a₂‖))) := by
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hb1 : ‖a₁‖ < R := lt_of_le_of_lt ha₁ hR
  have hb2 : ‖a₂‖ < R := lt_of_le_of_lt ha₂ hR
  have hb3 : ‖a₃‖ < R := lt_of_le_of_lt ha₃ hR
  let d₁ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₁) * Polynomial.X
  let d₂ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₂) * Polynomial.X
  let d₃ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₃) * Polynomial.X
  let D : Polynomial ℂ := d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2
  let s₁ : ℂ := ((R ^ 2 - ‖a₁‖ ^ 2 : ℝ) : ℂ)
  let s₂ : ℂ := ((R ^ 2 - ‖a₂‖ ^ 2 : ℝ) : ℂ)
  let s₃ : ℂ := ((R ^ 2 - ‖a₃‖ ^ 2 : ℝ) : ℂ)
  let κ₁ : ℂ := a₁ ^ k * s₁ ^ 2 *
    (((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₁) / (a₁ - a₂)) *
    (((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₁) / (a₁ - a₃))
  let κ₂ : ℂ := a₂ ^ k * s₂ ^ 2 *
    (((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₂) / (a₂ - a₁)) *
    (((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₂) / (a₂ - a₃))
  let κ₃ : ℂ := a₃ ^ k * s₃ ^ 2 *
    (((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₃) / (a₃ - a₁)) *
    (((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₃) / (a₃ - a₂))
  let N₁ : Polynomial ℂ :=
    Polynomial.C κ₁ * (Polynomial.X - Polynomial.C a₂) * (Polynomial.X - Polynomial.C a₃) * d₂ * d₃
  let N₂ : Polynomial ℂ :=
    Polynomial.C κ₂ * (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₃) * d₁ * d₃
  let N₃ : Polynomial ℂ :=
    Polynomial.C κ₃ * (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) * d₁ * d₂
  let N : Polynomial ℂ := N₁ + N₂ + N₃
  have hD_ne : ∀ z : ℂ, ‖z‖ ≤ R → D.eval z ≠ 0 := by
    intro z hz
    simp only [D, Polynomial.eval_mul, Polynomial.eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (by simpa [d₁] using sq_sub_conj_mul_ne_zero hR0 hb1 hz))
        (pow_ne_zero 2 (by simpa [d₂] using sq_sub_conj_mul_ne_zero hR0 hb2 hz)))
      (pow_ne_zero 2 (by simpa [d₃] using sq_sub_conj_mul_ne_zero hR0 hb3 hz))
  have hmain := norm_pow_le_of_poly_div_contour hK hA hfac hR k (N := N) (D := D) hD_ne
    (szego_poisson_dvd (R := R) h12 h13 h23 k)
  let C₁ : ℝ := ‖a₁‖ ^ k * (R ^ 2 - ‖a₁‖ ^ 2) *
    (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₁‖ / (R * ‖a₁ - a₂‖)) *
    (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₁‖ / (R * ‖a₁ - a₃‖))
  let C₂ : ℝ := ‖a₂‖ ^ k * (R ^ 2 - ‖a₂‖ ^ 2) *
    (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₂‖ / (R * ‖a₂ - a₁‖)) *
    (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * a₂‖ / (R * ‖a₂ - a₃‖))
  let C₃ : ℝ := ‖a₃‖ ^ k * (R ^ 2 - ‖a₃‖ ^ 2) *
    (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₃‖ / (R * ‖a₃ - a₁‖)) *
    (‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * a₃‖ / (R * ‖a₃ - a₂‖))
  let P₁ : ℝ → ℝ := fun θ =>
    (R ^ 2 - ‖a₁‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * circleMap (0 : ℂ) R θ‖ ^ 2
  let P₂ : ℝ → ℝ := fun θ =>
    (R ^ 2 - ‖a₂‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * circleMap (0 : ℂ) R θ‖ ^ 2
  let P₃ : ℝ → ℝ := fun θ =>
    (R ^ 2 - ‖a₃‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * circleMap (0 : ℂ) R θ‖ ^ 2
  have hpt_bound : ∀ θ : ℝ,
      ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖ ≤
        C₁ * P₁ θ + C₂ * P₂ θ + C₃ * P₃ θ := by
    intro θ
    let z : ℂ := circleMap (0 : ℂ) R θ
    have hz_norm : ‖z‖ = R := by dsimp [z]; rw [norm_circleMap_zero, abs_of_pos hR0]
    have hsplit : N.eval z / D.eval z =
        N₁.eval z / D.eval z + N₂.eval z / D.eval z + N₃.eval z / D.eval z := by
      simp only [N, Polynomial.eval_add, add_div]
    have hD_ev : D.eval z = d₁.eval z ^ 2 * d₂.eval z ^ 2 * d₃.eval z ^ 2 := by
      simp only [D, Polynomial.eval_mul, Polynomial.eval_pow]
    have ht1 : ‖N₁.eval z / D.eval z‖ = C₁ * P₁ θ := by
      rw [hD_ev]
      exact szego_poisson_single_eval_norm hR0 hb1 hb2 hb3 hz_norm
    have ht2 : ‖N₂.eval z / D.eval z‖ = C₂ * P₂ θ := by
      have hDc2 : D.eval z = d₂.eval z ^ 2 * d₁.eval z ^ 2 * d₃.eval z ^ 2 := by rw [hD_ev]; ring
      rw [hDc2]
      exact szego_poisson_single_eval_norm hR0 hb2 hb1 hb3 hz_norm
    have ht3 : ‖N₃.eval z / D.eval z‖ = C₃ * P₃ θ := by
      have hDc3 : D.eval z = d₃.eval z ^ 2 * d₁.eval z ^ 2 * d₂.eval z ^ 2 := by rw [hD_ev]; ring
      rw [hDc3]
      exact szego_poisson_single_eval_norm hR0 hb3 hb1 hb2 hz_norm
    change ‖N.eval z / D.eval z‖ ≤ _
    rw [hsplit, ← ht1, ← ht2, ← ht3]
    exact norm_add₃_le
  have hcont_lhs : Continuous
      (fun θ : ℝ => ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖) := by
    refine continuous_norm.comp ((N.continuous.comp (continuous_circleMap 0 R)).div
      (D.continuous.comp (continuous_circleMap 0 R)) fun θ => ?_)
    exact hD_ne _ (norm_circleMap_zero_le hR0 θ)
  have hP1_int : IntervalIntegrable (fun θ => C₁ * P₁ θ) MeasureTheory.volume 0 (2 * π) :=
    poisson_term_intervalIntegrable hR0 hb1
  have hP2_int : IntervalIntegrable (fun θ => C₂ * P₂ θ) MeasureTheory.volume 0 (2 * π) :=
    poisson_term_intervalIntegrable hR0 hb2
  have hP3_int : IntervalIntegrable (fun θ => C₃ * P₃ θ) MeasureTheory.volume 0 (2 * π) :=
    poisson_term_intervalIntegrable hR0 hb3
  have hint_le : (∫ θ in (0 : ℝ)..(2 * π),
      ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖) ≤
      (2 * π / R ^ 2) * (C₁ + C₂ + C₃) := by
    calc (∫ θ in (0 : ℝ)..(2 * π),
            ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖)
        ≤ ∫ θ in (0 : ℝ)..(2 * π), (C₁ * P₁ θ + C₂ * P₂ θ + C₃ * P₃ θ) :=
          intervalIntegral.integral_mono_on (by positivity)
            (hcont_lhs.intervalIntegrable 0 (2 * π))
            ((hP1_int.add hP2_int).add hP3_int)
            fun θ _ => hpt_bound θ
      _ = C₁ * (∫ θ in (0 : ℝ)..(2 * π), P₁ θ) +
            C₂ * (∫ θ in (0 : ℝ)..(2 * π), P₂ θ) +
            C₃ * (∫ θ in (0 : ℝ)..(2 * π), P₃ θ) := by
          rw [intervalIntegral.integral_add (hP1_int.add hP2_int) hP3_int,
            intervalIntegral.integral_add hP1_int hP2_int,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
      _ = (2 * π / R ^ 2) * (C₁ + C₂ + C₃) := by
          rw [poisson_kernel_circle_integral hR0 hb1, poisson_kernel_circle_integral hR0 hb2,
            poisson_kernel_circle_integral hR0 hb3]
          ring
  have h2pi_pos : 0 < 2 * π := by positivity
  have hpref_nn : 0 ≤ R * K / (2 * π * (R - 1)) := by positivity
  calc ‖A ^ k‖
      ≤ (R * K / (2 * π * (R - 1))) *
          ∫ θ in (0 : ℝ)..(2 * π),
            ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖ := hmain
    _ ≤ (R * K / (2 * π * (R - 1))) * ((2 * π / R ^ 2) * (C₁ + C₂ + C₃)) :=
        mul_le_mul_of_nonneg_left hint_le hpref_nn
    _ = (K / (R * (R - 1))) * (C₁ + C₂ + C₃) := by
        field_simp [hR0.ne', hR1.ne', h2pi_pos.ne']

/-- Newton–Blaschke general polynomial-divisibility Banach power bound on `|z| = R > 1` (valid for
both distinct and coincident cubic roots `a₁, a₂, a₃`). -/
theorem norm_pow_le_newton_blaschke_of_dvd_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K R : ℝ} (hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {a₁ a₂ a₃ c₀ c₁ c₂ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (ha₃ : ‖a₃‖ ≤ 1) (hR : 1 < R) (k : ℕ)
    (hdvd :
      let d₁ : Polynomial ℂ :=
        Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₁) * Polynomial.X
      let d₂ : Polynomial ℂ :=
        Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₂) * Polynomial.X
      let d₃ : Polynomial ℂ :=
        Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₃) * Polynomial.X
      let s₁ : ℂ := ((R ^ 2 - ‖a₁‖ ^ 2 : ℝ) : ℂ)
      let s₂ : ℂ := ((R ^ 2 - ‖a₂‖ ^ 2 : ℝ) : ℂ)
      let s₃ : ℂ := ((R ^ 2 - ‖a₃‖ ^ 2 : ℝ) : ℂ)
      let N : Polynomial ℂ :=
        Polynomial.C (c₀ * s₁ ^ 2) * d₂ ^ 2 * d₃ ^ 2 +
          Polynomial.C (c₁ * (R : ℂ) * s₂ ^ 2) * (Polynomial.X - Polynomial.C a₁) * d₁ * d₃ ^ 2 +
          Polynomial.C (c₂ * (R : ℂ) ^ 2 * s₃ ^ 2) *
            (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) * d₁ * d₂
      ((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
        (Polynomial.X - Polynomial.C a₃)) ∣
        (Polynomial.X ^ k * (d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2) - N)) :
    ‖A ^ k‖ ≤
      (K / (R * (R - 1))) *
        (‖c₀‖ * (R ^ 2 - ‖a₁‖ ^ 2) + ‖c₁‖ * (R ^ 2 - ‖a₂‖ ^ 2) + ‖c₂‖ * (R ^ 2 - ‖a₃‖ ^ 2)) := by
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hb1 : ‖a₁‖ < R := lt_of_le_of_lt ha₁ hR
  have hb2 : ‖a₂‖ < R := lt_of_le_of_lt ha₂ hR
  have hb3 : ‖a₃‖ < R := lt_of_le_of_lt ha₃ hR
  let d₁ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₁) * Polynomial.X
  let d₂ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₂) * Polynomial.X
  let d₃ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₃) * Polynomial.X
  let D : Polynomial ℂ := d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2
  let s₁ : ℂ := ((R ^ 2 - ‖a₁‖ ^ 2 : ℝ) : ℂ)
  let s₂ : ℂ := ((R ^ 2 - ‖a₂‖ ^ 2 : ℝ) : ℂ)
  let s₃ : ℂ := ((R ^ 2 - ‖a₃‖ ^ 2 : ℝ) : ℂ)
  let N₁ : Polynomial ℂ := Polynomial.C (c₀ * s₁ ^ 2) * d₂ ^ 2 * d₃ ^ 2
  let N₂ : Polynomial ℂ :=
    Polynomial.C (c₁ * (R : ℂ) * s₂ ^ 2) * (Polynomial.X - Polynomial.C a₁) * d₁ * d₃ ^ 2
  let N₃ : Polynomial ℂ :=
    Polynomial.C (c₂ * (R : ℂ) ^ 2 * s₃ ^ 2) *
      (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) * d₁ * d₂
  let N : Polynomial ℂ := N₁ + N₂ + N₃
  have hd1_ne : ∀ z : ℂ, ‖z‖ ≤ R → d₁.eval z ≠ 0 := fun z hz => by
    simpa [d₁] using sq_sub_conj_mul_ne_zero hR0 hb1 hz
  have hd2_ne : ∀ z : ℂ, ‖z‖ ≤ R → d₂.eval z ≠ 0 := fun z hz => by
    simpa [d₂] using sq_sub_conj_mul_ne_zero hR0 hb2 hz
  have hd3_ne : ∀ z : ℂ, ‖z‖ ≤ R → d₃.eval z ≠ 0 := fun z hz => by
    simpa [d₃] using sq_sub_conj_mul_ne_zero hR0 hb3 hz
  have hD_ne : ∀ z : ℂ, ‖z‖ ≤ R → D.eval z ≠ 0 := fun z hz => by
    simp only [D, Polynomial.eval_mul, Polynomial.eval_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hd1_ne z hz)) (pow_ne_zero 2 (hd2_ne z hz)))
      (pow_ne_zero 2 (hd3_ne z hz))
  have hmain := norm_pow_le_of_poly_div_contour hK hA hfac hR k (N := N) (D := D) hD_ne hdvd
  let C₁ : ℝ := ‖c₀‖ * (R ^ 2 - ‖a₁‖ ^ 2)
  let C₂ : ℝ := ‖c₁‖ * (R ^ 2 - ‖a₂‖ ^ 2)
  let C₃ : ℝ := ‖c₂‖ * (R ^ 2 - ‖a₃‖ ^ 2)
  let P₁ : ℝ → ℝ := fun θ =>
    (R ^ 2 - ‖a₁‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * circleMap (0 : ℂ) R θ‖ ^ 2
  let P₂ : ℝ → ℝ := fun θ =>
    (R ^ 2 - ‖a₂‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * circleMap (0 : ℂ) R θ‖ ^ 2
  let P₃ : ℝ → ℝ := fun θ =>
    (R ^ 2 - ‖a₃‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * circleMap (0 : ℂ) R θ‖ ^ 2
  have hpt_bound : ∀ θ : ℝ,
      ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖ ≤
        C₁ * P₁ θ + C₂ * P₂ θ + C₃ * P₃ θ := by
    intro θ
    let z : ℂ := circleMap (0 : ℂ) R θ
    have hz_norm : ‖z‖ = R := by dsimp [z]; rw [norm_circleMap_zero, abs_of_pos hR0]
    have hd1z : d₁.eval z ≠ 0 := hd1_ne z hz_norm.le
    have hd2z : d₂.eval z ≠ 0 := hd2_ne z hz_norm.le
    have hd3z : d₃.eval z ≠ 0 := hd3_ne z hz_norm.le
    have hsplit : N.eval z / D.eval z =
        N₁.eval z / D.eval z + N₂.eval z / D.eval z + N₃.eval z / D.eval z := by
      simp only [N, Polynomial.eval_add, add_div]
    have hbl1 : ‖z - a₁‖ / ‖d₁.eval z‖ = R⁻¹ := by
      have hb := norm_blaschke_num_eq_den hR0.le (a := a₁) hz_norm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le] at hb
      have hdn : ‖d₁.eval z‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z‖ := by simp [d₁]
      have hdpos : 0 < ‖d₁.eval z‖ := norm_pos_iff.mpr hd1z
      rw [div_eq_iff hdpos.ne', hdn, ← hb]; field_simp [hR0.ne']
    have hbl2 : ‖z - a₂‖ / ‖d₂.eval z‖ = R⁻¹ := by
      have hb := norm_blaschke_num_eq_den hR0.le (a := a₂) hz_norm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le] at hb
      have hdn : ‖d₂.eval z‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z‖ := by simp [d₂]
      have hdpos : 0 < ‖d₂.eval z‖ := norm_pos_iff.mpr hd2z
      rw [div_eq_iff hdpos.ne', hdn, ← hb]; field_simp [hR0.ne']
    have hs1_norm : ‖s₁‖ = R ^ 2 - ‖a₁‖ ^ 2 := by
      dsimp [s₁]; rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg a₁])]
    have hs2_norm : ‖s₂‖ = R ^ 2 - ‖a₂‖ ^ 2 := by
      dsimp [s₂]; rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg a₂])]
    have hs3_norm : ‖s₃‖ = R ^ 2 - ‖a₃‖ ^ 2 := by
      dsimp [s₃]; rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg a₃])]
    have hR_norm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have ht1 : ‖N₁.eval z / D.eval z‖ = C₁ * P₁ θ := by
      have halg : N₁.eval z / D.eval z = (c₀ * s₁ ^ 2) / (d₁.eval z ^ 2) := by
        simp only [N₁, D, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
        field_simp [hd1z, hd2z, hd3z]
      rw [halg]
      simp only [norm_div, norm_mul, norm_pow, hs1_norm]
      have hd1n : ‖d₁.eval z‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z‖ := by simp [d₁]
      rw [hd1n]; dsimp [C₁, P₁, z]; ring
    have ht2 : ‖N₂.eval z / D.eval z‖ = C₂ * P₂ θ := by
      have halg : N₂.eval z / D.eval z =
          (c₁ * (R : ℂ) * s₂ ^ 2) * ((z - a₁) / d₁.eval z) / (d₂.eval z ^ 2) := by
        simp only [N₂, D, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hd1z, hd2z, hd3z]
      rw [halg]
      simp only [norm_div, norm_mul, norm_pow, hs2_norm, hbl1, hR_norm]
      have hd2n : ‖d₂.eval z‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z‖ := by simp [d₂]
      rw [hd2n]; dsimp [C₂, P₂, z]; field_simp [hR0.ne']
    have ht3 : ‖N₃.eval z / D.eval z‖ = C₃ * P₃ θ := by
      have halg : N₃.eval z / D.eval z =
          (c₂ * (R : ℂ) ^ 2 * s₃ ^ 2) * ((z - a₁) / d₁.eval z) * ((z - a₂) / d₂.eval z) /
            (d₃.eval z ^ 2) := by
        simp only [N₃, D, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hd1z, hd2z, hd3z]
      rw [halg]
      simp only [norm_div, norm_mul, norm_pow, hs3_norm, hbl1, hbl2, hR_norm]
      have hd3n : ‖d₃.eval z‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z‖ := by simp [d₃]
      rw [hd3n]; dsimp [C₃, P₃, z]; field_simp [hR0.ne']
    change ‖N.eval z / D.eval z‖ ≤ _
    rw [hsplit, ← ht1, ← ht2, ← ht3]
    exact norm_add₃_le
  have hcont_lhs : Continuous
      (fun θ : ℝ => ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖) := by
    refine continuous_norm.comp ((N.continuous.comp (continuous_circleMap 0 R)).div
      (D.continuous.comp (continuous_circleMap 0 R)) fun θ => ?_)
    exact hD_ne _ (norm_circleMap_zero_le hR0 θ)
  have hP1_int : IntervalIntegrable (fun θ => C₁ * P₁ θ) MeasureTheory.volume 0 (2 * π) := by
    refine (continuous_const.mul (continuous_const.div ((continuous_norm.comp
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R)))).pow 2) fun θ => ?_)).intervalIntegrable 0 (2 * π)
    exact pow_ne_zero 2 (norm_pos_iff.mpr (sq_sub_conj_mul_ne_zero hR0 hb1
      (norm_circleMap_zero_le hR0 θ))).ne'
  have hP2_int : IntervalIntegrable (fun θ => C₂ * P₂ θ) MeasureTheory.volume 0 (2 * π) := by
    refine (continuous_const.mul (continuous_const.div ((continuous_norm.comp
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R)))).pow 2) fun θ => ?_)).intervalIntegrable 0 (2 * π)
    exact pow_ne_zero 2 (norm_pos_iff.mpr (sq_sub_conj_mul_ne_zero hR0 hb2
      (norm_circleMap_zero_le hR0 θ))).ne'
  have hP3_int : IntervalIntegrable (fun θ => C₃ * P₃ θ) MeasureTheory.volume 0 (2 * π) := by
    refine (continuous_const.mul (continuous_const.div ((continuous_norm.comp
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R)))).pow 2) fun θ => ?_)).intervalIntegrable 0 (2 * π)
    exact pow_ne_zero 2 (norm_pos_iff.mpr (sq_sub_conj_mul_ne_zero hR0 hb3
      (norm_circleMap_zero_le hR0 θ))).ne'
  have hint_le : (∫ θ in (0 : ℝ)..(2 * π),
      ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖) ≤
      (2 * π / R ^ 2) * (C₁ + C₂ + C₃) := by
    calc (∫ θ in (0 : ℝ)..(2 * π),
            ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖)
        ≤ ∫ θ in (0 : ℝ)..(2 * π), (C₁ * P₁ θ + C₂ * P₂ θ + C₃ * P₃ θ) :=
          intervalIntegral.integral_mono_on (by positivity)
            (hcont_lhs.intervalIntegrable 0 (2 * π))
            ((hP1_int.add hP2_int).add hP3_int)
            fun θ _ => hpt_bound θ
      _ = C₁ * (∫ θ in (0 : ℝ)..(2 * π), P₁ θ) +
            C₂ * (∫ θ in (0 : ℝ)..(2 * π), P₂ θ) +
            C₃ * (∫ θ in (0 : ℝ)..(2 * π), P₃ θ) := by
          rw [intervalIntegral.integral_add (hP1_int.add hP2_int) hP3_int,
            intervalIntegral.integral_add hP1_int hP2_int,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
      _ = (2 * π / R ^ 2) * (C₁ + C₂ + C₃) := by
          rw [poisson_kernel_circle_integral hR0 hb1, poisson_kernel_circle_integral hR0 hb2,
            poisson_kernel_circle_integral hR0 hb3]
          ring
  have h2pi_pos : 0 < 2 * π := by positivity
  calc ‖A ^ k‖
      ≤ (R * K / (2 * π * (R - 1))) *
          ∫ θ in (0 : ℝ)..(2 * π),
            ‖N.eval (circleMap (0 : ℂ) R θ) / D.eval (circleMap (0 : ℂ) R θ)‖ := hmain
    _ ≤ (R * K / (2 * π * (R - 1))) * ((2 * π / R ^ 2) * (C₁ + C₂ + C₃)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (K / (R * (R - 1))) * (C₁ + C₂ + C₃) := by
        field_simp [hR0.ne', hR1.ne', h2pi_pos.ne']

/-- Orthogonality of a Takenaka–Malmquist cross term on `|z| = R`:
`∫_0^{2π} conj(R / (R^2 - conj(a) z)) * (R(z - a) / (R^2 - conj(a) z)) * g(z) dθ = 0` for any
`g : ℂ → ℂ` holomorphic on `|z| ≤ R`. -/
theorem takenaka_malmquist_cross_integral_zero {R : ℝ} {a : ℂ} {g : ℂ → ℂ}
    (hR0 : 0 < R) (ha : ‖a‖ < R) (hg : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ g z) :
    (∫ θ in (0 : ℝ)..(2 * π),
        starRingEnd ℂ ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * circleMap (0 : ℂ) R θ)) *
          (((R : ℂ) * (circleMap (0 : ℂ) R θ - a)) /
            ((R : ℂ) ^ 2 - starRingEnd ℂ a * circleMap (0 : ℂ) R θ)) *
          g (circleMap (0 : ℂ) R θ)) = 0 := by
  let h : ℂ → ℂ := fun z => (-Complex.I) * (g z / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z))
  have hh_diff : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ h z := by
    intro z hz
    dsimp [h]
    refine (differentiableAt_const _).mul ((hg z hz).div ?_ (sq_sub_conj_mul_ne_zero hR0 ha hz))
    exact (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  have hh_cont : ContinuousOn h (Metric.closedBall (0 : ℂ) R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (hh_diff z hz).continuousAt.continuousWithinAt
  have hzero : (∮ z in C((0 : ℂ), R), h z) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hR0.le Set.countable_empty hh_cont fun z hz => ?_
    have hzle : ‖z‖ ≤ R := by
      have hlt : z ∈ Metric.ball (0 : ℂ) R := hz.1
      rw [Metric.mem_ball, dist_zero_right] at hlt
      exact hlt.le
    exact hh_diff z hzle
  have hpt : ∀ θ : ℝ,
      starRingEnd ℂ ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * circleMap (0 : ℂ) R θ)) *
          (((R : ℂ) * (circleMap (0 : ℂ) R θ - a)) /
            ((R : ℂ) ^ 2 - starRingEnd ℂ a * circleMap (0 : ℂ) R θ)) *
          g (circleMap (0 : ℂ) R θ) =
        deriv (circleMap (0 : ℂ) R) θ • h (circleMap (0 : ℂ) R θ) := by
    intro θ
    let z : ℂ := circleMap (0 : ℂ) R θ
    have hz_norm : ‖z‖ = R := by dsimp [z]; rw [norm_circleMap_zero, abs_of_pos hR0]
    have hzz : z * starRingEnd ℂ z = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm, Complex.ofReal_pow]
    let w : ℂ := (R : ℂ) ^ 2 - starRingEnd ℂ a * z
    have hw_ne : w ≠ 0 := sq_sub_conj_mul_ne_zero hR0 ha hz_norm.le
    have hcw_ne : starRingEnd ℂ w ≠ 0 := fun h0 => hw_ne ((starRingEnd ℂ).injective (by simpa using h0))
    have hw_conj : starRingEnd ℂ w = (R : ℂ) ^ 2 - a * starRingEnd ℂ z := by
      dsimp [w]
      simp only [map_sub, map_pow, Complex.conj_ofReal, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
    have hza_rel : (R : ℂ) ^ 2 * (z - a) = z * starRingEnd ℂ w := by
      rw [hw_conj, ← hzz]; ring
    have hd : deriv (circleMap (0 : ℂ) R) θ = z * Complex.I := deriv_circleMap 0 R θ
    change starRingEnd ℂ ((R : ℂ) / w) * (((R : ℂ) * (z - a)) / w) * g z =
      deriv (circleMap (0 : ℂ) R) θ * h z
    rw [hd, map_div₀, Complex.conj_ofReal]
    dsimp [h]
    change ((R : ℂ) / starRingEnd ℂ w) * (((R : ℂ) * (z - a)) / w) * g z =
      (z * Complex.I) * (-Complex.I * (g z / w))
    field_simp [hw_ne, hcw_ne]
    rw [hza_rel, Complex.I_sq]
    ring
  change (∫ θ in (0 : ℝ)..(2 * π),
      deriv (circleMap (0 : ℂ) R) θ • h (circleMap (0 : ℂ) R θ)) = 0 at hzero
  simp_rw [hpt]
  exact hzero

/-- **Takenaka–Malmquist `L²` orthonormality on `|z| = R`**: for any `a₁, a₂, a₃` in `|z| < R`
and any coefficients `α₁, α₂, α₃ : ℂ`,
`∫_0^{2π} ‖α₁ φ₁(R e^{iθ}) + α₂ φ₂(R e^{iθ}) + α₃ φ₃(R e^{iθ})‖^2 dθ = 2π (‖α₁‖^2 + ‖α₂‖^2 + ‖α₃‖^2)`. -/
theorem takenaka_malmquist_l2_integral {R : ℝ} {a₁ a₂ a₃ α₁ α₂ α₃ : ℂ}
    (hR0 : 0 < R) (hb1 : ‖a₁‖ < R) (hb2 : ‖a₂‖ < R) (hb3 : ‖a₃‖ < R) :
    let s₁ : ℝ := Real.sqrt (R ^ 2 - ‖a₁‖ ^ 2)
    let s₂ : ℝ := Real.sqrt (R ^ 2 - ‖a₂‖ ^ 2)
    let s₃ : ℝ := Real.sqrt (R ^ 2 - ‖a₃‖ ^ 2)
    let φ₁ : ℂ → ℂ := fun z => ((R : ℂ) * (s₁ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z)
    let B₁ : ℂ → ℂ := fun z => ((R : ℂ) * (z - a₁)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z)
    let B₂ : ℂ → ℂ := fun z => ((R : ℂ) * (z - a₂)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z)
    let φ₂ : ℂ → ℂ := fun z =>
      B₁ z * (((R : ℂ) * (s₂ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z))
    let φ₃ : ℂ → ℂ := fun z =>
      B₁ z * B₂ z * (((R : ℂ) * (s₃ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z))
    (∫ θ in (0 : ℝ)..(2 * π),
      ‖α₁ * φ₁ (circleMap (0 : ℂ) R θ) + α₂ * φ₂ (circleMap (0 : ℂ) R θ) +
        α₃ * φ₃ (circleMap (0 : ℂ) R θ)‖ ^ 2) =
      2 * π * (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 + ‖α₃‖ ^ 2) := by
  let s₁ : ℝ := Real.sqrt (R ^ 2 - ‖a₁‖ ^ 2)
  let s₂ : ℝ := Real.sqrt (R ^ 2 - ‖a₂‖ ^ 2)
  let s₃ : ℝ := Real.sqrt (R ^ 2 - ‖a₃‖ ^ 2)
  let φ₁ : ℂ → ℂ := fun z => ((R : ℂ) * (s₁ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z)
  let B₁ : ℂ → ℂ := fun z => ((R : ℂ) * (z - a₁)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z)
  let B₂ : ℂ → ℂ := fun z => ((R : ℂ) * (z - a₂)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z)
  let φ₂ : ℂ → ℂ := fun z => B₁ z * (((R : ℂ) * (s₂ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z))
  let φ₃ : ℂ → ℂ := fun z =>
    B₁ z * B₂ z * (((R : ℂ) * (s₃ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z))
  let u₁ : ℝ → ℂ := fun θ => α₁ * φ₁ (circleMap (0 : ℂ) R θ)
  let u₂ : ℝ → ℂ := fun θ => α₂ * φ₂ (circleMap (0 : ℂ) R θ)
  let u₃ : ℝ → ℂ := fun θ => α₃ * φ₃ (circleMap (0 : ℂ) R θ)
  have hexp : ∀ θ : ℝ, ‖u₁ θ + u₂ θ + u₃ θ‖ ^ 2 =
      ‖u₁ θ‖ ^ 2 + ‖u₂ θ‖ ^ 2 + ‖u₃ θ‖ ^ 2 +
        2 * (starRingEnd ℂ (u₁ θ) * u₂ θ + starRingEnd ℂ (u₁ θ) * u₃ θ +
          starRingEnd ℂ (u₂ θ) * u₃ θ).re := by
    intro θ
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hB1_norm : ∀ θ : ℝ, ‖B₁ (circleMap (0 : ℂ) R θ)‖ = 1 := by
    intro θ
    let z : ℂ := circleMap (0 : ℂ) R θ
    have hz_norm : ‖z‖ = R := by dsimp [z]; rw [norm_circleMap_zero, abs_of_pos hR0]
    have hden_pos : 0 < ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z‖ :=
      norm_pos_iff.mpr (sq_sub_conj_mul_ne_zero hR0 hb1 hz_norm.le)
    dsimp [B₁]
    rw [norm_div, norm_blaschke_num_eq_den hR0.le hz_norm, div_self hden_pos.ne']
  have hB2_norm : ∀ θ : ℝ, ‖B₂ (circleMap (0 : ℂ) R θ)‖ = 1 := by
    intro θ
    let z : ℂ := circleMap (0 : ℂ) R θ
    have hz_norm : ‖z‖ = R := by dsimp [z]; rw [norm_circleMap_zero, abs_of_pos hR0]
    have hden_pos : 0 < ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z‖ :=
      norm_pos_iff.mpr (sq_sub_conj_mul_ne_zero hR0 hb2 hz_norm.le)
    dsimp [B₂]
    rw [norm_div, norm_blaschke_num_eq_den hR0.le hz_norm, div_self hden_pos.ne']
  have hs1_sq : s₁ ^ 2 = R ^ 2 - ‖a₁‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg a₁])
  have hs2_sq : s₂ ^ 2 = R ^ 2 - ‖a₂‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg a₂])
  have hs3_sq : s₃ ^ 2 = R ^ 2 - ‖a₃‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg a₃])
  have hR_norm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hs1_norm : ‖(s₁ : ℂ)‖ = s₁ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs2_norm : ‖(s₂ : ℂ)‖ = s₂ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs3_norm : ‖(s₃ : ℂ)‖ = s₃ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hdiag1 : (∫ θ in (0 : ℝ)..(2 * π), ‖u₁ θ‖ ^ 2) = 2 * π * ‖α₁‖ ^ 2 := by
    have hpt1 : ∀ θ : ℝ, ‖u₁ θ‖ ^ 2 = (‖α₁‖ ^ 2 * R ^ 2) *
        ((R ^ 2 - ‖a₁‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₁ * circleMap (0 : ℂ) R θ‖ ^ 2) := by
      intro θ; dsimp [u₁, φ₁]
      rw [norm_mul, norm_div, norm_mul, hR_norm, hs1_norm, mul_pow, div_pow, mul_pow, hs1_sq]
      ring
    simp_rw [hpt1, intervalIntegral.integral_const_mul, poisson_kernel_circle_integral hR0 hb1]
    field_simp [hR0.ne']
  have hdiag2 : (∫ θ in (0 : ℝ)..(2 * π), ‖u₂ θ‖ ^ 2) = 2 * π * ‖α₂‖ ^ 2 := by
    have hpt2 : ∀ θ : ℝ, ‖u₂ θ‖ ^ 2 = (‖α₂‖ ^ 2 * R ^ 2) *
        ((R ^ 2 - ‖a₂‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₂ * circleMap (0 : ℂ) R θ‖ ^ 2) := by
      intro θ; dsimp [u₂, φ₂]
      rw [norm_mul, norm_mul, hB1_norm, one_mul, norm_div, norm_mul, hR_norm, hs2_norm,
        mul_pow, div_pow, mul_pow, hs2_sq]
      ring
    simp_rw [hpt2, intervalIntegral.integral_const_mul, poisson_kernel_circle_integral hR0 hb2]
    field_simp [hR0.ne']
  have hdiag3 : (∫ θ in (0 : ℝ)..(2 * π), ‖u₃ θ‖ ^ 2) = 2 * π * ‖α₃‖ ^ 2 := by
    have hpt3 : ∀ θ : ℝ, ‖u₃ θ‖ ^ 2 = (‖α₃‖ ^ 2 * R ^ 2) *
        ((R ^ 2 - ‖a₃‖ ^ 2) / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a₃ * circleMap (0 : ℂ) R θ‖ ^ 2) := by
      intro θ; dsimp [u₃, φ₃]
      rw [norm_mul, norm_mul, norm_mul, hB1_norm, hB2_norm, mul_one, one_mul, norm_div,
        norm_mul, hR_norm, hs3_norm, mul_pow, div_pow, mul_pow, hs3_sq]
      ring
    simp_rw [hpt3, intervalIntegral.integral_const_mul, poisson_kernel_circle_integral hR0 hb3]
    field_simp [hR0.ne']
  have hcross12 : (∫ θ in (0 : ℝ)..(2 * π), starRingEnd ℂ (u₁ θ) * u₂ θ) = 0 := by
    let g12 : ℂ → ℂ := fun z =>
      (starRingEnd ℂ α₁ * α₂ * (s₁ : ℂ) * ((R : ℂ) * (s₂ : ℂ))) /
        ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z)
    have hg12 : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ g12 z := fun z hz =>
      (differentiableAt_const _).div
        ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
        (sq_sub_conj_mul_ne_zero hR0 hb2 hz)
    have hpt12 : ∀ θ : ℝ, starRingEnd ℂ (u₁ θ) * u₂ θ =
        starRingEnd ℂ ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * circleMap (0 : ℂ) R θ)) *
          B₁ (circleMap (0 : ℂ) R θ) * g12 (circleMap (0 : ℂ) R θ) := by
      intro θ; dsimp [u₁, u₂, φ₁, φ₂, g12]; simp only [map_mul, map_div₀, Complex.conj_ofReal]; ring
    simp_rw [hpt12]
    exact takenaka_malmquist_cross_integral_zero hR0 hb1 hg12
  have hcross13 : (∫ θ in (0 : ℝ)..(2 * π), starRingEnd ℂ (u₁ θ) * u₃ θ) = 0 := by
    let g13 : ℂ → ℂ := fun z =>
      (starRingEnd ℂ α₁ * α₃ * (s₁ : ℂ)) * B₂ z *
        (((R : ℂ) * (s₃ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z))
    have hg13 : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ g13 z := by
      intro z hz; dsimp [g13, B₂]
      refine ((differentiableAt_const _).mul ?_).mul ?_
      · exact ((differentiableAt_const _).mul (differentiableAt_id.sub
          (differentiableAt_const _))).div
          ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
          (sq_sub_conj_mul_ne_zero hR0 hb2 hz)
      · exact (differentiableAt_const _).div
          ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
          (sq_sub_conj_mul_ne_zero hR0 hb3 hz)
    have hpt13 : ∀ θ : ℝ, starRingEnd ℂ (u₁ θ) * u₃ θ =
        starRingEnd ℂ ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * circleMap (0 : ℂ) R θ)) *
          B₁ (circleMap (0 : ℂ) R θ) * g13 (circleMap (0 : ℂ) R θ) := by
      intro θ; dsimp [u₁, u₃, φ₁, φ₃, g13]; simp only [map_mul, map_div₀, Complex.conj_ofReal]; ring
    simp_rw [hpt13]
    exact takenaka_malmquist_cross_integral_zero hR0 hb1 hg13
  have hcross23 : (∫ θ in (0 : ℝ)..(2 * π), starRingEnd ℂ (u₂ θ) * u₃ θ) = 0 := by
    let g23 : ℂ → ℂ := fun z =>
      (starRingEnd ℂ α₂ * α₃ * (s₂ : ℂ) * ((R : ℂ) * (s₃ : ℂ))) /
        ((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z)
    have hg23 : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ g23 z := fun z hz =>
      (differentiableAt_const _).div
        ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
        (sq_sub_conj_mul_ne_zero hR0 hb3 hz)
    have hpt23 : ∀ θ : ℝ, starRingEnd ℂ (u₂ θ) * u₃ θ =
        starRingEnd ℂ ((R : ℂ) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * circleMap (0 : ℂ) R θ)) *
          B₂ (circleMap (0 : ℂ) R θ) * g23 (circleMap (0 : ℂ) R θ) := by
      intro θ
      have hB1_unit : starRingEnd ℂ (B₁ (circleMap (0 : ℂ) R θ)) * B₁ (circleMap (0 : ℂ) R θ) =
          1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hB1_norm θ]; norm_num
      have hconj_q2 :
          starRingEnd ℂ (((R : ℂ) * (s₂ : ℂ)) /
            ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * circleMap (0 : ℂ) R θ)) =
          starRingEnd ℂ ((R : ℂ) /
            ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * circleMap (0 : ℂ) R θ)) * (s₂ : ℂ) := by
        rw [mul_div_right_comm, map_mul, Complex.conj_ofReal]
      dsimp only [u₂, u₃, φ₂, φ₃, g23]
      rw [map_mul, map_mul, hconj_q2]
      exact tm_cross23_alg hB1_unit
    simp_rw [hpt23]
    exact takenaka_malmquist_cross_integral_zero hR0 hb2 hg23
  have hu1_cont : Continuous u₁ :=
    continuous_const.mul (continuous_const.div
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R))) fun θ =>
        sq_sub_conj_mul_ne_zero hR0 hb1 (norm_circleMap_zero_le hR0 θ))
  have hB1_cont : Continuous (fun θ : ℝ => B₁ (circleMap (0 : ℂ) R θ)) :=
    ((continuous_const.mul ((continuous_circleMap 0 R).sub continuous_const))).div
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R))) fun θ =>
        sq_sub_conj_mul_ne_zero hR0 hb1 (norm_circleMap_zero_le hR0 θ)
  have hB2_cont : Continuous (fun θ : ℝ => B₂ (circleMap (0 : ℂ) R θ)) :=
    ((continuous_const.mul ((continuous_circleMap 0 R).sub continuous_const))).div
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R))) fun θ =>
        sq_sub_conj_mul_ne_zero hR0 hb2 (norm_circleMap_zero_le hR0 θ)
  have hu2_cont : Continuous u₂ :=
    continuous_const.mul (hB1_cont.mul (continuous_const.div
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R))) fun θ =>
        sq_sub_conj_mul_ne_zero hR0 hb2 (norm_circleMap_zero_le hR0 θ)))
  have hu3_cont : Continuous u₃ :=
    continuous_const.mul ((hB1_cont.mul hB2_cont).mul (continuous_const.div
      (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R))) fun θ =>
        sq_sub_conj_mul_ne_zero hR0 hb3 (norm_circleMap_zero_le hR0 θ)))
  have hc12_cont : Continuous (fun θ : ℝ => starRingEnd ℂ (u₁ θ) * u₂ θ) :=
    (Complex.continuous_conj.comp hu1_cont).mul hu2_cont
  have hc13_cont : Continuous (fun θ : ℝ => starRingEnd ℂ (u₁ θ) * u₃ θ) :=
    (Complex.continuous_conj.comp hu1_cont).mul hu3_cont
  have hc23_cont : Continuous (fun θ : ℝ => starRingEnd ℂ (u₂ θ) * u₃ θ) :=
    (Complex.continuous_conj.comp hu2_cont).mul hu3_cont
  have hc12_i : IntervalIntegrable (fun θ => starRingEnd ℂ (u₁ θ) * u₂ θ) MeasureTheory.volume 0 (2 * π) :=
    hc12_cont.intervalIntegrable 0 (2 * π)
  have hc13_i : IntervalIntegrable (fun θ => starRingEnd ℂ (u₁ θ) * u₃ θ) MeasureTheory.volume 0 (2 * π) :=
    hc13_cont.intervalIntegrable 0 (2 * π)
  have hc23_i : IntervalIntegrable (fun θ => starRingEnd ℂ (u₂ θ) * u₃ θ) MeasureTheory.volume 0 (2 * π) :=
    hc23_cont.intervalIntegrable 0 (2 * π)
  have hcross_re_zero :
      (∫ θ in (0 : ℝ)..(2 * π),
        (starRingEnd ℂ (u₁ θ) * u₂ θ + starRingEnd ℂ (u₁ θ) * u₃ θ +
          starRingEnd ℂ (u₂ θ) * u₃ θ).re) = 0 := by
    have hsum_c : (∫ θ in (0 : ℝ)..(2 * π),
        (starRingEnd ℂ (u₁ θ) * u₂ θ + starRingEnd ℂ (u₁ θ) * u₃ θ +
          starRingEnd ℂ (u₂ θ) * u₃ θ)) = 0 := by
      rw [intervalIntegral.integral_add (hc12_i.add hc13_i) hc23_i,
        intervalIntegral.integral_add hc12_i hc13_i,
        hcross12, hcross13, hcross23, add_zero, add_zero]
    have hre := Complex.reCLM.intervalIntegral_comp_comm ((hc12_i.add hc13_i).add hc23_i)
    change (∫ θ in (0 : ℝ)..(2 * π),
      Complex.reCLM (starRingEnd ℂ (u₁ θ) * u₂ θ + starRingEnd ℂ (u₁ θ) * u₃ θ +
        starRingEnd ℂ (u₂ θ) * u₃ θ)) = 0
    rw [hre, hsum_c, map_zero]
  change (∫ θ in (0 : ℝ)..(2 * π), ‖u₁ θ + u₂ θ + u₃ θ‖ ^ 2) = _
  simp_rw [hexp]
  have hd1_i : IntervalIntegrable (fun θ => ‖u₁ θ‖ ^ 2) MeasureTheory.volume 0 (2 * π) :=
    ((continuous_norm.comp hu1_cont).pow 2).intervalIntegrable 0 (2 * π)
  have hd2_i : IntervalIntegrable (fun θ => ‖u₂ θ‖ ^ 2) MeasureTheory.volume 0 (2 * π) :=
    ((continuous_norm.comp hu2_cont).pow 2).intervalIntegrable 0 (2 * π)
  have hd3_i : IntervalIntegrable (fun θ => ‖u₃ θ‖ ^ 2) MeasureTheory.volume 0 (2 * π) :=
    ((continuous_norm.comp hu3_cont).pow 2).intervalIntegrable 0 (2 * π)
  have hcr_i : IntervalIntegrable
      (fun θ => 2 * (starRingEnd ℂ (u₁ θ) * u₂ θ + starRingEnd ℂ (u₁ θ) * u₃ θ +
        starRingEnd ℂ (u₂ θ) * u₃ θ).re) MeasureTheory.volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((hc12_cont.add hc13_cont).add hc23_cont))).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_add ((hd1_i.add hd2_i).add hd3_i) hcr_i,
    intervalIntegral.integral_add (hd1_i.add hd2_i) hd3_i,
    intervalIntegral.integral_add hd1_i hd2_i,
    intervalIntegral.integral_const_mul, hdiag1, hdiag2, hdiag3, hcross_re_zero, mul_zero,
    add_zero]
  ring

/-- **Takenaka–Malmquist Square Banach power bound**: if `G(z) = α₁ φ₁(z) + α₂ φ₂(z) + α₃ φ₃(z)`
has `G(z)^2 ≡ z^k` modulo `(z - a₁)(z - a₂)(z - a₃)` (expressed via polynomial divisibility of the
cleared numerator, valid for both distinct and coincident roots), then
`‖A ^ k‖ ≤ (R / (R - 1)) * (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 + ‖α₃‖ ^ 2) * K`. -/
theorem norm_pow_le_takenaka_malmquist_sq_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K R : ℝ} (hK : 0 ≤ K) (hA : IsKreissBounded A K)
    {a₁ a₂ a₃ α₁ α₂ α₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (ha₃ : ‖a₃‖ ≤ 1) (hR : 1 < R) (k : ℕ)
    (hdvd :
      let d₁ : Polynomial ℂ :=
        Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₁) * Polynomial.X
      let d₂ : Polynomial ℂ :=
        Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₂) * Polynomial.X
      let d₃ : Polynomial ℂ :=
        Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₃) * Polynomial.X
      let r₁ : ℂ := ((Real.sqrt (R ^ 2 - ‖a₁‖ ^ 2) : ℝ) : ℂ)
      let r₂ : ℂ := ((Real.sqrt (R ^ 2 - ‖a₂‖ ^ 2) : ℝ) : ℂ)
      let r₃ : ℂ := ((Real.sqrt (R ^ 2 - ‖a₃‖ ^ 2) : ℝ) : ℂ)
      let M : Polynomial ℂ :=
        Polynomial.C (α₁ * (R : ℂ) * r₁) * d₂ * d₃ +
          Polynomial.C (α₂ * (R : ℂ) ^ 2 * r₂) * (Polynomial.X - Polynomial.C a₁) * d₃ +
          Polynomial.C (α₃ * (R : ℂ) ^ 3 * r₃) *
            (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂)
      ((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
        (Polynomial.X - Polynomial.C a₃)) ∣
        (Polynomial.X ^ k * (d₁ * d₂ * d₃) ^ 2 - M ^ 2)) :
    ‖A ^ k‖ ≤ (R / (R - 1)) * (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 + ‖α₃‖ ^ 2) * K := by
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hb1 : ‖a₁‖ < R := lt_of_le_of_lt ha₁ hR
  have hb2 : ‖a₂‖ < R := lt_of_le_of_lt ha₂ hR
  have hb3 : ‖a₃‖ < R := lt_of_le_of_lt ha₃ hR
  let d₁ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₁) * Polynomial.X
  let d₂ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₂) * Polynomial.X
  let d₃ : Polynomial ℂ := Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₃) * Polynomial.X
  let D₀ : Polynomial ℂ := d₁ * d₂ * d₃
  let s₁ : ℝ := Real.sqrt (R ^ 2 - ‖a₁‖ ^ 2)
  let s₂ : ℝ := Real.sqrt (R ^ 2 - ‖a₂‖ ^ 2)
  let s₃ : ℝ := Real.sqrt (R ^ 2 - ‖a₃‖ ^ 2)
  let M : Polynomial ℂ :=
    Polynomial.C (α₁ * (R : ℂ) * (s₁ : ℂ)) * d₂ * d₃ +
      Polynomial.C (α₂ * (R : ℂ) ^ 2 * (s₂ : ℂ)) * (Polynomial.X - Polynomial.C a₁) * d₃ +
      Polynomial.C (α₃ * (R : ℂ) ^ 3 * (s₃ : ℂ)) *
        (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂)
  have hD_ne : ∀ z : ℂ, ‖z‖ ≤ R → (D₀ ^ 2).eval z ≠ 0 := fun z hz => by
    simp only [D₀, Polynomial.eval_pow, Polynomial.eval_mul]
    exact pow_ne_zero 2 (mul_ne_zero
      (mul_ne_zero (by simpa [d₁] using sq_sub_conj_mul_ne_zero hR0 hb1 hz)
        (by simpa [d₂] using sq_sub_conj_mul_ne_zero hR0 hb2 hz))
      (by simpa [d₃] using sq_sub_conj_mul_ne_zero hR0 hb3 hz))
  have hmain := norm_pow_le_of_poly_div_contour hK hA hfac hR k (N := M ^ 2) (D := D₀ ^ 2)
    hD_ne hdvd
  let φ₁ : ℂ → ℂ := fun z => ((R : ℂ) * (s₁ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z)
  let B₁ : ℂ → ℂ := fun z => ((R : ℂ) * (z - a₁)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z)
  let B₂ : ℂ → ℂ := fun z => ((R : ℂ) * (z - a₂)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z)
  let φ₂ : ℂ → ℂ := fun z => B₁ z * (((R : ℂ) * (s₂ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z))
  let φ₃ : ℂ → ℂ := fun z =>
    B₁ z * B₂ z * (((R : ℂ) * (s₃ : ℂ)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z))
  have hpt : ∀ θ : ℝ,
      ‖(M ^ 2).eval (circleMap (0 : ℂ) R θ) / (D₀ ^ 2).eval (circleMap (0 : ℂ) R θ)‖ =
        ‖α₁ * φ₁ (circleMap (0 : ℂ) R θ) + α₂ * φ₂ (circleMap (0 : ℂ) R θ) +
          α₃ * φ₃ (circleMap (0 : ℂ) R θ)‖ ^ 2 := by
    intro θ
    let z : ℂ := circleMap (0 : ℂ) R θ
    have hd1z : (R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z ≠ 0 :=
      sq_sub_conj_mul_ne_zero hR0 hb1 (norm_circleMap_zero_le hR0 θ)
    have hd2z : (R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z ≠ 0 :=
      sq_sub_conj_mul_ne_zero hR0 hb2 (norm_circleMap_zero_le hR0 θ)
    have hd3z : (R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z ≠ 0 :=
      sq_sub_conj_mul_ne_zero hR0 hb3 (norm_circleMap_zero_le hR0 θ)
    have hD0_ev : D₀.eval z = ((R : ℂ) ^ 2 - starRingEnd ℂ a₁ * z) *
        ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z) * ((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z) := by
      simp [D₀, d₁, d₂, d₃]
    have hM_ev : M.eval z =
        (α₁ * (R : ℂ) * (s₁ : ℂ)) * ((R : ℂ) ^ 2 - starRingEnd ℂ a₂ * z) *
            ((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z) +
          (α₂ * (R : ℂ) ^ 2 * (s₂ : ℂ)) * (z - a₁) * ((R : ℂ) ^ 2 - starRingEnd ℂ a₃ * z) +
          (α₃ * (R : ℂ) ^ 3 * (s₃ : ℂ)) * (z - a₁) * (z - a₂) := by
      simp [M, d₂, d₃]
    have hquot : M.eval z / D₀.eval z = α₁ * φ₁ z + α₂ * φ₂ z + α₃ * φ₃ z := by
      rw [hM_ev, hD0_ev]
      exact tm_quot_alg hd1z hd2z hd3z
    change ‖(M ^ 2).eval z / (D₀ ^ 2).eval z‖ = _
    rw [Polynomial.eval_pow, Polynomial.eval_pow, ← div_pow, hquot, norm_pow]
  simp_rw [hpt] at hmain
  have hl2 := takenaka_malmquist_l2_integral (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) hR0 hb1 hb2 hb3
  dsimp only at hl2
  rw [hl2] at hmain
  have h2pi_pos : 0 < 2 * π := by positivity
  calc ‖A ^ k‖
      ≤ (R * K / (2 * π * (R - 1))) * (2 * π * (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 + ‖α₃‖ ^ 2)) := hmain
    _ = (R / (R - 1)) * (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 + ‖α₃‖ ^ 2) * K := by
        field_simp [hR1.ne', h2pi_pos.ne']

end PoissonAndTakenakaMalmquist

end TruthMines.CubicKreissPowerBounds
