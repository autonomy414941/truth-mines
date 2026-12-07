import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TruthMines.QuadraticKreissPowerBounds.Defs

/-!
# First-Power Kreiss Bounds in Arbitrary Hilbert and Banach Spaces

All-dimension first-power bounds for discrete-time Kreiss-bounded operators:
- On any complex Hilbert space `H`, `IsKreissBounded A K` with `1 ≤ K` implies
  `‖A‖ ≤ sharpKreissBound K = 2 * (K + √(K ^ 2 - 1))`, proved via a Möbius-transformed
  contraction and the Schwarz lemma.
- On any complex Banach space `E`, `IsKreissBounded A K` with `1 ≤ K` implies
  `‖A‖ ≤ 4 * K`, proved via the Cauchy integral formula for the first derivative.
-/

set_option autoImplicit false

open scoped InnerProductSpace Real

namespace TruthMines.QuadraticKreissPowerBounds

section HilbertFirstPower

/-- Contractive identity for the operator Möbius transform on a complex Hilbert space:
if `‖F‖ ≤ 1` and `t ∈ [0, 1]` with `u = y - t • F y` and `v = F y - t • y`, then `‖v‖ ≤ ‖u‖`. -/
private theorem norm_mobius_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
    rw [h1, h2]
    ring
  have hFy : ‖F y‖ ≤ ‖y‖ :=
    (F.le_opNorm y).trans (by simpa using mul_le_mul_of_nonneg_right hF (norm_nonneg y))
  have hsq1 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hsq2 : 0 ≤ ‖y‖ ^ 2 - ‖F y‖ ^ 2 := by nlinarith [norm_nonneg (F y), norm_nonneg y]
  have hle : ‖F y - (t : ℂ) • y‖ ^ 2 ≤ ‖y - (t : ℂ) • F y‖ ^ 2 := by
    linarith [mul_nonneg hsq1 hsq2]
  nlinarith [norm_nonneg (F y - (t : ℂ) • y), norm_nonneg (y - (t : ℂ) • F y)]

/-- Parametric Hilbert-space first-power Kreiss bound: for every `r ∈ (0, 1)` with `t = (1 - r) / K`,
`‖A‖ ≤ (1 - t ^ 2) / (t * r)`. -/
private theorem norm_le_of_hilbert_param {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} {K r : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) (hr0 : 0 < r) (hr1 : r < 1) :
    ‖A‖ ≤ (1 - ((1 - r) / K) ^ 2) / (((1 - r) / K) * r) := by
  let t : ℝ := (1 - r) / K
  have hKpos : 0 < K := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hKpos
  have ht1 : t < 1 := (div_lt_one hKpos).mpr (by linarith)
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have h1t2_ne : ((1 - t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t2_pos.ne'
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
        rw [hinv_norm]
        exact (one_lt_inv₀ hrw_pos).mpr hrw_lt
      exact (TruthMines.Core.isUnit_one_sub_smul_iff hrw_ne).mpr (hA _ hgt).1
  have hF_zero : F 0 = (t : ℂ) • (1 : H →L[ℂ] H) := by
    simp [F]
  have hF_norm : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖F w‖ ≤ 1 := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0, hF_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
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
        rw [hinv_norm]
        exact (one_lt_inv₀ hrw_pos).mpr hrw_lt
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
              have hne : r * ‖w‖ ≠ 0 := hrw_pos.ne'
              field_simp [hne]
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
  have hG_zero : G 0 = 0 := by
    simp [G, hF_zero]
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
    exact norm_mobius_le ht0.le ht1.le (hF_norm w hw) y
  have hF_diff : ∀ w : ℂ, ‖w‖ ≤ 1 → DifferentiableAt ℂ F w := by
    intro w hw
    have hinv : DifferentiableAt ℂ (fun ζ : ℂ => Ring.inverse (1 - ζ • A)) ((r : ℂ) * w) :=
      TruthMines.Core.differentiableAt_ringInverse_one_sub_smul A (hunit1 w hw)
    have hmul : DifferentiableAt ℂ (fun z : ℂ => (r : ℂ) * z) w :=
      differentiableAt_id.const_mul (r : ℂ)
    exact (hinv.comp w hmul).const_smul (t : ℂ)
  have hG2_diff : ∀ w : ℂ, ‖w‖ ≤ 1 →
      DifferentiableAt ℂ (fun z : ℂ => Ring.inverse (1 - (t : ℂ) • F z)) w := by
    intro w hw
    have hsub : DifferentiableAt ℂ (fun z : ℂ => (1 : H →L[ℂ] H) - (t : ℂ) • F z) w :=
      (differentiableAt_const _).sub ((hF_diff w hw).const_smul (t : ℂ))
    exact (differentiableAt_inverse (hunit2 w hw)).comp w hsub
  have hG_diffOn : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hwle : ‖w‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hw.le
    have h1 : DifferentiableAt ℂ (fun z : ℂ => F z - (t : ℂ) • (1 : H →L[ℂ] H)) w :=
      (hF_diff w hwle).sub (differentiableAt_const _)
    exact (h1.mul (hG2_diff w hwle)).differentiableWithinAt
  have hG_maps : Set.MapsTo G (Metric.ball (0 : ℂ) 1) (Metric.closedBall (G 0) 1) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_closedBall, hG_zero, dist_zero_right]
    exact hG_norm w hw.le
  have hF_deriv : HasDerivAt F (((t * r : ℝ) : ℂ) • A) 0 := by
    have h0 := TruthMines.Core.hasDerivAt_ringInverse_one_sub_smul_zero A
    have hr_deriv : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have hcomp : HasDerivAt (fun z : ℂ => Ring.inverse (1 - ((r : ℂ) * z) • A))
        ((r : ℂ) • A) 0 :=
      h0.scomp_of_eq (0 : ℂ) hr_deriv (by simp)
    have hsmul := hcomp.const_smul (t : ℂ)
    convert hsmul using 1
    rw [Complex.ofReal_mul, smul_smul]
  have hinv0 : Ring.inverse (1 - (t : ℂ) • F 0) =
      (((1 - t ^ 2 : ℝ) : ℂ)⁻¹) • (1 : H →L[ℂ] H) := by
    have hval : (1 : H →L[ℂ] H) - (t : ℂ) • F 0 =
        ((1 - t ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [hF_zero, smul_smul]
      have hc : ((1 - t ^ 2 : ℝ) : ℂ) = 1 - (t : ℂ) * (t : ℂ) := by
        push_cast
        ring
      rw [hc, sub_smul, one_smul]
    rw [hval]
    refine TruthMines.Core.ringInverse_eq_of_mul_eq_one ?_ ?_
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ h1t2_ne, one_smul, mul_one]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ h1t2_ne, one_smul, mul_one]
  have hG_deriv : HasDerivAt G (((t * r / (1 - t ^ 2) : ℝ) : ℂ) • A) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => F z - (t : ℂ) • (1 : H →L[ℂ] H))
        (((t * r : ℝ) : ℂ) • A) 0 :=
      hF_deriv.sub_const ((t : ℂ) • (1 : H →L[ℂ] H))
    have h2 : HasDerivAt (fun z : ℂ => Ring.inverse (1 - (t : ℂ) • F z))
        (deriv (fun z : ℂ => Ring.inverse (1 - (t : ℂ) • F z)) 0) 0 :=
      (hG2_diff 0 (by simp)).hasDerivAt
    have hmul := h1.mul h2
    convert hmul using 1
    rw [hinv0, hF_zero, sub_self, zero_mul, add_zero, smul_mul_smul_comm, mul_one]
    congr 1
    push_cast
    rw [div_eq_mul_inv]
  have hschwarz : ‖deriv G 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hG_diffOn hG_maps zero_lt_one
  rw [hG_deriv.deriv, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (mul_nonneg ht0.le hr0.le) h1t2_pos.le)] at hschwarz
  have htr_pos : 0 < t * r := mul_pos ht0 hr0
  rw [le_div_iff₀ htr_pos]
  have hmul_le : (t * r) * ‖A‖ ≤ 1 - t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hschwarz h1t2_pos.le
    have hne : 1 - t ^ 2 ≠ 0 := h1t2_pos.ne'
    have hsimp : t * r / (1 - t ^ 2) * ‖A‖ * (1 - t ^ 2) = t * r * ‖A‖ := by
      field_simp [hne]
    linarith
  linarith

/-- All-dimension Hilbert-space first-power Kreiss bound: if `A` is a bounded operator on a
complex Hilbert space with `IsKreissBounded A K` and `1 ≤ K`, then
`‖A‖ ≤ sharpKreissBound K = 2 * (K + √(K ^ 2 - 1))`. -/
theorem norm_le_sharpKreissBound_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) :
    ‖A‖ ≤ sharpKreissBound K := by
  by_cases hKgt : 1 < K
  · have hKpos : 0 < K := by linarith
    have hKinv_lt : K⁻¹ < 1 := inv_lt_one_of_one_lt₀ hKgt
    have hKinv_nn : 0 ≤ K⁻¹ := inv_nonneg.mpr hKpos.le
    have hrad_pos : 0 < 1 - K⁻¹ ^ 2 := by nlinarith
    let ℓ : ℝ := Real.sqrt (1 - K⁻¹ ^ 2)
    have hℓ_pos : 0 < ℓ := Real.sqrt_pos.mpr hrad_pos
    have hℓ_sq : ℓ ^ 2 = 1 - K⁻¹ ^ 2 := Real.sq_sqrt hrad_pos.le
    let r : ℝ := ℓ / (1 + ℓ)
    have hr0 : 0 < r := div_pos hℓ_pos (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hbound := norm_le_of_hilbert_param hK hA hr0 hr1
    have hsqrt_eq : Real.sqrt (K ^ 2 - 1) = K * ℓ := by
      have hsq : (K * ℓ) ^ 2 = K ^ 2 - 1 := by
        calc (K * ℓ) ^ 2 = K ^ 2 * ℓ ^ 2 := by ring
          _ = K ^ 2 * (1 - K⁻¹ ^ 2) := by rw [hℓ_sq]
          _ = K ^ 2 - 1 := by field_simp [hKpos.ne']
      rw [← hsq, Real.sqrt_sq (mul_nonneg hKpos.le hℓ_pos.le)]
    have hrhs : (1 - ((1 - r) / K) ^ 2) / (((1 - r) / K) * r) = sharpKreissBound K := by
      unfold sharpKreissBound
      rw [hsqrt_eq]
      have h1l : 1 + ℓ ≠ 0 := by linarith
      have h1r : 1 - r = 1 / (1 + ℓ) := by
        simp only [r]
        field_simp [h1l]
        ring
      have hKsq : K ^ 2 * (1 - ℓ ^ 2) = 1 := by
        rw [hℓ_sq]
        field_simp [hKpos.ne']
        ring
      rw [h1r]
      simp only [r]
      have hnum : 1 - (1 / (1 + ℓ) / K) ^ 2 = 2 * ℓ / (1 + ℓ) := by
        have hK2 : K ^ 2 ≠ 0 := pow_ne_zero 2 hKpos.ne'
        have h1l2 : (1 + ℓ) ^ 2 ≠ 0 := pow_ne_zero 2 h1l
        field_simp [hKpos.ne', h1l]
        nlinarith [hKsq]
      rw [hnum]
      field_simp [hKpos.ne', h1l, hℓ_pos.ne']
    linarith
  · have hK1 : K = 1 := le_antisymm (not_lt.mp hKgt) hK
    subst hK1
    have hsharp : sharpKreissBound 1 = 2 := by
      unfold sharpKreissBound
      norm_num
    rw [hsharp]
    by_contra hgt
    push Not at hgt
    let ε : ℝ := ‖A‖ - 2
    have hε : 0 < ε := by linarith
    let r : ℝ := ε / (2 * (1 + ε))
    have hr0 : 0 < r := div_pos hε (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hbound := norm_le_of_hilbert_param (le_refl 1) hA hr0 hr1
    have h1r_pos : 0 < 1 - r := by linarith
    have hsimp : (1 - ((1 - r) / 1) ^ 2) / (((1 - r) / 1) * r) = (2 - r) / (1 - r) := by
      field_simp [hr0.ne', h1r_pos.ne']
      ring
    rw [hsimp, le_div_iff₀ h1r_pos] at hbound
    have hcalc : (1 + ε) * r = ε / 2 := by
      simp only [r]
      have h1ε : 1 + ε ≠ 0 := by linarith
      field_simp [h1ε]
    have hlt : 2 - r < ‖A‖ * (1 - r) := by
      have hAeq : ‖A‖ = 2 + ε := by simp [ε]
      rw [hAeq]
      linarith
    linarith

end HilbertFirstPower

section BanachFirstPower

/-- All-dimension Banach-space first-power Kreiss bound: if `A` is a bounded operator on a
complex Banach space with `IsKreissBounded A K` and `1 ≤ K`, then `‖A‖ ≤ 4 * K`. -/
theorem norm_le_four_mul_of_banach {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) :
    ‖A‖ ≤ 4 * K := by
  have _ : 0 ≤ K := zero_le_one.trans hK
  let g : ℂ → (E →L[ℂ] E) := fun w => Ring.inverse (1 - (w / 2) • A)
  have hunit : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, IsUnit (1 - (w / 2) • A) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw2_ne : w / 2 ≠ 0 := div_ne_zero hw0 (by norm_num)
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hnorm : ‖(w / 2)⁻¹‖ = 2 / ‖w‖ := by
        rw [norm_inv, norm_div, Complex.norm_ofNat, inv_div]
      have hgt : 1 < ‖(w / 2)⁻¹‖ := by
        rw [hnorm, one_lt_div hwpos]
        linarith
      exact (TruthMines.Core.isUnit_one_sub_smul_iff hw2_ne).mpr (hA _ hgt).1
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    have hinv : DifferentiableAt ℂ (fun ζ : ℂ => Ring.inverse (1 - ζ • A)) (w / 2) :=
      TruthMines.Core.differentiableAt_ringInverse_one_sub_smul A (hunit w hw)
    have hdiv : DifferentiableAt ℂ (fun z : ℂ => z / 2) w :=
      differentiableAt_id.div_const (2 : ℂ)
    exact (hinv.comp w hdiv).differentiableWithinAt
  have hcauchy : ∮ z in C((0 : ℂ), 1), (1 / (z - 0) ^ 2) • g z =
      (2 * ↑π * Complex.I) • deriv g 0 :=
    hg_diff.deriv_eq_smul_circleIntegral zero_lt_one
  have hderiv_eq : deriv g 0 =
      (2 * ↑π * Complex.I)⁻¹ • ∮ z in C((0 : ℂ), 1), (1 / (z - 0) ^ 2) • g z := by
    rw [hcauchy, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
  have hcircle_bound : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖(1 / (z - 0) ^ 2) • g z‖ ≤ 2 * K := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      norm_num at hz
    have hz2_ne : z / 2 ≠ 0 := div_ne_zero hz0 (by norm_num)
    have hinv_norm : ‖(z / 2)⁻¹‖ = 2 := by
      rw [norm_inv, norm_div, hz, Complex.norm_ofNat]
      norm_num
    have hgt : 1 < ‖(z / 2)⁻¹‖ := by rw [hinv_norm]; norm_num
    obtain ⟨hres, hbound⟩ := hA _ hgt
    rw [hinv_norm] at hbound
    have hgz : g z = (z / 2)⁻¹ • resolvent A (z / 2)⁻¹ :=
      TruthMines.Core.ringInverse_one_sub_smul hz2_ne hres
    rw [norm_smul, sub_zero, norm_div, norm_one, norm_pow, hz, one_pow, div_one, one_mul,
      hgz, norm_smul, hinv_norm]
    linarith
  have hderiv_norm : ‖deriv g 0‖ ≤ 2 * K := by
    rw [hderiv_eq]
    have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      zero_le_one hcircle_bound
    simpa using h
  have hg_deriv : HasDerivAt g ((1 / 2 : ℂ) • A) 0 := by
    have h0 := TruthMines.Core.hasDerivAt_ringInverse_one_sub_smul_zero A
    have hdiv : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
    exact h0.scomp_of_eq (0 : ℂ) hdiv (by simp)
  rw [hg_deriv.deriv, norm_smul] at hderiv_norm
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf] at hderiv_norm
  linarith

end BanachFirstPower

end TruthMines.QuadraticKreissPowerBounds
