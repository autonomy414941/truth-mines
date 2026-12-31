module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TruthMines.Core.OperatorTheory.Kreiss


/-!
# Universal Banach Second-Power Kreiss Bound (`‖A ^ 2‖ ≤ (27 / 4) * K`)

Establishes the sharp all-dimension Banach second-power bound for discrete-time Kreiss-bounded
operators: on any complete complex normed space `E`, every bounded linear operator `A : E →L[ℂ] E`
satisfying `IsKreissBounded A K` with `1 ≤ K` satisfies `‖A ^ 2‖ ≤ (27 / 4) * K`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Real
open TruthMines.Core.OperatorTheory.Kreiss

namespace TruthMines.Results.ArbitraryNormCubicKreiss

/-- Scalar contour vanishing `∮_{|z|=1} (1 / z ^ 3) • c dz = 0` via
`circleIntegral.integral_sub_zpow_of_ne`. -/
private theorem circleIntegral_inv_cube_smul_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (c : E) :
    (∮ z in C((0 : ℂ), 1), (1 / z ^ 3) • c) = 0 := by
  have heq : (fun z : ℂ => (1 / z ^ 3) • c) = fun z : ℂ => ((z - 0) ^ (-3 : ℤ)) • c := by
    funext z
    simp [zpow_neg, zpow_ofNat, one_div]
  rw [heq, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_zpow_of_ne (by decide : (-3 : ℤ) ≠ -1), zero_smul]

/-- **All-dimension Banach second-power Kreiss bound**: on any complete complex normed space `E`,
if `A : E →L[ℂ] E` satisfies `IsKreissBounded A K` with `1 ≤ K`, then
`‖A ^ 2‖ ≤ (27 / 4) * K`. -/
theorem norm_sq_le_twentySeven_div_four_mul_of_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ} (hK : 1 ≤ K) (hA : IsKreissBounded A K) :
    ‖A ^ 2‖ ≤ (27 / 4) * K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let α : ℂ := 2 / 3
  have hα_ne : α ≠ 0 := by dsimp [α]; norm_num
  let g : ℂ → (E →L[ℂ] E) := fun w => Ring.inverse (1 - (α * w) • A)
  let Lmul : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) := ContinuousLinearMap.mul ℂ (E →L[ℂ] E) A
  let f : ℂ → (E →L[ℂ] E) := fun w => α • Lmul (g w)
  have hunit : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, IsUnit (1 - (α * w) • A) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hαw_ne : α * w ≠ 0 := mul_ne_zero hα_ne hw0
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hα_norm : ‖α‖ = (2 / 3 : ℝ) := by dsimp [α]; norm_num
      have hnorm : ‖(α * w)⁻¹‖ = 3 / (2 * ‖w‖) := by
        rw [norm_inv, norm_mul, hα_norm]; field_simp [hwpos.ne']
      have hgt : 1 < ‖(α * w)⁻¹‖ := by
        rw [hnorm, one_lt_div (by positivity)]
        linarith
      exact (TruthMines.Core.OperatorTheory.isUnit_one_sub_smul_iff hαw_ne).mpr (hA _ hgt).1
  have hg_diffAt : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ g w := by
    intro w hw
    have hinv : DifferentiableAt ℂ (fun ζ : ℂ => Ring.inverse (1 - ζ • A)) (α * w) :=
      TruthMines.Core.OperatorTheory.differentiableAt_ringInverse_one_sub_smul A (hunit w hw)
    exact hinv.comp w (differentiableAt_id.const_mul α)
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    have hmul : DifferentiableAt ℂ (fun z : ℂ => Lmul (g z)) w :=
      Lmul.differentiableAt.comp w (hg_diffAt w hw)
    exact (hmul.const_smul α).differentiableWithinAt
  have hcauchy : ∮ z in C((0 : ℂ), 1), (1 / (z - 0) ^ 2) • f z =
      (2 * ↑π * Complex.I) • deriv f 0 :=
    hf_diff.deriv_eq_smul_circleIntegral zero_lt_one
  have hint_eq : (∮ z in C((0 : ℂ), 1), (1 / (z - 0) ^ 2) • f z) =
      ∮ z in C((0 : ℂ), 1), (1 / z ^ 3) • g z := by
    have hpt : Set.EqOn (fun z : ℂ => (1 / (z - 0) ^ 2) • f z)
        (fun z : ℂ => (1 / z ^ 3) • g z - (1 / z ^ 3) • (1 : E →L[ℂ] E))
        (Metric.sphere (0 : ℂ) 1) := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hz0 : z ≠ 0 := by
        intro h; rw [h, norm_zero] at hz; norm_num at hz
      have hmem_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hz]
      have hmul_inv : (1 - (α * z) • A) * g z = 1 :=
        Ring.mul_inverse_cancel _ (hunit z hmem_cb)
      have hzf : z • f z = g z - 1 := by
        have h1 : g z - (α * z) • (A * g z) = 1 := by
          simpa [sub_mul, one_mul, smul_mul_assoc] using hmul_inv
        have h2 : (α * z) • (A * g z) = g z - 1 := by
          calc (α * z) • (A * g z) = g z - (g z - (α * z) • (A * g z)) := by abel
            _ = g z - 1 := by rw [h1]
        have hLf : Lmul (g z) = A * g z := rfl
        calc z • f z = (z * α) • (A * g z) := by dsimp [f]; rw [hLf, smul_smul]
          _ = (α * z) • (A * g z) := by rw [mul_comm]
          _ = g z - 1 := h2
      have hsc : (1 / (z - 0) ^ 2 : ℂ) = (1 / z ^ 3) * z := by
        rw [sub_zero]; field_simp [hz0]
      calc (1 / (z - 0) ^ 2) • f z
          = (1 / z ^ 3) • (z • f z) := by rw [hsc, mul_smul]
        _ = (1 / z ^ 3) • (g z - 1) := by rw [hzf]
        _ = (1 / z ^ 3) • g z - (1 / z ^ 3) • (1 : E →L[ℂ] E) := smul_sub _ _ _
    rw [circleIntegral.integral_congr zero_le_one hpt]
    have hcont_inv : ContinuousOn (fun z : ℂ => (1 / z ^ 3 : ℂ)) (Metric.sphere (0 : ℂ) 1) := by
      refine continuousOn_const.div (continuousOn_pow 3) fun z hz => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      refine pow_ne_zero 3 fun h => ?_
      rw [h, norm_zero] at hz; norm_num at hz
    have hcont_g_only : ContinuousOn g (Metric.sphere (0 : ℂ) 1) := by
      intro z hz
      exact (hg_diffAt z (Metric.sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
    have hcont_g : ContinuousOn (fun z : ℂ => (1 / z ^ 3) • g z) (Metric.sphere (0 : ℂ) 1) :=
      hcont_inv.smul hcont_g_only
    have hcont_1 : ContinuousOn (fun z : ℂ => (1 / z ^ 3) • (1 : E →L[ℂ] E))
        (Metric.sphere (0 : ℂ) 1) :=
      hcont_inv.smul continuousOn_const
    rw [circleIntegral.integral_sub
      (hcont_g.circleIntegrable zero_le_one)
      (hcont_1.circleIntegrable zero_le_one),
      circleIntegral_inv_cube_smul_const (1 : E →L[ℂ] E), sub_zero]
  have hderiv_eq : deriv f 0 =
      (2 * ↑π * Complex.I)⁻¹ • ∮ z in C((0 : ℂ), 1), (1 / z ^ 3) • g z := by
    rw [← hint_eq, hcauchy, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
  have hcircle_bound : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖(1 / z ^ 3) • g z‖ ≤ 3 * K := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; norm_num at hz
    have hαz_ne : α * z ≠ 0 := mul_ne_zero hα_ne hz0
    have hα_norm : ‖α‖ = (2 / 3 : ℝ) := by dsimp [α]; norm_num
    have hinv_norm : ‖(α * z)⁻¹‖ = 3 / 2 := by
      rw [norm_inv, norm_mul, hα_norm, hz]; norm_num
    have hgt : 1 < ‖(α * z)⁻¹‖ := by rw [hinv_norm]; norm_num
    obtain ⟨hres, hbound⟩ := hA _ hgt
    rw [hinv_norm] at hbound
    have hgz : g z = (α * z)⁻¹ • resolvent A (α * z)⁻¹ :=
      TruthMines.Core.OperatorTheory.ringInverse_one_sub_smul hαz_ne hres
    rw [norm_smul, norm_div, norm_one, norm_pow, hz, one_pow, div_one, one_mul,
      hgz, norm_smul, hinv_norm]
    linarith
  have hderiv_norm : ‖deriv f 0‖ ≤ 3 * K := by
    rw [hderiv_eq]
    simpa using circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      zero_le_one hcircle_bound
  have hg_deriv : HasDerivAt g (α • A) 0 := by
    have h0 := TruthMines.Core.OperatorTheory.hasDerivAt_ringInverse_one_sub_smul_zero A
    have hmul : HasDerivAt (fun z : ℂ => α * z) α 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul α
    exact h0.scomp_of_eq (0 : ℂ) hmul (by simp)
  have hf_deriv : HasDerivAt f ((4 / 9 : ℂ) • A ^ 2) 0 := by
    have hmul : HasDerivAt (fun z : ℂ => Lmul (g z)) (Lmul (α • A)) 0 :=
      Lmul.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg_deriv
    have hsmul := hmul.const_smul α
    convert hsmul using 1
    change (4 / 9 : ℂ) • A ^ 2 = α • (A * (α • A))
    rw [mul_smul_comm, ← sq, smul_smul]
    congr 1; dsimp [α]; norm_num
  rw [hf_deriv.deriv, norm_smul] at hderiv_norm
  have h49 : ‖(4 / 9 : ℂ)‖ = (4 / 9 : ℝ) := by norm_num
  rw [h49] at hderiv_norm
  linarith

end TruthMines.Results.ArbitraryNormCubicKreiss
