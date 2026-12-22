module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronDoubling
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeight

/-!
# Analytic local Néron height without a minimal-model hypothesis

Work with the ordinary coordinate topology realized by the one-point
compactification. Homogeneous scaling makes the log distortion
continuous even at the identity. The shared summable majorant controls
its full doubling sum, yielding continuity and the logarithmic remainder.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open Set Filter WeierstrassCurve LocalReduction TateKummer
open scoped Classical Matrix Topology

noncomputable section

variable {F : Type*} [NormedField F] [ProperSpace F] (W : WeierstrassCurve F) [W.IsElliptic]
local notation "G" => W.toAffine.Point
local notation "A" => NormedField.toAbsoluteValue F
local notation "μ" => (fun P : G ↦ ∑' n, localTateSeriesTerm A W P n)

local instance : TopologicalSpace G := nativePointAffineCompactificationTopology W

omit [ProperSpace F] in
private theorem continuousAt_logDuplicationRadiusExpr {P₀ : G} {R : G → Fin 2 → F}
    (h₀ : ContinuousAt (fun P ↦ R P 0) P₀) (h₁ : ContinuousAt (fun P ↦ R P 1) P₀)
    (hR : R P₀ ≠ 0) (hD : duplicationLift W (R P₀) ≠ 0) :
    ContinuousAt (fun P ↦ Real.log (radius A (duplicationLift W (R P))) -
      4 * Real.log (radius A (R P))) P₀ := by
  have hr : ContinuousAt (fun P ↦ radius A (R P)) P₀ := by
    simp_rw [radius_fin_two]
    exact h₀.norm.max h₁.norm
  have hd : ContinuousAt (fun P ↦ radius A (duplicationLift W (R P))) P₀ := by
    simp_rw [radius_fin_two]
    exact (continuousAt_duplicationLift_eval W h₀ h₁ 0).norm.max
      (continuousAt_duplicationLift_eval W h₀ h₁ 1).norm
  exact (hd.log (radius_pos A hD).ne').sub
    (continuousAt_const.mul (hr.log (radius_pos A hR).ne'))

omit [ProperSpace F] [W.IsElliptic] in
private theorem nativePointDuplicationLift_ne_zero (P : G) :
    duplicationLift W P.xRep ≠ 0 := by
  obtain ⟨a, ha, hEq⟩ := duplicationLift_eq_smul_xRep P
  rw [hEq]
  exact smul_ne_zero ha ((2 : ℕ) • P).xRep_ne_zero

/-- The log distortion is continuous in the ordinary point topology. -/
theorem nativePoint_logDuplicationRatio_continuous :
    Continuous (logDuplicationRatio A W) := by
  refine continuous_iff_continuousAt.2 fun P₀ ↦ ?_
  by_cases hP₀ : P₀ = 0
  · subst P₀
    let R := nativePointInfinityRep W
    have hR₀ : R (0 : G) = (0 : G).xRep := nativePointInfinityRep_zero W
    have hR : R 0 ≠ 0 := by rw [hR₀]; exact (0 : G).xRep_ne_zero
    have hD : duplicationLift W (R 0) ≠ 0 := by
      rw [hR₀]
      exact nativePointDuplicationLift_ne_zero W 0
    have hc := continuousAt_logDuplicationRadiusExpr W
      (R := R) (P₀ := 0) continuousAt_const (nativePointReciprocalX_continuousAt_zero W) hR hD
    refine hc.congr ?_
    filter_upwards [nativePoint_eventually_xRep0_ne_zero W] with P hP
    exact (logDuplicationRatio_eq_of_scaled_representative A W P
      ⟨(P.xRep 0)⁻¹, inv_ne_zero hP, nativePointInfinityRep_eq_smul W hP⟩).symm
  · have hEq : logDuplicationRatio A W = fun P : G ↦
        Real.log (radius A (duplicationLift W P.xRep)) - 4 * Real.log (radius A P.xRep) :=
      funext (logDuplicationRatio_eq_log_radius_duplicationLift A W)
    rw [hEq]
    exact continuousAt_logDuplicationRadiusExpr W
      (nativePoint_xRep_continuousAt W P₀ hP₀ 0) (nativePoint_xRep_continuousAt W P₀ hP₀ 1)
      P₀.xRep_ne_zero (nativePointDuplicationLift_ne_zero W P₀)

private theorem continuous_doubling_power (n : ℕ) :
    Continuous (fun P : G ↦ (2 ^ n : ℕ) • P) := by
  induction n with
  | zero =>
    rw [show (fun P : G ↦ (2 ^ 0 : ℕ) • P) = id from funext (by simp)]
    exact continuous_id
  | succ n ih =>
    have hEq : (fun P : G ↦ (2 ^ (n + 1) : ℕ) • P) =
        (fun P : G ↦ (2 : ℕ) • P) ∘ (fun P : G ↦ (2 ^ n : ℕ) • P) := by
      funext P
      rw [Function.comp_apply, smul_smul, pow_succ']
    rw [hEq]
    exact (nativePointDouble_continuous W).comp ih

private theorem nativePoint_tateCorrection_continuous : Continuous μ := by
  obtain ⟨b, hb, hBound⟩ := exists_summable_bound_localTateSeriesTerm A W
  refine continuous_tsum ?_ hb hBound
  intro n
  have hc := (nativePoint_logDuplicationRatio_continuous W).comp (continuous_doubling_power W n)
  unfold localTateSeriesTerm
  fun_prop

/-- Continuity of the actual normalized Néron height on the punctured curve,
for any elliptic model over a proper normed field. -/
theorem localNeronHeight_continuous :
    Continuous (localNeronHeight A W) := by
  have h₀ : ContinuousOn (fun P : G ↦ P.xRep 0) {0}ᶜ := fun P hP ↦
    (nativePoint_xRep_continuousAt W P hP 0).continuousWithinAt
  have h₁ : ContinuousOn (fun P : G ↦ P.xRep 1) {0}ᶜ := fun P hP ↦
    (nativePoint_xRep_continuousAt W P hP 1).continuousWithinAt
  have hr : ContinuousOn (fun P : G ↦ Real.log (radius A P.xRep)) {0}ᶜ := by
    have hRad : ContinuousOn (fun P : G ↦ radius A P.xRep) {0}ᶜ := by
      simp_rw [radius_fin_two]
      exact h₀.norm.sup h₁.norm
    exact hRad.log fun P _ ↦ (radius_pos A P.xRep_ne_zero).ne'
  have hCorr : ContinuousOn μ {0}ᶜ := (nativePoint_tateCorrection_continuous W).continuousOn
  have hHeight : ContinuousOn (fun P : G ↦
      (1 / 2 : ℝ) * (Real.log (radius A P.xRep) + μ P) - Real.log (A W.Δ) / 12) {0}ᶜ :=
    (continuousOn_const.mul (hr.add hCorr)).sub continuousOn_const
  exact continuousOn_iff_continuous_domRestrict.mp hHeight

/-- The logarithmic remainder of the normalized local height at the
identity of any elliptic model, in its ordinary topology. -/
theorem localNeronHeight_logarithmic_remainder :
    Tendsto (fun P : {P : G // P ≠ 0} ↦
      localNeronHeight A W P - (1 / 2 : ℝ) * Real.log ‖P.val.xRep 0‖)
      (comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0))
      (𝓝 (-Real.log ‖W.Δ‖ / 12)) := by
  let l := comap (Subtype.val : {P : G // P ≠ 0} → G) (𝓝 0)
  have hP : Tendsto (Subtype.val : {P : G // P ≠ 0} → G) l (𝓝 0) := tendsto_comap
  have hμ₀ : (∑' n, localTateSeriesTerm A W (0 : G) n) = 0 := by
    simp [localTateSeriesTerm, logDuplicationRatio_zero]
  have hμ : Tendsto μ (𝓝 (0 : G)) (𝓝 0) := by
    have hc : ContinuousAt μ (0 : G) := (nativePoint_tateCorrection_continuous W).continuousAt
    rw [ContinuousAt, hμ₀] at hc
    exact hc
  have hRef : Tendsto (fun P : {P : G // P ≠ 0} ↦ (1 / 2 : ℝ) * μ P.val - Real.log ‖W.Δ‖ / 12)
      l (𝓝 (-Real.log ‖W.Δ‖ / 12)) := by
    have hHalf : Tendsto (fun _ : {P : G // P ≠ 0} ↦ (1 / 2 : ℝ)) l (𝓝 (1 / 2)) :=
      tendsto_const_nhds
    have hDelta : Tendsto (fun _ : {P : G // P ≠ 0} ↦ Real.log ‖W.Δ‖ / 12) l
        (𝓝 (Real.log ‖W.Δ‖ / 12)) := tendsto_const_nhds
    simpa only [Function.comp_apply, mul_zero, zero_sub, neg_div] using
      (hHalf.mul (hμ.comp hP)).sub hDelta
  have hr₀ : nativePointReciprocalX W (0 : G) = 0 := by
    change (0 : F) / 1 = 0
    exact zero_div _
  have hRec : Tendsto (nativePointReciprocalX W) (𝓝 (0 : G)) (𝓝 (0 : F)) := by
    simpa only [hr₀] using (nativePointReciprocalX_continuousAt_zero W).tendsto
  have hRecNorm : Tendsto (fun P : {P : G // P ≠ 0} ↦ ‖nativePointReciprocalX W P.val‖) l (𝓝 0) := by
    simpa only [norm_zero, Function.comp_apply] using (hRec.comp hP).norm
  refine hRef.congr' ?_
  filter_upwards [hP.eventually (nativePoint_eventually_xRep0_ne_zero W),
    hRecNorm.eventually (Iio_mem_nhds zero_lt_one)] with P hNZ hSmall
  obtain ⟨P, hP₀⟩ := P
  cases P with
  | zero => exact (hP₀ rfl).elim
  | some x y h =>
    have hx : x ≠ 0 := hNZ
    have hInv : 1 / ‖x‖ < 1 := by
      change ‖(1 : F) / x‖ < 1 at hSmall
      simpa only [norm_div, norm_one] using hSmall
    have hLarge : 1 < ‖x‖ := (div_lt_one (norm_pos_iff.mpr hx)).mp hInv
    let P : G := Affine.Point.some x y h
    have hRadius : radius A P.xRep = ‖x‖ := by
      change radius A ![x, 1] = ‖x‖
      simp [radius_fin_two, max_eq_left hLarge.le]
    change (1 / 2 : ℝ) * μ P - Real.log ‖W.Δ‖ / 12 =
      (1 / 2 : ℝ) * (Real.log (radius A P.xRep) + μ P) - Real.log ‖W.Δ‖ / 12 -
        (1 / 2 : ℝ) * Real.log ‖x‖
    rw [hRadius]
    ring

end

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
