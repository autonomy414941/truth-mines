/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedScale

/-! # Retained logarithmic corner discs: the actual reference comparison

The only quantitative premises are the two genuine retained-disc
defect bounds. The reference comparison uses the actual density and
its normal derivative, at the Whitney reference radius. No claim is
made about which centres are retained in a family.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The true physical reference mean at a retained centre, uniformly
in the actual background and the positive scale of the disc. -/
theorem actualCorner_retained_log_reference {B : ℝ} (hB : 0≤B) :
    ∃ ε₀>0, ∃ r>0, r≤1/8 ∧ ∀ (S : Space) (T : GlobalTwist S) (left north upper : Bool)
        (r0 t₀ h : ℝ), 0<r0 → r0<S.μ*Real.pi → r0<Real.pi →
      0<h → 4*h<t₀ → 4*h<Real.pi/3 →
      (∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B) →
      (∫ z in ball (microscopicEuclidean (0,t₀)) (4*h),
        cornerRetainedH S T left north upper r0 B z)≤ε₀ →
      h⁻¹*(∫ z in ball (microscopicEuclidean (0,t₀)) (4*h),
        gradientMagnitude (cornerRetainedW S T left north upper r0 B) z)≤1 →
      let f := cornerNormalDensity S T left north upper r0
      let c := microscopicEuclidean (h*r/4,t₀)
      let d := partialDeriv 0 f (microscopicEuclidean (0,t₀))
      IntegrableOn (fun z=>Real.log (f z)) (ball c (h*r/256)) ∧
      |diskMean (fun z=>Real.log (f z)) c (h*r/256)-Real.log ((h*r/2)*d)|≤Real.log 2048 := by
  let C := retainedCornerConstant B
  have hC : 2≤C := retainedCornerConstant_two_le B
  have hCpos : 0<C := by linarith
  obtain ⟨ε,hε,r,hr,hr₁,H⟩ := retainedDiskPotential_log_normal_reference_whitney
    (A:=1) (B:=retainedCorrectionBound B) (by norm_num) (retainedCorrectionBound_nonneg B)
  refine ⟨ε/C,div_pos hε hCpos,r,hr,hr₁,?_⟩
  intro S T left north upper r0 t₀ h h0 h0x h0y hh ht hθ hb hmass hgrad
  let c := microscopicEuclidean (0,t₀)
  let U := cornerRetainedW S T left north upper r0 B
  let a₀ := cornerRetainedA S T left north upper r0
  let F₀ := cornerRetainedF S T left north upper r0 B
  let Q := cornerNormalPotential S left north upper r0
  let f := cornerNormalDensity S T left north upper r0
  let D := cornerRetainedH S T left north upper r0 B
  let L : ℝ := (4*h+min t₀ (Real.pi/2))/2
  have hmin : 4*h<min t₀ (Real.pi/2) := lt_min ht (by linarith [Real.pi_pos])
  have hL : 4*h<L := by dsimp [L]; linarith
  have hLt : L≤t₀ := by dsimp [L]; linarith [min_le_left t₀ (Real.pi/2)]
  have hLθ : L≤Real.pi/2 := by dsimp [L]; linarith [min_le_right t₀ (Real.pi/2)]
  have patch (z : E₂) (hz : z∈ball c L) :
      ContDiffAt ℝ ∞ U z ∧ ContDiffAt ℝ ∞ a₀ z ∧
      |F₀ z|≤retainedCorrectionBound B ∧ 0≤D z ∧
      Q z+(gradientMagnitude a₀ z)^2≤C*D z := by
    obtain ⟨hzτ,hzθ⟩ := cornerRetained_ball_coordinates hLt hLθ hz
    exact cornerRetained_actual_patch S T left north upper h0 h0x h0y hB hb hzτ hzθ
  have hUs : ContDiffOn ℝ ∞ U (ball c L) := fun z hz=>(patch z hz).1.contDiffWithinAt
  have has : ContDiffOn ℝ ∞ a₀ (ball c L) := fun z hz=>(patch z hz).2.1.contDiffWithinAt
  have hsub4 : ball c (4*h)⊆ball c L := ball_subset_ball hL.le
  have hsub3 : ball c (h*3)⊆ball c (4*h) := ball_subset_ball (by linarith)
  obtain ⟨hDI,hUI,_⟩ := retainedLocal_source_gradient_integrable (by positivity : 0<4*h) hL hUs
  obtain ⟨_,_,haI⟩ := retainedLocal_source_gradient_integrable (by positivity : 0<4*h) hL has
  have hQs : ContDiff ℝ ∞ Q := cornerNormalPotential_smooth S left north upper h0
  have hQI : IntegrableOn Q (ball c (4*h)) := continuous_integrableOn_ball hQs.continuous c _
  have hQnon (z : E₂) : 0≤Q z := by
    unfold Q cornerNormalPotential logCornerQ
    exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le
  have hDnon : ∀ z∈ball c (4*h), 0≤D z := fun z hz=>(patch z (hsub4 hz)).2.2.2.1
  have hD3 : (∫ z in ball c (h*3),D z)≤ε/C :=
    (setIntegral_mono_set hDI
      ((ae_restrict_mem measurableSet_ball).mono hDnon)
      (Eventually.of_forall hsub3)).trans hmass
  have hgrad3 : h⁻¹*(∫ z in ball c (h*3),gradientMagnitude U z)≤1 :=
    (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hUI (Eventually.of_forall fun z=>norm_nonneg (fderiv ℝ U z))
        (Eventually.of_forall hsub3)) (inv_nonneg.mpr hh.le)).trans hgrad
  have hQ3 : (∫ z in ball c (h*3),Q z)≤ε := by
    calc
      _ ≤ ∫ z in ball c (h*3),C*D z := setIntegral_mono_on (hQI.mono_set hsub3)
        ((hDI.mono_set hsub3).const_mul C) measurableSet_ball (fun z hz=>by
          have H := (patch z (hsub4 (hsub3 hz))).2.2.2.2
          linarith only [H,sq_nonneg (gradientMagnitude a₀ z)])
      _ = C*(∫ z in ball c (h*3),D z) := integral_const_mul _ _
      _ ≤ C*(ε/C) := mul_le_mul_of_nonneg_left hD3 hCpos.le
      _ = ε := by field_simp [hCpos.ne']
  have ha3 : (∫ z in ball c (h*3),(gradientMagnitude a₀ z)^2)≤ε := by
    calc
      _ ≤ ∫ z in ball c (h*3),C*D z := setIntegral_mono_on (haI.mono_set hsub3)
        ((hDI.mono_set hsub3).const_mul C) measurableSet_ball (fun z hz=>by
          have H := (patch z (hsub4 (hsub3 hz))).2.2.2.2
          linarith only [H,hQnon z])
      _ = C*(∫ z in ball c (h*3),D z) := integral_const_mul _ _
      _ ≤ C*(ε/C) := mul_le_mul_of_nonneg_left hD3 hCpos.le
      _ = ε := by field_simp [hCpos.ne']
  let W := U∘blowupAffine c h
  let a := a₀∘blowupAffine c h
  let F := F₀∘blowupAffine c h
  let k := h^2*(2*S.Λ)
  have hk : 0≤k := mul_nonneg (sq_nonneg h) (mul_nonneg (by norm_num) S.Λ_pos.le)
  have hW : ContDiffOn ℝ ∞ W (ball (0:E₂) 4) :=
    retainedAffine_smooth hh (hUs.mono (by simpa [mul_comm h] using hsub4))
  have ha : ContDiffOn ℝ ∞ a (ball (0:E₂) 4) :=
    retainedAffine_smooth hh (has.mono (by simpa [mul_comm h] using hsub4))
  have hcoord (z : E₂) (hz : z∈ball (0:E₂) 3) : blowupAffine c h z∈ball c L :=
    hsub4 (hsub3 (blowupAffine_mem_ball hh hz))
  have hF : ∀ z∈ball (0:E₂) 3, |F z|≤retainedCorrectionBound B :=
    fun z hz=>(patch _ (hcoord z hz)).2.2.1
  have hneg : ∀ z∈ball (0:E₂) 3, Δ W z≤0 := by
    intro z hz
    change Δ (U∘blowupAffine c h) z≤0
    rw [retainedAffine_laplacian hUs (hcoord z hz)]
    have H : 0≤ -Δ U (blowupAffine c h z) := (patch _ (hcoord z hz)).2.2.2.1
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) (neg_nonneg.mp H)
  have hsrc : (∫ z in ball (0:E₂) 3,-Δ W z)≤ε := by
    change (∫ z in ball (0:E₂) 3,-Δ (U∘blowupAffine c h) z)≤ε
    rw [retainedAffine_source_integral hh (hUs.mono (hsub3.trans hsub4))]
    exact hD3.trans (div_le_self hε.le (by linarith))
  have hGW : (∫ z in ball (0:E₂) 3,gradientMagnitude W z)≤1 := by
    change (∫ z in ball (0:E₂) 3,gradientMagnitude (U∘blowupAffine c h) z)≤1
    rw [retainedAffine_gradient_integral hh (hUs.mono (hsub3.trans hsub4))]
    exact hgrad3
  have hEa : (∫ z in ball (0:E₂) 3,(gradientMagnitude a z)^2)≤ε := by
    change (∫ z in ball (0:E₂) 3,(gradientMagnitude (a₀∘blowupAffine c h) z)^2)≤ε
    rw [retainedAffine_energy_integral hh (has.mono (hsub3.trans hsub4))]
    exact ha3
  have He : ∀ z:E₂,retainedScaledPotential Q t₀ h z=retainedDiskPotential W a F k z := by
    intro z
    unfold retainedScaledPotential retainedDiskPotential W a F k c Q
    simp only [Function.comp_apply]
    rw [cornerRetained_potential_eq S T left north upper r0 B]
    ring
  have hQscaled : IntegrableOn (retainedScaledPotential Q t₀ h) (ball (0:E₂) 3) := by
    apply continuous_integrableOn_ball
    exact continuous_const.mul (hQs.continuous.comp (blowupAffine_smooth c h).continuous)
  have hQI' : IntegrableOn (retainedDiskPotential W a F k) (ball (0:E₂) 3) :=
    hQscaled.congr_fun (fun z _=>He z) measurableSet_ball
  have hQmass : (∫ z in ball (0:E₂) 3,retainedDiskPotential W a F k z)≤1*ε := by
    rw [←show retainedScaledPotential Q t₀ h=retainedDiskPotential W a F k from funext He]
    change (∫ z in ball (0:E₂) 3,h^2*Q (blowupAffine c h z))≤_
    rw [blowupAffine_integral_ball Q c hh 3,one_mul]
    exact hQ3
  have data := actualCorner_retainedOddDensityData S T left north upper h0 h0x h0y hh
    (by linarith : h<t₀) (by linarith [Real.pi_pos] : h≤Real.pi/4)
  exact H W a F k f Q t₀ h hh hk hW ha hF hneg hsrc hGW hEa hQI' hQmass data (fun z _=>He z)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
