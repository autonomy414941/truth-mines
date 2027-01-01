/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedSignedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisSelectedAnnularDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity

/-! # Actual ordinary-axis distance-weighted logarithmic density gradient

The fixed-gauge linear vanishing and first-jet estimates imply the
distance-weighted bound on the positive half-disk. The same bound in
the original physical coordinates follows from the true normal swap
and the physical affine chart, not an anisotropic coordinate norm.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem matched_log_derivative_norm {f:E₂→ℝ}(hf:ContDiff ℝ ∞ f)
    (m:ℝ)(z:E₂)(hp:0<f z/Real.exp m):
    ‖fderiv ℝ (fun w=>Real.log (f w)) z‖=
      (f z/Real.exp m)⁻¹*‖fderiv ℝ (fun w=>f w/Real.exp m) z‖ :=by
  let u:=fun w=>f w/Real.exp m
  have hu:0<u z:=hp
  have hfpos:0<f z:=(div_pos_iff_of_pos_right (Real.exp_pos m)).mp hp
  have hD:ContDiff ℝ ∞ u:=hf.div_const _
  have heq:(fun w=>Real.log (f w))=ᶠ[𝓝 z] fun w=>Real.log (u w)+m:=by
    filter_upwards [(isOpen_lt continuous_const hf.continuous).mem_nhds hfpos] with w hw
    dsimp [u]
    rw [Real.log_div hw.ne' (Real.exp_ne_zero m),Real.log_exp]
    ring
  have hder:=((hD.differentiable (by simp) z).hasFDerivAt.log hu.ne').add_const m
  rw [heq.fderiv_eq,hder.fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu)]

/-- The same true bound holds for the original normal-first chart and
for the physical Euclidean coordinates of the meridian. The factor
z₀ is the true positive inward distance, not the normalized long
coordinate. -/
theorem nativeOpenAxis_normalized_density_distance_log_gradient_bound {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃a>0,a≤(r0/2048)/64∧∃C≥0,
      ∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c →
      ∀z∈closedBall (0:E₂) a,0<z 0 →
        z 0*‖fderiv ℝ (fun w=>Real.log (nativeOpenAxisNormalDensity S north c w)) z‖≤C ∧
        z 0*‖fderiv ℝ (fun w=>Real.log (nativeCurrentDensity S (physicalTargetPoint S w)))
          (nativeOpenAxisAffine north c (axisNormalSwap z))‖≤C :=by
  obtain ⟨a,ha,haR,L,hL,D,hD,H⟩:=nativeOpenAxis_matched_signed_density_uniform
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  refine ⟨a,ha,haR,D/L,by positivity,?_⟩
  intro S T north c hp z hz hz0
  let m:=nativeOpenAxisReferenceLogMean S north c r0
  let f:=nativeOpenAxisNormalDensity S north c
  let u:=nativeOpenAxisNormalMatchedDensity S north c m
  have HC:=H S T north c hp
  have hlo:L*z 0≤u z:=(HC.1 z hz hz0.le).1
  have hu:0<u z:=(mul_pos hL hz0).trans_le hlo
  have hgrad:‖fderiv ℝ u z‖≤D:=(HC.2.1 z hz).2
  have hdiv:z 0/u z≤1/L:=(div_le_div_iff₀ hu hL).mpr (by nlinarith only [hlo])
  have hb:z 0*((u z)⁻¹*‖fderiv ℝ u z‖)≤D/L:=by
    calc
      _=(z 0/u z)*‖fderiv ℝ u z‖:=by ring
      _≤(1/L)*D:=mul_le_mul hdiv hgrad (norm_nonneg _) (by positivity)
      _=D/L:=by ring
  constructor
  · rw [matched_log_derivative_norm (nativeOpenAxisNormalDensity_smooth S north c) m z hu]
    exact hb
  · let w:=axisNormalSwap z
    let p:=nativeOpenAxisAffine north c w
    let g:=fun y:E₂=>nativeCurrentDensity S (physicalTargetPoint S y)
    let v:=fun y=>g y/Real.exp m
    let u':=nativeOpenAxisMatchedDensity S north c m
    have hgin:ContDiff ℝ ∞ g:=(nativeCurrentDensity_smooth S).comp (physicalTargetPoint_smooth S)
    have hv:ContDiff ℝ ∞ v:=hgin.div_const _
    have hswap:axisNormalSwap w=z:=by
      rw [show w=axisNormalSwap z from rfl,axisNormalSwap_apply,axisNormalSwap_apply]
      ext i;fin_cases i<;>rfl
    have heq:u'=v∘nativeOpenAxisAffine north c:=by
      funext y
      change (Real.exp m)⁻¹*nativeCurrentDensity S (nativeOpenAxisChart S north c y)=
        nativeCurrentDensity S (physicalTargetPoint S (nativeOpenAxisAffine north c y))/Real.exp m
      rw [show nativeOpenAxisChart S north c y=physicalTargetPoint S (nativeOpenAxisAffine north c y) from rfl]
      ring
    have hval:u z=v p:=by
      rw [show u=nativeOpenAxisNormalMatchedDensity S north c m from rfl,
        nativeOpenAxisNormalMatchedDensity_eq_swap]
      change u' w=v p
      rw [heq]
      rfl
    have hN:‖fderiv ℝ u z‖=‖fderiv ℝ v p‖:=by
      calc
        _=‖fderiv ℝ u' w‖:=by
          have Hs:=nativeOpenAxisNormalMatchedDensity_swap_derivative_norm S north c m w
          rw [hswap] at Hs
          exact Hs
        _=‖fderiv ℝ v p‖:=by
          rw [heq]
          exact polarAffine_fderiv_norm c (if north then 0 else Real.pi) (!north)
            (hv.differentiable (by simp) p)
    have hpv:0<v p:=hval ▸ hu
    change z 0*‖fderiv ℝ (fun y=>Real.log (g y)) p‖≤D/L
    rw [matched_log_derivative_norm hgin m p hpv]
    change z 0*((v p)⁻¹*‖fderiv ℝ v p‖)≤D/L
    rw [←hval,←hN]
    exact hb

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
