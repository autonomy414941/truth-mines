/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisExtendedReflectedPatch
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawDiskMoments
import Mathlib.Tactic

/-! # Raw ordinary-axis disk moments at a fixed physical margin

The genuine extended open-axis window supplies the reflected
square potential and conformal reference field. The packed
disk lies inside its actual reflected chart. The raw local disk
moment theorem is applied with the explicit upper ceiling on
the individual polar normalization, without any global
normalization or anchoring assertion.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem raw_axis_no_shift (u:E₂→ℝ):
    cornerNormalizedPull 1 0 (u∘microscopicEuclidean)=u:=by
  funext z
  unfold cornerNormalizedPull
  rw [cornerShiftEquiv_apply,zero_add,←euclideanPlane_apply]
  simp only [Function.comp_apply,microscopicEuclidean_leftInv,div_one]

/-- The common raw first-jet and source moments on ordinary physical
open-axis disks, given the explicit normalization ceiling and stated
geometric margins. The square defect and both three-halves moments
are the genuine ordinary Euclidean integrals. -/
theorem nativeOpenAxis_raw_disk_moments {r0 δ B Mmax:ℝ}
    (hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hMmax:0≤Mmax):
    ∃N≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      r0≤S.μ*Real.pi/2→
      r0/4≤c→c≤S.μ*Real.pi-r0/4→
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax→
      let R:=r0/128
      let W:=nativeOpenAxisReflectedW S T north c B
      let σ:=nativeOpenAxisReflectedSigma S north c
      let V:=ball (0:E₂) (3*R)
      let D:=ball (0:E₂) R
      ContDiffOn ℝ ∞ W (ball (0:E₂) (4*R)) ∧ ContDiff ℝ ∞ σ ∧
      (IntegrableOn (fun z=>|Δ W z|) V volume ∧ (∫z in V,|Δ W z|)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient σ z‖) V volume ∧ (∫z in V,‖planarGradient σ z‖)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient W z-planarGradient σ z‖^2) V volume ∧
        (∫z in V,‖planarGradient W z-planarGradient σ z‖^2)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient W z‖) V volume ∧
        (∫z in V,‖planarGradient W z‖)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient W z‖^(3/2:ℝ)) D volume ∧
        (∫z in D,‖planarGradient W z‖^(3/2:ℝ))≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient σ z‖^(3/2:ℝ)) D volume ∧
        (∫z in D,‖planarGradient σ z‖^(3/2:ℝ))≤N) := by
  let R:=r0/128
  let L:=8*R
  let C₀:ℝ:=(⌈Real.log 8⌉₊:ℝ)+1
  let K:ℝ:=2*max C₀ (r0*(C₀+(volume:Measure E₂).real logCornerInnerAxisRect))+((⌈L⌉₊:ℝ)+1)
  let C:=axisDefectConstant B
  have hR:0<R:=by dsimp [R];positivity
  have hK:0≤2*K:=by
    have hC₀:0≤C₀:=by dsimp [C₀];positivity
    have hm:0≤max C₀ (r0*(C₀+(volume:Measure E₂).real logCornerInnerAxisRect)):=
      hC₀.trans (le_max_left _ _)
    dsimp [K]
    positivity
  have hC:0≤C:=axisDefectConstant_nonneg B
  obtain ⟨N₀,hN₀,hRaw⟩:=reflectedCorner_raw_local_disk_bounds
    (Mmax:=Mmax) (K:=2*K) (C:=C) (R:=R) hMmax hK hC hR
  let P:=2*K*Mmax
  let V:=ball (0:E₂) (3*R)
  let D:=ball (0:E₂) R
  let G:=P+Real.sqrt (C*P)*Real.sqrt (volume.real V)
  let N:=max N₀ (max P (max (C*P) G))
  have hNN:0≤N:=hN₀.trans (le_max_left _ _)
  have hn₀:N₀≤N:=le_max_left _ _
  have hnP:P≤N:=(le_max_left _ _).trans (le_max_right _ _)
  have hnCP:C*P≤N:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hnG:G≤N:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨N,hNN,?_⟩
  intro S T north c hrx hc hc' hb hMM
  let a:=c-4*R
  let b:=c+4*R
  let U:=Icc (a-c) (b-c) ×ˢ Icc (-(r0/16)) (r0/16)
  let W:=nativeOpenAxisReflectedW S T north c B
  let σ:=nativeOpenAxisReflectedSigma S north c
  let f:=W∘microscopicEuclidean
  let sigma:=σ∘microscopicEuclidean
  have ha:r0/8≤a:=by dsimp [a,R];linarith only [hc,hr]
  have hab:a≤b:=by dsimp [a,b];linarith only [hR]
  have hbnd:b≤S.μ*Real.pi-r0/8:=by dsimp [b,R];linarith only [hc',hr]
  have hL:b-a≤L:=by dsimp [b,a,L];linarith
  have hpatch:=nativeOpenAxis_extended_reflected_patch_bounds S T north
    (r0:=r0) (δ:=δ) (B:=B) (d:=r0/4) (c:=c) (a:=a) (b:=b) (L:=L)
    hr hrx hry hrδ hδ hδπ hB (by positivity) (by linarith) le_rfl hb ha hab hbnd hL
  change ReflectedCornerPatchBounds (nativePolarNormalization S T r0 δ B (r0/4))
    (2*K) C U f sigma at hpatch
  have hsub:closedBall (0:E₂) (4*R)⊆cornerShiftEquiv 0 ⁻¹' U:=by
    intro z hz
    have hzN:‖z‖≤4*R:=by simpa only [mem_closedBall,dist_zero_right] using hz
    have hcoord(i:Fin 2):|z i|≤4*R:=
      (show |z i|≤‖z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans hzN
    change cornerShiftEquiv 0 z∈U
    rw [cornerShiftEquiv_apply,zero_add]
    obtain ⟨H₀,H₁⟩:=abs_le.mp (hcoord 0)
    obtain ⟨H₂,H₃⟩:=abs_le.mp (hcoord 1)
    change (a-c≤z 0∧z 0≤b-c)∧(-(r0/16)≤z 1∧z 1≤r0/16)
    dsimp [a,b,R] at *
    exact ⟨⟨by linarith only [H₀],by linarith only [H₁]⟩,
      ⟨by linarith only [H₂,hr],by linarith only [H₃,hr]⟩⟩
  have H:=hRaw (t:=0) hMM (0:E₂) f sigma U hpatch hsub
  dsimp only at H
  rw [raw_axis_no_shift W,raw_axis_no_shift σ] at H
  obtain ⟨hW,hσ,⟨iLap,bLap⟩,⟨iSig,bSig⟩,⟨iDef,bDef⟩,⟨iW,bW⟩,
    ⟨iWm,bWm⟩,⟨iSm,bSm⟩⟩:=H
  exact ⟨hW,hσ,⟨iLap,bLap.trans hnP⟩,⟨iSig,bSig.trans hnP⟩,⟨iDef,bDef.trans hnCP⟩,
    ⟨iW,bW.trans hnG⟩,⟨iWm,bWm.trans hn₀⟩,⟨iSm,bSm.trans hn₀⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
