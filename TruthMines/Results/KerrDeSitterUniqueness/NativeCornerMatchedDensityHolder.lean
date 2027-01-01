/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedDensityGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Tactic

/-! # Conditional Hölder control of the signed matched edge density -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ContDiff Laplacian ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The genuine signed matched density has local first derivative
Hölder control on both sides of the edge and at its fixed points,
conditional on the actual amplitude and fourth potential moment. -/
theorem nativeCornerMatched_normal_density_holder_bound {h D N:ℝ}
    (hh:0<h)(hD:0≤D)(hN:0≤N):
    ∃ C:ℝ≥0,∀ (S:Space)(T:GlobalTwist S)(left north upper:Bool)
      (r0 m t₀:ℝ),0<r0 → r0<S.μ*Real.pi → r0<Real.pi → h<t₀ → h≤Real.pi/4 →
      let c:=microscopicEuclidean (0,t₀)
      let u:=cornerNormalMatchedDensity S T left north upper r0 m
      let Q:=cornerNormalPotential S left north upper r0
      (∀z∈closedBall c (h/4),|u z|≤D)→
      IntegrableOn (fun z=>|Q z|^(4:ℝ)) (ball c (h/4))→
      (∫ z in ball c (h/4),|Q z|^(4:ℝ))≤N→
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall c (h/12)):=by
  let B:=(D^(4:ℝ)*N)^(1/4:ℝ)
  have hB:0≤B:=Real.rpow_nonneg (by positivity) _
  obtain ⟨C,hC⟩:=bounded_poisson_local_derivative_holder (R:=h/12)
    (by positivity) hD hB
  obtain ⟨K,hK,hgrad⟩:=nativeCornerMatched_normal_density_gradient_bound hh hD hN
  refine ⟨C,?_⟩
  intro S T left north upper r0 m t₀ hr hrx hry ht hθ
  dsimp only
  let c:=microscopicEuclidean (0,t₀)
  let u:=cornerNormalMatchedDensity S T left north upper r0 m
  let Q:=cornerNormalPotential S left north upper r0
  intro hval hQ hQmoment
  have us:ContDiff ℝ ∞ u:=cornerNormalMatchedDensity_smooth S T left north upper r0 m
  have hL:Continuous (Δ u):=laplacian_continuous us
  have H:=hgrad S T left north upper r0 m t₀ hr hrx hry ht hθ hval hQ hQmoment
  have hInt:IntegrableOn (fun z=>|Δ u z|^(4:ℝ)) (ball c (h/4)):=H.1
  have hMom:(∫z in ball c (h/4),|Δ u z|^(4:ℝ))≤D^(4:ℝ)*N:=H.2.1
  have hmeas:AEStronglyMeasurable (Δ u) (volume.restrict (ball c (h/4))):=
    hL.aestronglyMeasurable
  have hMem:MemLp (Δ u) 4 (volume.restrict (ball c (h/4))):=by
    apply (integrable_norm_rpow_iff hmeas (by norm_num) (by norm_num)).mp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofNat,IntegrableOn] using hInt
  have hnorm:lpNorm (Δ u) 4 (volume.restrict (ball c (h/4)))≤B:=by
    rw [←diskFourthNorm_eq_lpNorm hmeas]
    exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
      (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)) hMom (by norm_num)
  have he:3*(h/12)=h/4:=by ring
  apply hC c u us.contDiffOn
  · simpa only [he] using hval
  · simpa only [he] using hMem
  · simpa only [he] using hnorm

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
