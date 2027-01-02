/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowFilledEinstein
public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveGeneralModelBundle
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderConditionalBonnetMyers
import Mathlib.Tactic

/-! # Exclusion of actual long positive-density corner cylinders

The genuine actual filled Einstein metric from long positive
windows has a true global conformal floor and thus is complete
for its native Riemannian uniformity. The verified native model
transfer and intrinsic Bonnet–Myers theorem contradict its
actual unbounded time direction. No extra geometric premise is
required. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function Bundle
open scoped Topology ContDiff NNReal ENNReal Laplacian Manifold
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.StaticCircular
open TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "IX" => filledCylinderModel
local notation "Conn" => CovariantDerivative IX CylinderModel (TangentSpace IX : FilledCylinder→Type _)

set_option maxHeartbeats 1500000 in
theorem nativeCornerDensityMoment_no_long_positive_windows
    {Λ r0 δ B d Mmax dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(left north:Bool)(Tstar:ℝ)
    : ¬ (∀L:ℝ,0<L→∃(S:Space)(T:GlobalTwist S)(a:ℝ),Tstar≤a∧
      S.Λ=Λ∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      ∀t∈Icc a (a+2*L),dstar≤nativeCornerDensityMoment S T left north r0 t):=by

  intro hfail
  obtain ⟨Dstar,hDstar,hDp,R,hR,F,N,hN,hSigma,H,G,hPol,hCap,hPos,hTime,D,hmet,hTor,hReg,hEinstein⟩:=
    nativeCornerD0Normalized_positive_window_filled_einstein hΛ hr hry hrδ hδ hδπ hB hd hMmax
      hdstar left north Tstar hfail
  have hLower(q:OrbitPlane)(hq:q∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2)):-N≤F.sigmaField q:=
    (abs_le.mp (hSigma q hq)).1
  let _ : RiemannianBundle (fun p:FilledCylinder=>TangentSpace IX p):=nativePositiveRiemannianBundle IX G hPos
  let _ : IsContMDiffRiemannianBundle IX ∞ CylinderModel (fun p:FilledCylinder=>TangentSpace IX p):=
    nativePositiveRiemannian_smooth IX G hPos
  have hComplete:@CompleteSpace FilledCylinder (EMetricSpace.ofRiemannianMetric IX FilledCylinder).toUniformSpace:=
    filledCylinder_nativePositive_complete F G hPos hPol hLower
  have hRic(p:FilledCylinder)(u:TangentSpace IX p):
      (Λ*Dstar)*G.form p u u≤CurvatureOperator.ricciTensor D hReg hTor p u u:=by
    rw [hEinstein p]
    simp only [smul_apply,smul_eq_mul,le_refl]
  exact filledCylinder_complete_positiveRicci_impossible G hPos (nativePositiveRiemannian_norm_sq IX G hPos)
    hComplete D hmet hTor hReg (mul_pos hΛ hDp) hRic

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
