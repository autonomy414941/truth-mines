/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalColdGap
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalAnalyticRegularity

/-! # The unconditional stable-horizon cold gap

The native semilinear equations provide the analyticity used in the
rigid-tube argument. No analytic regularity premise is imposed on
the frozen smooth space. -/

@[expose] public noncomputable section
open Set
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness

theorem nativeNonlongitudinal_index_strict_of_smooth (S:Space)(T:GlobalTwist S)
    {x:ℝ}(hx:minimumHorizon S x)(hJ:T.J≠0)
    (hnot:¬∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 T.Y p=0):
    ∀c≥0,0<horizonGraphIndex S x (nativeAreaTrial S x c):=by
  obtain ⟨hy,hv,ha⟩:=RadialLift.native_spatial_twist_analytic S T
  exact nativeNonlongitudinal_index_strict S T hx hJ hnot hy hv ha

theorem nativeNonlongitudinal_minimumHorizon_cold_gap_of_smooth (S:Space)(T:GlobalTwist S)
    {x:ℝ}(hx:minimumHorizon S x)(hJ:T.J≠0)
    (hnot:¬∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 T.Y p=0):
    let L:=S.Λ*horizonAreaScale S x
    let j:=4*(S.Λ*T.J)^2
    ∃ l u:ℝ,l∈Ioo 0 ColdArea.criticalArea∧u∈Ioo ColdArea.criticalArea 1∧
      ColdArea.spinPolynomial l=j∧ColdArea.spinPolynomial u=j∧l<L∧L<u∧
      (∀ v∈Icc 0 ColdArea.criticalArea,ColdArea.spinPolynomial v=j→v=l)∧
      (∀ v∈Icc ColdArea.criticalArea 1,ColdArea.spinPolynomial v=j→v=u):=by
  obtain ⟨hy,hv,ha⟩:=RadialLift.native_spatial_twist_analytic S T
  exact nativeNonlongitudinal_minimumHorizon_cold_gap S T hx hJ hnot hy hv ha

end TruthMines.Results.KerrDeSitterUniqueness
