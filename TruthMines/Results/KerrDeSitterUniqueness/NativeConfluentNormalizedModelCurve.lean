/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentRawModelRealized
public import TruthMines.Results.KerrDeSitterUniqueness.NativeParametricMeanZeroChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroChartLimitData
import Mathlib.Tactic

/-! The actual signed Kerr--Nariai model curve in the genuine
mean-zero Holder chart. Both sides of the confluent point are realized
by native Einstein spacetimes, and their true left area is strictly
monotone on the whole signed interval. No model-locus exhaustion is
inferred from continuity alone. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale

namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily

variable {Λ J:ℝ}{K:FixedSpinAreaLevels Λ J}{B:K.MassBranches}
variable {S:B.SeparationInverse}(C:S.CurveClockFamily)

/-- A single continuous actual normalized curve on the entire signed
separation interval, including zero. The matching clause ensures
that any exact physical raw realization gives this same chart,
rather than choosing independent points for subsequent applications. -/
theorem exists_actual_normalized_model_curve:
    ∃ Φ:ℝ→MeanZeroHolderSpace,ContinuousOn Φ B.signedDomain ∧
      (∀d∈B.signedDomain,(Φ d).2=C.inverseModulus d)∧
      (∀d∈B.signedDomain,∀(R:Space)(T:GlobalTwist R),
        C.RawModelAgrees d R T→Φ d=meanZeroHolderChart R T)∧
      (∀d∈B.signedDomain,
        chartArea 0 (Φ d).1=4*Real.pi*S.leftAreaRadius d∧
        chartArea Real.pi (Φ d).1=4*Real.pi*S.leftAreaRadius (-d))∧
      StrictAntiOn (fun d=>chartArea 0 (Φ d).1) B.signedDomain ∧
      (∀d∈B.signedDomain,∃(R:Space)(T:GlobalTwist R),R.Λ=Λ∧T.J=J∧IsModel R∧
        R.horizonAreaLeft=4*Real.pi*S.leftAreaRadius d∧
        R.horizonAreaRight=4*Real.pi*S.leftAreaRadius (-d)∧
        C.RawModelAgrees d R T∧Φ d=meanZeroHolderChart R T):=by
  obtain ⟨Φ,hΦ,hk,hm⟩:=exists_parametricMeanZeroChart
    (I:=B.signedDomain) isOpen_Ioo C.rawFields C.inverseModulus
    C.rawFields_joint_smooth (fun i _ hd=>C.rawFields_reflected hd i)
    C.inverseModulus_smooth.continuousOn
  have hmatch(d:ℝ)(hd:d∈B.signedDomain)(R:Space)(T:GlobalTwist R)
      (h:C.RawModelAgrees d R T):Φ d=meanZeroHolderChart R T:=by
    obtain ⟨hμ,_,b,hb,h⟩:=h
    exact hm d hd R T (Real.log b) hμ.symm (fun p=>(h p).1)
      (fun p=>(h p).2.1.symm) (fun p=>(h p).2.2.1.symm) (fun p=>(h p).2.2.2.symm)
  have hreal(d:ℝ)(hd:d∈B.signedDomain):∃(R:Space)(T:GlobalTwist R),R.Λ=Λ∧T.J=J∧IsModel R∧
        R.horizonAreaLeft=4*Real.pi*S.leftAreaRadius d∧
        R.horizonAreaRight=4*Real.pi*S.leftAreaRadius (-d)∧
        C.RawModelAgrees d R T∧Φ d=meanZeroHolderChart R T:=by
    obtain ⟨R,T,hΛ,hM,hL,hR,hA⟩:=C.actual_signed_model_realized hd
    exact ⟨R,T,hΛ,hA.2.1,hM,hL,hR,hA,hmatch d hd R T hA⟩
  have hArea(d:ℝ)(hd:d∈B.signedDomain):
      chartArea 0 (Φ d).1=4*Real.pi*S.leftAreaRadius d∧
        chartArea Real.pi (Φ d).1=4*Real.pi*S.leftAreaRadius (-d):=by
    obtain ⟨R,T,_,_,_,hL,hR,_,hEq⟩:=hreal d hd
    rw [hEq]
    obtain ⟨HL,HR⟩:=meanZeroHolderChart_areas R T
    exact ⟨HL.trans hL,HR.trans hR⟩
  refine ⟨Φ,hΦ,hk,hmatch,hArea,?_,hreal⟩
  intro d hd e he hde
  change chartArea 0 (Φ e).1<chartArea 0 (Φ d).1
  rw [(hArea d hd).1,(hArea e he).1]
  exact mul_lt_mul_of_pos_left (S.leftAreaRadius_strictAnti hd he hde) (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
end
