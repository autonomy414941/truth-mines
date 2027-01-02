/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingTraceConstants
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingCylinderConstant
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingEnergyLimit
import Mathlib.Tactic

/-! # Exclusion of an escaping near-maximal corner window

The genuine two-patch gradient extraction gives a common scalar
limit. The two actual retained-edge trace limits identify its
boundary traces, and weak even periodic extension with a bounded
unit window forces the scalar limit to be constant. Consequently
every term of the selected normalized corner energy vanishes.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeCornerEscaping_failure_impossible
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (hE:∀n,nativeCornerSequenceNormalization S T r0 δ B d n/4<
      nativePolarWindowEnergy (S n) (T n) r0 δ B (.corner left north (t n))):False:=by
  obtain ⟨⟨A,H⟩⟩:=exists_nativeCorner_two_strip_covers
  obtain ⟨ψ,hψ,g,hgm,hA,hH⟩:=nativeCornerEscaping_commonGradient S T left north
    hr hry hrδ hδ hδπ hB hd hparam t ht hM A H
  let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t
  let q:=nativeCornerNormalizedAxisFamily S T left north r0 δ B d t
  let w:=nativeCornerNormalizedHorizonFamily S T left north r0 δ B d t
  have hs:∀n,ContDiff ℝ ∞ (sigma n):=nativeCornerNormalizedSigmaFamily_smooth S T left north hr δ B d t
  obtain ⟨v,hvm,hv⟩:=cornerCommonGradient_scalar_limit A H q w sigma ψ g hs hA hH
  obtain ⟨C0,C1,hTrace⟩:=nativeCornerEscaping_trace_constants S T left north
    hr hry hrδ hδ hδπ hB hd hparam t ht hM A H ψ hψ g hA hH v hv
  obtain ⟨C,hC⟩:=nativeCornerEscaping_scalar_constant_of_trace S T left north
    hr hry hrδ hδ hδπ hB hd hparam t ht hM A H ψ hψ v hvm hv C0 (fun s=>(hTrace s (s+1)).1)
  have h0:=nativeCornerEscaping_normalized_energy_zero_of_constant S T left north
    hr hry hrδ hδ hδπ hB hd hparam t ht hM A H ψ hψ v g hA hH hv hC
  have hL(n:ℕ): (1/4:ℝ)<nativePolarWindowEnergy (S (ψ n)) (T (ψ n)) r0 δ B
      (.corner left north (t (ψ n)))/nativeCornerSequenceNormalization S T r0 δ B d (ψ n):=by
    have hP:0<nativeCornerSequenceNormalization S T r0 δ B d (ψ n):=
      (show (0:ℝ)<1 by norm_num).trans_le (nativePolarNormalization_pos (S (ψ n)) (T (ψ n)) r0 δ B d)
    apply (lt_div_iff₀ hP).2
    convert hE (ψ n) using 1
    ring
  have hfalse:(1/4:ℝ)≤0:=le_of_tendsto_of_tendsto tendsto_const_nhds h0
    (Eventually.of_forall fun n=>(hL n).le)
  norm_num at hfalse

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
