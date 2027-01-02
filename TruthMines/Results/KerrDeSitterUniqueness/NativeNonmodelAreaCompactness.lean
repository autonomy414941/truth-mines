/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeModelChartOpenness
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroChartLimitReconstruction
public import Mathlib.Topology.Sequences

/-! # Compactness of the actual non-model area set

The actual realized chart subsequence theorem gives a genuine limiting
space under the explicit higher-Holder and reciprocal-modulus bounds.
Relative openness at model charts excludes a model limit of non-models.
The actual two areas converge, hence so does their minimum.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter
open scoped Topology NNReal ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- Conditional compactness of the actual nonmodelAreaSet with its
literal frozen-space witnesses. The uniform compactness bounds and
the genuine relative model openness are explicit. -/
theorem nonmodelAreaSet_isCompact_of_bounds_and_openness {Λ J a b C kmin kmax:ℝ}
    (hΛ:0<Λ)(hC:0≤C)(hkmin:0<kmin)
    (hNorm:∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ J a b S→‖meanZeroHolderSix S T‖≤C)
    (hk:∀ S:Space,fixedSpinWindow Λ J a b S→S.μ⁻¹∈Icc kmin kmax)
    (hopen:∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ J a b S→IsModel S→
      ∃ O:Set MeanZeroHolderSpace,IsOpen O∧meanZeroHolderChart S T∈O∧
        ∀ R:Space,∀ Q:GlobalTwist R,R.Λ=Λ→Q.J=J→meanZeroHolderChart R Q∈O→IsModel R):
    IsCompact (nonmodelAreaSet Λ J a b):=by
  apply IsSeqCompact.isCompact
  intro x hx
  have hW(n:ℕ):∃ S:Space,fixedSpinWindow Λ J a b S∧¬IsModel S∧smallerArea S=x n:=hx n
  choose S hS hn ha using hW
  let T:(n:ℕ)→GlobalTwist (S n):=fun n=>Classical.choice (globalTwist_exists (S n))
  obtain ⟨ψ,hψ,R,Q,hR,hQ,hlim,hAL,hAR⟩:=
    fixedSpinWindow_chart_seqcompact_of_bounds hΛ S T hS hC hkmin
      (fun n=>hNorm (S n) (T n) (hS n)) (fun n=>hk (S n) (hS n))
  have hN:¬IsModel R:=by
    intro hm
    obtain ⟨O,hO,hRO,hmodel⟩:=hopen R Q hR hm
    have hev:∀ᶠ n in atTop,meanZeroHolderChart (S (ψ n)) (T (ψ n))∈O:=
      hlim.eventually (hO.mem_nhds hRO)
    obtain ⟨n,hnO⟩:=hev.exists
    have hJ:(T (ψ n)).J=J:=
      ((T (ψ n)).komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).symm.trans (hS (ψ n)).2.1
    exact hn (ψ n) (hmodel (S (ψ n)) (T (ψ n)) (hS (ψ n)).1 hJ hnO)
  refine ⟨smallerArea R,⟨R,hR,hN,rfl⟩,ψ,hψ,?_⟩
  have hL:Tendsto (fun n=>smallerArea (S (ψ n))) atTop (𝓝 (smallerArea R)):=hAL.min hAR
  simpa only [ha,Function.comp_def] using hL

/-- The exact compactness input of the fixed-spin area maximum argument,
given the actual uniform bounds and the actual two-sided realized model
curves. No existence of the model curves or uniform analytic estimates
is asserted by this connector. -/
theorem nonmodelAreaSet_isCompact_of_bounds_and_model_curves {Λ J a b C kmin kmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hC:0≤C)(hkmin:0<kmin)
    (hNorm:∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ J a b S→‖meanZeroHolderSix S T‖≤C)
    (hk:∀ S:Space,fixedSpinWindow Λ J a b S→S.μ⁻¹∈Icc kmin kmax)
    (hcurve:∀ S:Space,∀ T:GlobalTwist S,fixedSpinWindow Λ J a b S→IsModel S→
      ∃ l r d₀:ℝ,l<d₀∧d₀<r∧∃ Φ:ℝ→MeanZeroHolderSpace,
        ContinuousOn Φ (Icc l r)∧
        StrictAntiOn (fun d=>chartArea 0 (Φ d).1) (Icc l r)∧
        Φ d₀=meanZeroHolderChart S T∧
        ∀d∈Icc l r,∃ R:Space,∃ Q:GlobalTwist R,
          R.Λ=Λ∧Q.J=J∧IsModel R∧meanZeroHolderChart R Q=Φ d):
    IsCompact (nonmodelAreaSet Λ J a b):=by
  apply nonmodelAreaSet_isCompact_of_bounds_and_openness hΛ hC hkmin hNorm hk
  intro S T hS hm
  have hTJ:T.J=J:=
    (T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).symm.trans hS.2.1
  have hTne:T.J≠0:=by rw [hTJ];exact hJ
  obtain ⟨l,r,d₀,hld,hdr,Φ,hΦ,hanti,hbase,hreal⟩:=hcurve S T hS hm
  have hreal'(d:ℝ)(hd:d∈Icc l r):∃ R:Space,∃ Q:GlobalTwist R,
      R.Λ=S.Λ∧Q.J=T.J∧IsModel R∧meanZeroHolderChart R Q=Φ d:=by
    obtain ⟨R,Q,hΛ',hJ',hM,hchart⟩:=hreal d hd
    exact ⟨R,Q,hΛ'.trans hS.1.symm,hJ'.trans hTJ.symm,hM,hchart⟩
  obtain ⟨O,hO,hSO,hmodel⟩:=
    native_meanZero_model_chart_neighborhood S T hTne hld hdr Φ hΦ hanti hbase hreal'
  refine ⟨O,hO,hSO,?_⟩
  intro R Q hΛ' hJ' hRO
  exact hmodel R Q (hΛ'.trans hS.1.symm) (hJ'.trans hTJ.symm) hRO

end TruthMines.Results.KerrDeSitterUniqueness
end
