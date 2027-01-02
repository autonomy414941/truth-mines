/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroChartLimitData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderReconstruction
import Mathlib.Tactic

/-! Reconstruction and physical fixed-spin window sequential
compactness from the explicit uniform higher-Holder and positive
reciprocal-modulus bounds. The genuine reconstructed spacetime
has precisely the limiting normalized chart and both limiting
horizon areas. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

local notation "X" => EvenPeriodic2 5 (1/2:ℝ≥0)

/-- The actual positive reciprocal-modulus limit is realized by a
literal frozen Space, with the same compact-area window. -/
theorem meanZeroHolderChart_limit_realized {Λ J a b:ℝ}(hΛ:0<Λ)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (hclass:∀n,fixedSpinWindow Λ J a b (S n))
    (u:Fin 4→X){k:ℝ}(hk:0<k)
    (hlim:Tendsto (fun n=>meanZeroHolderChart (S n) (T n)) atTop (𝓝 (u,k))):
    ∃(R:Space)(Q:GlobalTwist R),fixedSpinWindow Λ J a b R ∧ Q.J=J ∧
      meanZeroHolderChart R Q=(u,k) ∧
      Tendsto (fun n=>(S n).horizonAreaLeft) atTop (𝓝 R.horizonAreaLeft) ∧
      Tendsto (fun n=>(S n).horizonAreaRight) atTop (𝓝 R.horizonAreaRight):=by
  have hJ(n:ℕ):(T n).J=J:=
    ((T n).komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).symm.trans (hclass n).2.1
  obtain ⟨hR,hB,hQ,hs,hmean,hAL,hAR⟩:=meanZeroHolderChart_limit_data S T
    (fun n=>(hclass n).1) hJ u hk hlim
  obtain ⟨R,hμ,hΛR,_,_,_,hCharge,hL,hA,Q,hJQ,hFields⟩:=
    holderZero_reconstruct_chart (m:=3) halfHolderPos halfHolderLtOne.le Λ J hΛ
      (0:X) u hk (chartArea 0 u) hs hR hB hQ
  have hA':R.horizonAreaRight=chartArea Real.pi u:=hA
  have hsp:actualSpin R=J:=hCharge _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hm:rectangleIntegralCLM (nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) halfHolderLtOne.le
      R Q 0)=0:=by rw [hFields];exact hmean
  have hchart:meanZeroHolderChart R Q=(u,k):=by
    rw [meanZeroHolderChart_eq_native R Q hm,hFields,hμ,inv_inv]
  have hAL':Tendsto (fun n=>(S n).horizonAreaLeft) atTop (𝓝 R.horizonAreaLeft):=
    by rw [hL];exact hAL
  have hAR':Tendsto (fun n=>(S n).horizonAreaRight) atTop (𝓝 R.horizonAreaRight):=
    by rw [hA'];exact hAR
  have hmin:a≤smallerArea R:=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hAL'.min hAR')
      (Eventually.of_forall fun n=>(hclass n).2.2.1)
  have hmax:largerArea R≤b:=
    le_of_tendsto_of_tendsto (hAL'.max hAR') tendsto_const_nhds
      (Eventually.of_forall fun n=>(hclass n).2.2.2)
  exact ⟨R,Q,⟨hΛR,hsp,hmin,hmax⟩,hJQ,hchart,hAL',hAR'⟩

/-- Conditional sequential compactness of the physical fixed-spin
window in the actual normalized Banach chart. The still-needed
uniform higher norm and modulus bounds are explicit. -/
theorem fixedSpinWindow_chart_seqcompact_of_bounds {Λ J a b:ℝ}(hΛ:0<Λ)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (hclass:∀n,fixedSpinWindow Λ J a b (S n))
    {C kmin kmax:ℝ}(hC:0≤C)(hkmin:0<kmin)
    (hNorm:∀n,‖meanZeroHolderSix (S n) (T n)‖≤C)
    (hk:∀n,(S n).μ⁻¹∈Icc kmin kmax):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃(R:Space)(Q:GlobalTwist R),
      fixedSpinWindow Λ J a b R ∧ Q.J=J ∧
      Tendsto (fun n=>meanZeroHolderChart (S (ψ n)) (T (ψ n))) atTop (𝓝 (meanZeroHolderChart R Q)) ∧
      Tendsto (fun n=>(S (ψ n)).horizonAreaLeft) atTop (𝓝 R.horizonAreaLeft) ∧
      Tendsto (fun n=>(S (ψ n)).horizonAreaRight) atTop (𝓝 R.horizonAreaRight):=by
  obtain ⟨ψ,hψ,u,k,_,hk0,hlim⟩:=meanZeroHolderChart_subsequence_of_bounds S T hC hkmin hNorm hk
  obtain ⟨R,Q,hR,hQ,hC',hAL,hAR⟩:=
    meanZeroHolderChart_limit_realized hΛ (fun n=>S (ψ n)) (fun n=>T (ψ n))
      (fun n=>hclass (ψ n)) u hk0 hlim
  exact ⟨ψ,hψ,R,Q,hR,hQ,(by rw [hC'];exact hlim),hAL,hAR⟩

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
