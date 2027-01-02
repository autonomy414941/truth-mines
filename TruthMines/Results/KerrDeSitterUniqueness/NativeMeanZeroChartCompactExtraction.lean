/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroHolderChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderLowerTopology
import Mathlib.Tactic

/-! Compact extraction in the actual normalized Holder chart from
an explicit higher Holder norm bound and a compact positive
reciprocal-modulus interval. These are the estimates needed later;
their unconditional validity is not assumed by this chapter. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter Metric
open scoped Topology NNReal ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

/-- The same normalized native profiles one Holder order higher,
with exactly the same actual time gauge. -/
def meanZeroHolderSix (S:Space)(T:GlobalTwist S):Fin 4→EvenPeriodic2 6 (1/2:ℝ≥0):=
  nativeHolderFields (n:=6) (α:=(1/2:ℝ≥0)) (by norm_num)
    (meanZeroNormalize S) (meanZeroTwist S T)

theorem meanZeroHolderSix_lower (S:Space)(T:GlobalTwist S):
    lowerFields (m:=4) (α:=(1/2:ℝ≥0)) (by norm_num) (meanZeroHolderSix S T)=
      (meanZeroHolderChart S T).1:=by
  funext i
  apply EvenPeriodic2.ext
  intro p
  rw [lowerFields_apply]
  obtain ⟨h0,h1,h2,h3⟩:=nativeHolderFields_values (n:=6) (α:=(1/2:ℝ≥0)) (by norm_num)
    (meanZeroNormalize S) (meanZeroTwist S T) p
  obtain ⟨g0,g1,g2,g3⟩:=nativeHolderFields_values (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num)
    (meanZeroNormalize S) (meanZeroTwist S T) p
  fin_cases i
  · exact h0.trans g0.symm
  · exact h1.trans g1.symm
  · exact h2.trans g2.symm
  · exact h3.trans g3.symm

/-- Compact extraction for the actual chart. The order-six ceiling
and both positive reciprocal-modulus endpoints are explicit input,
not consequences of the earlier polar integrability statement. -/
theorem meanZeroHolderChart_subsequence_of_bounds
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n)){C kmin kmax:ℝ}
    (hC:0≤C)(hkmin:0<kmin)
    (hNorm:∀n,‖meanZeroHolderSix (S n) (T n)‖≤C)
    (hk:∀n,(S n).μ⁻¹∈Icc kmin kmax):
    ∃(ψ:ℕ→ℕ),StrictMono ψ∧∃u:Fin 4→EvenPeriodic2 5 (1/2:ℝ≥0),∃k∈Icc kmin kmax,
      0<k ∧ Tendsto (fun n=>meanZeroHolderChart (S (ψ n)) (T (ψ n))) atTop (𝓝 (u,k)):=by
  let L:=lowerFields (m:=4) (α:=(1/2:ℝ≥0)) (by norm_num)
  have hL:IsCompactOperator L:=lowerFields_compact (m:=4)
    (show (0:ℝ≥0)<1/2 by norm_num) (by norm_num)
  obtain ⟨K,hK,hLK⟩:=
    (isCompactOperator_iff_image_closedBall_subset_compact L.toLinearMap
      (r:=C+1) (by positivity)).mp hL
  have hmem(n:ℕ):(meanZeroHolderChart (S n) (T n))∈K×ˢ Icc kmin kmax:=by
    refine ⟨?_,hk n⟩
    rw [←meanZeroHolderSix_lower]
    apply hLK
    refine ⟨meanZeroHolderSix (S n) (T n),?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [hNorm n]
  obtain ⟨z,hz,ψ,hψ,hlim⟩:=(hK.prod isCompact_Icc).isSeqCompact hmem
  exact ⟨ψ,hψ,z.1,z.2,hz.2,hkmin.trans_le hz.2.1,hlim⟩

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
