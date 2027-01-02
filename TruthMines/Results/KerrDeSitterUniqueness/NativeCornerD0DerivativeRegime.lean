/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTurningContradiction
import Mathlib.Tactic

/-! # Uniform derivative exclusion in the small density regime

Failure of the uniform implication selects actual members of the
original admissible class with increasing translated times, positive
density at most 1/(n+1), and logarithmic derivative less than one.
The established actual turning-sequence contradiction excludes the
failure. This is the low-density derivative estimate, not the
exclusion of long intervals of positive density.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine uniform implication (7.5) for the fixed original class.
The constants are chosen before the solution, twist, and time. -/
theorem nativeCornerDensityMoment_uniform_small_derivative
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool):
    ∃dstar>0,∃Tstar≥2,∀(S:Space)(T:GlobalTwist S)(t:ℝ),Tstar≤t→S.Λ=Λ→
      r0≤S.μ*Real.pi/2→
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      nativeCornerDensityMoment S T left north r0 t≤dstar→
      nativeCornerDensityMoment S T left north r0 t≤
        |deriv (nativeCornerDensityMoment S T left north r0) t|:=by
  by_contra! hf
  have hex(n:ℕ):∃(S:Space)(T:GlobalTwist S)(t:ℝ),(n:ℝ)+2≤t∧S.Λ=Λ∧
      r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      nativeCornerDensityMoment S T left north r0 t≤1/((n:ℝ)+1)∧
      |deriv (nativeCornerDensityMoment S T left north r0) t|<
        nativeCornerDensityMoment S T left north r0 t :=
    hf (1/((n:ℝ)+1)) (by positivity) ((n:ℝ)+2) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  choose S T t ht0 hΛS hrS hbS hMS hsmall hturn using hex
  let D:=fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
  have ht:Tendsto t atTop atTop:=by
    have H:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    apply tendsto_atTop.2
    intro s
    filter_upwards [H.eventually_ge_atTop s] with n hn
    exact hn.trans (ht0 n)
  have hD0:∀n,0<D n:=fun n=>lt_of_le_of_lt (abs_nonneg _) (hturn n)
  have hD:Tendsto D atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n=>(hD0 n).le) hsmall
  exact nativeCornerD0Normalized_turning_sequence_impossible hΛ hr hry hrδ hδ hδπ hB hd hMmax
    left north S T t ht (Eventually.of_forall fun n=>⟨hΛS n,hrS n,hbS n,hMS n⟩)
    hD (Eventually.of_forall fun n=>(hturn n).le)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
