/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualSignedWindowEndgame
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalLogJetBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeModulusFloor
import Mathlib.Tactic

/-! The remaining upper modulus input, with the actual fixed-spin window
unchanged. All other analytic and model-locus inputs are discharged by
the genuine fixed-spin estimates. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- Conditional model existence: only a genuine uniform upper modulus
for the original fixed-spin area window is required. -/
theorem model_of_actual_fixedSpinWindow_modulus_cap (S:Space)(T:GlobalTwist S)
    {μmax:ℝ}(hμmax:0<μmax)
    (hμ:∀R:Space,fixedSpinWindow S.Λ T.J (smallerArea S) (largerArea S) R→R.μ≤μmax):
    IsModel S:=by
  have hSpin:actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  by_cases hzero:T.J=0
  · exact model_of_zero_spin S (hSpin.trans hzero)
  obtain ⟨ε,hε,HF⟩:=fixedSpin_modulus_floor S.Λ_pos hzero
  let μmin:=ε/Real.pi
  have hμmin:0<μmin:=div_pos hε Real.pi_pos
  obtain ⟨C,hC,HC⟩:=(RadialLift.fixedSpin_meanZeroHolderSix_bound_of_modulus_cap
    (A:=largerArea S) (δ:=Real.pi/4) S.Λ_pos hzero (by positivity)
    (by linarith [Real.pi_pos]) hμmax)
  apply model_of_actual_fixedSpinWindow_bounds S T (C:=C) (kmin:=μmax⁻¹) (kmax:=μmin⁻¹)
    hC (inv_pos.mpr hμmax)
  · intro R Q hR
    have hRQ:actualSpin R=Q.J:=Q.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    apply HC R Q hR.1 (hRQ.symm.trans hR.2.1)
    · exact (le_max_left _ _).trans hR.2.2.2
    · exact (le_max_right _ _).trans hR.2.2.2
    · exact hμ R hR
  · intro R hR
    have hmin:μmin≤R.μ:=(div_le_iff₀ Real.pi_pos).mpr (HF R hR.1 hR.2.1)
    exact ⟨inv_anti₀ R.μ_pos (hμ R hR),inv_anti₀ hμmin hmin⟩

end TruthMines.Results.KerrDeSitterUniqueness
end
