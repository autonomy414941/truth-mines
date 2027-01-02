/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeConfluentNormalizedModelCurve
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentSelectedModelWitness
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedSpinWindowEndgame
import Mathlib.Tactic

/-! The genuine selected signed model families supply both
topological inputs of the fixed-spin window endgame. Only the
two analytic compactness bounds remain explicit. No unconditional
model existence or final frozen Claim is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped NNReal Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- The actual chosen signed coefficient branches and native
realizations, in a single continuous normalized chart. -/
theorem fixedSpinAreaLevels_signed_realized_curve {Λ J:ℝ}(K:FixedSpinAreaLevels Λ J):
    ∃(B:K.MassBranches)(I:B.SeparationInverse)(Φ:ℝ→MeanZeroHolderSpace),
      ContinuousOn Φ B.signedDomain∧
      ∀d∈B.signedDomain,∃(R:Space)(T:GlobalTwist R),
        R.Λ=Λ∧T.J=J∧I.SignedModelAt d R∧EquatorialRegular R T∧
        meanZeroHolderChart R T=Φ d:=by
  obtain ⟨B⟩:=K.massBranches_exists
  obtain ⟨I⟩:=B.separationInverse_exists
  obtain ⟨C⟩:=I.curveClockFamily_exists
  obtain ⟨Φ,hΦ,_,hmatch,_,_,_⟩:=C.exists_actual_normalized_model_curve
  refine ⟨B,I,Φ,hΦ,?_⟩
  intro d hd
  obtain ⟨R,T,hΛ,hm,he,_,_,hA⟩:=C.actual_signed_model_realized_witness hd
  exact ⟨R,T,hΛ,hA.2.1,hm,he,(hmatch d hd R T hA).symm⟩

/-- Reversing the sign uses precisely the same two physical area
thresholds; the signed model fields themselves are then realized
by the just-proved genuine signed curve at that charge. -/
def fixedSpinAreaLevels_negSpin {Λ J:ℝ}(K:FixedSpinAreaLevels Λ J):FixedSpinAreaLevels Λ (-J) where
  lambdaPos:=K.lambdaPos
  spinNe:=neg_ne_zero.mpr K.spinNe
  c:=K.c
  n:=K.n
  c_mem:=K.c_mem
  n_mem:=K.n_mem
  c_eq:=by rw [K.c_eq,mul_neg,neg_sq]
  n_eq:=by rw [K.n_eq,mul_neg,neg_sq]

/-- Both true signed curves at any cutoff strictly above the
physical cold threshold, including their selected exact witnesses. -/
theorem fixedSpinAreaLevels_both_signed_curves {Λ J a:ℝ}(K:FixedSpinAreaLevels Λ J)
    (ha:4*Real.pi*K.c<a):
    ∀j:ℝ,j=J∨j= -J→
      ∃ (K':FixedSpinAreaLevels Λ j)(B:K'.MassBranches)(I:B.SeparationInverse)
        (Φ:ℝ→MeanZeroHolderSpace),
      4*Real.pi*K'.c<a ∧ ContinuousOn Φ B.signedDomain ∧
      ∀d∈B.signedDomain,∃ R:Space,∃Q:GlobalTwist R,
        R.Λ=Λ ∧ Q.J=j ∧ I.SignedModelAt d R ∧ EquatorialRegular R Q ∧
        meanZeroHolderChart R Q=Φ d:=by
  intro j hj
  rcases hj with rfl|rfl
  · obtain ⟨B,I,Φ,hΦ,hreal⟩:=fixedSpinAreaLevels_signed_realized_curve K
    exact ⟨K,B,I,Φ,ha,hΦ,hreal⟩
  · obtain ⟨B,I,Φ,hΦ,hreal⟩:=fixedSpinAreaLevels_signed_realized_curve (fixedSpinAreaLevels_negSpin K)
    exact ⟨(fixedSpinAreaLevels_negSpin K),B,I,Φ,ha,hΦ,hreal⟩

/-- Conditional final model existence for an actual Space with
bounds on its genuine fixed-charge area window. These are precisely
the still-needed true analytic Holder and reciprocal-modulus
bounds, not premises added to the frozen Claim. -/
theorem model_of_actual_fixedSpinWindow_bounds (S:Space)(T:GlobalTwist S)
    {C kmin kmax:ℝ}(hC:0≤C)(hkmin:0<kmin)
    (hNorm:∀R:Space,∀Q:GlobalTwist R,
      fixedSpinWindow S.Λ T.J (smallerArea S) (largerArea S) R→‖meanZeroHolderSix R Q‖≤C)
    (hk:∀R:Space,fixedSpinWindow S.Λ T.J (smallerArea S) (largerArea S) R→
      R.μ⁻¹∈Icc kmin kmax):
    IsModel S:=by
  have hSpin:actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  by_cases hzero:T.J=0
  · exact model_of_zero_spin S (hSpin.trans hzero)
  by_contra hn
  obtain ⟨K⟩:=actual_fixedSpinAreaLevels_exists S T hzero
  have hA:4*Real.pi*K.c<smallerArea S:=(nonmodel_actual_cold_area_gap K S T rfl rfl hn).1
  have hcurves:=fixedSpinAreaLevels_both_signed_curves K hA
  have hEmpty:=nonmodel_window_empty_of_signed_realized_curves S.Λ_pos hzero hC hkmin hNorm hk hcurves
  have hS:fixedSpinWindow S.Λ T.J (smallerArea S) (largerArea S) S:=⟨rfl,hSpin,le_rfl,le_rfl⟩
  have hm:smallerArea S∈nonmodelAreaSet S.Λ T.J (smallerArea S) (largerArea S):=
    ⟨S,hS,hn,rfl⟩
  rw [hEmpty] at hm
  exact hm

end TruthMines.Results.KerrDeSitterUniqueness
end
