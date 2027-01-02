/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMeanZeroHolderChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRigidFrameIsometry
import Mathlib.Tactic

/-! Equality of the actual normalized Holder chart identifies both
physical spacetimes up to the genuine rigid corotating frame shift.
In particular it preserves the frozen model predicate, not merely the
equality of a set of scalar invariants. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness.TimeScale

/-- Equal literal twist and base profiles determine the dragging
difference to be one spatial constant in the physical exterior. -/
theorem drag_const_of_profiles_and_twist {S R:Space}(T:GlobalTwist S)(Q:GlobalTwist R)
    (hμ:S.μ=R.μ)(hu:EqOn S.u₀ R.u₀ Exterior)(hv:EqOn S.v₀ R.v₀ Exterior)
    (hY:T.Y=Q.Y):
    ∃b:ℝ,∀p∈Exterior,S.drag p=R.drag p+b:=by
  let f:=fun p:OrbitPlane=>S.drag p-R.drag p
  have hs:ContDiff ℝ ∞ f:=S.drag_smooth.sub R.drag_smooth
  have hz(p:OrbitPlane)(hp:p∈Exterior):fderiv ℝ f p=0:=by
    have hU:S.U p=R.U p:=by unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U;rw [hu hp]
    have hV:S.V p=R.V p:=by unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V;rw [hv hp]
    have hW:RawCircular.weight S p=RawCircular.weight R p:=by dsimp [RawCircular.weight];rw [hU,hV]
    have hWn:RawCircular.weight R p≠0:=
      div_ne_zero (pow_ne_zero _ (V_pos R hp).ne') (U_pos R hp).ne'
    have hsin:Real.sin p.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
    have hX:=congrArg (fun F=>orbD 0 F p) hY
    have hY':=congrArg (fun F=>orbD 1 F p) hY
    change orbD 0 T.Y p=orbD 0 Q.Y p at hX
    change orbD 1 T.Y p=orbD 1 Q.Y p at hY'
    rw [T.dx,Q.dx,twistX_eq _ hsin,twistX_eq _ hsin,hμ,hW] at hX
    rw [T.dy,Q.dy,twistY_eq _ hsin,twistY_eq _ hsin,hμ,hW] at hY'
    have d0:orbD 0 S.drag p=orbD 0 R.drag p:=
      mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero R.μ_pos.ne') hWn)) hY'
    have d1:orbD 1 S.drag p=orbD 1 R.drag p:=
      mul_left_cancel₀ (mul_ne_zero R.μ_pos.ne' hWn) hX
    have h0:orbD 0 f p=0:=by unfold f;rw [orbD_sub S.drag_smooth R.drag_smooth,d0,sub_self]
    have h1:orbD 1 f p=0:=by unfold f;rw [orbD_sub S.drag_smooth R.drag_smooth,d1,sub_self]
    apply ContinuousLinearMap.ext
    intro u
    have E:u=u.1 • planarBasis 0+u.2 • planarBasis 1:=by ext <;> simp [planarBasis]
    nth_rw 1 [E]
    rw [map_add,map_smul,map_smul]
    change u.1*orbD 0 f p+u.2*orbD 1 f p=0
    rw [h0,h1]
    ring
  let p0:OrbitPlane:=(Real.pi/2,Real.pi/2)
  have hp0:p0∈Exterior:=⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,
    ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩
  have hC:Convex ℝ Exterior:=(convex_Ioo _ _).prod (convex_Ioo _ _)
  refine ⟨f p0,fun p hp=>?_⟩
  have E:=hC.is_const_of_fderivWithin_eq_zero
    ((hs.differentiable (by simp)).differentiableOn)
    (fun q hq=>by rw [fderivWithin_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) hq,hz q hq]) hp hp0
  change S.drag p-R.drag p=f p0 at E
  linarith

/-- Identical native chart points in the same signed-charge slice
are genuine model-equivalent spacetimes. -/
theorem meanZeroHolderChart_model_of_eq (S R:Space)(T:GlobalTwist S)(Q:GlobalTwist R)
    (hJ:T.J=Q.J)(h:meanZeroHolderChart S T=meanZeroHolderChart R Q)
    (hm:IsModel R):IsModel S:=by
  let S0:=meanZeroNormalize S
  let R0:=meanZeroNormalize R
  let T0:=meanZeroTwist S T
  let Q0:=meanZeroTwist R Q
  let F:=nativeRegularFields S0 T0
  let G:=nativeRegularFields R0 Q0
  have hμ:S0.μ=R0.μ:=by
    have he:=congrArg Prod.snd h
    change S0.μ⁻¹=R0.μ⁻¹ at he
    exact inv_injective he
  have hfields(p:OrbitPlane):F.r p=G.r p ∧ F.a p=G.a p ∧ F.b p=G.b p ∧ F.W p=G.W p:=by
    obtain ⟨h0,h1,h2,h3⟩:=nativeHolderFields_values (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S0 T0 p
    obtain ⟨g0,g1,g2,g3⟩:=nativeHolderFields_values (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) R0 Q0 p
    have he(i:Fin 4):nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) S0 T0 i p=
        nativeHolderFields (n:=5) (α:=(1/2:ℝ≥0)) (by norm_num) R0 Q0 i p:=
      congrArg (fun C:MeanZeroHolderSpace=>C.1 i p) h
    exact ⟨h0.symm.trans ((he 0).trans g0),h1.symm.trans ((he 1).trans g1),
      h2.symm.trans ((he 2).trans g2),h3.symm.trans ((he 3).trans g3)⟩
  have hv:EqOn S0.v₀ R0.v₀ Exterior:=by
    intro p hp
    have H:Real.log (S0.v₀ p)=Real.log (R0.v₀ p):=(hfields p).2.1
    have hh:=congrArg Real.exp H
    rwa [Real.exp_log (vProfile_pos S0 p),Real.exp_log (vProfile_pos R0 p)] at hh
  have hu:EqOn S0.u₀ R0.u₀ Exterior:=by
    intro p hp
    have H:Real.log (S0.u₀ p)+Real.log (S0.v₀ p)=
      Real.log (R0.u₀ p)+Real.log (R0.v₀ p):=(hfields p).1
    rw [hv hp] at H
    have hh:=congrArg Real.exp (add_right_cancel H)
    rwa [Real.exp_log (uProfile_pos S0 p),Real.exp_log (uProfile_pos R0 p)] at hh
  have ha:EqOn S0.a R0.a Exterior:=fun p hp=>(hfields p).2.2.1
  have hY:T0.Y=Q0.Y:=by
    funext p
    rw [←show F.twist T0.J=T0.Y from nativeRegularFields_twist S0 T0,
      ←show G.twist Q0.J=Q0.Y from nativeRegularFields_twist R0 Q0]
    unfold RegularTrialFields.twist
    rw [(hfields p).2.2.2,show T0.J=Q0.J from hJ]
  obtain ⟨b,hb⟩:=drag_const_of_profiles_and_twist T0 Q0 hμ hu hv hY
  exact (meanZeroNormalize_model_iff S).mp
    (FrameChange.model_of_frame b hμ hu hv ha hb ((meanZeroNormalize_model_iff R).mpr hm))

theorem meanZeroHolderChart_model_iff (S R:Space)(T:GlobalTwist S)(Q:GlobalTwist R)
    (hJ:T.J=Q.J)(h:meanZeroHolderChart S T=meanZeroHolderChart R Q):
    IsModel S↔IsModel R:=
  ⟨meanZeroHolderChart_model_of_eq R S Q T hJ.symm h.symm,
    meanZeroHolderChart_model_of_eq S R T Q hJ h⟩

end TruthMines.Results.KerrDeSitterUniqueness.TimeScale
end
