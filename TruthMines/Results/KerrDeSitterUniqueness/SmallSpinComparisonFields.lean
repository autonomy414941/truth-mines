/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinRegularQuotients
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinBoundaryComparison
import Mathlib.Tactic

/-! The regularized differences of the actual source and the
harmonically reparametrized latitude model. These are not assumed
smooth or conically matched: the signed quotients prove the required
boundary identities. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

variable (S:Space)(C:ℝ)(v:OrbitPlane→ℝ)

def latSinQuot : OrbitPlane→ℝ := sinQuotY (fun p=>sin (v p))
def latGradSq (p:OrbitPlane):ℝ:=S.μ⁻¹^2*(orbD 0 v p)^2+(orbD 1 v p)^2
def fieldZ (p:OrbitPlane):ℝ := (C/S.Λ)*(latSinQuot v p)^2/(S.v₀ p)^2
def fieldK (p:OrbitPlane):ℝ := log (C/S.Λ)+log (latSinQuot v p)+
  (1/2)*log (latGradSq S v p)-srcReg S p
def fieldB (T:GlobalTwist S)(Yhat:OrbitPlane→ℝ)(p:OrbitPlane):ℝ :=
  sinQuotY (sinQuotY (fun q=>Yhat q-T.Y q)) p/(S.v₀ p)^2

theorem latGradSq_smooth (hv:ContDiff ℝ ∞ v):ContDiff ℝ ∞ (latGradSq S v):=
  (contDiff_const.mul ((orbD_smooth hv 0).pow 2)).add ((orbD_smooth hv 1).pow 2)
theorem latGradSq_pos {p:OrbitPlane}(hp:0<orbD 1 v p):0<latGradSq S v p:=by
  unfold latGradSq
  exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos hp)
theorem latSinQuot_smooth (hv:ContDiff ℝ ∞ v)(hz:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0):
    ContDiff ℝ ∞ (latSinQuot v):=
  sinQuotY_smooth (contDiff_sin.comp hv) hz

theorem orbD_sin (hv:ContDiff ℝ ∞ v)(p:OrbitPlane)(i:OrbitSlot):
    orbD i (fun q=>sin (v q)) p=cos (v p)*orbD i v p:=by
  have D:HasFDerivAt (sin ∘ v) _ p:=(hasDerivAt_sin (v p)).comp_hasFDerivAt p
    ((hv.differentiable (by simp) p).hasFDerivAt)
  change fderiv ℝ (sin ∘ v) p (planarBasis i)=_
  rw [D.fderiv]
  rfl

theorem quotient_axis_rate (hv:ContDiff ℝ ∞ v)(hz:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0)
    (p:OrbitPlane)(ha:p.2=0∨p.2=π)(hA:v p=p.2):
    latSinQuot v p=orbD 1 v p:=by
  have sy:sin p.2=0:=by rcases ha with h|h <;> simp [h]
  have cy:cos p.2≠0:=by rcases ha with h|h <;> simp [h]
  have e:=quotient_rate_at_axis (contDiff_sin.comp hv) hz p sy
  change orbD 1 (fun q=>sin (v q)) p=cos p.2*latSinQuot v p at e
  rw [orbD_sin v hv,hA] at e
  exact (mul_left_cancel₀ cy e).symm

theorem quotient_pos (hv:ContDiff ℝ ∞ v)(hz:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0)
    {p:OrbitPlane}(hp:p∈closedOrbitRect2)(hRate:0<orbD 1 v p)
    (hA:p.2=0∨p.2=π→v p=p.2)(hI:p.2∈Ioo 0 π→v p∈Ioo 0 π):
    0<latSinQuot v p:=by
  by_cases h:p.2=0∨p.2=π
  · rw [quotient_axis_rate v hv hz p h (hA h)]
    exact hRate
  · have hy:p.2∈Ioo 0 π:=⟨lt_of_le_of_ne hp.2.1 (Ne.symm (fun e=>h (Or.inl e))),
      lt_of_le_of_ne hp.2.2 (fun e=>h (Or.inr e))⟩
    unfold latSinQuot
    rw [sinQuotY_eq p (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi (hI hy).1 (hI hy).2) (sin_pos_of_pos_of_lt_pi hy.1 hy.2)

theorem fieldZ_smooth (hv:ContDiff ℝ ∞ v)(hz:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0):
    ContDiff ℝ ∞ (fieldZ S C v):=
  (contDiff_const.mul ((latSinQuot_smooth v hv hz).pow 2)).div (S.v₀_smooth.pow 2)
    (fun p=>pow_ne_zero _ (vProfile_pos S p).ne')
theorem fieldZ_pos (hc:0<C){p:OrbitPlane}(hQ:0<latSinQuot v p):0<fieldZ S C v p:=by
  unfold fieldZ
  exact div_pos (mul_pos (div_pos hc S.Λ_pos) (sq_pos_of_pos hQ)) (sq_pos_of_pos (vProfile_pos S p))

theorem fieldK_smoothAt (_hc:0<C)(hv:ContDiff ℝ ∞ v)(hz:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0)
    {p:OrbitPlane}(hQ:0<latSinQuot v p)(hG:0<latGradSq S v p):
    ContDiffAt ℝ ∞ (fieldK S C v) p:=
  ((contDiffAt_const.add ((latSinQuot_smooth v hv hz).contDiffAt.log hQ.ne')).add
    (contDiffAt_const.mul ((latGradSq_smooth S v hv).contDiffAt.log hG.ne'))).sub
    (srcReg_smooth S).contDiffAt

theorem fieldB_smooth (T:GlobalTwist S)(Yhat:OrbitPlane→ℝ)(hY:ContDiff ℝ ∞ Yhat)
    (h0:∀p:OrbitPlane,sin p.2=0→ Yhat p=T.Y p)
    (h1:∀p:OrbitPlane,sin p.2=0→ orbD 1 Yhat p=orbD 1 T.Y p):
    ContDiff ℝ ∞ (fieldB S T Yhat):=
  (quotient_twice_smooth (hY.sub T.smooth)
    (fun p hp=>sub_eq_zero.mpr (h0 p hp))
    (fun p hp=>by rw [orbD_sub hY T.smooth,h1 p hp,sub_self])).div
      (S.v₀_smooth.pow 2) (fun p=>pow_ne_zero _ (vProfile_pos S p).ne')

theorem fieldB_axis_zero (T:GlobalTwist S)(Yhat:OrbitPlane→ℝ)(hY:ContDiff ℝ ∞ Yhat)
    (h0:∀p:OrbitPlane,sin p.2=0→ Yhat p=T.Y p)
    (h1:∀p:OrbitPlane,sin p.2=0→ orbD 1 Yhat p=orbD 1 T.Y p)
    (h2:∀p:OrbitPlane,sin p.2=0→ orbD 1 (orbD 1 Yhat) p=orbD 1 (orbD 1 T.Y) p)
    (p:OrbitPlane)(hp:sin p.2=0):fieldB S T Yhat p=0:=by
  have d:orbD 1 (fun q=>Yhat q-T.Y q)=fun q=>orbD 1 Yhat q-orbD 1 T.Y q:=
    funext fun q=>orbD_sub hY T.smooth q 1
  have E:=quotient_second_zero_given_three_jets (hY.sub T.smooth)
    (fun p hp=>sub_eq_zero.mpr (h0 p hp))
    (fun p hp=>by rw [d]; change orbD 1 Yhat p-orbD 1 T.Y p=0;rw [h1 p hp,sub_self])
    (fun p hp=>by rw [d,orbD_sub (orbD_smooth hY 1) (orbD_smooth T.smooth 1),h2 p hp,sub_self])
    p hp
  unfold fieldB
  rw [E,zero_div]

theorem fieldK_axis (hc:0<C)(hv:ContDiff ℝ ∞ v)(hz:∀p:OrbitPlane,sin p.2=0→ sin (v p)=0)
    (x y:ℝ)(hx:x∈Icc 0 π)(hy:y=0∨y=π)
    (hA:v (x,y)=y)(hDx:orbD 0 v (x,y)=0)(hDy:0<orbD 1 v (x,y)):
    fieldK S C v (x,y)=log (fieldZ S C v (x,y)):=by
  have q:=quotient_axis_rate v hv hz (x,y) hy hA
  have ax: S.v₀ (x,y)=exp (S.a (x,y)):=by
    rcases hy with H|H
    · rw [H];exact (S.strut_free_axes x hx).1
    · rw [H];exact (S.strut_free_axes x hx).2
  unfold fieldK fieldZ latGradSq srcReg
  rw [hDx,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add,q,
    log_div (mul_ne_zero (div_ne_zero hc.ne' S.Λ_pos.ne') (pow_ne_zero _ hDy.ne'))
      (pow_ne_zero _ (vProfile_pos S _).ne'),
    log_mul (div_ne_zero hc.ne' S.Λ_pos.ne') (pow_ne_zero _ hDy.ne'),log_pow,log_pow,
    ax,log_exp]
  ring

theorem fieldZ_height (_hc:0<C){p:OrbitPlane}(hp:p∈Exterior):
    fieldZ S C v p*(S.V p)^2=(C/S.Λ)*(sin (v p))^2:=by
  unfold fieldZ latSinQuot TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [sinQuotY_eq p (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne']
  field_simp [(vProfile_pos S p).ne',(sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne']

theorem fieldB_twist (T:GlobalTwist S)(Yhat:OrbitPlane→ℝ){p:OrbitPlane}(hp:p∈Exterior):
    T.Y p+fieldB S T Yhat p*(S.V p)^2=Yhat p:=by
  unfold fieldB TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [quotient_twice_eq p (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne']
  field_simp [(vProfile_pos S p).ne',(sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne']
  ring

theorem fieldK_value (hc:0<C){p:OrbitPlane}(hy:p.2∈Ioo 0 π)(hV:sin (v p)>0):
    fieldK S C v p + srcK S p=
      log ((C/S.Λ)*sin (v p))+(1/2)*log (latGradSq S v p):=by
  unfold fieldK latSinQuot srcReg srcK TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  have sy:0<sin p.2:=sin_pos_of_pos_of_lt_pi hy.1 hy.2
  rw [sinQuotY_eq p sy.ne',log_div hV.ne' sy.ne',log_mul sy.ne' (vProfile_pos S p).ne',
    log_mul (div_ne_zero hc.ne' S.Λ_pos.ne') hV.ne']
  ring

theorem fieldPotential (hc:0<C){p:OrbitPlane}(hQ:0<latSinQuot v p)(hG:0<latGradSq S v p):
    S.Λ*exp (2*S.a p)*(exp (2*fieldK S C v p)/fieldZ S C v p)=C*latGradSq S v p:=by
  have vv:=vProfile_pos S p
  have CZ:0<C/S.Λ:=div_pos hc S.Λ_pos
  unfold fieldK fieldZ srcReg
  have E:2*(log (C/S.Λ)+log (latSinQuot v p)+(1/2)*log (latGradSq S v p)-
      (S.a p+log (S.v₀ p)))=
      2*log (C/S.Λ)+2*log (latSinQuot v p)+log (latGradSq S v p)-2*S.a p-2*log (S.v₀ p):=by ring
  rw [E,exp_sub,exp_sub,exp_add,exp_add,show 2*log (C/S.Λ)=log ((C/S.Λ)^2) by rw [log_pow];ring,
    show 2*log (latSinQuot v p)=log ((latSinQuot v p)^2) by rw [log_pow];ring,
    show 2*log (S.v₀ p)=log ((S.v₀ p)^2) by rw [log_pow];ring,
    exp_log (sq_pos_of_pos CZ),exp_log (sq_pos_of_pos hQ),exp_log hG,exp_log (sq_pos_of_pos vv)]
  field_simp [S.Λ_pos.ne',hc.ne',hQ.ne',vv.ne',(exp_pos _).ne']

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
