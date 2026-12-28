module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.FlagshipDefinitions
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.IsothermalAngles
import Mathlib.Tactic

/-! # Determination of the model parameters by oriented horizon invariants

The horizon equation determines the signed ratio a/r_b from the
area and angular momentum. The black-hole area then determines
r_b itself; the second area determines r_c; the third nonnegative
root is uniquely prescribed by the factored quartic. This includes
zero spin, without any division by the angular momentum. -/

@[expose] public noncomputable section
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
namespace TruthMines.Results.KerrDeSitterUniqueness
namespace SubextremalKerrDeSitterParams

private theorem rb_pos (P:SubextremalKerrDeSitterParams):0<P.r_b:=
  P.r_m_nonneg.trans_lt P.r_m_lt_r_b

private theorem rc_pos (P:SubextremalKerrDeSitterParams):0<P.r_c:=
  (rb_pos P).trans P.r_b_lt_r_c

private theorem xi_pos (P:SubextremalKerrDeSitterParams):0<kdsXiScalar P.Λ P.a:=by
  unfold kdsXiScalar
  have h:=P.Λ_pos
  positivity

private def areaB (P:SubextremalKerrDeSitterParams):ℝ:=
  (P.r_b^2+P.a^2)/kdsXiScalar P.Λ P.a

private theorem areaB_pos (P:SubextremalKerrDeSitterParams):0<areaB P:=by
  unfold areaB
  exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos (rb_pos P)) (sq_nonneg _)) (xi_pos P)

private theorem areaB_eq (P:SubextremalKerrDeSitterParams):
    P.blackHoleArea=4*Real.pi*areaB P:=by
  unfold blackHoleArea areaB
  ring

private theorem mass_horizon (P:SubextremalKerrDeSitterParams):
    P.M/(kdsXiScalar P.Λ P.a)^2* (2*P.r_b)=
      areaB P*(1-(P.Λ/3)*areaB P):=by
  let ξ:=kdsXiScalar P.Λ P.a
  have ξ0:0<ξ:=xi_pos P
  have area:ξ*areaB P=P.r_b^2+P.a^2:=by
    unfold areaB
    change ξ*((P.r_b^2+P.a^2)/ξ)=_
    field_simp
  have radial:1-(P.Λ/3)*P.r_b^2=ξ*(1-(P.Λ/3)*areaB P):=by
    rw [mul_sub,←mul_assoc,mul_comm ξ (P.Λ/3),mul_assoc,area]
    unfold ξ kdsXiScalar
    ring
  have z:=P.root_b
  unfold kdsDeltaRScalar at z
  rw [←area,radial] at z
  apply (mul_left_cancel₀ (pow_ne_zero 2 ξ0.ne'))
  change ξ^2*(P.M/ξ^2*(2*P.r_b))=ξ^2*(areaB P*(1-P.Λ/3*areaB P))
  field_simp [ξ0.ne']
  nlinarith only [z]

private theorem ratio_recovery (P:SubextremalKerrDeSitterParams):
    P.komarAngularMomentum=(areaB P*(1-P.Λ/3*areaB P)/2)*(P.a/P.r_b):=by
  rw [←mass_horizon P]
  unfold komarAngularMomentum
  field_simp [(rb_pos P).ne',(xi_pos P).ne']

private theorem area_factor_pos (P:SubextremalKerrDeSitterParams):
    0<areaB P*(1-P.Λ/3*areaB P)/2:=by
  rw [←mass_horizon]
  have hM:=P.M_pos
  have hr:=rb_pos P
  have hξ:=xi_pos P
  positivity

private theorem real_eq_of_pos_sq_eq {u v:ℝ}(hu:0<u)(hv:0<v)(h:u^2=v^2):u=v:=by
  have z:(u-v)*(u+v)=0:=by nlinarith only [h]
  rcases mul_eq_zero.mp z with e|e
  · linarith
  · linarith

theorem parameters_eq_of_invariants (P Q:SubextremalKerrDeSitterParams)
    (hΛ:P.Λ=Q.Λ)(hB:P.blackHoleArea=Q.blackHoleArea)
    (hC:P.cosmologicalArea=Q.cosmologicalArea)
    (hJ:P.komarAngularMomentum=Q.komarAngularMomentum):P=Q:=by
  rw [areaB_eq,areaB_eq] at hB
  have A:areaB P=areaB Q:=mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_pos.ne') hB
  have kEq:P.a/P.r_b=Q.a/Q.r_b:=by
    rw [ratio_recovery,ratio_recovery,←A,←hΛ] at hJ
    exact mul_left_cancel₀ (area_factor_pos P).ne' hJ
  let k:=P.a/P.r_b
  have pK:P.a=k*P.r_b:=by unfold k;field_simp [(rb_pos P).ne']
  have qK:Q.a=k*Q.r_b:=by unfold k;rw [kEq];field_simp [(rb_pos Q).ne']
  let t:=1+k^2-P.Λ/3*areaB P*k^2
  have areaEq (R:SubextremalKerrDeSitterParams)(a:R.a=k*R.r_b)
      (l:R.Λ=P.Λ)(b:areaB R=areaB P):areaB P=R.r_b^2*t:=by
    have e:areaB R*kdsXiScalar R.Λ R.a=R.r_b^2+R.a^2:=by
      unfold areaB
      field_simp [(xi_pos R).ne']
    rw [b,a,l] at e
    unfold kdsXiScalar at e
    unfold t
    nlinarith only [e]
  have ep:=areaEq P pK rfl rfl
  have eq:=areaEq Q qK hΛ.symm A.symm
  have t0:t≠0:=by
    intro z
    rw [z,mul_zero] at ep
    exact (areaB_pos P).ne' ep
  have sq:P.r_b^2=Q.r_b^2:=mul_right_cancel₀ t0 (ep.symm.trans eq)
  have rb:=real_eq_of_pos_sq_eq (rb_pos P) (rb_pos Q) sq
  have a:P.a=Q.a:=by rw [pK,qK,rb]
  have ξ:kdsXiScalar P.Λ P.a=kdsXiScalar Q.Λ Q.a:=by rw [hΛ,a]
  have rc:P.r_c=Q.r_c:=by
    unfold cosmologicalArea at hC
    rw [hΛ,a] at hC
    have H:= (div_left_inj' (xi_pos Q).ne').mp hC
    have e:=mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_pos.ne') H
    exact real_eq_of_pos_sq_eq (rc_pos P) (rc_pos Q) (by linarith only [e])
  have M:P.M=Q.M:=by
    have p:=P.root_b
    have q:=Q.root_b
    rw [hΛ,a,rb] at p
    unfold kdsDeltaRScalar at p q
    have H:(P.M-Q.M)*(2*Q.r_b)=0:=by nlinarith only [p,q]
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (mul_ne_zero (by norm_num) (rb_pos Q).ne'))
  have rm:P.r_m=Q.r_m:=by
    have factor:=rootFactor (l:=P.Λ/3) (M:=P.M) (a:=P.a)
      P.r_m_lt_r_b P.r_b_lt_r_c P.root_m P.root_b P.root_c Q.r_m
    have z:Radial.delta (P.Λ/3) P.M P.a Q.r_m=0:=by
      rw [hΛ,a,M]
      exact Q.root_m
    rw [z] at factor
    have f₁:(P.Λ/3:ℝ)≠0:=by have p:=P.Λ_pos;positivity
    have f₂:Q.r_m-P.r_b≠0:=by rw [rb];exact (sub_neg.mpr Q.r_m_lt_r_b).ne
    have f₃:P.r_c-Q.r_m≠0:=by rw [rc];exact (sub_pos.mpr (Q.r_m_lt_r_b.trans Q.r_b_lt_r_c)).ne'
    have f₄:Q.r_m+P.r_m+P.r_b+P.r_c≠0:=by
      have h₁:=Q.r_m_nonneg
      have h₂:=P.r_m_nonneg
      have h₃:=rb_pos P
      have h₄:=rc_pos P
      positivity
    have t₁:= (mul_eq_zero.mp factor.symm).resolve_right f₄
    have t₂:= (mul_eq_zero.mp t₁).resolve_right f₃
    have t₃:= (mul_eq_zero.mp t₂).resolve_right f₂
    exact (sub_eq_zero.mp ((mul_eq_zero.mp t₃).resolve_left f₁)).symm
  cases P
  cases Q
  simp_all

end SubextremalKerrDeSitterParams

namespace KerrNariaiParams

theorem parameters_eq_of_area (P Q:KerrNariaiParams)
    (hΛ:P.Λ=Q.Λ)(hA:P.horizonArea=Q.horizonArea):P=Q:=by
  have sqrt3:=Real.sq_sqrt (by norm_num:0≤(3:ℝ))
  have B:2*Real.sqrt 3-3<1:=by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have p:P.s_p^2<1:=P.sub_ultracold.trans B
  have q:Q.s_p^2<1:=Q.sub_ultracold.trans B
  have lp:=P.Λ_pos
  have lq:=Q.Λ_pos
  unfold horizonArea at hA
  rw [hΛ] at hA
  have e:P.s_p^2=Q.s_p^2:=by
    have hP:Q.Λ*(3-P.s_p^2)≠0:=(mul_pos lq (by linarith only [p])).ne'
    have hQ:Q.Λ*(3-Q.s_p^2)≠0:=(mul_pos lq (by linarith only [q])).ne'
    rw [div_eq_div_iff hP hQ] at hA
    have C:(12*Real.pi*Q.Λ)*(P.s_p^2-Q.s_p^2)=0:=by nlinarith only [hA]
    have F:12*Real.pi*Q.Λ≠0:=by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp C).resolve_left F)
  have d:P.s_p=Q.s_p:=by
    have H:(P.s_p-Q.s_p)*(P.s_p+Q.s_p)=0:=by nlinarith only [e]
    rcases mul_eq_zero.mp H with h|h
    · linarith
    · linarith [P.s_p_nonneg,Q.s_p_nonneg]
  cases P
  cases Q
  simp_all

end KerrNariaiParams
end TruthMines.Results.KerrDeSitterUniqueness
