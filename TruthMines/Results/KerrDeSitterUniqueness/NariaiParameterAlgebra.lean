module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Exact scalar normalization of the confluent Carter quartic -/

public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem confluent_parameter_relation {Λ C r p ε B μ:ℝ}
    (hΛ:0<Λ)(hC:0<C)(hr:0<r)(hμ:0<μ)
    (he:ε*r= -2*(Λ*C/3)*r^3-C)
    (hb:B=C*r-(Λ*C/3)*r^4)
    (hp:B=p^2*(-ε+(Λ*C/3)*p^2))
    (hm:μ⁻¹^2*r=4*(Λ*C/3)*r^3-C):
    let t:=(p/r)^2
    1-t=(Λ*r^3/3)*(1+t)^2 ∧ t<2*Real.sqrt 3-3:=by
  let t:=(p/r)^2
  have t0:0≤t:=sq_nonneg _
  have p2:p^2=t*r^2:=by unfold t;field_simp [hr.ne']
  have e:C*(r^2-p^2)=(Λ*C/3)*r*(r^2+p^2)^2:=by
    linear_combination -r*hb+r*hp-p^2*he
  have e':r^2-p^2=(Λ*r/3)*(r^2+p^2)^2:=by
    apply mul_left_cancel₀ hC.ne'
    linear_combination e
  rw [p2] at e'
  have rel:1-t=(Λ*r^3/3)*(1+t)^2:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
    linear_combination e'
  refine ⟨rel,?_⟩
  have up:0<4*(Λ*r^3/3)-1:=by
    apply pos_of_mul_pos_right (b:=4*(Λ*r^3/3)-1) (a:=C) _ hC.le
    have s:0<μ⁻¹^2*r:=mul_pos (sq_pos_of_pos (inv_pos.mpr hμ)) hr
    rw [hm] at s
    convert s using 1 <;> ring
  have den:0<(1+t)^2:=sq_pos_of_pos (by linarith)
  have e:0<3-6*t-t^2:=by
    have z:=mul_pos up den
    convert z using 1
    linear_combination 4*rel
  have s3:0<Real.sqrt 3:=Real.sqrt_pos_of_pos (by norm_num)
  have z:(t+3)^2<(2*Real.sqrt 3)^2:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ))]
  have p:(t+3)<2*Real.sqrt 3:=by
    by_contra! hn
    exact (not_le_of_gt z) (pow_le_pow_left₀ (by positivity) hn 2)
  linarith

theorem confluent_norm_identities {Λ C r p ε μ α:ℝ}(hΛ:0<Λ)(hC:0<C)(hr:0<r)
    (hμ:0<μ)(hα:0<α)
    (he:ε*r= -2*(Λ*C/3)*r^3-C)
    (hm:μ⁻¹^2*r=4*(Λ*C/3)*r^3-C)
    (hs:α^2*(-ε+(Λ*C/3)*p^2)=C)
    (rel:1-(p/r)^2=(Λ*r^3/3)*(1+(p/r)^2)^2):
    let t:=(p/r)^2
    α^2*r^2=3*(1-t)/(Λ*(3+t)) ∧
    α^2/(C*μ^2)=(3-6*t-t^2)/(3+t):=by
  let t:=(p/r)^2
  let B:=Λ*r^3/3
  have t0:0≤t:=sq_nonneg _
  have p2:p^2=t*r^2:=by unfold t;field_simp [hr.ne']
  change 1-t=B*(1+t)^2 at rel
  have den:α^2*(1+B*(2+t))=r:=by
    rw [p2] at hs
    apply mul_left_cancel₀ hC.ne'
    unfold B
    linear_combination r*hs+α^2*he
  have den':α^2*(3+t)=r*(1+t)^2:=by
    have e: (1+B*(2+t))*(1+t)^2=3+t:=by
      linear_combination -(2+t)*rel
    calc
      _=α^2*((1+B*(2+t))*(1+t)^2):=by rw [e]
      _=r*(1+t)^2:=by rw [←mul_assoc,den]
  have n3:3+t≠0:=ne_of_gt (by linarith)
  have rscale:α^2*r^2=3*(1-t)/(Λ*(3+t)):=by
    apply (eq_div_iff (mul_ne_zero hΛ.ne' n3)).2
    unfold B at rel
    linear_combination Λ*r^2*den'-3*rel
  have bscale:α^2/(C*μ^2)=(3-6*t-t^2)/(3+t):=by
    have e:α^2*(4*B-1)*(3+t)=r*(3-6*t-t^2):=by
      linear_combination (4*B-1)*den'-4*r*rel
    have hm':(C*μ^2)*(4*B-1)=r:=by
      unfold B
      field_simp [hμ.ne'] at hm
      linear_combination -hm/3
    apply (eq_div_iff n3).2
    apply mul_left_cancel₀ (mul_ne_zero hC.ne' (pow_ne_zero 2 hμ.ne'))
    field_simp [hC.ne',hμ.ne']
    have z:=e
    rw [←hm'] at z
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show 4*B≠1 by
      have h:0<μ⁻¹^2*r:=mul_pos (sq_pos_of_pos (inv_pos.mpr hμ)) hr
      rw [hm] at h
      intro hz
      have zz:4*(Λ*C/3)*r^3-C=0:=by unfold B at hz;linear_combination C*hz
      linarith))
    linear_combination z
  exact ⟨rscale,bscale⟩

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
