module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterRadialHorizonSlope
import Mathlib.Tactic

/-! # The third positive Kerr–de Sitter root follows from the true simple lower root -/

@[expose] public noncomputable section
open Set
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem carter_third_root {K C ε B b c:ℝ}
    (hK:0<K)(hB:0<B)(hb:0<b)(hbc:b<c)
    (eb:-K*b^4+ε*b^2-2*C*b+B=0)
    (ec:-K*c^4+ε*c^2-2*C*c+B=0)
    (slope:0< -4*K*b^3+2*ε*b-2*C):
    ∃m∈Ioo 0 b,-K*m^4+ε*m^2-2*C*m+B=0:=by
  have hc:=hb.trans hbc
  let d:=B/(K*b*c)
  have d0:0<d:=div_pos hB (mul_pos (mul_pos hK hb) hc)
  have de:K*b*c*d=B:=by unfold d;field_simp [hK.ne',hb.ne',hc.ne']
  have f:(c-b)*(K*b*c*(b^2+b*c+c^2)-ε*b*c+B)=0:=by
    linear_combination c*eb-b*ec
  have f0:K*b*c*(b^2+b*c+c^2)-ε*b*c+B=0:=
    (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr hbc.ne')
  have εe:ε=K*(b^2+b*c+c^2+d):=by
    apply mul_left_cancel₀ (mul_ne_zero hb.ne' hc.ne')
    linear_combination -f0-de
  have Ce:2*C=K*(b+c)*(b*c+d):=by
    rw [εe] at eb
    apply mul_left_cancel₀ hb.ne'
    linear_combination -eb-de
  let q:=fun t:ℝ=>t^2+(b+c)*t-d
  have factor(t:ℝ): -K*t^4+ε*t^2-2*C*t+B= -K*(t-b)*(t-c)*q t:=by
    rw [εe,Ce,←de]
    unfold q
    ring
  have qb:0<q b:=by
    have e: -4*K*b^3+2*ε*b-2*C=K*(c-b)*q b:=by
      rw [εe,Ce]
      unfold q
      ring
    rw [e] at slope
    exact pos_of_mul_pos_right slope (mul_pos hK (sub_pos.mpr hbc)).le
  have q0:q 0<0:=by unfold q;norm_num;linarith
  have qc:Continuous q:=((continuous_id.pow 2).add (continuous_const.mul continuous_id)).sub continuous_const
  have z:0∈Ioo (q 0) (q b):=⟨q0,qb⟩
  obtain ⟨m,hm,em⟩:=intermediate_value_Ioo hb.le qc.continuousOn z
  exact ⟨m,hm,by rw [factor m,em,mul_zero]⟩

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
