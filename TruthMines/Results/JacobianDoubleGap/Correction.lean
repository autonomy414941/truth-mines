module

public import TruthMines.Results.JacobianDoubleGap.Integral

/-!
# Removing a leading relative weight using the second quotient
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

variable [CharZero K]

theorem Strict.same_order (h : Strict m b r s d P Q B)
    (hx : OrderAt r s (d*k) x) (hy : OrderAt r s (d*k) y)
    (hx' : Small r s 0 (ham P x)) (hy' : Small r s 0 (ham P y)) :
    ∃ c : K, Small r s (d*k-1) (x-con c*y) := by
  obtain ⟨T,F,ht,hf⟩ := present x
  obtain ⟨U,G,hu,hg⟩ := present y
  have hT := sharp_exact h.hr.ne' s (mul_ne_zero ht hu)
  have hx₁ : inc (T*U)*x=inc (F*U) := by rw [map_mul,map_mul,← hf];ring
  have hy₁ : inc (T*U)*y=inc (G*T) := by rw [map_mul,map_mul,← hg];ring
  have hF := hx.numerator h.hr.ne' hT hx₁
  have hG := hy.numerator h.hr.ne' hT hy₁
  have hk : 0≤d*k := mul_nonneg h.hd.le (Int.natCast_nonneg _)
  have e₁ := h.lead_ratio hT hx₁ hF.lim hk hx'
  have e₂ := h.lead_ratio hT hy₁ hG.lim hk hy'
  obtain ⟨c,_,fc⟩ := e₁.integer h.hd h.hb hF.top hT.top
  obtain ⟨a,ha,fa⟩ := e₂.integer h.hd h.hb hG.top hT.top
  refine ⟨c/a,T*U,F*U-C (c/a)*(G*T),_,hT,?_,?_⟩
  · rw [map_sub,map_mul (inc (K:=K)) (C _),inc_C,← hx₁,← hy₁]
    ring
  rw [← add_sub_assoc]
  apply (hF.lim.sub (hG.lim.scale _)).drop h.hr.ne'
  rw [face_sub,hG.lim.face_scale,fc,fa,← mul_assoc (Polynomial.C (c/a)),
    ← map_mul,div_mul_cancel₀ _ ha,sub_self]

theorem Strict.monomial (h : Strict m b r s d P Q B)
    (hx : OrderAt r s (d*k) x) (hx' : Admissible m P Q x) (hk : k≤2*m+1) :
    ∃ c : K, Small r s (d*k-1) (x-ev (second P Q) (Polynomial.monomial k c)) := by
  have hw := h.weights_slope.1
  have hy : OrderAt r s (d*k) (second P Q^k) := by rw [mul_comm];exact hw.pow h.hr.ne' _
  have hy' : Small r s 0 (ham P (second P Q^k)) := by
    let p := (Polynomial.X : Polynomial K)^k
    have hd : p.natDegree=k := by simp [p]
    have he : ev (second P Q) p = second P Q^k := by rw [show p=Polynomial.X^k from rfl,map_pow,ev_X]
    rw [← he,ham_ev]
    let v₀ := singleScale (K:=K) r s h.hd.le
    have hh : v₀.ok 1 (second P Q) := hw.lim.weaken (by rw [one_mul])
    have ht : Small r s ((2*m)*d) (ev (second P Q) p.derivative) :=
      v₀.grow (v₀.d_eval hh p) (show (p.natDegree:ℤ)-1≤2*m by rw [hd];omega)
    exact (ht.mul h.hsecond).weaken (by linarith)
  obtain ⟨c,hc⟩ := h.same_order hx hy (hx'.bracket h) hy'
  exact ⟨c,by rw [ev_monomial];exact hc⟩

end
end TruthMines.JacobianDoubleGap
