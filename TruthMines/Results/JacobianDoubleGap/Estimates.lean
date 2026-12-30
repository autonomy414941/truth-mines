module

public import TruthMines.Results.JacobianDoubleGap.Slopes
public import TruthMines.Results.JacobianDoubleGap.Leading

/-!
# Slope weights and the constant Jacobian
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {r s a b w t : ℤ} {F G P Q T : LaurentPolyY K} {x y : RatY K}
variable {c : K}

theorem small_first (ht : Sharp r s (a-s) (pderivY P))
    (hq : Bound r s (a+b) Q) : Small r s b (first P Q) :=
  ⟨_,_,_,ht,first_clear ht.ne Q,(dy_limit hq).weaken (by omega)⟩

theorem cross_bound (hp : Bound r s a P) (hq : Bound r s (2*a+b) Q) :
    Bound r s (3*(a-s)+b) (cross P Q) := by
  apply Bound.sub
  · exact ((dy_limit hp).mul (dy_limit (dy_limit hq))).weaken (by omega)
  exact ((dy_limit hq).mul (dy_limit (dy_limit hp))).weaken (by omega)

theorem small_second (ht : Sharp r s (a-s) (pderivY P))
    (hp : Bound r s a P) (hq : Bound r s (2*a+b) Q) : Small r s b (second P Q) :=
  ⟨_,_,_,ht.pow 3,by rw [map_pow];exact second_clear ht.ne Q,
    (cross_bound hp hq).weaken (by norm_num)⟩

theorem small_ham_first (hr : r ≠ 0) (ht : Sharp r s (a-s) (pderivY P))
    (he : laurentBracket P Q = C c) : Small r s (-a) (ham P (first P Q)) := by
  apply Small.cancel _ hr ((ht.inc_order hr).pow hr 2)
  rw [first_ham he ht.ne]
  rw [← zero_sub (con c * inc (pderivY (pderivY P)))]
  exact ((small_zero _ _ (a-s-s)).sub ((small_inc (dy_limit ht.lim)).scale c)).weaken
    (by norm_num;omega)

theorem small_ham_second (hr : r ≠ 0) (ht : Sharp r s (a-s) (pderivY P))
    (he : laurentBracket P Q = C c) : Small r s (-(2*a)) (ham P (second P Q)) := by
  apply Small.cancel _ hr ((ht.inc_order hr).pow hr 4)
  rw [second_ham he ht.ne]
  apply Small.scale
  apply Small.sub
  · exact (((small_inc (dy_limit ht.lim)).pow 2).times 3).weaken (by norm_num;omega)
  exact ((small_inc ht.lim).mul (small_inc (dy_limit (dy_limit ht.lim)))).weaken (by norm_num;omega)

theorem ham_dy_order [CharZero K] (hr : r ≠ 0) (hp : Sharp r s a P)
    (hd : Sharp r s (a-s) (pderivY P)) (hx : OrderAt r s b x)
    (hk : Small r s t (ham P x))
    (hb : 0 < b) (hl : t < a+b-(r+s)) :
    OrderAt r s (b-s) (ham X x) := by
  refine ⟨hx.lim.dy hr,fun h => ?_⟩
  obtain ⟨T,F,w,ht,he,hf⟩ := hx.lim
  have fn : face r s (w+b) F ≠ 0 := by
    intro hf'
    exact hx.high ⟨T,F,w,ht,he,(hf.drop hr hf').weaken (by omega)⟩
  have e := ratio_of_ham hr hp.lim ht hf he hk hl
  have hz := h.clear hr (ht.pow 2) (clear_ham X ht.ne he)
  have h₁ := hz.face_zero (show (↑(2:ℕ):ℤ)*w+(b-s-1) < w+(w+b-s) by norm_num;omega)
  rw [bracket_X,bracket_X,face_sub,ht.lim.face_mul (dy_limit hf),
    show w+(w+b-s)=w+b+(w-s) by ring,hf.face_mul (dy_limit ht.lim),face_dy hf,
    face_dy ht.lim] at h₁
  unfold Ratio at e
  rw [h₁,mul_zero] at e
  have hd' := hd.top
  rw [face_dy hp.lim] at hd'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr
    (show (b:K) ≠ 0 by exact_mod_cast hb.ne')) hd') fn) ht.top e.symm

/-- Both the second derivative and its transverse derivative have
the expected leading weight. -/
theorem second_order [CharZero K] (hr : r ≠ 0) (hb : 0 < b) (ha : 0 < a) (hm : r+s≤a)
    (hp : Sharp r s a P) (hq : Bound r s (2*a+b) Q)
    (ht : Sharp r s (a-s) (pderivY P)) (hv : Sharp r s (2*a+b-s) (pderivY Q))
    (he : laurentBracket P Q = C c) :
    OrderAt r s b (second P Q) ∧ OrderAt r s (b-s) (ham X (second P Q)) := by
  have h : OrderAt r s (a+b) (first P Q) := by
    refine ⟨small_first ht (hq.weaken (by omega)),fun hw => (hv.inc_order hr).high ?_⟩
    rw [← first_clear ht.ne Q]
    exact ((small_inc ht.lim).mul hw).weaken (by omega)
  have hu := ham_dy_order hr hp ht h (small_ham_first hr ht he) (by omega) (by omega)
  rw [first_dy ht.ne Q] at hu
  have hw : OrderAt r s b (second P Q) :=
    ⟨small_second ht hp.lim hq, fun h₁ => hu.high
      (((small_inc ht.lim).mul h₁).weaken (by omega))⟩
  exact ⟨hw,ham_dy_order hr hp ht hw (small_ham_second hr ht he) hb (by omega)⟩

end
end TruthMines.JacobianDoubleGap
