module

public import TruthMines.Results.JacobianDoubleGap.Hamiltonian
public import TruthMines.Results.JacobianDoubleGap.PoleRoot

/-!
# Leading equation with and without a regular subtraction
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {r s a b w t : ℤ} {F G P Q T : LaurentPolyY K} {x y : RatY K}

theorem clear_ham (P : LaurentPolyY K) (ht : T ≠ 0) (he : inc T*x=inc F) :
    inc (T^2) * ham P x = inc (T*laurentBracket P F-F*laurentBracket P T) := by
  rw [map_pow,map_sub,map_mul,map_mul,← he]
  linear_combination inc T * ham_eq P ht he

theorem face_equation (hr : r ≠ 0) (hp : Bound r s a P) (ht : Sharp r s t T)
    (hf : Bound r s (t+w) F) (he : inc T*x = inc F)
    (hk : Small r s b (ham P x + inc G)) (hb : b < a+w-(r+s)) :
    let p := face r s a P
    let f := face r s (t+w) F
    let g := face r s t T
    Polynomial.C (a:K)*p*(g*f.derivative-f*g.derivative) =
      Polynomial.C (w:K)*p.derivative*f*g +
        g^2*(-Polynomial.C (r:K)*face r s (a+w-(r+s)) G) := by
  intro p f g
  have hg : Bound r s (a+w-(r+s)) G := by
    have hz := (hk.weaken hb.le).sub ((show Small r s w x from ⟨T,F,t,ht,he,hf⟩).bracket hp hr)
    rw [add_sub_cancel_left] at hz
    exact hz.down hr
  have h₁ : inc (T^2)*(ham P x+inc G) =
      inc ((T*laurentBracket P F - F*laurentBracket P T) + T^2*G) := by
    rw [mul_add,clear_ham P ht.ne he,map_add,map_mul (inc (K:=K)) (T^2)]
  have hu := hk.clear hr (ht.pow 2) h₁
  have hx := hu.face_zero (show (↑(2:ℕ):ℤ)*t+b < t+(a+(t+w)-(r+s)) by norm_num;omega)
  have h₂ := hf.face_mul (hp.bracket ht.lim)
  have h₃ := (ht.lim.pow 2).face_mul hg
  rw [show t+w+(a+t-(r+s))=t+(a+(t+w)-(r+s)) by ring] at h₂
  rw [show (↑(2:ℕ):ℤ)*t+(a+w-(r+s))=t+(a+(t+w)-(r+s)) by norm_num;ring] at h₃
  rw [face_add,face_sub,h₂,h₃,ht.lim.face_pow,ht.lim.face_mul (hp.bracket hf)] at hx
  have h₄ := hp.face_bracket hf
  have h₅ := hp.face_bracket ht.lim
  simp only [Int.cast_add,map_add] at h₄
  dsimp only [p,f,g]
  linear_combination Polynomial.C (r:K)*hx - face r s t T*h₄ + face r s (t+w) F*h₅

theorem ratio_of_ham (hr : r ≠ 0) (hp : Bound r s a P) (ht : Sharp r s t T)
    (hf : Bound r s (t+w) F) (he : inc T*x=inc F)
    (hk : Small r s b (ham P x)) (hb : b < a+w-(r+s)) :
    Ratio a w (face r s a P) (face r s (t+w) F) (face r s t T) := by
  have e := face_equation hr hp ht hf he (G:=0)
    (by rw [map_zero,add_zero];exact hk) hb
  dsimp only at e
  rwa [(bound_zero r s b).face_zero hb,mul_zero,mul_zero,add_zero] at e

theorem regular_pole [CharZero K] {H : LaurentPolyY K} {z : K} (hr : r ≠ 0)
    (hp : Bound r s a P) (ha : 0<a) (ht : Sharp r s t T)
    (hf : Sharp r s (t+w) F) (he : inc T*(x-inc H)=inc F)
    (hk : Small r s b (ham P x)) (hb : b < a+w-(r+s))
    (hl : (face r s (t+w) F).rootMultiplicity z < (face r s t T).rootMultiplicity z) :
    (face r s a P).IsRoot z := by
  have e := face_equation hr hp ht hf.lim he (G:=laurentBracket P H)
    (by rw [ham_sub,ham_inc,sub_add_cancel];exact hk) hb
  exact pole_root (by exact_mod_cast ha.ne') hf.top ht.top hl e

end
end TruthMines.JacobianDoubleGap
