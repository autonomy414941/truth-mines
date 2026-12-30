module

public import TruthMines.Results.JacobianConsecutive.Partition


/-!
# The linear term in the bracket at a last edge
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s t k d : ℤ} {A Z G F : LaurentPolyY K} {c b : K}

private theorem transport_face
    (ha : Bound r s t A) (hg : Bound r s t G)
    (hf : Bound r s (t-k) F) (hz : Bound r s d Z)
    (h₁ : face r s t A = Polynomial.C c)
    (h₂ : face r s t G = Polynomial.C c)
    (h₃ : face r s d Z = Polynomial.C b * Polynomial.X)
    (he : r+s=2*t+d) :
    Polynomial.C (r:K) * face r s (-k) (F * laurentBracket A Z + G * laurentBracket F Z) =
      Polynomial.C (c*b) * (Polynomial.C ((2*(t:K)-k)) * face r s (t-k) F -
      Polynomial.C (d:K) * ((face r s (t-k) F).derivative * Polynomial.X)) := by
  have hA := ha.face_bracket hz
  have hF := hf.face_bracket hz
  rw [h₁,h₃,Polynomial.derivative_C_mul,Polynomial.derivative_X,Polynomial.derivative_C,
    mul_one,mul_zero,zero_mul,sub_zero] at hA
  rw [h₃,Polynomial.derivative_C_mul,Polynomial.derivative_X,mul_one,Int.cast_sub,
    map_sub] at hF
  have hA' := hf.face_mul (ha.bracket hz)
  have hF' := hg.face_mul (hf.bracket hz)
  rw [show t-k+(t+d-(r+s)) = -k by omega] at hA'
  rw [show t+(t-k+d-(r+s)) = -k by omega,h₂] at hF'
  rw [face_add,hA',hF',map_sub,map_mul,map_mul,map_ofNat]
  linear_combination face r s (t-k) F * hA + Polynomial.C c * hF

theorem transport_nonzero [CharZero K]
    (ha : Bound r s t A) (hg : Bound r s t G)
    (hf : Bound r s (t-k) F) (hz : Bound r s d Z)
    (h₁ : face r s t A = Polynomial.C c)
    (h₂ : face r s t G = Polynomial.C c)
    (h₃ : face r s d Z = Polynomial.C b * Polynomial.X)
    (he : r+s=2*t+d) (hc : c ≠ 0) (hb : b ≠ 0)
    {i : ℤ} {j : ℕ} (hi : r*i+s*j=t-k) (hr : r ≠ 0)
    (hj : d*j < 2*t-k) (hn : F.coeff (i,j) ≠ 0) :
    (face r s (-k) (F * laurentBracket A Z + G * laurentBracket F Z)).coeff j ≠ 0 := by
  intro hh
  have hx := congrArg (fun B : Polynomial K => B.coeff j)
    (transport_face ha hg hf hz h₁ h₂ h₃ he)
  rw [Polynomial.coeff_C_mul,hh,mul_zero,Polynomial.coeff_C_mul,Polynomial.coeff_sub,
    Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,coeff_top_dy,coeff_face hr hi,
    ← mul_assoc (d:K),← sub_mul] at hx
  have hlt : (2*(t:K)-k)-(d:K)*j ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hj).ne'
  exact mul_ne_zero (mul_ne_zero hc hb) (mul_ne_zero hlt hn) hx.symm

end
end TruthMines.JacobianConsecutive
