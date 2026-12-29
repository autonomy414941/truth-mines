module

public import TruthMines.Results.JacobianElliptic.Estimate

/-!
# The weights 2, 3, 4 and 6 from the three differential identities
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

variable [CharZero K] {W : WeightFn (Plane K)} {r : ℤ}

theorem Flow.estimates (f : Flow P a b x y t) (h : Estimate P W r) :
    W.val x≤2*(r-W.val t) ∧ W.val y≤3*(r-W.val t) ∧
      W.val (slope a x)≤4*(r-W.val t) := by
  have h₁ := h.bound f.xn (show diff P x≠0 by rw [f.dx];exact mul_ne_zero f.tn f.yn)
  have hy : diff P y≠0 := right_ne_zero_of_mul (show 2*diff P y≠0 by
    rw [f.dy];exact mul_ne_zero f.tn f.sn)
  have h₂ := h.bound f.yn hy
  have e := congrArg W.val f.dy
  rw [weighted_scale W two_ne_zero h.two hy,W.mul f.tn f.sn] at e
  rw [f.dx,W.mul f.tn f.yn] at h₁
  have h₃ := h.bound f.sn (show diff P (slope a x)≠0 by
    rw [f.ds];exact mul_ne_zero (mul_ne_zero (by norm_num) f.xn) (mul_ne_zero f.tn f.yn))
  rw [f.ds,W.mul (mul_ne_zero (by norm_num) f.xn) (mul_ne_zero f.tn f.yn),
    weighted_scale W (by norm_num) h.six f.xn,W.mul f.tn f.yn] at h₃
  omega

theorem Flow.coefficients (f : Flow P a b x y t) (h : Estimate P W r) :
    AtMost W (4*(r-W.val t)) a ∧ AtMost W (6*(r-W.val t)) b := by
  obtain ⟨hx,hy,hs⟩ := f.estimates h
  have ha : AtMost W (4*(r-W.val t)) a := by
    have h₁ : AtMost W (4*(r-W.val t)) (3*x^2) := by
      intro _
      rw [weighted_scale W (by norm_num) h.three (pow_ne_zero _ f.xn),W.pow f.xn]
      omega
    have h₂ : AtMost W (4*(r-W.val t)) (slope a x) := fun _ => hs
    simpa only [slope,add_sub_cancel_left] using h₂.sub h₁
  refine ⟨ha,?_⟩
  have h₁ : AtMost W (6*(r-W.val t)) (y^2) := by
    intro _
    rw [W.pow f.yn]
    omega
  have h₂ : AtMost W (6*(r-W.val t)) (x^3) := by
    intro _
    rw [W.pow f.xn]
    omega
  have h₃ : AtMost W (6*(r-W.val t)) (a*x) :=
    (ha.mul (AtMost.self W x)).weaken (by omega)
  simpa only [f.cubic,add_sub_cancel_left] using h₁.sub (h₂.add h₃)

end
end TruthMines.JacobianElliptic
