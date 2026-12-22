import CasselsWeierstrassAffineDedekindScratch
import Mathlib.Algebra.Polynomial.Derivative

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassPointIdealNormScratch

open WeierstrassCurve Affine Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "Crd" => W.CoordinateRing

private theorem yClass_eq_smul_basis (p : F[X]) :
    CoordinateRing.YClass W p = (-p) • (1 : Crd) + (1 : F[X]) • CoordinateRing.mk W Y := by
  rw [CoordinateRing.YClass,CoordinateRing.smul,mul_one,one_smul,map_sub,C_neg,map_neg,sub_eq_add_neg]
  exact add_comm _ _

/-- The native norm of the ordinate of the difference from a line
is the native Weierstrass polynomial specialized to that line. -/
theorem norm_yClass (p : F[X]) :
    Algebra.norm F[X] (CoordinateRing.YClass W p) =
      p^2 + (C W.a₁*X+C W.a₃)*p - (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆) := by
  rw [yClass_eq_smul_basis,CoordinateRing.norm_smul_basis]
  ring

private theorem derivative_norm_line (a b s : F) :
    (Algebra.norm F[X] (CoordinateRing.YClass W (Affine.linePolynomial a b s))).derivative.eval a =
      W.a₁*b-(3*a^2+2*W.a₂*a+W.a₄) + s*(2*b+W.a₁*a+W.a₃) := by
  rw [norm_yClass]
  simp [Affine.linePolynomial,Polynomial.derivative_pow,Polynomial.eval_pow]
  ring

/-- An ordinary line through a smooth affine point can be chosen whose
norm polynomial has a simple root at the point's x-coordinate. This
recovers that the ideal's relative norm has exponent one, without
requiring a separability argument for the whole fraction-field tower. -/
theorem exists_norm_line_derivative_ne_zero {a b : F} (h : W.Nonsingular a b) :
    ∃ s : F, (Algebra.norm F[X]
        (CoordinateRing.YClass W (Affine.linePolynomial a b s))).derivative.eval a ≠ 0 := by
  by_cases h₀ : W.a₁*b-(3*a^2+2*W.a₂*a+W.a₄) = 0
  · refine ⟨1,?_⟩
    rw [derivative_norm_line,h₀,zero_add,one_mul]
    exact ((Affine.nonsingular_iff' ..).mp h).2.resolve_left (fun hne => hne h₀)
  · refine ⟨0,?_⟩
    rw [derivative_norm_line,zero_mul,add_zero]
    exact h₀

#print axioms norm_yClass
#print axioms exists_norm_line_derivative_ne_zero

end CasselsWeierstrassPointIdealNormScratch
