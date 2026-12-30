module

public import TruthMines.Results.JacobianF11.Entry


/-!
# The quadratic change of the second variable

The parameter of the first face determines the single translation v = w + z²/t.
After this change the leading part is a monomial and the Jacobian is linear
in w with a nonzero z² term.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {m n : ℕ} {P Q : LaurentPolyY K} {a b c t A B D E : K}

/-- Quadratic in the first variable, affine in the second. -/
def parabola (A B D E : K) : LaurentPolyY K :=
  C A * X ^ 2 + C B * X + C D + C E * Y

structure Chart (m n : ℕ) (P Q : LaurentPolyY K) (A B D E : K) : Prop where
  idx : Indices m n
  ha : A ≠ 0
  he : E ≠ 0
  hp : IsPolynomialSupport P
  hq : IsPolynomialSupport Q
  cp : Corner 1 2 m (m * 3) P
  cq : Corner 1 2 n (n * 3) Q
  jac : laurentBracket P Q = parabola A B D E

private theorem flip_form (a t : K) (m : ℕ) :
    flip (C a * form t ^ m) =
      C a * (X * (X ^ 2 - C t * Y) ^ 3) ^ m := by
  let f : MvPolynomial (Fin 2) K := MvPolynomial.C a *
    (MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 2 - MvPolynomial.C t * MvPolynomial.X 0) ^ 3) ^ m
  have h : C a * form t ^ m = ofPoly f := by
    simp only [f, form, map_mul, map_pow, map_sub, ofPoly_X_zero, ofPoly_X_one, ofPoly_C]
  rw [h, flip_ofPoly]
  simp only [f, map_mul, map_pow, map_sub, swapPoly_X_zero, swapPoly_X_one, swapPoly_C,
    ofPoly_X_zero, ofPoly_X_one, ofPoly_C]

theorem flip_monom_one (c : K) : flip (monom 1 0 c) = C c * Y := by
  rw [monom_x, ← ofPoly_X_zero, ← ofPoly_C, ← map_mul, flip_ofPoly, map_mul, swapPoly_C,
    swapPoly_X_zero, map_mul, ofPoly_C, ofPoly_X_one]

theorem quadratic_corner (ha : a ≠ 0) (ht : t ≠ 0) (hp : Bound 2 1 (m * 7) P)
    (fp : face 2 1 (m * 7) P = Polynomial.C a * initial t ^ m) :
    Corner 1 2 m (m * 3) (shearAut (-2) t⁻¹ (flip P)) := by
  have hh : homogPart 2 1 (m * 7) P = C a * form t ^ m := by
    apply dehomX_injective_of_isWeightedHomog (by decide : (2 : ℤ) ≠ 0)
      (homogPart_isWeightedHomog 2 1 _ _) (isWeightedHomog_C_mul _ (weighted_pow (form_homog t) m))
    rw [map_mul, map_pow, dehomX_C, dehom_form]
    exact fp
  have hf : face 1 2 (m * 7) (flip P) =
      Polynomial.C a * (1 - Polynomial.C t * Polynomial.X) ^ (3 * m) := by
    rw [face, flip_part, hh, flip_form]
    simp only [map_mul, map_pow, map_sub, dehomX_C, dehomX_X, dehomX_Y, one_pow, one_mul,
      pow_mul]
  have hw : (1 : ℤ) * m + 2 * (↑(m * 3 : ℕ) : ℤ) = m * 7 := by omega
  have he : (1 : ℤ) * (-(-2)) = 2 := by decide
  apply corner_of_face (by decide : (1 : ℤ) ≠ 0) hw (hp.flip_bound.shear he.le t⁻¹)
    (mul_ne_zero ha (pow_ne_zero (m * 3) (neg_ne_zero.mpr ht)))
  rw [hp.flip_bound.shear_face he.le, ite_eq_left he, hf, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  have huu : 1 - Polynomial.C t * (Polynomial.X + Polynomial.C t⁻¹) =
      Polynomial.C (-t) * Polynomial.X := by
    rw [mul_add, ← map_mul, mul_inv_cancel₀ ht, map_one, map_neg]
    ring
  rw [huu, mul_comm 3 m, mul_pow, map_mul, map_pow, mul_assoc]

theorem Pole.chart (h : Pole m n P Q a b c t) (hp : IsPolynomialSupport P)
    (hq : IsPolynomialSupport Q) :
    Chart m n (shearAut (-2) t⁻¹ (flip P)) (shearAut (-2) t⁻¹ (flip Q))
      (-c * t⁻¹) 0 0 (-c) := by
  refine ⟨h.seed.idx, mul_ne_zero (neg_ne_zero.mpr h.hc) (inv_ne_zero h.ht),
    neg_ne_zero.mpr h.hc, shear_poly (flip_poly _) (by decide) _,
    shear_poly (flip_poly _) (by decide) _,
    quadratic_corner h.seed.ha h.ht h.seed.bp h.seed.fp,
    quadratic_corner h.seed.hb h.ht h.seed.bq h.seed.fq, ?_⟩
  rw [laurentBracket_shearAut, flip_bracket hp hq, h.jp, flip_monom_one, map_neg,
    map_mul, shearAut_C, shearAut_Y, neg_neg, monom_x_sq, parabola, C_zero, C_mul]
  have hn : C (-c) = -C c := map_neg (algebraMap K (LaurentPolyY K)) c
  rw [hn]
  ring

end
end TruthMines.JacobianF11
