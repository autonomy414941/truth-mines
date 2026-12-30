module

public import TruthMines.Results.JacobianDegreeColumn.Spacing
public import TruthMines.Results.JacobianF11.Main


/-!
# Recognizing the complete F11 face in ordinary coordinates
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}

theorem xy_coordinates (p : Fin 2 →₀ ℕ) : xyExp (p 0) (p 1) = p := by
  ext i
  fin_cases i
  · exact xyExp_zero _ _
  exact xyExp_one _ _

theorem coeff_of_point (f : MvPolynomial (Fin 2) K) (p : Fin 2 →₀ ℕ) :
    (ofPoly f).coeff ((p 0 : ℤ),p 1) = f.coeff p := by
  rw [coeff_ofPoly_nat,coeffXY,xy_coordinates]

theorem coeff_to_point (P : LaurentPolyY K) (p : Fin 2 →₀ ℕ) :
    (toPoly P).coeff p = P.coeff ((p 0 : ℤ),p 1) := by
  rw [← coeffXY_toPoly,coeffXY,xy_coordinates]

private theorem edge_face (m : ℕ) (t a : K) :
    face 7 (-2) (m*7) (ofPoly (MvPolynomial.C a * edge t ^ m)) =
      Polynomial.C a * (Polynomial.X ^ 7 - Polynomial.C t) ^ (m*3) := by
  have hx := weighted_X (K := K) 7 (-2)
  have hy := weighted_Y (K := K) 7 (-2)
  have ht : IsWeightedHomog 7 (-2) 0 (C t) :=
    isWeightedHomog_monom 7 (-2) 0 0 t
  have hxy : IsWeightedHomog 7 (-2) 0 ((X : LaurentPolyY K)^2 * Y^7) :=
    isWeightedHomog_mul (weighted_pow hx 2) (weighted_pow hy 7)
  have he : IsWeightedHomog 7 (-2) 7 (X * (X^2 * Y^7 - C t)^3) :=
    isWeightedHomog_mul hx (weighted_pow (isWeightedHomog_sub hxy ht) 3)
  have hf := isWeightedHomog_C_mul a (weighted_pow he m)
  simp only [face,edge,map_mul,map_sub,map_pow,ofPoly_C,ofPoly_X_zero,ofPoly_X_one]
  rw [homogPart_eq_self_of_isWeightedHomog hf]
  simp only [map_mul,map_pow,map_sub,dehomX_X,dehomX_Y,dehomX_C,one_pow,one_mul,
    ← pow_mul,mul_comm 3 m]

private theorem last_coeff {a t : K} (hf : face 7 (-2) (m*7) P =
    Polynomial.C a * (Polynomial.X^7 - Polynomial.C t)^(m*3)) (p : Fin 2 →₀ ℕ)
    (hp : 7*p 0 = 7*m + 2*p 1) :
    (toPoly P).coeff p = (MvPolynomial.C a * edge t ^ m).coeff p := by
  have hw : (7 : ℤ)*(p 0)+(-2)*(p 1) = m*7 := by omega
  rw [coeff_to_point,← coeff_of_point,← coeff_face (by decide) hw,
    ← coeff_face (by decide) hw,hf,edge_face]

theorem Chart.exhaust [CharZero K] {z : K} (h : Chart (↑(7 : ℕ)) (-2) 7 m n P Q B)
    (hb : B.natDegree = 21) (hz : z ≠ 0) (hk : B.rootMultiplicity z = 3) :
    ∃ a : K, a ≠ 0 ∧ ∀ p : Fin 2 →₀ ℕ, 7*p 0 = 7*m + 2*p 1 →
      (toPoly P).coeff p = (MvPolynomial.C a * edge (z^7) ^ m).coeff p := by
  obtain ⟨R,hr⟩ := h.orbit hz
  rw [hk] at hr
  have ne := h.fp.ne h.hb
  have hr' : R ≠ 0 := fun e => ne (by rw [hr,e,mul_zero])
  have ht : Polynomial.X^7 - Polynomial.C (z^7) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [degree_binomial (by decide)]; decide)
  have hd := h.fp.degree
  rw [hr,Polynomial.natDegree_mul (pow_ne_zero _ ht) hr',Polynomial.natDegree_pow,
    degree_binomial (by decide),hb] at hd
  obtain ⟨a,ha⟩ := Polynomial.natDegree_eq_zero.mp (by omega : R.natDegree = 0)
  refine ⟨a,Polynomial.C_ne_zero.mp (ha.symm ▸ hr'),?_⟩
  apply last_coeff
  rw [mul_comm (Polynomial.C a),ha]
  exact hr

end
end TruthMines.JacobianDegreeColumn
