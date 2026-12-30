module

public import TruthMines.Results.JacobianF11.Rows


/-!
# The eight right-hand rows and normalization of the quadratic coefficient
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {P Q : LaurentPolyY K} {A B D E L M : K} {m : ℕ}

private theorem row_monom (i k : ℤ) (j : ℕ) (a : K) :
    row (monom i j a) k = if k = i then Polynomial.C a * Polynomial.X ^ j else 0 := by
  split
  · next h =>
    subst k
    simpa only [row, one_mul, zero_mul, add_zero] using face_monom 1 0 i j a
  · rename_i he
    apply row_zero
    intro l
    rw [coeff_monom, ite_eq_right (by intro h; exact he (congrArg Prod.fst h).symm)]

private theorem term_monom (i j : ℕ) (a : K) :
    monom (i : ℤ) j a = C a * X ^ i * Y ^ j := by
  rw [C_eq_monom, X_pow_eq_monom, Y_pow_eq_monom, monom_mul_monom, monom_mul_monom]
  simp

private theorem rhs_expand (a b d e l u : K) :
    rhs a b d e l u =
      monom (↑(0 : ℕ)) 0 e + monom (↑(1 : ℕ)) 0 d + monom (↑(2 : ℕ)) 0 (b*u) +
      monom (↑(3 : ℕ)) 0 (a*u^2+b*l) +
      monom (↑(4 : ℕ)) 0 (2*a*l*u) + monom (↑(4 : ℕ)) 1 b +
      monom (↑(5 : ℕ)) 0 (a*l^2) + monom (↑(5 : ℕ)) 1 (2*a*u) +
      monom (↑(6 : ℕ)) 1 (2*a*l) + monom (↑(7 : ℕ)) 2 a := by
  have h₂ : C (2 : K) = (2 : LaurentPolyY K) := map_ofNat (algebraMap K (LaurentPolyY K)) 2
  have hh (x : K) : C (x ^ 2) = C x ^ 2 := map_pow (algebraMap K (LaurentPolyY K)) _ _
  simp only [term_monom, rhs, zed, C_mul, C_add, hh, h₂]
  ring

/-- The row polynomial on the right hand side of the bracket. -/
def target (a b d e l u : K) (k : ℤ) : Polynomial K :=
  (if k = 0 then Polynomial.C e else 0) +
  (if k = 1 then Polynomial.C d else 0) +
  (if k = 2 then Polynomial.C (b*u) else 0) +
  (if k = 3 then Polynomial.C (a*u^2+b*l) else 0) +
  (if k = 4 then Polynomial.C (2*a*l*u) else 0) +
  (if k = 4 then Polynomial.C b * Polynomial.X else 0) +
  (if k = 5 then Polynomial.C (a*l^2) else 0) +
  (if k = 5 then Polynomial.C (2*a*u) * Polynomial.X else 0) +
  (if k = 6 then Polynomial.C (2*a*l) * Polynomial.X else 0) +
  (if k = 7 then Polynomial.C a * Polynomial.X ^ 2 else 0)

theorem rhs_row (a b d e l u : K) (k : ℤ) :
    row (rhs a b d e l u) k = target a b d e l u k := by
  rw [rhs_expand]
  simp only [row_add, row_monom, target, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, mul_one]

theorem Reduced.top_ne (h : Reduced m P Q A B D E L M) : P.coeff (2,1) ≠ 0 := by
  intro hz
  have hh := quadratic_row h.hp h.bp Q 7
  rw [h.jac, rhs_row, h.leading, hz, row_above h.bq (by decide : (6 : ℤ) < 7),
    row_above h.bq (by decide : (6 : ℤ) < 7+1)] at hh
  have hn := mul_ne_zero (Polynomial.C_ne_zero.mpr h.ha)
    (pow_ne_zero 2 Polynomial.X_ne_zero)
  apply hn
  simpa [target] using hh

theorem Reduced.scale (h : Reduced m P Q A B D E L M) {a : K} (ha : a ≠ 0) :
    Reduced m (C a * P) Q (a*A) (a*B) (a*D) (a*E) L M := by
  refine ⟨mul_ne_zero ha h.ha, mul_ne_zero ha h.he, ?_, h.hq, h.bp.scale a, h.bq,
    h.tri.scale a, ?_, ?_, ?_⟩
  · intro p hp
    apply h.hp
    rw [Finsupp.mem_support_iff, coeff_C_mul] at hp
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp)
  · unfold Tip
    rw [coeff_C_mul]
    exact mul_ne_zero ha h.tip
  · rw [coeff_C_mul, h.missing, mul_zero]
  rw [laurentBracket_C_mul_left, h.jac]
  simp only [rhs, C_mul]
  ring

theorem Reduced.normalize (h : Reduced m P Q A B D E L M) :
    ∃ (F : LaurentPolyY K) (a b d e : K), Reduced m F Q a b d e L M ∧ row F 2 = Polynomial.X := by
  refine ⟨_, _, _, _, _, h.scale (inv_ne_zero h.top_ne), ?_⟩
  rw [row_scale, h.leading, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h.top_ne, map_one, one_mul]

end
end TruthMines.JacobianF11
