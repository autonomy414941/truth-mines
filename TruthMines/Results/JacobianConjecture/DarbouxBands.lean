module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Defs


/-!
# Darboux Weight Band Decomposition and Right-Edge Commutation for `(8, 28)`

For any bivariate polynomials `P, Q ∈ R[x, y]` supported in the Case 1 polygons
`inCaseOnePolygonP` and `inCaseOnePolygonQ` of Guccione, Guccione, Horruitiner, and Valqui
(`arXiv:2204.14178`, Proposition 4.3), we grade monomials `x^i y^j` by the Darboux weight
`w(i, j) = 2i - j`, under which `z = x y^2` has weight `0` and `[P^{(w₁)}, Q^{(w₂)}]` has weight
`w₁ + w₂ - 1`.

When `jacobianBracket P Q = C κ * X 0 ^ 2`, separating weights `w = 4, 3, 2, 1` yields four
exact univariate polynomial differential equations in `R[z]`, and separating the maximum `x`-degree
`x^19` yields the right-edge Wronskian commutation equation `8 P_8 Q_12' = 12 Q_12 P_8'`.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

section BandDecomposition

variable {R : Type*} [CommRing R]

/-- Embedding `R[z] →+* R[x, y]` sending `z ↦ x y^2` (Darboux weight `0`). -/
noncomputable def liftZ : Polynomial R →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2)

/-- Embedding `R[y] →+* R[x, y]` sending `y ↦ y`. -/
noncomputable def liftY : Polynomial R →+* MvPolynomial (Fin 2) R :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

@[simp]
theorem liftZ_C (c : R) : liftZ (Polynomial.C c) = MvPolynomial.C c := by
  simp [liftZ]

@[simp]
theorem liftZ_X :
    liftZ (Polynomial.X : Polynomial R) = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  simp [liftZ]

@[simp]
theorem liftY_C (c : R) : liftY (Polynomial.C c) = MvPolynomial.C c := by
  simp [liftY]

@[simp]
theorem liftY_X : liftY (Polynomial.X : Polynomial R) = MvPolynomial.X 1 := by
  simp [liftY]

/-- Chain rule for `∂/∂x` on `liftZ U = U(x y^2)`. -/
theorem pderiv_zero_liftZ (U : Polynomial R) :
    MvPolynomial.pderiv (0 : Fin 2) (liftZ U) =
      MvPolynomial.X 1 ^ 2 * liftZ (Polynomial.derivative U) := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq]
      ring
  | monomial n a =>
      cases n with
      | zero =>
          simp [Polynomial.monomial_zero_left]
      | succ k =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          have hd : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (k + 1)) =
              Polynomial.C a * Polynomial.C ((k + 1 : ℕ) : R) * Polynomial.X ^ k := by
            rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
              Polynomial.derivative_X_pow]
            simp [mul_assoc]
          rw [hd]
          simp only [map_mul, map_pow, liftZ_C, liftZ_X, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_C, zero_mul, zero_add]
          have hpow :
              MvPolynomial.pderiv (0 : Fin 2)
                ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) R) ^ (k + 1)) =
              MvPolynomial.C ((k + 1 : ℕ) : R) *
                (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) ^ k * MvPolynomial.X 1 ^ 2 := by
            clear hd
            induction k with
            | zero =>
                simp [sq]
            | succ m ih =>
                rw [pow_succ _ (m + 1), MvPolynomial.pderiv_mul, ih]
                simp only [MvPolynomial.pderiv_mul, sq, MvPolynomial.pderiv_X, Pi.single_eq_same,
                  Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), map_add, map_one, Nat.cast_add,
                  Nat.cast_one]
                ring
          rw [hpow]
          ring

/-- Chain rule for `∂/∂y` on `liftZ U = U(x y^2)`. -/
theorem pderiv_one_liftZ (U : Polynomial R) :
    MvPolynomial.pderiv (1 : Fin 2) (liftZ U) =
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * liftZ (Polynomial.derivative U) := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq]
      ring
  | monomial n a =>
      cases n with
      | zero =>
          simp [Polynomial.monomial_zero_left]
      | succ k =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          have hd : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (k + 1)) =
              Polynomial.C a * Polynomial.C ((k + 1 : ℕ) : R) * Polynomial.X ^ k := by
            rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
              Polynomial.derivative_X_pow]
            simp [mul_assoc]
          rw [hd]
          simp only [map_mul, map_pow, liftZ_C, liftZ_X, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_C, zero_mul, zero_add]
          have hpow :
              MvPolynomial.pderiv (1 : Fin 2)
                ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) R) ^ (k + 1)) =
              MvPolynomial.C ((k + 1 : ℕ) : R) *
                (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) ^ k *
                (2 * MvPolynomial.X 0 * MvPolynomial.X 1) := by
            clear hd
            induction k with
            | zero =>
                simp [sq]
                ring
            | succ m ih =>
                rw [pow_succ _ (m + 1), MvPolynomial.pderiv_mul, ih]
                simp only [MvPolynomial.pderiv_mul, sq, MvPolynomial.pderiv_X, Pi.single_eq_same,
                  Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_add, map_one, Nat.cast_add, Nat.cast_one]
                ring
          rw [hpow]
          ring

/-- Chain rule for `∂/∂x` on `liftY U = U(y)`. -/
theorem pderiv_zero_liftY (U : Polynomial R) :
    MvPolynomial.pderiv (0 : Fin 2) (liftY U) = 0 := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, liftY_C, liftY_X, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, zero_mul, zero_add]
      have hp : MvPolynomial.pderiv (0 : Fin 2)
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ n) = 0 := by
        induction n with
        | zero => simp
        | succ m ih =>
            rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X,
              Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            simp
      rw [hp, mul_zero]

/-- Chain rule for `∂/∂y` on `liftY U = U(y)`. -/
theorem pderiv_one_liftY (U : Polynomial R) :
    MvPolynomial.pderiv (1 : Fin 2) (liftY U) = liftY (Polynomial.derivative U) := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | monomial n a =>
      cases n with
      | zero =>
          simp [Polynomial.monomial_zero_left]
      | succ k =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          have hd : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (k + 1)) =
              Polynomial.C a * Polynomial.C ((k + 1 : ℕ) : R) * Polynomial.X ^ k := by
            rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
              Polynomial.derivative_X_pow]
            simp [mul_assoc]
          rw [hd]
          simp only [map_mul, map_pow, liftY_C, liftY_X, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_C, zero_mul, zero_add]
          have hpow :
              MvPolynomial.pderiv (1 : Fin 2) ((MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (k + 1)) =
                MvPolynomial.C ((k + 1 : ℕ) : R) * MvPolynomial.X 1 ^ k := by
            clear hd
            induction k with
            | zero => simp
            | succ m ih =>
                rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X,
                  Pi.single_eq_same]
                push_cast
                simp only [map_add, map_one]
                ring
          rw [hpow]
          ring

/-! ### Monomial coefficients, `HasMaxWeight`, and `HasMaxXDeg` -/

theorem xyExp_eta (d : Fin 2 →₀ ℕ) : xyExp (d 0) (d 1) = d := by
  ext k
  fin_cases k <;> simp [xyExp]

@[simp]
theorem coeffXY_add (M₁ M₂ : MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (M₁ + M₂) i j = coeffXY M₁ i j + coeffXY M₂ i j := by
  unfold coeffXY
  simp

@[simp]
theorem coeffXY_sub (M₁ M₂ : MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (M₁ - M₂) i j = coeffXY M₁ i j - coeffXY M₂ i j := by
  unfold coeffXY
  simp

theorem X_zero_eq_monomial :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = MvPolynomial.monomial (xyExp 1 0) 1 := by
  have h : Finsupp.single (0 : Fin 2) 1 = xyExp 1 0 := by
    ext k
    fin_cases k <;> simp [xyExp]
  rw [MvPolynomial.X, h]

theorem X_one_eq_monomial :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = MvPolynomial.monomial (xyExp 0 1) 1 := by
  have h : Finsupp.single (1 : Fin 2) 1 = xyExp 0 1 := by
    ext k
    fin_cases k <;> simp [xyExp]
  rw [MvPolynomial.X, h]

theorem X_zero_pow_mul_X_one_pow (a b : ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ a * MvPolynomial.X 1 ^ b =
      MvPolynomial.monomial (xyExp a b) 1 := by
  have ha : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ a =
      MvPolynomial.monomial (xyExp a 0) 1 := by
    induction a with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ih, X_zero_eq_monomial, MvPolynomial.monomial_mul_monomial, xyExp_add, mul_one,
          Nat.add_zero]
  have hb : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ b =
      MvPolynomial.monomial (xyExp 0 b) 1 := by
    induction b with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ih, X_one_eq_monomial, MvPolynomial.monomial_mul_monomial, xyExp_add, mul_one,
          Nat.zero_add]
  rw [ha, hb, MvPolynomial.monomial_mul_monomial, xyExp_add, Nat.add_zero, Nat.zero_add, mul_one]

theorem z_pow_eq_monomial (k : ℕ) :
    (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) R) ^ k =
      MvPolynomial.monomial (xyExp k (2 * k)) 1 := by
  rw [mul_pow, ← pow_mul, X_zero_pow_mul_X_one_pow]

theorem carrier_mul_liftZ_eq_sum (a b : ℕ) (U : Polynomial R) :
    MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * liftZ U =
      ∑ k ∈ Finset.range (U.natDegree + 1),
        MvPolynomial.monomial (xyExp (k + a) (2 * k + b)) (U.coeff k) := by
  conv_lhs => rw [Polynomial.as_sum_range U]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, liftZ_C, liftZ_X]
  rw [X_zero_pow_mul_X_one_pow, z_pow_eq_monomial, MvPolynomial.C_apply, ← xyExp_zero_zero,
    ← mul_assoc, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    xyExp_add, xyExp_add]
  have hexp : xyExp (a + 0 + k) (b + 0 + 2 * k) = xyExp (k + a) (2 * k + b) := by
    congr 1 <;> omega
  rw [hexp]
  congr 1
  ring

theorem coeffXY_carrier_mul_liftZ_same (a b m : ℕ) (U : Polynomial R) :
    coeffXY (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * liftZ U) (m + a) (2 * m + b) =
      U.coeff m := by
  classical
  unfold coeffXY
  rw [carrier_mul_liftZ_eq_sum, MvPolynomial.coeff_sum]
  by_cases hm : m < U.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hinj := xyExp_inj heq
        omega
      · rfl
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hm)
  · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    intro k hk
    have hkm : k ≠ m := by
      have := Finset.mem_range.mp hk
      omega
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso
      have hinj := xyExp_inj heq
      omega
    · rfl

theorem coeffXY_carrier_mul_liftZ_diff (a b i j : ℕ) (U : Polynomial R)
    (hw : 2 * (i : ℤ) - (j : ℤ) ≠ 2 * (a : ℤ) - (b : ℤ)) :
    coeffXY (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * liftZ U) i j = 0 := by
  classical
  unfold coeffXY
  rw [carrier_mul_liftZ_eq_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with heq
  · exfalso
    have hinj := xyExp_inj heq
    omega
  · rfl

theorem X_zero_pow_mul_liftY_eq_sum (a : ℕ) (U : Polynomial R) :
    MvPolynomial.X 0 ^ a * liftY U =
      ∑ k ∈ Finset.range (U.natDegree + 1),
        MvPolynomial.monomial (xyExp a k) (U.coeff k) := by
  conv_lhs => rw [Polynomial.as_sum_range U]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, liftY_C, liftY_X]
  have ha : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ a =
      MvPolynomial.monomial (xyExp a 0) 1 := by
    simpa using X_zero_pow_mul_X_one_pow (R := R) a 0
  have hk : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ k =
      MvPolynomial.monomial (xyExp 0 k) 1 := by
    simpa using X_zero_pow_mul_X_one_pow (R := R) 0 k
  rw [ha, hk, ← mul_assoc, MvPolynomial.C_apply, ← xyExp_zero_zero,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    xyExp_add, xyExp_add]
  have hexp : xyExp (a + 0 + 0) (0 + 0 + k) = xyExp a k := by
    simp
  rw [hexp]
  congr 1
  ring

theorem coeffXY_X_zero_pow_mul_liftY (a m : ℕ) (U : Polynomial R) :
    coeffXY (MvPolynomial.X 0 ^ a * liftY U) a m = U.coeff m := by
  classical
  unfold coeffXY
  rw [X_zero_pow_mul_liftY_eq_sum, MvPolynomial.coeff_sum]
  by_cases hm : m < U.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hinj := xyExp_inj heq
        omega
      · rfl
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hm)
  · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    intro k hk
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso
      have := Finset.mem_range.mp hk
      have hinj := xyExp_inj heq
      omega
    · rfl

/-- `M` has Darboux weight `2i - j ≤ w` on all nonzero coefficients. -/
def HasMaxWeight (w : ℤ) (M : MvPolynomial (Fin 2) R) : Prop :=
  ∀ i j : ℕ, w < 2 * (i : ℤ) - (j : ℤ) → coeffXY M i j = 0

theorem HasMaxWeight.mono {w₁ w₂ : ℤ} {M : MvPolynomial (Fin 2) R}
    (h : HasMaxWeight w₁ M) (hle : w₁ ≤ w₂) : HasMaxWeight w₂ M :=
  fun i j hij => h i j (lt_of_le_of_lt hle hij)

theorem HasMaxWeight.add {w : ℤ} {M₁ M₂ : MvPolynomial (Fin 2) R}
    (h₁ : HasMaxWeight w M₁) (h₂ : HasMaxWeight w M₂) : HasMaxWeight w (M₁ + M₂) := by
  intro i j hij
  rw [coeffXY_add, h₁ i j hij, h₂ i j hij, add_zero]

theorem HasMaxWeight.sub {w : ℤ} {M₁ M₂ : MvPolynomial (Fin 2) R}
    (h₁ : HasMaxWeight w M₁) (h₂ : HasMaxWeight w M₂) : HasMaxWeight w (M₁ - M₂) := by
  intro i j hij
  rw [coeffXY_sub, h₁ i j hij, h₂ i j hij, sub_zero]

theorem HasMaxWeight.mul {w₁ w₂ : ℤ} {M₁ M₂ : MvPolynomial (Fin 2) R}
    (h₁ : HasMaxWeight w₁ M₁) (h₂ : HasMaxWeight w₂ M₂) :
    HasMaxWeight (w₁ + w₂) (M₁ * M₂) := by
  classical
  intro i j hij
  unfold coeffXY at *
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hi : p.1 0 + p.2 0 = i := by
    simpa [xyExp_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hp
  have hj : p.1 1 + p.2 1 = j := by
    simpa [xyExp_one] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hp
  by_cases hleft : w₁ < 2 * (p.1 0 : ℤ) - (p.1 1 : ℤ)
  · have hzero := h₁ (p.1 0) (p.1 1) hleft
    unfold coeffXY at hzero
    rw [xyExp_eta] at hzero
    rw [hzero, zero_mul]
  · have hright : w₂ < 2 * (p.2 0 : ℤ) - (p.2 1 : ℤ) := by omega
    have hzero := h₂ (p.2 0) (p.2 1) hright
    unfold coeffXY at hzero
    rw [xyExp_eta] at hzero
    rw [hzero, mul_zero]

theorem coeffXY_pderiv_zero (M : MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (MvPolynomial.pderiv (0 : Fin 2) M) i j =
      ((i + 1 : ℕ) : R) * coeffXY M (i + 1) j := by
  unfold coeffXY
  rw [MvPolynomial.coeff_pderiv]
  have hadd : xyExp i j + Finsupp.single (0 : Fin 2) 1 = xyExp (i + 1) j := by
    ext k
    fin_cases k <;> simp [xyExp]
  rw [hadd]
  simp [mul_comm]

theorem coeffXY_pderiv_one (M : MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (MvPolynomial.pderiv (1 : Fin 2) M) i j =
      ((j + 1 : ℕ) : R) * coeffXY M i (j + 1) := by
  unfold coeffXY
  rw [MvPolynomial.coeff_pderiv]
  have hadd : xyExp i j + Finsupp.single (1 : Fin 2) 1 = xyExp i (j + 1) := by
    ext k
    fin_cases k <;> simp [xyExp]
  rw [hadd]
  simp [mul_comm]

theorem HasMaxWeight.pderiv_zero {w : ℤ} {M : MvPolynomial (Fin 2) R}
    (h : HasMaxWeight w M) : HasMaxWeight (w - 2) (MvPolynomial.pderiv (0 : Fin 2) M) := by
  intro i j hij
  rw [coeffXY_pderiv_zero, h (i + 1) j (by omega), mul_zero]

theorem HasMaxWeight.pderiv_one {w : ℤ} {M : MvPolynomial (Fin 2) R}
    (h : HasMaxWeight w M) : HasMaxWeight (w + 1) (MvPolynomial.pderiv (1 : Fin 2) M) := by
  intro i j hij
  rw [coeffXY_pderiv_one, h i (j + 1) (by omega), mul_zero]

theorem HasMaxWeight.jacobianBracket {w₁ w₂ : ℤ} {M₁ M₂ : MvPolynomial (Fin 2) R}
    (h₁ : HasMaxWeight w₁ M₁) (h₂ : HasMaxWeight w₂ M₂) :
    HasMaxWeight (w₁ + w₂ - 1) (jacobianBracket M₁ M₂) := by
  unfold TruthMines.Core.Algebra.PlanarJacobian.jacobianBracket
  have hA : HasMaxWeight (w₁ + w₂ - 1)
      (MvPolynomial.pderiv (0 : Fin 2) M₁ * MvPolynomial.pderiv (1 : Fin 2) M₂) := by
    have := h₁.pderiv_zero.mul h₂.pderiv_one
    exact this.mono (by omega)
  have hB : HasMaxWeight (w₁ + w₂ - 1)
      (MvPolynomial.pderiv (1 : Fin 2) M₁ * MvPolynomial.pderiv (0 : Fin 2) M₂) := by
    have := h₁.pderiv_one.mul h₂.pderiv_zero
    exact this.mono (by omega)
  exact hA.sub hB

theorem hasMaxWeight_carrier_mul_liftZ (a b : ℕ) (U : Polynomial R) :
    HasMaxWeight (2 * (a : ℤ) - (b : ℤ))
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * liftZ U) :=
  fun i j hij => coeffXY_carrier_mul_liftZ_diff a b i j U (by omega)

/-- `M` has `x`-degree at most `d` on all nonzero coefficients. -/
def HasMaxXDeg (d : ℕ) (M : MvPolynomial (Fin 2) R) : Prop :=
  ∀ i j : ℕ, d < i → coeffXY M i j = 0

theorem HasMaxXDeg.mono {d₁ d₂ : ℕ} {M : MvPolynomial (Fin 2) R}
    (h : HasMaxXDeg d₁ M) (hle : d₁ ≤ d₂) : HasMaxXDeg d₂ M :=
  fun i j hij => h i j (lt_of_le_of_lt hle hij)

theorem HasMaxXDeg.add {d : ℕ} {M₁ M₂ : MvPolynomial (Fin 2) R}
    (h₁ : HasMaxXDeg d M₁) (h₂ : HasMaxXDeg d M₂) : HasMaxXDeg d (M₁ + M₂) := by
  intro i j hij
  rw [coeffXY_add, h₁ i j hij, h₂ i j hij, add_zero]

theorem HasMaxXDeg.sub {d : ℕ} {M₁ M₂ : MvPolynomial (Fin 2) R}
    (h₁ : HasMaxXDeg d M₁) (h₂ : HasMaxXDeg d M₂) : HasMaxXDeg d (M₁ - M₂) := by
  intro i j hij
  rw [coeffXY_sub, h₁ i j hij, h₂ i j hij, sub_zero]

theorem HasMaxXDeg.mul {d₁ d₂ : ℕ} {M₁ M₂ : MvPolynomial (Fin 2) R}
    (h₁ : HasMaxXDeg d₁ M₁) (h₂ : HasMaxXDeg d₂ M₂) :
    HasMaxXDeg (d₁ + d₂) (M₁ * M₂) := by
  classical
  intro i j hij
  unfold coeffXY at *
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hi : p.1 0 + p.2 0 = i := by
    simpa [xyExp_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hp
  by_cases hleft : d₁ < p.1 0
  · have hzero := h₁ (p.1 0) (p.1 1) hleft
    unfold coeffXY at hzero
    rw [xyExp_eta] at hzero
    rw [hzero, zero_mul]
  · have hright : d₂ < p.2 0 := by omega
    have hzero := h₂ (p.2 0) (p.2 1) hright
    unfold coeffXY at hzero
    rw [xyExp_eta] at hzero
    rw [hzero, mul_zero]

theorem HasMaxXDeg.pderiv_zero {d : ℕ} {M : MvPolynomial (Fin 2) R}
    (h : HasMaxXDeg (d + 1) M) : HasMaxXDeg d (MvPolynomial.pderiv (0 : Fin 2) M) := by
  intro i j hij
  rw [coeffXY_pderiv_zero, h (i + 1) j (by omega), mul_zero]

theorem HasMaxXDeg.pderiv_one {d : ℕ} {M : MvPolynomial (Fin 2) R}
    (h : HasMaxXDeg d M) : HasMaxXDeg d (MvPolynomial.pderiv (1 : Fin 2) M) := by
  intro i j hij
  rw [coeffXY_pderiv_one, h i (j + 1) hij, mul_zero]

theorem HasMaxXDeg.jacobianBracket {d₁ d₂ : ℕ} {M₁ M₂ : MvPolynomial (Fin 2) R}
    (h₁ : HasMaxXDeg (d₁ + 1) M₁) (h₂ : HasMaxXDeg (d₂ + 1) M₂) :
    HasMaxXDeg (d₁ + d₂ + 1) (jacobianBracket M₁ M₂) := by
  unfold TruthMines.Core.Algebra.PlanarJacobian.jacobianBracket
  have hA : HasMaxXDeg (d₁ + d₂ + 1)
      (MvPolynomial.pderiv (0 : Fin 2) M₁ * MvPolynomial.pderiv (1 : Fin 2) M₂) := by
    have := h₁.pderiv_zero.mul h₂.pderiv_one
    exact this.mono (by omega)
  have hB : HasMaxXDeg (d₁ + d₂ + 1)
      (MvPolynomial.pderiv (1 : Fin 2) M₁ * MvPolynomial.pderiv (0 : Fin 2) M₂) := by
    have := h₁.pderiv_one.mul h₂.pderiv_zero
    exact this.mono (by omega)
  exact hA.sub hB

/-! ### Univariate Darboux band polynomials and right-edge slices -/

theorem coeff_sum_range_C_mul_X_pow (N : ℕ) (f : ℕ → R) (m : ℕ) :
    (∑ k ∈ Finset.range N, Polynomial.C (f k) * Polynomial.X ^ k).coeff m =
      if m < N then f m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [hkm.symm]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hm)
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hne : m ≠ k := by
      have := Finset.mem_range.mp hk
      omega
    simp [hne]

theorem coeff_eq_zero_of_sum_range (N : ℕ) (f : ℕ → R) {m : ℕ} (hm : N ≤ m) :
    (∑ k ∈ Finset.range N, Polynomial.C (f k) * Polynomial.X ^ k).coeff m = 0 := by
  rw [coeff_sum_range_C_mul_X_pow]
  split_ifs with hlt
  · omega
  · rfl

theorem natDegree_sum_range_le (N : ℕ) (f : ℕ → R) :
    (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Polynomial.X ^ k).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  exact coeff_eq_zero_of_sum_range (N + 1) f (by omega)

/-- Weight-`2` band `C(z)` of `P` (`P^{(2)} = x C(x y^2)`). -/
noncomputable def bandP2 (P : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ k ∈ Finset.range 8, Polynomial.C (coeffXY P (k + 1) (2 * k)) * Polynomial.X ^ k

/-- Weight-`1` band `B(z)` of `P` (`P^{(1)} = x y B(x y^2)`). -/
noncomputable def bandP1 (P : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ k ∈ Finset.range 8, Polynomial.C (coeffXY P (k + 1) (2 * k + 1)) * Polynomial.X ^ k

/-- Weight-`0` band `A(z)` of `P` (`P^{(0)} = A(x y^2)`). -/
noncomputable def bandP0 (P : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ k ∈ Finset.range 9, Polynomial.C (coeffXY P k (2 * k)) * Polynomial.X ^ k

/-- Weight-`(-1)` band `P_{-1}(z)` of `P` (`P^{(-1)} = y P_{-1}(x y^2)`). -/
noncomputable def bandPneg1 (P : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ k ∈ Finset.range 8, Polynomial.C (coeffXY P k (2 * k + 1)) * Polynomial.X ^ k

/-- Weight-`3` band `G(z)` of `Q` (`Q^{(3)} = x^2 y G(x y^2)`). -/
noncomputable def bandQ3 (Q : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ k ∈ Finset.range 11, Polynomial.C (coeffXY Q (k + 2) (2 * k + 1)) * Polynomial.X ^ k

/-- Weight-`2` band `F(z)` of `Q` (`Q^{(2)} = x F(x y^2)`). -/
noncomputable def bandQ2 (Q : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ k ∈ Finset.range 12, Polynomial.C (coeffXY Q (k + 1) (2 * k)) * Polynomial.X ^ k

/-- Weight-`1` band `E(z)` of `Q` (`Q^{(1)} = x y E(x y^2)`). -/
noncomputable def bandQ1 (Q : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ k ∈ Finset.range 12, Polynomial.C (coeffXY Q (k + 1) (2 * k + 1)) * Polynomial.X ^ k

/-- Weight-`0` band `D(z)` of `Q` (`Q^{(0)} = D(x y^2)`). -/
noncomputable def bandQ0 (Q : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ k ∈ Finset.range 13, Polynomial.C (coeffXY Q k (2 * k)) * Polynomial.X ^ k

/-- Normalized right-edge quadratic `u(y) = p_{8, 14} + p_{8, 15} y + p_{8, 16} y^2` of `P`
(`P_8(y) = y^14 u(y)`). -/
noncomputable def rightEdgeU (P : MvPolynomial (Fin 2) R) : Polynomial R :=
  Polynomial.C (coeffXY P 8 14) +
    Polynomial.C (coeffXY P 8 15) * Polynomial.X +
    Polynomial.C (coeffXY P 8 16) * Polynomial.X ^ 2

/-- Normalized right-edge cubic `v(y) = q_{12, 21} + q_{12, 22} y + q_{12, 23} y^2 + q_{12, 24} y^3`
of `Q` (`Q_12(y) = y^21 v(y)`). -/
noncomputable def rightEdgeV (Q : MvPolynomial (Fin 2) R) : Polynomial R :=
  Polynomial.C (coeffXY Q 12 21) +
    Polynomial.C (coeffXY Q 12 22) * Polynomial.X +
    Polynomial.C (coeffXY Q 12 23) * Polynomial.X ^ 2 +
    Polynomial.C (coeffXY Q 12 24) * Polynomial.X ^ 3

theorem natDegree_bandP2_le (P : MvPolynomial (Fin 2) R) : (bandP2 P).natDegree ≤ 7 :=
  natDegree_sum_range_le 7 _

theorem natDegree_bandP1_le (P : MvPolynomial (Fin 2) R) : (bandP1 P).natDegree ≤ 7 :=
  natDegree_sum_range_le 7 _

theorem natDegree_bandP0_le (P : MvPolynomial (Fin 2) R) : (bandP0 P).natDegree ≤ 8 :=
  natDegree_sum_range_le 8 _

theorem natDegree_bandPneg1_le (P : MvPolynomial (Fin 2) R) : (bandPneg1 P).natDegree ≤ 7 :=
  natDegree_sum_range_le 7 _

theorem natDegree_bandQ3_le (Q : MvPolynomial (Fin 2) R) : (bandQ3 Q).natDegree ≤ 10 :=
  natDegree_sum_range_le 10 _

theorem natDegree_bandQ2_le (Q : MvPolynomial (Fin 2) R) : (bandQ2 Q).natDegree ≤ 11 :=
  natDegree_sum_range_le 11 _

theorem natDegree_bandQ1_le (Q : MvPolynomial (Fin 2) R) : (bandQ1 Q).natDegree ≤ 11 :=
  natDegree_sum_range_le 11 _

theorem natDegree_bandQ0_le (Q : MvPolynomial (Fin 2) R) : (bandQ0 Q).natDegree ≤ 12 :=
  natDegree_sum_range_le 12 _

theorem bandQ2_coeff_zero_of_caseOne {Q : MvPolynomial (Fin 2) R}
    (hQ : SupportedIn inCaseOnePolygonQ Q) :
    (bandQ2 Q).coeff 0 = 0 := by
  unfold bandQ2
  rw [coeff_sum_range_C_mul_X_pow]
  simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add, Nat.mul_zero]
  exact coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)

theorem bandPneg1_eq_zero_of_caseTwo {P : MvPolynomial (Fin 2) R}
    (hP : SupportedIn inCaseTwoPolygonP P) :
    bandPneg1 P = 0 := by
  ext m
  unfold bandPneg1
  rw [coeff_sum_range_C_mul_X_pow, Polynomial.coeff_zero]
  split_ifs with hm
  · exact coeffXY_eq_zero_of_not_mem hP (by unfold inCaseTwoPolygonP; omega)
  · rfl

/-- Exact algebraic bracket decomposition of the top four bands of `P` and `Q` into Darboux
weights `w = 4, 3, 2, 1` plus a remainder of weight `≤ 0`. -/
theorem topBands_jacobianBracket_decomposition (C B A Pm1 G F E D : Polynomial R) :
    let P_top : MvPolynomial (Fin 2) R :=
      MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * liftZ C +
      MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * liftZ B +
      MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * liftZ A +
      MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * liftZ Pm1
    let Q_top : MvPolynomial (Fin 2) R :=
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * liftZ G +
      MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * liftZ F +
      MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * liftZ E +
      MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * liftZ D
    let E4 : Polynomial R :=
      C * G + 2 * Polynomial.X * C * Polynomial.derivative G -
        3 * Polynomial.X * Polynomial.derivative C * G
    let E3 : Polynomial R :=
      Polynomial.X * (B * Polynomial.derivative G - 3 * G * Polynomial.derivative B) - B * G +
        2 * (C * Polynomial.derivative F - F * Polynomial.derivative C)
    let E2 : Polynomial R :=
      Polynomial.X * (B * Polynomial.derivative F - 2 * F * Polynomial.derivative B +
        2 * C * Polynomial.derivative E - E * Polynomial.derivative C -
        3 * G * Polynomial.derivative A) + C * E - B * F
    let E1 : Polynomial R :=
      Polynomial.X * (B * Polynomial.derivative E - E * Polynomial.derivative B) +
        2 * (C * Polynomial.derivative D - F * Polynomial.derivative A) -
        (2 * Pm1 * G + Polynomial.X * Pm1 * Polynomial.derivative G +
          3 * Polynomial.X * Polynomial.derivative Pm1 * G)
    HasMaxWeight 0
      (jacobianBracket P_top Q_top -
        (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * liftZ E4 +
         MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * liftZ E3 +
         MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * liftZ E2 +
         MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * liftZ E1)) := by
  intro P_top Q_top E4 E3 E2 E1
  let R0 : Polynomial R :=
    Polynomial.X * (B * Polynomial.derivative D - E * Polynomial.derivative A) -
      (Pm1 * F + Polynomial.X * Pm1 * Polynomial.derivative F +
        2 * Polynomial.X * Polynomial.derivative Pm1 * F)
  let Rm1 : Polynomial R :=
    -(Pm1 * E + Polynomial.X * Pm1 * Polynomial.derivative E +
      Polynomial.X * Polynomial.derivative Pm1 * E)
  let Rm2 : Polynomial R :=
    -Pm1 * Polynomial.derivative D
  have hId :
      jacobianBracket P_top Q_top -
        (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * liftZ E4 +
         MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * liftZ E3 +
         MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * liftZ E2 +
         MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * liftZ E1) =
      MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * liftZ R0 +
      MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * liftZ Rm1 +
      MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 * liftZ Rm2 := by
    have hdx0 :
        MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 1 := by
      simp [MvPolynomial.pderiv_X]
    have hdx1 :
        MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 0 := by
      rw [MvPolynomial.pderiv_X]
      exact Pi.single_eq_of_ne (M := fun _ : Fin 2 => MvPolynomial (Fin 2) R)
        (by decide : (1 : Fin 2) ≠ 0) _
    have hdy0 :
        MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 0 := by
      rw [MvPolynomial.pderiv_X]
      exact Pi.single_eq_of_ne (M := fun _ : Fin 2 => MvPolynomial (Fin 2) R)
        (by decide : (0 : Fin 2) ≠ 1) _
    have hdy1 :
        MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 1 := by
      simp [MvPolynomial.pderiv_X]
    have hsq0 :
        MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) R) =
          2 * MvPolynomial.X 0 := by
      simp only [sq, MvPolynomial.pderiv_mul, hdx0]
      ring
    have hsq1 :
        MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) R) = 0 := by
      simp only [sq, MvPolynomial.pderiv_mul, hdy0]
      ring
    dsimp [P_top, Q_top, E4, E3, E2, E1, R0, Rm1, Rm2, jacobianBracket]
    simp only [pow_zero, pow_one, one_mul, mul_one, map_add, map_sub, map_neg, map_mul,
      MvPolynomial.pderiv_mul, hdx0, hdx1, hdy0, hdy1,
      hsq0, hsq1, pderiv_zero_liftZ, pderiv_one_liftZ, liftZ_X, map_ofNat]
    ring
  rw [hId]
  have hw0 := (hasMaxWeight_carrier_mul_liftZ 0 0 R0).mono (by omega : 2 * (0 : ℤ) - 0 ≤ 0)
  have hwm1 := (hasMaxWeight_carrier_mul_liftZ 0 1 Rm1).mono (by omega : 2 * (0 : ℤ) - 1 ≤ 0)
  have hwm2 := (hasMaxWeight_carrier_mul_liftZ 0 2 Rm2).mono (by omega : 2 * (0 : ℤ) - 2 ≤ 0)
  exact (hw0.add hwm1).add hwm2

/-- Master Darboux band extraction theorem for Case 1 (and hence Case 2) of GGHV Proposition 4.3:
whenever `SupportedIn inCaseOnePolygonP P`, `SupportedIn inCaseOnePolygonQ Q`, and
`jacobianBracket P Q = C κ * X 0 ^ 2`, the univariate band polynomials `C, B, A, P_{-1}` and
`G, F, E, D` satisfy the four exact differential equations of weights `w = 4, 3, 2, 1`. -/
theorem caseOne_darboux_bands {P Q : MvPolynomial (Fin 2) R} {κ : R}
    (hP : SupportedIn inCaseOnePolygonP P)
    (hQ : SupportedIn inCaseOnePolygonQ Q)
    (hBr : jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2) :
    let C := bandP2 P
    let B := bandP1 P
    let A := bandP0 P
    let Pm1 := bandPneg1 P
    let G := bandQ3 Q
    let F := bandQ2 Q
    let E := bandQ1 Q
    let D := bandQ0 Q
    (C * G + 2 * Polynomial.X * C * Polynomial.derivative G -
      3 * Polynomial.X * Polynomial.derivative C * G = Polynomial.C κ) ∧
    (Polynomial.X * (B * Polynomial.derivative G - 3 * G * Polynomial.derivative B) - B * G +
      2 * (C * Polynomial.derivative F - F * Polynomial.derivative C) = 0) ∧
    (Polynomial.X * (B * Polynomial.derivative F - 2 * F * Polynomial.derivative B +
      2 * C * Polynomial.derivative E - E * Polynomial.derivative C -
      3 * G * Polynomial.derivative A) + C * E - B * F = 0) ∧
    (Polynomial.X * (B * Polynomial.derivative E - E * Polynomial.derivative B) +
      2 * (C * Polynomial.derivative D - F * Polynomial.derivative A) -
      (2 * Pm1 * G + Polynomial.X * Pm1 * Polynomial.derivative G +
        3 * Polynomial.X * Polynomial.derivative Pm1 * G) = 0) := by
  dsimp only
  set C := bandP2 P
  set B := bandP1 P
  set A := bandP0 P
  set Pm1 := bandPneg1 P
  set G := bandQ3 Q
  set F := bandQ2 Q
  set E := bandQ1 Q
  set D := bandQ0 Q
  let P_top : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * liftZ C +
    MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * liftZ B +
    MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * liftZ A +
    MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * liftZ Pm1
  let Q_top : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * liftZ G +
    MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * liftZ F +
    MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * liftZ E +
    MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * liftZ D
  have hP_top_wt : HasMaxWeight 2 P_top := by
    refine (((hasMaxWeight_carrier_mul_liftZ 1 0 C).mono (by omega)).add
      ((hasMaxWeight_carrier_mul_liftZ 1 1 B).mono (by omega))).add
      ((hasMaxWeight_carrier_mul_liftZ 0 0 A).mono (by omega)) |>.add
      ((hasMaxWeight_carrier_mul_liftZ 0 1 Pm1).mono (by omega))
  have hQ_top_wt : HasMaxWeight 3 Q_top := by
    refine (((hasMaxWeight_carrier_mul_liftZ 2 1 G).mono (by omega)).add
      ((hasMaxWeight_carrier_mul_liftZ 1 0 F).mono (by omega))).add
      ((hasMaxWeight_carrier_mul_liftZ 1 1 E).mono (by omega)) |>.add
      ((hasMaxWeight_carrier_mul_liftZ 0 0 D).mono (by omega))
  have hP_rem : HasMaxWeight (-2) (P - P_top) := by
    intro i j hij
    by_cases hwgt : 2 < 2 * (i : ℤ) - (j : ℤ)
    · rw [coeffXY_sub]
      have hP0 : coeffXY P i j = 0 :=
        coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)
      have hPt0 : coeffXY P_top i j = 0 := hP_top_wt i j hwgt
      rw [hP0, hPt0, sub_self]
    · have hcases :
          2 * (i : ℤ) - (j : ℤ) = 2 ∨ 2 * (i : ℤ) - (j : ℤ) = 1 ∨
          2 * (i : ℤ) - (j : ℤ) = 0 ∨ 2 * (i : ℤ) - (j : ℤ) = -1 := by omega
      rw [coeffXY_sub]
      dsimp [P_top]
      simp only [coeffXY_add]
      rcases hcases with hw | hw | hw | hw
      · have hi1 : 1 ≤ i := by omega
        have hij_eq : i = (i - 1) + 1 ∧ j = 2 * (i - 1) + 0 := by omega
        conv_lhs =>
          rw [hij_eq.1, hij_eq.2]
        rw [coeffXY_carrier_mul_liftZ_same,
          coeffXY_carrier_mul_liftZ_diff 1 1 _ _ B (by omega),
          coeffXY_carrier_mul_liftZ_diff 0 0 _ _ A (by omega),
          coeffXY_carrier_mul_liftZ_diff 0 1 _ _ Pm1 (by omega)]
        simp only [add_zero, C, bandP2, coeff_sum_range_C_mul_X_pow]
        split_ifs with hlt
        · simp
        · have h0 : coeffXY P ((i - 1) + 1) (2 * (i - 1)) = 0 :=
            coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)
          simp [h0]
      · have hi1 : 1 ≤ i := by omega
        have hij_eq : i = (i - 1) + 1 ∧ j = 2 * (i - 1) + 1 := by omega
        rw [hij_eq.1, hij_eq.2]
        rw [coeffXY_carrier_mul_liftZ_diff 1 0 _ _ C (by omega),
          coeffXY_carrier_mul_liftZ_same,
          coeffXY_carrier_mul_liftZ_diff 0 0 _ _ A (by omega),
          coeffXY_carrier_mul_liftZ_diff 0 1 _ _ Pm1 (by omega)]
        simp only [zero_add, add_zero, B, bandP1, coeff_sum_range_C_mul_X_pow]
        split_ifs with hlt
        · simp
        · have h0 : coeffXY P ((i - 1) + 1) (2 * (i - 1) + 1) = 0 :=
            coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)
          simp [h0]
      · have hij_eq : j = 2 * i := by omega
        rw [hij_eq]
        have hsame := coeffXY_carrier_mul_liftZ_same 0 0 i A
        simp only [Nat.add_zero] at hsame
        rw [coeffXY_carrier_mul_liftZ_diff 1 0 _ _ C (by omega),
          coeffXY_carrier_mul_liftZ_diff 1 1 _ _ B (by omega),
          hsame,
          coeffXY_carrier_mul_liftZ_diff 0 1 _ _ Pm1 (by omega)]
        simp only [zero_add, add_zero, A, bandP0, coeff_sum_range_C_mul_X_pow]
        split_ifs with hlt
        · simp
        · have h0 : coeffXY P i (2 * i) = 0 :=
            coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)
          simp [h0]
      · have hij_eq : j = 2 * i + 1 := by omega
        rw [hij_eq]
        have hsame := coeffXY_carrier_mul_liftZ_same 0 1 i Pm1
        simp only [Nat.add_zero] at hsame
        rw [coeffXY_carrier_mul_liftZ_diff 1 0 _ _ C (by omega),
          coeffXY_carrier_mul_liftZ_diff 1 1 _ _ B (by omega),
          coeffXY_carrier_mul_liftZ_diff 0 0 _ _ A (by omega),
          hsame]
        simp only [zero_add, Pm1, bandPneg1, coeff_sum_range_C_mul_X_pow]
        split_ifs with hlt
        · simp
        · have h0 : coeffXY P i (2 * i + 1) = 0 :=
            coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)
          simp [h0]
  have hQ_rem : HasMaxWeight (-1) (Q - Q_top) := by
    intro i j hij
    by_cases hwgt : 3 < 2 * (i : ℤ) - (j : ℤ)
    · rw [coeffXY_sub]
      have hQ0 : coeffXY Q i j = 0 :=
        coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)
      have hQt0 : coeffXY Q_top i j = 0 := hQ_top_wt i j hwgt
      rw [hQ0, hQt0, sub_self]
    · have hcases :
          2 * (i : ℤ) - (j : ℤ) = 3 ∨ 2 * (i : ℤ) - (j : ℤ) = 2 ∨
          2 * (i : ℤ) - (j : ℤ) = 1 ∨ 2 * (i : ℤ) - (j : ℤ) = 0 := by omega
      rw [coeffXY_sub]
      dsimp [Q_top]
      simp only [coeffXY_add]
      rcases hcases with hw | hw | hw | hw
      · have hij_eq : i = (i - 2) + 2 ∧ j = 2 * (i - 2) + 1 := by omega
        rw [hij_eq.1, hij_eq.2]
        rw [coeffXY_carrier_mul_liftZ_same,
          coeffXY_carrier_mul_liftZ_diff 1 0 _ _ F (by omega),
          coeffXY_carrier_mul_liftZ_diff 1 1 _ _ E (by omega),
          coeffXY_carrier_mul_liftZ_diff 0 0 _ _ D (by omega)]
        simp only [add_zero, G, bandQ3, coeff_sum_range_C_mul_X_pow]
        split_ifs with hlt
        · simp
        · have h0 : coeffXY Q ((i - 2) + 2) (2 * (i - 2) + 1) = 0 :=
            coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)
          simp [h0]
      · have hij_eq : i = (i - 1) + 1 ∧ j = 2 * (i - 1) + 0 := by omega
        rw [hij_eq.1, hij_eq.2]
        rw [coeffXY_carrier_mul_liftZ_diff 2 1 _ _ G (by omega),
          coeffXY_carrier_mul_liftZ_same,
          coeffXY_carrier_mul_liftZ_diff 1 1 _ _ E (by omega),
          coeffXY_carrier_mul_liftZ_diff 0 0 _ _ D (by omega)]
        simp only [zero_add, add_zero, F, bandQ2, coeff_sum_range_C_mul_X_pow]
        split_ifs with hlt
        · simp
        · have h0 : coeffXY Q ((i - 1) + 1) (2 * (i - 1)) = 0 :=
            coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)
          simp [h0]
      · have hij_eq : i = (i - 1) + 1 ∧ j = 2 * (i - 1) + 1 := by omega
        rw [hij_eq.1, hij_eq.2]
        rw [coeffXY_carrier_mul_liftZ_diff 2 1 _ _ G (by omega),
          coeffXY_carrier_mul_liftZ_diff 1 0 _ _ F (by omega),
          coeffXY_carrier_mul_liftZ_same,
          coeffXY_carrier_mul_liftZ_diff 0 0 _ _ D (by omega)]
        simp only [zero_add, add_zero, E, bandQ1, coeff_sum_range_C_mul_X_pow]
        split_ifs with hlt
        · simp
        · have h0 : coeffXY Q ((i - 1) + 1) (2 * (i - 1) + 1) = 0 :=
            coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)
          simp [h0]
      · have hij_eq : j = 2 * i := by omega
        rw [hij_eq]
        have hsame := coeffXY_carrier_mul_liftZ_same 0 0 i D
        simp only [Nat.add_zero] at hsame
        rw [coeffXY_carrier_mul_liftZ_diff 2 1 _ _ G (by omega),
          coeffXY_carrier_mul_liftZ_diff 1 0 _ _ F (by omega),
          coeffXY_carrier_mul_liftZ_diff 1 1 _ _ E (by omega),
          hsame]
        simp only [zero_add, D, bandQ0, coeff_sum_range_C_mul_X_pow]
        split_ifs with hlt
        · simp
        · have h0 : coeffXY Q i (2 * i) = 0 :=
            coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)
          simp [h0]
  let E4 : Polynomial R :=
    C * G + 2 * Polynomial.X * C * Polynomial.derivative G -
      3 * Polynomial.X * Polynomial.derivative C * G
  let E3 : Polynomial R :=
    Polynomial.X * (B * Polynomial.derivative G - 3 * G * Polynomial.derivative B) - B * G +
      2 * (C * Polynomial.derivative F - F * Polynomial.derivative C)
  let E2 : Polynomial R :=
    Polynomial.X * (B * Polynomial.derivative F - 2 * F * Polynomial.derivative B +
      2 * C * Polynomial.derivative E - E * Polynomial.derivative C -
      3 * G * Polynomial.derivative A) + C * E - B * F
  let E1 : Polynomial R :=
    Polynomial.X * (B * Polynomial.derivative E - E * Polynomial.derivative B) +
      2 * (C * Polynomial.derivative D - F * Polynomial.derivative A) -
      (2 * Pm1 * G + Polynomial.X * Pm1 * Polynomial.derivative G +
        3 * Polynomial.X * Polynomial.derivative Pm1 * G)
  let S_hi : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * liftZ E4 +
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * liftZ E3 +
    MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * liftZ E2 +
    MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 * liftZ E1
  have hDiff_wt : HasMaxWeight 0 (jacobianBracket P Q - S_hi) := by
    have hsplit :
        jacobianBracket P Q - S_hi =
          (jacobianBracket P_top Q_top - S_hi) +
          jacobianBracket P_top (Q - Q_top) +
          jacobianBracket (P - P_top) Q_top +
          jacobianBracket (P - P_top) (Q - Q_top) := by
      have hP_eq : P = P_top + (P - P_top) := by ring
      have hQ_eq : Q = Q_top + (Q - Q_top) := by ring
      conv_lhs => rw [hP_eq]
      rw [jacobianBracket_add_left]
      conv_lhs => rw [hQ_eq]
      rw [jacobianBracket_add_right P_top Q_top (Q - Q_top),
        jacobianBracket_add_right (P - P_top) Q_top (Q - Q_top)]
      ring
    rw [hsplit]
    have h0 := topBands_jacobianBracket_decomposition C B A Pm1 G F E D
    have h1 : HasMaxWeight 0 (jacobianBracket P_top (Q - Q_top)) :=
      (hP_top_wt.jacobianBracket hQ_rem).mono (by omega)
    have h2 : HasMaxWeight 0 (jacobianBracket (P - P_top) Q_top) :=
      (hP_rem.jacobianBracket hQ_top_wt).mono (by omega)
    have h3 : HasMaxWeight 0 (jacobianBracket (P - P_top) (Q - Q_top)) :=
      (hP_rem.jacobianBracket hQ_rem).mono (by omega)
    exact ((h0.add h1).add h2).add h3
  have hBr_rhs : MvPolynomial.C κ * MvPolynomial.X 0 ^ 2 =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * liftZ (Polynomial.C κ) := by
    simp [mul_comm]
  have hCoeff_eq : ∀ a b m : ℕ, 0 < 2 * (a : ℤ) - (b : ℤ) →
      coeffXY S_hi (m + a) (2 * m + b) =
        coeffXY (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * liftZ (Polynomial.C κ))
          (m + a) (2 * m + b) := by
    intro a b m hab
    have hzero := hDiff_wt (m + a) (2 * m + b) (by omega)
    rw [coeffXY_sub, hBr, hBr_rhs] at hzero
    exact (sub_eq_zero.mp hzero).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Polynomial.ext fun m => ?_
    have h := hCoeff_eq 2 0 m (by omega)
    dsimp [S_hi] at h
    simp only [coeffXY_add] at h
    have hs1 : coeffXY (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * liftZ E4) (m + 2) (2 * m) =
        E4.coeff m := coeffXY_carrier_mul_liftZ_same 2 0 m E4
    have hs2 : coeffXY (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * liftZ (Polynomial.C κ))
        (m + 2) (2 * m) = (Polynomial.C κ).coeff m :=
      coeffXY_carrier_mul_liftZ_same 2 0 m (Polynomial.C κ)
    rw [hs1,
      coeffXY_carrier_mul_liftZ_diff 2 1 _ _ E3 (by omega),
      coeffXY_carrier_mul_liftZ_diff 1 0 _ _ E2 (by omega),
      coeffXY_carrier_mul_liftZ_diff 1 1 _ _ E1 (by omega),
      hs2] at h
    simpa only [zero_add, add_zero] using h
  · refine Polynomial.ext fun m => ?_
    have h := hCoeff_eq 2 1 m (by omega)
    dsimp [S_hi] at h
    simp only [coeffXY_add] at h
    rw [coeffXY_carrier_mul_liftZ_diff 2 0 _ _ E4 (by omega),
      coeffXY_carrier_mul_liftZ_same,
      coeffXY_carrier_mul_liftZ_diff 1 0 _ _ E2 (by omega),
      coeffXY_carrier_mul_liftZ_diff 1 1 _ _ E1 (by omega),
      coeffXY_carrier_mul_liftZ_diff 2 0 _ _ (Polynomial.C κ) (by omega)] at h
    rw [Polynomial.coeff_zero]
    simpa only [zero_add, add_zero] using h
  · refine Polynomial.ext fun m => ?_
    have h := hCoeff_eq 1 0 m (by omega)
    dsimp [S_hi] at h
    simp only [coeffXY_add] at h
    have hs3 : coeffXY (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * liftZ E2) (m + 1) (2 * m) =
        E2.coeff m := coeffXY_carrier_mul_liftZ_same 1 0 m E2
    rw [coeffXY_carrier_mul_liftZ_diff 2 0 _ _ E4 (by omega),
      coeffXY_carrier_mul_liftZ_diff 2 1 _ _ E3 (by omega),
      hs3,
      coeffXY_carrier_mul_liftZ_diff 1 1 _ _ E1 (by omega),
      coeffXY_carrier_mul_liftZ_diff 2 0 _ _ (Polynomial.C κ) (by omega)] at h
    rw [Polynomial.coeff_zero]
    simpa only [zero_add, add_zero] using h
  · refine Polynomial.ext fun m => ?_
    have h := hCoeff_eq 1 1 m (by omega)
    dsimp [S_hi] at h
    simp only [coeffXY_add] at h
    rw [coeffXY_carrier_mul_liftZ_diff 2 0 _ _ E4 (by omega),
      coeffXY_carrier_mul_liftZ_diff 2 1 _ _ E3 (by omega),
      coeffXY_carrier_mul_liftZ_diff 1 0 _ _ E2 (by omega),
      coeffXY_carrier_mul_liftZ_same,
      coeffXY_carrier_mul_liftZ_diff 2 0 _ _ (Polynomial.C κ) (by omega)] at h
    rw [Polynomial.coeff_zero]
    simpa only [zero_add, add_zero] using h

/-- Right-edge Wronskian commutation at `x^19`: for any `P, Q` supported in the Case 1 polygons
with `jacobianBracket P Q = C κ * X 0 ^ 2`, their vertical `x = 8` and `x = 12` edge polynomials
`P_8(y) = y^14 u(y)` and `Q_12(y) = y^21 v(y)` satisfy
`8 * (y^14 * u) * (y^21 * v)' = 12 * (y^21 * v) * (y^14 * u)'`. -/
theorem caseOne_rightEdge_commutation {P Q : MvPolynomial (Fin 2) R} {κ : R}
    (hP : SupportedIn inCaseOnePolygonP P)
    (hQ : SupportedIn inCaseOnePolygonQ Q)
    (hBr : jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2) :
    8 * (Polynomial.X ^ 14 * rightEdgeU P) *
        Polynomial.derivative (Polynomial.X ^ 21 * rightEdgeV Q) =
      12 * (Polynomial.X ^ 21 * rightEdgeV Q) *
        Polynomial.derivative (Polynomial.X ^ 14 * rightEdgeU P) := by
  let P8 : Polynomial R := Polynomial.X ^ 14 * rightEdgeU P
  let Q12 : Polynomial R := Polynomial.X ^ 21 * rightEdgeV Q
  have hP8_coeff : ∀ j : ℕ, P8.coeff j = coeffXY P 8 j := by
    intro j
    dsimp [P8, rightEdgeU]
    have hexp :
        Polynomial.X ^ 14 *
          (Polynomial.C (coeffXY P 8 14) +
            Polynomial.C (coeffXY P 8 15) * Polynomial.X +
            Polynomial.C (coeffXY P 8 16) * Polynomial.X ^ 2) =
        Polynomial.C (coeffXY P 8 14) * Polynomial.X ^ 14 +
        Polynomial.C (coeffXY P 8 15) * Polynomial.X ^ 15 +
        Polynomial.C (coeffXY P 8 16) * Polynomial.X ^ 16 := by ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases h14 : j = 14
    · subst h14; simp
    · by_cases h15 : j = 15
      · subst h15; simp
      · by_cases h16 : j = 16
        · subst h16; simp
        · simp only [h14, h15, h16, ↓reduceIte, add_zero]
          exact (coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)).symm
  have hQ12_coeff : ∀ j : ℕ, Q12.coeff j = coeffXY Q 12 j := by
    intro j
    dsimp [Q12, rightEdgeV]
    have hexp :
        Polynomial.X ^ 21 *
          (Polynomial.C (coeffXY Q 12 21) +
            Polynomial.C (coeffXY Q 12 22) * Polynomial.X +
            Polynomial.C (coeffXY Q 12 23) * Polynomial.X ^ 2 +
            Polynomial.C (coeffXY Q 12 24) * Polynomial.X ^ 3) =
        Polynomial.C (coeffXY Q 12 21) * Polynomial.X ^ 21 +
        Polynomial.C (coeffXY Q 12 22) * Polynomial.X ^ 22 +
        Polynomial.C (coeffXY Q 12 23) * Polynomial.X ^ 23 +
        Polynomial.C (coeffXY Q 12 24) * Polynomial.X ^ 24 := by ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases h21 : j = 21
    · subst h21; simp
    · by_cases h22 : j = 22
      · subst h22; simp
      · by_cases h23 : j = 23
        · subst h23; simp
        · by_cases h24 : j = 24
          · subst h24; simp
          · simp only [h21, h22, h23, h24, ↓reduceIte, add_zero]
            exact (coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)).symm
  have hP_top : HasMaxXDeg 8 (MvPolynomial.X 0 ^ 8 * liftY P8) := by
    intro i j hi
    unfold coeffXY
    rw [X_zero_pow_mul_liftY_eq_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso; have := (xyExp_inj heq).1; omega
    · rfl
  have hQ_top : HasMaxXDeg 12 (MvPolynomial.X 0 ^ 12 * liftY Q12) := by
    intro i j hi
    unfold coeffXY
    rw [X_zero_pow_mul_liftY_eq_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso; have := (xyExp_inj heq).1; omega
    · rfl
  have hP_rem : HasMaxXDeg 7 (P - MvPolynomial.X 0 ^ 8 * liftY P8) := by
    intro i j _
    rw [coeffXY_sub]
    by_cases hi8 : i = 8
    · subst hi8
      rw [coeffXY_X_zero_pow_mul_liftY, hP8_coeff, sub_self]
    · have hP0 : coeffXY P i j = 0 :=
        coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)
      rw [hP0, hP_top i j (by omega), sub_self]
  have hQ_rem : HasMaxXDeg 11 (Q - MvPolynomial.X 0 ^ 12 * liftY Q12) := by
    intro i j _
    rw [coeffXY_sub]
    by_cases hi12 : i = 12
    · subst hi12
      rw [coeffXY_X_zero_pow_mul_liftY, hQ12_coeff, sub_self]
    · have hQ0 : coeffXY Q i j = 0 :=
        coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)
      rw [hQ0, hQ_top i j (by omega), sub_self]
  have hBr_top :
      jacobianBracket (MvPolynomial.X 0 ^ 8 * liftY P8) (MvPolynomial.X 0 ^ 12 * liftY Q12) =
        MvPolynomial.X 0 ^ 19 *
          liftY (8 * P8 * Polynomial.derivative Q12 - 12 * Q12 * Polynomial.derivative P8) := by
    have hpx : ∀ (n : ℕ) (U : Polynomial R),
        MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0 ^ (n + 1) * liftY U) =
          MvPolynomial.C ((n + 1 : ℕ) : R) * MvPolynomial.X 0 ^ n * liftY U := by
      intro n U
      rw [MvPolynomial.pderiv_mul, pderiv_zero_liftY, mul_zero, add_zero]
      have hpow : MvPolynomial.pderiv (0 : Fin 2)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (n + 1)) =
          MvPolynomial.C ((n + 1 : ℕ) : R) * MvPolynomial.X 0 ^ n := by
        induction n with
        | zero => simp
        | succ m ih =>
            rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X,
              Pi.single_eq_same]
            push_cast
            simp only [map_add, map_one]
            ring
      rw [hpow]
    have hpy : ∀ (n : ℕ) (U : Polynomial R),
        MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 ^ n * liftY U) =
          MvPolynomial.X 0 ^ n * liftY (Polynomial.derivative U) := by
      intro n U
      rw [MvPolynomial.pderiv_mul, pderiv_one_liftY]
      have hpow : MvPolynomial.pderiv (1 : Fin 2)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ n) = 0 := by
        induction n with
        | zero => simp
        | succ m ih =>
            rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X,
              Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            simp
      rw [hpow, zero_mul, zero_add]
    unfold jacobianBracket
    rw [hpx 7 P8, hpx 11 Q12, hpy 8 P8, hpy 12 Q12]
    push_cast
    simp only [map_sub, map_mul, map_ofNat]
    ring
  have hDiff_deg :
      HasMaxXDeg 18
        (jacobianBracket P Q -
          MvPolynomial.X 0 ^ 19 *
            liftY (8 * P8 * Polynomial.derivative Q12 - 12 * Q12 * Polynomial.derivative P8)) := by
    rw [← hBr_top]
    have hsplit :
        jacobianBracket P Q -
          jacobianBracket (MvPolynomial.X 0 ^ 8 * liftY P8) (MvPolynomial.X 0 ^ 12 * liftY Q12) =
          jacobianBracket (MvPolynomial.X 0 ^ 8 * liftY P8) (Q - MvPolynomial.X 0 ^ 12 * liftY Q12) +
          jacobianBracket (P - MvPolynomial.X 0 ^ 8 * liftY P8) (MvPolynomial.X 0 ^ 12 * liftY Q12) +
          jacobianBracket (P - MvPolynomial.X 0 ^ 8 * liftY P8)
            (Q - MvPolynomial.X 0 ^ 12 * liftY Q12) := by
      have hP_eq : P = MvPolynomial.X 0 ^ 8 * liftY P8 + (P - MvPolynomial.X 0 ^ 8 * liftY P8) := by
        ring
      have hQ_eq : Q = MvPolynomial.X 0 ^ 12 * liftY Q12 + (Q - MvPolynomial.X 0 ^ 12 * liftY Q12) := by
        ring
      conv_lhs => rw [hP_eq]
      rw [jacobianBracket_add_left]
      conv_lhs => rw [hQ_eq]
      rw [jacobianBracket_add_right (MvPolynomial.X 0 ^ 8 * liftY P8)
          (MvPolynomial.X 0 ^ 12 * liftY Q12) _,
        jacobianBracket_add_right (P - MvPolynomial.X 0 ^ 8 * liftY P8)
          (MvPolynomial.X 0 ^ 12 * liftY Q12) _]
      ring
    rw [hsplit]
    have h1 : HasMaxXDeg 18
        (jacobianBracket (MvPolynomial.X 0 ^ 8 * liftY P8) (Q - MvPolynomial.X 0 ^ 12 * liftY Q12)) :=
      (hP_top.jacobianBracket hQ_rem).mono (by omega)
    have h2 : HasMaxXDeg 18
        (jacobianBracket (P - MvPolynomial.X 0 ^ 8 * liftY P8) (MvPolynomial.X 0 ^ 12 * liftY Q12)) :=
      (hP_rem.jacobianBracket hQ_top).mono (by omega)
    have h3 : HasMaxXDeg 18
        (jacobianBracket (P - MvPolynomial.X 0 ^ 8 * liftY P8)
          (Q - MvPolynomial.X 0 ^ 12 * liftY Q12)) :=
      (hP_rem.jacobianBracket hQ_rem).mono (by omega)
    exact (h1.add h2).add h3
  refine Polynomial.ext fun m => ?_
  have hzero := hDiff_deg 19 m (by omega)
  rw [coeffXY_sub, hBr] at hzero
  have hRhs0 : coeffXY (MvPolynomial.C κ * MvPolynomial.X 0 ^ 2) 19 m = 0 := by
    unfold coeffXY
    have hmon : MvPolynomial.C κ * MvPolynomial.X 0 ^ 2 = MvPolynomial.monomial (xyExp 2 0) κ := by
      have hx2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2 =
          MvPolynomial.monomial (xyExp 2 0) 1 := by
        simpa using X_zero_pow_mul_X_one_pow (R := R) 2 0
      rw [hx2, MvPolynomial.C_apply, ← xyExp_zero_zero, MvPolynomial.monomial_mul_monomial,
        xyExp_add]
      simp
    rw [hmon, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have := (xyExp_inj heq).1; omega
    · rfl
  rw [hRhs0, zero_sub, neg_eq_zero] at hzero
  have hCoeff :
      coeffXY (MvPolynomial.X 0 ^ 19 *
        liftY (8 * P8 * Polynomial.derivative Q12 - 12 * Q12 * Polynomial.derivative P8)) 19 m = 0 :=
    hzero
  rw [coeffXY_X_zero_pow_mul_liftY, Polynomial.coeff_sub] at hCoeff
  exact sub_eq_zero.mp hCoeff

end BandDecomposition

end TruthMines.JacobianConjecture
