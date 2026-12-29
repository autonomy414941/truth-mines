module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Defs
public import TruthMines.Results.JacobianConjecture.DarbouxBands


/-!
# Right-Edge `(x = ∞, y = -1)` Wronskian Cascade for Normalized Case 1 Pairs

For any normalized Case 1 pair `(Pn, Qn)` over a characteristic-zero field `K` satisfying
`SupportedIn inCaseOnePolygonP Pn`, `SupportedIn inCaseOnePolygonQ Qn`,
`[Pn, Qn] = κn x^2`, `Pn_8(y) = y^{14} (y + 1)^2`, and `Qn_{12}(y) = y^{21} (y + 1)^3`,
extracting the `x^{18}`, `x^{17}`, `x^{16}`, and `x^{15}` Wronskian slices of `[Pn, Qn] = 0` and
expanding around `y = -1` (`y = η - 1`) yields two exact radical eliminations:

1. `Qn_{11}(-1) = Qn_{11}'(-1) = Pn_7(-1) = 0`, which cancels `coeffXY Qn 11 23` via
   `4 f(-1) + f'(-1) = 0` on `Qn_{11}(y) = y^{19} f(y)` and forces the exact linear relation
   `coeffXY Qn 11 22 = 2 * coeffXY Qn 11 21 - 3 * coeffXY Qn 11 20 + 4 * coeffXY Qn 11 19`;
2. `-9 (Pn_7'(-1)^2 - 4 Pn_6(-1))^2 = 0`, forcing the exact quadratic relation
   `4 * (p_{6,10} - p_{6,11} + p_{6,12} - p_{6,13} + p_{6,14}) = (-12 p_{7,12} + 13 p_{7,13} - 14 p_{7,14} + 15 p_{7,15})^2`.

Together these two identities reduce the five free lower-band parameters of Case 1 directly to
three (`u_0 = q_{11, 20}`, `u_1 = q_{11, 21}`, `u_2 = q_{10, 20}`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConjecture

section XDegreeSlicing

variable {R : Type*} [CommRing R]

/-- Univariate `y`-slice `P_i(y) = ∑_{j < N} coeffXY P i j · y^j` at `x`-degree `i`. -/
noncomputable def sliceX (N : ℕ) (P : MvPolynomial (Fin 2) R) (i : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range N, Polynomial.C (coeffXY P i j) * Polynomial.X ^ j

theorem coeff_sliceX (N : ℕ) (P : MvPolynomial (Fin 2) R) (i j : ℕ) :
    (sliceX N P i).coeff j = if j < N then coeffXY P i j else 0 := by
  unfold sliceX
  exact coeff_sum_range_C_mul_X_pow N (fun k => coeffXY P i k) j

private theorem coeffXY_X_zero_pow_mul_liftY_ne (a i m : ℕ) (U : Polynomial R) (hne : i ≠ a) :
    coeffXY (MvPolynomial.X 0 ^ a * liftY U) i m = 0 := by
  classical
  unfold coeffXY
  rw [X_zero_pow_mul_liftY_eq_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with heq
  · exfalso
    exact hne (xyExp_inj heq).1.symm
  · rfl

private theorem coeffXY_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (∑ x ∈ s, f x) i j = ∑ x ∈ s, coeffXY (f x) i j := by
  unfold coeffXY
  exact MvPolynomial.coeff_sum s f (xyExp i j)

theorem eq_sum_sliceX_of_caseOneP {P : MvPolynomial (Fin 2) R}
    (hP : SupportedIn inCaseOnePolygonP P) :
    P = ∑ i ∈ Finset.range 9, MvPolynomial.X 0 ^ i * liftY (sliceX 17 P i) := by
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [← xyExp_eta d]
  change coeffXY P (d 0) (d 1) =
    coeffXY (∑ i ∈ Finset.range 9, MvPolynomial.X 0 ^ i * liftY (sliceX 17 P i)) (d 0) (d 1)
  rw [coeffXY_finset_sum]
  by_cases hi : d 0 < 9
  · rw [Finset.sum_eq_single (d 0)]
    · rw [coeffXY_X_zero_pow_mul_liftY, coeff_sliceX]
      split_ifs with hj
      · rfl
      · exact coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)
    · intro a _ hne
      exact coeffXY_X_zero_pow_mul_liftY_ne a (d 0) (d 1) _ hne.symm
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · exact coeffXY_eq_zero_of_not_mem hP (by unfold inCaseOnePolygonP; omega)
    · intro a ha
      have hne : d 0 ≠ a := by have := Finset.mem_range.mp ha; omega
      exact coeffXY_X_zero_pow_mul_liftY_ne a (d 0) (d 1) _ hne

theorem eq_sum_sliceX_of_caseOneQ {Q : MvPolynomial (Fin 2) R}
    (hQ : SupportedIn inCaseOnePolygonQ Q) :
    Q = ∑ b ∈ Finset.range 13, MvPolynomial.X 0 ^ b * liftY (sliceX 25 Q b) := by
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [← xyExp_eta d]
  change coeffXY Q (d 0) (d 1) =
    coeffXY (∑ b ∈ Finset.range 13, MvPolynomial.X 0 ^ b * liftY (sliceX 25 Q b)) (d 0) (d 1)
  rw [coeffXY_finset_sum]
  by_cases hi : d 0 < 13
  · rw [Finset.sum_eq_single (d 0)]
    · rw [coeffXY_X_zero_pow_mul_liftY, coeff_sliceX]
      split_ifs with hj
      · rfl
      · exact coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)
    · intro b _ hne
      exact coeffXY_X_zero_pow_mul_liftY_ne b (d 0) (d 1) _ hne.symm
    · intro hnot
      exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · exact coeffXY_eq_zero_of_not_mem hQ (by unfold inCaseOnePolygonQ; omega)
    · intro b hb
      have hne : d 0 ≠ b := by have := Finset.mem_range.mp hb; omega
      exact coeffXY_X_zero_pow_mul_liftY_ne b (d 0) (d 1) _ hne

private theorem pderiv_zero_X_zero_pow :
    ∀ n : ℕ, MvPolynomial.pderiv (0 : Fin 2)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (n + 1)) =
      MvPolynomial.C ((n + 1 : ℕ) : R) * MvPolynomial.X 0 ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, MvPolynomial.pderiv_mul, pderiv_zero_X_zero_pow n,
        MvPolynomial.pderiv_X_self]
      push_cast
      simp only [map_add, map_one]
      ring

private theorem pderiv_one_X_zero_pow :
    ∀ n : ℕ, MvPolynomial.pderiv (1 : Fin 2)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ n) = 0
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, MvPolynomial.pderiv_mul, pderiv_one_X_zero_pow n,
        MvPolynomial.pderiv_X_of_ne (by decide)]
      simp

theorem jacobianBracket_X_pow_liftY (a b : ℕ) (U V : Polynomial R) :
    jacobianBracket (MvPolynomial.X 0 ^ a * liftY U) (MvPolynomial.X 0 ^ b * liftY V) =
      if a + b = 0 then 0
      else
        MvPolynomial.X 0 ^ (a + b - 1) *
          liftY (Polynomial.C ((a : ℕ) : R) * U * Polynomial.derivative V -
            Polynomial.C ((b : ℕ) : R) * Polynomial.derivative U * V) := by
  cases a with
  | zero =>
      cases b with
      | zero =>
          simp only [Nat.add_zero, ↓reduceIte, pow_zero, one_mul]
          unfold jacobianBracket
          rw [pderiv_zero_liftY, pderiv_zero_liftY, zero_mul, mul_zero, sub_self]
      | succ b' =>
          simp only [Nat.zero_add, show ¬(b' + 1 = 0) by omega, ↓reduceIte,
            Nat.add_sub_cancel, pow_zero, one_mul,
            Nat.cast_zero, map_zero, zero_mul, zero_sub]
          unfold jacobianBracket
          rw [pderiv_zero_liftY, zero_mul, zero_sub, pderiv_one_liftY, MvPolynomial.pderiv_mul,
            pderiv_zero_liftY, mul_zero, add_zero, pderiv_zero_X_zero_pow]
          simp only [map_neg, map_mul, liftY_C]
          ring
  | succ a' =>
      cases b with
      | zero =>
          simp only [show ¬(a' + 1 + 0 = 0) by omega, ↓reduceIte,
            Nat.add_zero, Nat.add_sub_cancel, pow_zero, one_mul,
            Nat.cast_zero, map_zero, zero_mul, sub_zero]
          unfold jacobianBracket
          rw [pderiv_zero_liftY, mul_zero, sub_zero, pderiv_one_liftY, MvPolynomial.pderiv_mul,
            pderiv_zero_liftY, mul_zero, add_zero, pderiv_zero_X_zero_pow]
          simp only [map_mul, liftY_C]
          ring
      | succ b' =>
          have hexp : a' + 1 + (b' + 1) - 1 = a' + (b' + 1) := by omega
          have hexp2 : a' + 1 + b' = a' + (b' + 1) := by omega
          simp only [show ¬(a' + 1 + (b' + 1) = 0) by omega, ↓reduceIte, hexp]
          unfold jacobianBracket
          rw [MvPolynomial.pderiv_mul, pderiv_zero_liftY, mul_zero, add_zero,
            pderiv_zero_X_zero_pow,
            MvPolynomial.pderiv_mul, pderiv_one_X_zero_pow, zero_mul, zero_add, pderiv_one_liftY,
            MvPolynomial.pderiv_mul, pderiv_one_X_zero_pow, zero_mul, zero_add, pderiv_one_liftY,
            MvPolynomial.pderiv_mul, pderiv_zero_liftY, mul_zero, add_zero,
            pderiv_zero_X_zero_pow]
          simp only [map_sub, map_mul, liftY_C]
          calc
            MvPolynomial.C ((a' + 1 : ℕ) : R) * MvPolynomial.X 0 ^ a' * liftY U *
                (MvPolynomial.X 0 ^ (b' + 1) * liftY (Polynomial.derivative V)) -
              MvPolynomial.X 0 ^ (a' + 1) * liftY (Polynomial.derivative U) *
                (MvPolynomial.C ((b' + 1 : ℕ) : R) * MvPolynomial.X 0 ^ b' * liftY V)
              = MvPolynomial.X 0 ^ a' * MvPolynomial.X 0 ^ (b' + 1) *
                  (MvPolynomial.C ((a' + 1 : ℕ) : R) * liftY U * liftY (Polynomial.derivative V)) -
                MvPolynomial.X 0 ^ (a' + 1) * MvPolynomial.X 0 ^ b' *
                  (MvPolynomial.C ((b' + 1 : ℕ) : R) * liftY (Polynomial.derivative U) * liftY V) := by
                  ring
            _ = MvPolynomial.X 0 ^ (a' + (b' + 1)) *
                  (MvPolynomial.C ((a' + 1 : ℕ) : R) * liftY U * liftY (Polynomial.derivative V) -
                    MvPolynomial.C ((b' + 1 : ℕ) : R) * liftY (Polynomial.derivative U) * liftY V) := by
                  rw [← pow_add, ← pow_add, hexp2]
                  ring

private theorem jacobianBracket_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) R) (Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (∑ i ∈ s, f i) Q = ∑ i ∈ s, jacobianBracket (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jacobianBracket]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, jacobianBracket_add_left, ih, Finset.sum_insert ha]

private theorem jacobianBracket_sum_right {ι : Type*} (P : MvPolynomial (Fin 2) R)
    (s : Finset ι) (g : ι → MvPolynomial (Fin 2) R) :
    jacobianBracket P (∑ j ∈ s, g j) = ∑ j ∈ s, jacobianBracket P (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jacobianBracket]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, jacobianBracket_add_right, ih, Finset.sum_insert ha]

/-- For every `m ≥ 3`, the `x^m` Wronskian slice of `[P, Q] = C κ * X 0 ^ 2` vanishes identically
in `Polynomial R`. -/
theorem caseOne_wronskian_slice_eq_zero {P Q : MvPolynomial (Fin 2) R} {κ : R}
    (hP : SupportedIn inCaseOnePolygonP P)
    (hQ : SupportedIn inCaseOnePolygonQ Q)
    (hBr : jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2)
    {m : ℕ} (hm : 3 ≤ m) :
    ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 13,
      (if a + b = m + 1 then
        Polynomial.C ((a : ℕ) : R) * sliceX 17 P a * Polynomial.derivative (sliceX 25 Q b) -
          Polynomial.C ((b : ℕ) : R) * Polynomial.derivative (sliceX 17 P a) * sliceX 25 Q b
       else 0) = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff]
  have hRhs0 : coeffXY (MvPolynomial.C κ * MvPolynomial.X 0 ^ 2) m k = 0 := by
    unfold coeffXY
    rw [MvPolynomial.coeff_C_mul]
    have hx2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2 =
        MvPolynomial.monomial (xyExp 2 0) 1 := by
      simpa using X_zero_pow_mul_X_one_pow (R := R) 2 0
    rw [hx2, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso; have := (xyExp_inj heq).1; omega
    · simp
  have hLhs := congrArg (fun M => coeffXY M m k) hBr
  rw [hRhs0] at hLhs
  conv_lhs at hLhs =>
    rw [eq_sum_sliceX_of_caseOneP hP, eq_sum_sliceX_of_caseOneQ hQ,
      jacobianBracket_sum_left]
  rw [coeffXY_finset_sum] at hLhs
  rw [← hLhs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.finsetSum_coeff, jacobianBracket_sum_right, coeffXY_finset_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [jacobianBracket_X_pow_liftY]
  split_ifs with habm hab0 hab0'
  · omega
  · have hsub : a + b - 1 = m := by omega
    rw [hsub, coeffXY_X_zero_pow_mul_liftY]
  · simp [coeffXY]
  · rw [Polynomial.coeff_zero]
    have hne : m ≠ a + b - 1 := by omega
    exact (coeffXY_X_zero_pow_mul_liftY_ne (a + b - 1) m k _ hne).symm

end XDegreeSlicing

section ShiftNegOneAndCascade

variable {K : Type*} [Field K]

/-- Taylor-shift ring homomorphism `f(y) ↦ f(η - 1)` around `y = -1`. -/
noncomputable def shiftNegOne : Polynomial K →+* Polynomial K :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1)

@[simp]
theorem shiftNegOne_C (c : K) : shiftNegOne (Polynomial.C c) = Polynomial.C c := by
  simp [shiftNegOne]

@[simp]
theorem shiftNegOne_X : shiftNegOne (Polynomial.X : Polynomial K) = Polynomial.X - 1 := by
  simp [shiftNegOne]

theorem derivative_shiftNegOne (f : Polynomial K) :
    Polynomial.derivative (shiftNegOne f) = shiftNegOne (Polynomial.derivative f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      cases n with
      | zero => simp
      | succ m =>
          have hd : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (m + 1)) =
              Polynomial.C a * Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.X ^ m := by
            rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
              Polynomial.derivative_X_pow]
            simp [mul_assoc]
          rw [hd]
          simp only [map_mul, map_pow, shiftNegOne_C, shiftNegOne_X]
          have hpow :
              Polynomial.derivative ((Polynomial.X - 1 : Polynomial K) ^ (m + 1)) =
                Polynomial.C ((m + 1 : ℕ) : K) * (Polynomial.X - 1) ^ m := by
            clear hd
            induction m with
            | zero => simp
            | succ k ih =>
                rw [pow_succ, Polynomial.derivative_mul, ih, Polynomial.derivative_sub,
                  Polynomial.derivative_X, Polynomial.derivative_one, sub_zero, mul_one]
                push_cast
                simp only [map_add, map_one]
                ring
          rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, hpow]
          ring

theorem coeff_zero_shiftNegOne (f : Polynomial K) :
    (shiftNegOne f).coeff 0 = f.eval (-1) := by
  have hev : (shiftNegOne f).eval 0 = f.eval (-1) := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [zero_sub]
  rw [Polynomial.coeff_zero_eq_eval_zero, hev]

theorem coeff_one_shiftNegOne (f : Polynomial K) :
    (shiftNegOne f).coeff 1 = (Polynomial.derivative f).eval (-1) := by
  have hd0 : (Polynomial.derivative (shiftNegOne f)).coeff 0 = (shiftNegOne f).coeff 1 := by
    rw [Polynomial.coeff_derivative]; simp
  rw [← hd0, derivative_shiftNegOne, coeff_zero_shiftNegOne]

private theorem mul_coeff_0 (A B : Polynomial K) :
    (A * B).coeff 0 = A.coeff 0 * B.coeff 0 :=
  Polynomial.mul_coeff_zero A B

private theorem mul_coeff_1 (A B : Polynomial K) :
    (A * B).coeff 1 = A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]

private theorem mul_coeff_2 (A B : Polynomial K) :
    (A * B).coeff 2 =
      A.coeff 0 * B.coeff 2 + A.coeff 1 * B.coeff 1 + A.coeff 2 * B.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

private theorem mul_coeff_3 (A B : Polynomial K) :
    (A * B).coeff 3 =
      A.coeff 0 * B.coeff 3 + A.coeff 1 * B.coeff 2 +
        A.coeff 2 * B.coeff 1 + A.coeff 3 * B.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- **Right-edge Wronskian radical elimination for normalized Case 1 pairs**:
any normalized Case 1 pair `(Pn, Qn)` over `K` satisfies both
1. `coeffXY Qn 11 22 = 2 * coeffXY Qn 11 21 - 3 * coeffXY Qn 11 20 + 4 * coeffXY Qn 11 19`, and
2. `4 * (coeffXY Pn 6 10 - coeffXY Pn 6 11 + coeffXY Pn 6 12 - coeffXY Pn 6 13 + coeffXY Pn 6 14) =
    (-12 * coeffXY Pn 7 12 + 13 * coeffXY Pn 7 13 - 14 * coeffXY Pn 7 14 + 15 * coeffXY Pn 7 15) ^ 2`. -/
theorem caseOne_rightEdge_radical_relations [CharZero K]
    {Pn Qn : MvPolynomial (Fin 2) K} {κn : K}
    (hPn : SupportedIn inCaseOnePolygonP Pn)
    (hQn : SupportedIn inCaseOnePolygonQ Qn)
    (hBr : jacobianBracket Pn Qn = MvPolynomial.C κn * MvPolynomial.X 0 ^ 2)
    (hP814 : coeffXY Pn 8 14 = 1)
    (hP815 : coeffXY Pn 8 15 = 2)
    (hP816 : coeffXY Pn 8 16 = 1)
    (hQ1221 : coeffXY Qn 12 21 = 1)
    (hQ1222 : coeffXY Qn 12 22 = 3)
    (hQ1223 : coeffXY Qn 12 23 = 3)
    (hQ1224 : coeffXY Qn 12 24 = 1) :
    coeffXY Qn 11 22 =
      2 * coeffXY Qn 11 21 - 3 * coeffXY Qn 11 20 + 4 * coeffXY Qn 11 19 ∧
    4 * (coeffXY Pn 6 10 - coeffXY Pn 6 11 + coeffXY Pn 6 12 -
          coeffXY Pn 6 13 + coeffXY Pn 6 14) =
      (-12 * coeffXY Pn 7 12 + 13 * coeffXY Pn 7 13 -
        14 * coeffXY Pn 7 14 + 15 * coeffXY Pn 7 15) ^ 2 := by
  let P : ℕ → Polynomial K := sliceX 17 Pn
  let Q : ℕ → Polynomial K := sliceX 25 Qn
  let Pt : ℕ → Polynomial K := fun a => shiftNegOne (P a)
  let Qt : ℕ → Polynomial K := fun b => shiftNegOne (Q b)
  -- Identify P 8 = X^14 * (X + 1)^2 and Q 12 = X^21 * (X + 1)^3
  have hP8_eq : P 8 = Polynomial.X ^ 14 * (Polynomial.X + 1) ^ 2 := by
    dsimp [P, sliceX]
    have hzero : ∀ j < 14, coeffXY Pn 8 j = 0 := fun j hj =>
      coeffXY_eq_zero_of_not_mem hPn (by unfold inCaseOnePolygonP; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hzero 0 (by omega), hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega),
      hzero 4 (by omega), hzero 5 (by omega), hzero 6 (by omega), hzero 7 (by omega),
      hzero 8 (by omega), hzero 9 (by omega), hzero 10 (by omega), hzero 11 (by omega),
      hzero 12 (by omega), hzero 13 (by omega), hP814, hP815, hP816]
    simp only [map_zero, map_one, map_ofNat]
    ring
  have hQ12_eq : Q 12 = Polynomial.X ^ 21 * (Polynomial.X + 1) ^ 3 := by
    dsimp [Q, sliceX]
    have hzero : ∀ j < 21, coeffXY Qn 12 j = 0 := fun j hj =>
      coeffXY_eq_zero_of_not_mem hQn (by unfold inCaseOnePolygonQ; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hzero 0 (by omega), hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega),
      hzero 4 (by omega), hzero 5 (by omega), hzero 6 (by omega), hzero 7 (by omega),
      hzero 8 (by omega), hzero 9 (by omega), hzero 10 (by omega), hzero 11 (by omega),
      hzero 12 (by omega), hzero 13 (by omega), hzero 14 (by omega), hzero 15 (by omega),
      hzero 16 (by omega), hzero 17 (by omega), hzero 18 (by omega), hzero 19 (by omega),
      hzero 20 (by omega), hQ1221, hQ1222, hQ1223, hQ1224]
    simp only [map_zero, map_one, map_ofNat]
    ring
  have hPt8_eq : Pt 8 = (Polynomial.X - 1) ^ 14 * Polynomial.X ^ 2 := by
    dsimp [Pt]
    rw [hP8_eq, map_mul, map_pow, map_pow, map_add, shiftNegOne_X, map_one, sub_add_cancel]
  have hQt12_eq : Qt 12 = (Polynomial.X - 1) ^ 21 * Polynomial.X ^ 3 := by
    dsimp [Qt]
    rw [hQ12_eq, map_mul, map_pow, map_pow, map_add, shiftNegOne_X, map_one, sub_add_cancel]
  have hPt8_c0 : (Pt 8).coeff 0 = 0 := by
    rw [hPt8_eq, mul_coeff_0, Polynomial.coeff_X_pow]; simp
  have hPt8_c1 : (Pt 8).coeff 1 = 0 := by
    rw [hPt8_eq, mul_coeff_1, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]; simp
  have hPt8_c2 : (Pt 8).coeff 2 = 1 := by
    rw [hPt8_eq, mul_coeff_2, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow]
    simp only [show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
      ↓reduceIte, mul_zero, add_zero, mul_one]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
    norm_num
  have hQt12_c0 : (Qt 12).coeff 0 = 0 := by
    rw [hQt12_eq, mul_coeff_0, Polynomial.coeff_X_pow]; simp
  have hQt12_c1 : (Qt 12).coeff 1 = 0 := by
    rw [hQt12_eq, mul_coeff_1, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]; simp
  have hQt12_c2 : (Qt 12).coeff 2 = 0 := by
    rw [hQt12_eq, mul_coeff_2, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow]; simp
  have hQt12_c3 : (Qt 12).coeff 3 = -1 := by
    rw [hQt12_eq, mul_coeff_3, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    simp only [show (0 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 3 by decide,
      show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, mul_zero, add_zero, mul_one]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
    norm_num
  -- Shifted Wronskian slices W18, W17, W16, W15
  have hW_shift : ∀ m : ℕ, 3 ≤ m →
      ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 13,
        (if a + b = m + 1 then
          Polynomial.C ((a : ℕ) : K) * Pt a * Polynomial.derivative (Qt b) -
            Polynomial.C ((b : ℕ) : K) * Polynomial.derivative (Pt a) * Qt b
         else 0) = 0 := by
    intro m hm
    have h0 := congrArg shiftNegOne (caseOne_wronskian_slice_eq_zero hPn hQn hBr hm)
    rw [map_zero, map_sum] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a + b = m + 1
    · simp only [hab, ↓reduceIte, map_sub, map_mul, shiftNegOne_C, derivative_shiftNegOne, Pt, Qt, P, Q]
    · simp only [hab, ↓reduceIte, map_zero]
  have hW18 :
      Polynomial.C (7 : K) * Pt 7 * Polynomial.derivative (Qt 12) -
        Polynomial.C (12 : K) * Polynomial.derivative (Pt 7) * Qt 12 +
      (Polynomial.C (8 : K) * Pt 8 * Polynomial.derivative (Qt 11) -
        Polynomial.C (11 : K) * Polynomial.derivative (Pt 8) * Qt 11) = 0 := by
    have h := hW_shift 18 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num at h
    linear_combination h
  have hW17 :
      Polynomial.C (6 : K) * Pt 6 * Polynomial.derivative (Qt 12) -
        Polynomial.C (12 : K) * Polynomial.derivative (Pt 6) * Qt 12 +
      (Polynomial.C (7 : K) * Pt 7 * Polynomial.derivative (Qt 11) -
        Polynomial.C (11 : K) * Polynomial.derivative (Pt 7) * Qt 11) +
      (Polynomial.C (8 : K) * Pt 8 * Polynomial.derivative (Qt 10) -
        Polynomial.C (10 : K) * Polynomial.derivative (Pt 8) * Qt 10) = 0 := by
    have h := hW_shift 17 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num at h
    linear_combination h
  have hW16 :
      Polynomial.C (5 : K) * Pt 5 * Polynomial.derivative (Qt 12) -
        Polynomial.C (12 : K) * Polynomial.derivative (Pt 5) * Qt 12 +
      (Polynomial.C (6 : K) * Pt 6 * Polynomial.derivative (Qt 11) -
        Polynomial.C (11 : K) * Polynomial.derivative (Pt 6) * Qt 11) +
      (Polynomial.C (7 : K) * Pt 7 * Polynomial.derivative (Qt 10) -
        Polynomial.C (10 : K) * Polynomial.derivative (Pt 7) * Qt 10) +
      (Polynomial.C (8 : K) * Pt 8 * Polynomial.derivative (Qt 9) -
        Polynomial.C (9 : K) * Polynomial.derivative (Pt 8) * Qt 9) = 0 := by
    have h := hW_shift 16 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num at h
    linear_combination h
  have hW15 :
      Polynomial.C (4 : K) * Pt 4 * Polynomial.derivative (Qt 12) -
        Polynomial.C (12 : K) * Polynomial.derivative (Pt 4) * Qt 12 +
      (Polynomial.C (5 : K) * Pt 5 * Polynomial.derivative (Qt 11) -
        Polynomial.C (11 : K) * Polynomial.derivative (Pt 5) * Qt 11) +
      (Polynomial.C (6 : K) * Pt 6 * Polynomial.derivative (Qt 10) -
        Polynomial.C (10 : K) * Polynomial.derivative (Pt 6) * Qt 10) +
      (Polynomial.C (7 : K) * Pt 7 * Polynomial.derivative (Qt 9) -
        Polynomial.C (9 : K) * Polynomial.derivative (Pt 7) * Qt 9) +
      (Polynomial.C (8 : K) * Pt 8 * Polynomial.derivative (Qt 8) -
        Polynomial.C (8 : K) * Polynomial.derivative (Pt 8) * Qt 8) = 0 := by
    have h := hW_shift 15 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num at h
    linear_combination h
  -- Step 1: W18[1] => Qt 11[0] = 0
  have hQt11_c0 : (Qt 11).coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff 1) hW18
    simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
    simp only [mul_coeff_1, Polynomial.coeff_derivative,
      hPt8_c0, hPt8_c1, hPt8_c2, hQt12_c0, hQt12_c1, hQt12_c2] at h
    norm_num at h
    exact h
  -- Step 2: W18[2] => 2 * Qt 11[1] + 3 * Pt 7[0] = 0
  have hRel1 : 2 * (Qt 11).coeff 1 + 3 * (Pt 7).coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff 2) hW18
    simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
    simp only [mul_coeff_2, Polynomial.coeff_derivative,
      hPt8_c0, hPt8_c1, hPt8_c2, hQt12_c0, hQt12_c1, hQt12_c2, hQt12_c3, hQt11_c0] at h
    norm_num at h
    linear_combination -h / 7
  -- Step 3: W17[0] => Pt 7[0] * Qt 11[1] = 0 => Pt 7[0] = 0 and Qt 11[1] = 0
  have hPt7_c0 : (Pt 7).coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff 0) hW17
    simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
    simp only [mul_coeff_0, Polynomial.coeff_derivative,
      hPt8_c0, hPt8_c1, hQt12_c0, hQt12_c1, hQt11_c0] at h
    push_cast at h
    have hsq : ((Pt 7).coeff 0) ^ 2 = 0 := by
      linear_combination (-(2 : K) / 21) * h + ((1 : K) / 3) * (Pt 7).coeff 0 * hRel1
    exact sq_eq_zero_iff.mp hsq
  have hQt11_c1 : (Qt 11).coeff 1 = 0 := by
    linear_combination (hRel1 - 3 * hPt7_c0) / 2
  -- Step 4: W18[3] => 2 * Qt 11[2] + 3 * Pt 7[1] = 0
  have hRel2 : 2 * (Qt 11).coeff 2 + 3 * (Pt 7).coeff 1 = 0 := by
    have h := congrArg (fun p => p.coeff 3) hW18
    simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
    simp only [mul_coeff_3, Polynomial.coeff_derivative,
      hPt8_c0, hPt8_c1, hPt8_c2, hQt12_c0, hQt12_c1, hQt12_c2, hQt12_c3,
      hQt11_c0, hQt11_c1, hPt7_c0] at h
    norm_num at h
    linear_combination -h / 3
  -- Step 5: W17[1] => Qt 10[0] = 0
  have hQt10_c0 : (Qt 10).coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff 1) hW17
    simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
    simp only [mul_coeff_1, Polynomial.coeff_derivative,
      hPt8_c0, hPt8_c1, hPt8_c2, hQt12_c0, hQt12_c1, hQt12_c2,
      hQt11_c0, hQt11_c1, hPt7_c0] at h
    norm_num at h
    exact h
  -- Step 6: W17[2] => 8 * Qt 10[1] + 3 * (Pt 7[1])^2 + 12 * Pt 6[0] = 0
  have hRel3 : 8 * (Qt 10).coeff 1 + 3 * ((Pt 7).coeff 1) ^ 2 + 12 * (Pt 6).coeff 0 = 0 := by
    have h := congrArg (fun p => p.coeff 2) hW17
    simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
    simp only [mul_coeff_2, Polynomial.coeff_derivative,
      hPt8_c0, hPt8_c1, hPt8_c2, hQt12_c0, hQt12_c1, hQt12_c2, hQt12_c3,
      hQt11_c0, hQt11_c1, hPt7_c0, hQt10_c0] at h
    push_cast at h
    linear_combination (-(2 : K) / 3) * h + (Pt 7).coeff 1 * hRel2
  -- Step 7: W16[1] => 16 * Qt 9[0] - (Pt 7[1])^3 + 12 * Pt 6[0] * Pt 7[1] = 0
  have hRel4 :
      16 * (Qt 9).coeff 0 - ((Pt 7).coeff 1) ^ 3 + 12 * (Pt 6).coeff 0 * (Pt 7).coeff 1 = 0 := by
    have h := congrArg (fun p => p.coeff 1) hW16
    simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
    simp only [mul_coeff_1, Polynomial.coeff_derivative,
      hPt8_c0, hPt8_c1, hPt8_c2, hQt12_c0, hQt12_c1, hQt12_c2,
      hQt11_c0, hQt11_c1, hPt7_c0, hQt10_c0] at h
    push_cast at h
    linear_combination
      (-(8 : K) / 9) * h + (-(1 : K) / 3) * (Pt 7).coeff 1 * hRel3 +
        ((16 : K) / 3) * (Pt 6).coeff 0 * hRel2
  -- Step 8: W15[0] => (((Pt 7).coeff 1)^2 - 4 * (Pt 6).coeff 0)^2 = 0
  have hRad6 : 4 * (Pt 6).coeff 0 = ((Pt 7).coeff 1) ^ 2 := by
    have h := congrArg (fun p => p.coeff 0) hW15
    simp only [mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
    simp only [mul_coeff_0, Polynomial.coeff_derivative,
      hPt8_c0, hPt8_c1, hQt12_c0, hQt12_c1, hQt11_c0, hQt11_c1, hPt7_c0, hQt10_c0] at h
    push_cast at h
    have hsq : (((Pt 7).coeff 1) ^ 2 - 4 * (Pt 6).coeff 0) ^ 2 = 0 := by
      linear_combination
        (-(16 : K) / 9) * h - (Pt 7).coeff 1 * hRel4 + ((4 : K) / 3) * (Pt 6).coeff 0 * hRel3
    linear_combination -(sq_eq_zero_iff.mp hsq)
  -- Translate Qt 11[0] = Qt 11[1] = 0 and 4 * Pt 6[0] = (Pt 7[1])^2 into explicit coefficients!
  have hQ11_exp :
      Q 11 =
        Polynomial.C (coeffXY Qn 11 19) * Polynomial.X ^ 19 +
        Polynomial.C (coeffXY Qn 11 20) * Polynomial.X ^ 20 +
        Polynomial.C (coeffXY Qn 11 21) * Polynomial.X ^ 21 +
        Polynomial.C (coeffXY Qn 11 22) * Polynomial.X ^ 22 +
        Polynomial.C (coeffXY Qn 11 23) * Polynomial.X ^ 23 := by
    dsimp [Q, sliceX]
    have hlo : ∀ j < 19, coeffXY Qn 11 j = 0 := fun j hj =>
      coeffXY_eq_zero_of_not_mem hQn (by unfold inCaseOnePolygonQ; omega)
    have hhi : coeffXY Qn 11 24 = 0 :=
      coeffXY_eq_zero_of_not_mem hQn (by unfold inCaseOnePolygonQ; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega),
      hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega),
      hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega),
      hlo 12 (by omega), hlo 13 (by omega), hlo 14 (by omega), hlo 15 (by omega),
      hlo 16 (by omega), hlo 17 (by omega), hlo 18 (by omega), hhi]
    simp only [map_zero]
    ring
  have hP7_exp :
      P 7 =
        Polynomial.C (coeffXY Pn 7 12) * Polynomial.X ^ 12 +
        Polynomial.C (coeffXY Pn 7 13) * Polynomial.X ^ 13 +
        Polynomial.C (coeffXY Pn 7 14) * Polynomial.X ^ 14 +
        Polynomial.C (coeffXY Pn 7 15) * Polynomial.X ^ 15 := by
    dsimp [P, sliceX]
    have hlo : ∀ j < 12, coeffXY Pn 7 j = 0 := fun j hj =>
      coeffXY_eq_zero_of_not_mem hPn (by unfold inCaseOnePolygonP; omega)
    have hhi : coeffXY Pn 7 16 = 0 :=
      coeffXY_eq_zero_of_not_mem hPn (by unfold inCaseOnePolygonP; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega),
      hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega),
      hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), hhi]
    simp only [map_zero]
    ring
  have hP6_exp :
      P 6 =
        Polynomial.C (coeffXY Pn 6 10) * Polynomial.X ^ 10 +
        Polynomial.C (coeffXY Pn 6 11) * Polynomial.X ^ 11 +
        Polynomial.C (coeffXY Pn 6 12) * Polynomial.X ^ 12 +
        Polynomial.C (coeffXY Pn 6 13) * Polynomial.X ^ 13 +
        Polynomial.C (coeffXY Pn 6 14) * Polynomial.X ^ 14 := by
    dsimp [P, sliceX]
    have hlo : ∀ j < 10, coeffXY Pn 6 j = 0 := fun j hj =>
      coeffXY_eq_zero_of_not_mem hPn (by unfold inCaseOnePolygonP; omega)
    have hhi15 : coeffXY Pn 6 15 = 0 :=
      coeffXY_eq_zero_of_not_mem hPn (by unfold inCaseOnePolygonP; omega)
    have hhi16 : coeffXY Pn 6 16 = 0 :=
      coeffXY_eq_zero_of_not_mem hPn (by unfold inCaseOnePolygonP; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega),
      hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega),
      hlo 8 (by omega), hlo 9 (by omega), hhi15, hhi16]
    simp only [map_zero]
    ring
  have hQ11_ev0 :
      -coeffXY Qn 11 19 + coeffXY Qn 11 20 - coeffXY Qn 11 21 +
        coeffXY Qn 11 22 - coeffXY Qn 11 23 = 0 := by
    have h := hQt11_c0
    dsimp [Qt] at h
    rw [coeff_zero_shiftNegOne, hQ11_exp] at h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at h
    norm_num at h
    linear_combination h
  have hQ11_ev1 :
      19 * coeffXY Qn 11 19 - 20 * coeffXY Qn 11 20 + 21 * coeffXY Qn 11 21 -
        22 * coeffXY Qn 11 22 + 23 * coeffXY Qn 11 23 = 0 := by
    have h := hQt11_c1
    dsimp [Qt] at h
    rw [coeff_one_shiftNegOne, hQ11_exp] at h
    simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at h
    norm_num at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · linear_combination 23 * hQ11_ev0 + hQ11_ev1
  · dsimp [Pt] at hRad6
    rw [coeff_zero_shiftNegOne, coeff_one_shiftNegOne, hP6_exp, hP7_exp] at hRad6
    simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hRad6
    norm_num at hRad6
    linear_combination hRad6

end ShiftNegOneAndCascade

end TruthMines.JacobianConjecture
