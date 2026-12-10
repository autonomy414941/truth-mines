import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Algebraic-to-Boolean Quotient-Ring and Multilinearization Barrier (`VP ≠ VNP` vs. Boolean Circuits)

Following the November 2026 separation `VNP ⊄ overline(VP)` over all fields (`hexagon:2611.00954v1`),
this module formalizes the exact algebraic obstructions preventing formal-polynomial circuit lower
bounds over `𝔽₂` from transferring directly to Boolean circuit lower bounds (`NP ⊄ P/poly`):

1. **Characteristic-Two Permanent–Determinant Collapse (`permanent_eq_det_of_two_eq_zero`,
   `permanent_eq_det_zmod_two`, `permanent_eq_det_mvPolynomial_zmod_two`)**:
   Over every commutative ring `R` with `(2 : R) = 0`—in particular both `ZMod 2` and the formal
   multivariate polynomial ring `MvPolynomial σ (ZMod 2)`—`M.permanent = M.det` identically.

2. **Boolean Vanishing Ideal Invariance, Canonical Multilinear Representation, and Unbounded
   Coset Syntactic Degree (`evalBool_booleanIdealGen`, `evalBool_multilinearInterpolant`,
   `exists_same_evalBool_totalDegree_gt`)**:
   Every Boolean function `f : (Fin n → ZMod 2) → ZMod 2` admits an explicit multilinear polynomial
   representative, yet its equivalence class modulo `(X_i^2 - X_i)` contains formal polynomials over
   `ZMod 2` of arbitrarily large syntactic total degree, destroying homogenization without syntactic
   degree control.

3. **Full Exponential Bipartite Evaluation Rank from Linear Factors
   (`bipartiteEqualityMatrix_eq_one`, `bipartiteEqualityMatrix_det_eq_one`)**:
   The `m`-factor equality product `∏ i : Fin m, (1 + x_i + y_i)` over `ZMod 2` uses only `m`
   linear factors, yet its `2^m × 2^m` bipartite evaluation matrix on `(Fin m → ZMod 2)` is the
   identity matrix (`det = 1`, full rank `2^m`), proving that any quotient-invariant matrix-rank
   complexity measure across a variable bipartition saturates at `2^m` on linear-size formulas.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.PvsNPBarriers

/-! ## Section 1: Characteristic-Two Permanent–Determinant Collapse -/

/-- In any ring `R` where `(2 : R) = 0`, negation is the identity (`-a = a`). -/
theorem neg_eq_self_of_two_eq_zero {R : Type*} [Ring R] (hTwo : (2 : R) = 0) (a : R) :
    -a = a := by
  have hDouble : a + a = 0 := by
    calc
      a + a = (2 : R) * a := (two_mul a).symm
      _ = 0 := by rw [hTwo, zero_mul]
  calc
    -a = -a + 0 := (add_zero (-a)).symm
    _ = -a + (a + a) := by rw [hDouble]
    _ = (-a + a) + a := (add_assoc (-a) a a).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a

/-- Every integer unit (`1` or `-1`) coerces to `1` in any ring `R` with `(2 : R) = 0`. -/
theorem intUnits_cast_eq_one_of_two_eq_zero {R : Type*} [Ring R] (hTwo : (2 : R) = 0) (u : ℤˣ) :
    ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa using neg_eq_self_of_two_eq_zero hTwo (1 : R)

/-- Over every commutative ring `R` with `(2 : R) = 0`, the permanent of any square matrix equals
its determinant. -/
theorem permanent_eq_det_of_two_eq_zero {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (hTwo : (2 : R) = 0) (M : Matrix n n R) :
    M.permanent = M.det := by
  rw [Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hSign : ((Equiv.Perm.sign σ : ℤ) : R) = 1 :=
    intUnits_cast_eq_one_of_two_eq_zero hTwo (Equiv.Perm.sign σ)
  rw [Units.smul_def, zsmul_eq_mul, hSign, one_mul]

/-- Permanent equals determinant over `ZMod 2`. -/
theorem permanent_eq_det_zmod_two {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (ZMod 2)) :
    M.permanent = M.det :=
  permanent_eq_det_of_two_eq_zero (by decide) M

/-- Permanent equals determinant over the formal multivariate polynomial ring
`MvPolynomial σ (ZMod 2)`. -/
theorem permanent_eq_det_mvPolynomial_zmod_two {n σ : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (ZMod 2))) :
    M.permanent = M.det := by
  refine permanent_eq_det_of_two_eq_zero ?_ M
  change MvPolynomial.C (2 : ZMod 2) = 0
  have hTwo : (2 : ZMod 2) = 0 := by decide
  rw [hTwo, map_zero]

/-! ## Section 2: Boolean Ideal Collapse, Multilinear Interpolation, and Unbounded Coset Degree -/

/-- Boolean hypercube evaluation of a formal polynomial `P : MvPolynomial σ (ZMod 2)`. -/
noncomputable def evalBool {σ : Type*} (P : MvPolynomial σ (ZMod 2)) (x : σ → ZMod 2) : ZMod 2 :=
  MvPolynomial.eval x P

/-- Every element `a : ZMod 2` satisfies `a ^ 2 = a`. -/
theorem zmod_two_sq_eq_self (a : ZMod 2) : a ^ 2 = a := by
  match a with
  | 0 => decide
  | 1 => decide

/-- Every positive power `a ^ (k + 1)` in `ZMod 2` equals `a`. -/
theorem zmod_two_pow_succ_eq_self (a : ZMod 2) (k : ℕ) : a ^ (k + 1) = a := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    simpa [sq] using zmod_two_sq_eq_self a

/-- Generator `X_i^2 - X_i` of the Boolean vanishing ideal over `ZMod 2`. -/
noncomputable def booleanIdealGen {σ : Type*} (i : σ) : MvPolynomial σ (ZMod 2) :=
  MvPolynomial.X i ^ 2 - MvPolynomial.X i

/-- Every Boolean ideal generator vanishes identically on `(σ → ZMod 2)`. -/
theorem evalBool_booleanIdealGen {σ : Type*} (i : σ) (x : σ → ZMod 2) :
    evalBool (booleanIdealGen i) x = 0 := by
  simp [evalBool, booleanIdealGen, zmod_two_sq_eq_self (x i)]

/-- Adding any polynomial combination `∑ i, Q_i * (X_i^2 - X_i)` in the Boolean vanishing ideal
leaves the induced Boolean function on `(σ → ZMod 2)` completely unchanged. -/
theorem evalBool_add_idealCombination {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ (ZMod 2)) (Q : σ → MvPolynomial σ (ZMod 2)) :
    evalBool (P + ∑ i : σ, Q i * booleanIdealGen i) = evalBool P := by
  funext x
  simp only [evalBool, map_add, map_sum, map_mul]
  have hVanish : (∑ i : σ, MvPolynomial.eval x (Q i) *
      MvPolynomial.eval x (booleanIdealGen i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hGen : MvPolynomial.eval x (booleanIdealGen i) = 0 := evalBool_booleanIdealGen i x
    rw [hGen, mul_zero]
  rw [hVanish, add_zero]

lemma one_add_eq_one_iff_zmod_two (a b : ZMod 2) :
    1 + a + b = 1 ↔ a = b := by
  match a, b with
  | 0, 0 => decide
  | 0, 1 => decide
  | 1, 0 => decide
  | 1, 1 => decide

lemma one_add_eq_zero_of_ne_zmod_two {a b : ZMod 2} (hNe : a ≠ b) :
    1 + a + b = 0 := by
  match a, b with
  | 0, 0 => exact absurd rfl hNe
  | 0, 1 => decide
  | 1, 0 => decide
  | 1, 1 => exact absurd rfl hNe

/-- Point-indicator multilinear polynomial `∏ i, (1 + C (a i) + X i)` for `a : Fin n → ZMod 2`. -/
noncomputable def pointIndicatorPoly {n : ℕ} (a : Fin n → ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) :=
  ∏ i : Fin n, (1 + MvPolynomial.C (a i) + MvPolynomial.X i)

theorem evalBool_pointIndicatorPoly {n : ℕ} (a x : Fin n → ZMod 2) :
    evalBool (pointIndicatorPoly a) x = if x = a then 1 else 0 := by
  simp only [evalBool, pointIndicatorPoly, map_prod, map_add, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  by_cases hEq : x = a
  · subst hEq
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    exact (one_add_eq_one_iff_zmod_two (x i) (x i)).mpr rfl
  · simp only [hEq, ↓reduceIte]
    have hDiff : ∃ i : Fin n, a i ≠ x i := by
      by_contra hAll
      push Not at hAll
      exact hEq (funext fun i => (hAll i).symm)
    rcases hDiff with ⟨i₀, hNe⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (one_add_eq_zero_of_ne_zmod_two hNe)

/-- Canonical multilinear polynomial interpolating `f : (Fin n → ZMod 2) → ZMod 2`. -/
noncomputable def multilinearInterpolant {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) :=
  ∑ a : (Fin n → ZMod 2), MvPolynomial.C (f a) * pointIndicatorPoly a

/-- Every Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is realized on `(Fin n → ZMod 2)` by
`multilinearInterpolant f`. -/
theorem evalBool_multilinearInterpolant {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    evalBool (multilinearInterpolant f) = f := by
  funext x
  have hEval : evalBool (multilinearInterpolant f) x =
      ∑ a : (Fin n → ZMod 2), f a * evalBool (pointIndicatorPoly a) x := by
    simp [evalBool, multilinearInterpolant]
  rw [hEval]
  simp [evalBool_pointIndicatorPoly]

/-- Unbounded Coset Degree Obstruction: for any `n ≥ 1`, any polynomial
`P : MvPolynomial (Fin (n + 1)) (ZMod 2)`, and any degree threshold `d : ℕ`, there exists a formal
polynomial `Q` inducing the exact same Boolean function (`evalBool Q = evalBool P`) whose
total degree strictly exceeds `d`. -/
theorem exists_same_evalBool_totalDegree_gt {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) (ZMod 2)) (d : ℕ) :
    ∃ Q : MvPolynomial (Fin (n + 1)) (ZMod 2),
      evalBool Q = evalBool P ∧ d < Q.totalDegree := by
  let k : ℕ := max P.totalDegree d + 1
  let X0 : MvPolynomial (Fin (n + 1)) (ZMod 2) := MvPolynomial.X 0
  let Q : MvPolynomial (Fin (n + 1)) (ZMod 2) := (P + X0) + X0 ^ (k + 1)
  refine ⟨Q, ?_, ?_⟩
  · funext x
    have hCancel : x 0 + x 0 = 0 := by
      match x 0 with
      | 0 => decide
      | 1 => decide
    simp only [Q, X0, evalBool, map_add, map_pow, MvPolynomial.eval_X,
      zmod_two_pow_succ_eq_self (x 0) k, add_assoc, hCancel, add_zero]
  · have hDegX0 : X0.totalDegree = 1 := MvPolynomial.totalDegree_X 0
    have hDegPow : (X0 ^ (k + 1)).totalDegree = k + 1 := MvPolynomial.totalDegree_X_pow 0 (k + 1)
    have hLeftLe : (P + X0).totalDegree ≤ max P.totalDegree 1 := by
      simpa [hDegX0] using MvPolynomial.totalDegree_add P X0
    have hLt : (P + X0).totalDegree < (X0 ^ (k + 1)).totalDegree := by
      rw [hDegPow]
      have hMaxLt : max P.totalDegree 1 < k + 1 := by
        dsimp only [k]
        omega
      exact lt_of_le_of_lt hLeftLe hMaxLt
    have hEqDeg : Q.totalDegree = k + 1 := by
      dsimp only [Q]
      rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hLt, hDegPow]
    rw [hEqDeg]
    dsimp only [k]
    omega

/-! ## Section 3: Full Exponential Bipartite Evaluation Rank from Linear Factors -/

/-- Linear-size `m`-factor Boolean equality product `∏ i, (1 + x i + y i)` over `ZMod 2`. -/
def bipartiteEqualityProd (m : ℕ) (x y : Fin m → ZMod 2) : ZMod 2 :=
  ∏ i : Fin m, (1 + x i + y i)

/-- Bipartite `2^m × 2^m` evaluation matrix of `bipartiteEqualityProd m`. -/
def bipartiteEqualityMatrix (m : ℕ) :
    Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) (ZMod 2) :=
  Matrix.of (bipartiteEqualityProd m)

/-- The `2^m × 2^m` bipartite evaluation matrix of the `m`-factor product `∏ i, (1 + x i + y i)`
is the `2^m × 2^m` identity matrix over `ZMod 2`. -/
theorem bipartiteEqualityMatrix_eq_one (m : ℕ) :
    bipartiteEqualityMatrix m = 1 := by
  ext x y
  simp only [bipartiteEqualityMatrix, Matrix.of_apply, bipartiteEqualityProd, Matrix.one_apply]
  by_cases hEq : x = y
  · subst hEq
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    exact (one_add_eq_one_iff_zmod_two (x i) (x i)).mpr rfl
  · simp only [hEq, ↓reduceIte]
    have hDiff : ∃ i : Fin m, x i ≠ y i := by
      by_contra hAll
      push Not at hAll
      exact hEq (funext hAll)
    rcases hDiff with ⟨i₀, hNe⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (one_add_eq_zero_of_ne_zmod_two hNe)

/-- The `2^m × 2^m` bipartite evaluation matrix of `bipartiteEqualityProd m` has determinant `1`
(hence full rank `2^m`, despite requiring only `m` linear factors). -/
theorem bipartiteEqualityMatrix_det_eq_one (m : ℕ) :
    (bipartiteEqualityMatrix m).det = 1 := by
  rw [bipartiteEqualityMatrix_eq_one, Matrix.det_one]

end TruthMines.PvsNPBarriers
