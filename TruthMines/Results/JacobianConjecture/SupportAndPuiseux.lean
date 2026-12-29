module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Defs


/-!
# Vertex Forcing, Right-Edge Factorization, and `(8, 28)` Laurent-Series Obstructions

Unconditional structural theorems for the `(8, 28)` / degree-`(72, 108)` reduced configurations of
Guccione, Guccione, Horruitiner, and Valqui (`arXiv:2204.14178`, Proposition 4.3):

1. `coeff_x_sq_jacobianBracket_caseOne`: over any commutative ring `R`, for any polynomials `P, Q`
   supported in the Case 1 pentagons (and hence also in the Case 2 quadrilaterals), the `x^2`
   coefficient of `[P, Q]` is identically `coeffXY P 1 0 * coeffXY Q 2 1`. Consequently,
   `[P, Q] = κ x^2` (`κ ≠ 0`) unconditionally forces `(1, 0) ∈ supp(P)` and `(2, 1) ∈ supp(Q)`.
2. `degenerate_subpolygon_witness`: `(P, Q) = (x, x^2 y)` lies inside the Case 2 polygons and
   satisfies `[P, Q] = x^2`, proving sharpness and strict necessity of the upper-right vertex
   condition `(8, 14) ∈ supp(P)`.
3. `rightEdge_square_cube_factorization`: over any characteristic-zero field `K`, the `(1, 0)`-
   homogeneous right-edge commutation equation `2 u v' = 3 u' v` on `(8, 14)..(8, 16)` and
   `(12, 21)..(12, 24)` forces `u(y) = u_2 (y + α)^2` and `v(y) = v_3 (y + α)^3` with `α ≠ 0`.
4. `puiseux_tail_ode_iff`, `puiseuxQuartic_isCoprime_derivative`, and
   `puiseux_d_series_divisibility_obstruction`: the Section-5-type `(8, 28)` Laurent square-root
   differential-ring tail ODE `8 C_4 f_1' - 14 C_4' f_1 = C_4^2` for `C_4(y) = y^7 (y + 1)` has a
   unique polynomial solution `f_1(y)` whose quartic factor
   `2048 y^4 - 512 y^3 + 320 y^2 - 240 y + 195` is separable via its first-order ODE Bézout
   identity, and the polynomialized `D`-series satisfies
   `2 (W + d_3 L) = d_{-1} (d_2 d_{-1}^2 + 3 d_3 d_{-1} d_{-2} + 3 d_{-1} d_{-3} + 3 d_{-2}^2)`
   over every commutative ring.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

/-! ### Part 1: Unconditional vertex forcing and sub-polygon sharpness -/

section VertexForcing

open MvPolynomial

variable {R : Type*} [CommRing R]

private theorem fin2_finsupp_eq_xyExp (u : Fin 2 →₀ ℕ) :
    u = xyExp (u 0) (u 1) := by
  ext k
  fin_cases k <;> simp [xyExp]

private theorem xyExp_add_single_zero (i j : ℕ) :
    xyExp i j + Finsupp.single (0 : Fin 2) 1 = xyExp (i + 1) j := by
  ext k
  fin_cases k <;> simp [xyExp]

private theorem xyExp_add_single_one (i j : ℕ) :
    xyExp i j + Finsupp.single (1 : Fin 2) 1 = xyExp i (j + 1) := by
  ext k
  fin_cases k <;> simp [xyExp]

/-- Over any commutative ring `R`, for any `P, Q` supported in the Case 1 pentagons of
`arXiv:2204.14178`, Proposition 4.3, the coefficient of `x^2` in `[P, Q]` is identically
`coeffXY P 1 0 * coeffXY Q 2 1`. -/
theorem coeff_x_sq_jacobianBracket_caseOne {P Q : MvPolynomial (Fin 2) R}
    (hP : SupportedIn inCaseOnePolygonP P) (hQ : SupportedIn inCaseOnePolygonQ Q) :
    coeffXY (jacobianBracket P Q) 2 0 = coeffXY P 1 0 * coeffXY Q 2 1 := by
  classical
  unfold coeffXY jacobianBracket
  rw [coeff_sub, coeff_mul, coeff_mul]
  have hsecond :
      ∑ x ∈ Finset.antidiagonal (xyExp 2 0),
        (pderiv (1 : Fin 2) P).coeff x.1 * (pderiv (0 : Fin 2) Q).coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hx2_one : x.2 1 = 0 := by
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
      simp only [Finsupp.coe_add, Pi.add_apply, xyExp_one] at h1
      omega
    have hx2_eq : x.2 = xyExp (x.2 0) 0 := by
      nth_rw 1 [fin2_finsupp_eq_xyExp x.2]
      rw [hx2_one]
    rw [hx2_eq]
    have hq_pd : (pderiv (0 : Fin 2) Q).coeff (xyExp (x.2 0) 0) = 0 := by
      rw [coeff_pderiv, xyExp_add_single_zero, xyExp_zero]
      have hnot : ¬ inCaseOnePolygonQ (x.2 0 + 1) 0 := by
        unfold inCaseOnePolygonQ
        omega
      have hq0 : coeffXY Q (x.2 0 + 1) 0 = 0 := coeffXY_eq_zero_of_not_mem hQ hnot
      unfold coeffXY at hq0
      rw [hq0, zero_mul]
    rw [hq_pd, mul_zero]
  have hfirst :
      ∑ x ∈ Finset.antidiagonal (xyExp 2 0),
        (pderiv (0 : Fin 2) P).coeff x.1 * (pderiv (1 : Fin 2) Q).coeff x.2 =
      coeffXY P 1 0 * coeffXY Q 2 1 := by
    rw [Finset.sum_eq_single ((0 : Fin 2 →₀ ℕ), xyExp 2 0)]
    · change (pderiv (0 : Fin 2) P).coeff (0 : Fin 2 →₀ ℕ) *
        (pderiv (1 : Fin 2) Q).coeff (xyExp 2 0) = coeffXY P 1 0 * coeffXY Q 2 1
      rw [← xyExp_zero_zero, coeff_pderiv, xyExp_add_single_zero, xyExp_zero,
          coeff_pderiv, xyExp_add_single_one, xyExp_one]
      unfold coeffXY
      simp
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      have hx1_one : x.1 1 = 0 := by
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
        simp only [Finsupp.coe_add, Pi.add_apply, xyExp_one] at h1
        omega
      have hx1_pos : 1 ≤ x.1 0 := by
        by_contra h0
        have hx1_zero : x.1 0 = 0 := by omega
        have hx1_eq0 : x.1 = 0 := by
          nth_rw 1 [fin2_finsupp_eq_xyExp x.1]
          rw [hx1_zero, hx1_one, xyExp_zero_zero]
        have hx2_eq : x.2 = xyExp 2 0 := by
          rw [hx1_eq0, zero_add] at hx
          exact hx
        exact hne (Prod.ext hx1_eq0 hx2_eq)
      have hx1_eq : x.1 = xyExp (x.1 0) 0 := by
        nth_rw 1 [fin2_finsupp_eq_xyExp x.1]
        rw [hx1_one]
      rw [hx1_eq]
      have hp_pd : (pderiv (0 : Fin 2) P).coeff (xyExp (x.1 0) 0) = 0 := by
        rw [coeff_pderiv, xyExp_add_single_zero, xyExp_zero]
        have hnot : ¬ inCaseOnePolygonP (x.1 0 + 1) 0 := by
          unfold inCaseOnePolygonP
          omega
        have hp0 : coeffXY P (x.1 0 + 1) 0 = 0 := coeffXY_eq_zero_of_not_mem hP hnot
        unfold coeffXY at hp0
        rw [hp0, zero_mul]
      rw [hp_pd, zero_mul]
    · intro hnotmem
      exfalso
      apply hnotmem
      rw [Finset.mem_antidiagonal, zero_add]
  unfold coeffXY at hfirst
  rw [hfirst, hsecond, sub_zero]

theorem coeff_x_sq_jacobianBracket_caseTwo {P Q : MvPolynomial (Fin 2) R}
    (hP : SupportedIn inCaseTwoPolygonP P) (hQ : SupportedIn inCaseTwoPolygonQ Q) :
    coeffXY (jacobianBracket P Q) 2 0 = coeffXY P 1 0 * coeffXY Q 2 1 :=
  coeff_x_sq_jacobianBracket_caseOne
    (supportedIn_caseOneP_of_caseTwoP hP) (supportedIn_caseOneQ_of_caseTwoQ hQ)

private theorem single_zero_eq_xyExp :
    Finsupp.single (0 : Fin 2) (1 : ℕ) = xyExp 1 0 := by
  ext k
  fin_cases k <;> simp [xyExp]

private theorem single_one_eq_xyExp :
    Finsupp.single (1 : Fin 2) (1 : ℕ) = xyExp 0 1 := by
  ext k
  fin_cases k <;> simp [xyExp]

private theorem X_zero_eq_monomial :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = monomial (xyExp 1 0) 1 := by
  rw [X, single_zero_eq_xyExp]

private theorem X_one_eq_monomial :
    (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = monomial (xyExp 0 1) 1 := by
  rw [X, single_one_eq_xyExp]

private theorem coeffXY_X_zero_sq (c : R) :
    coeffXY (C c * (X (0 : Fin 2)) ^ 2) 2 0 = c := by
  unfold coeffXY
  have hX2 : (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ 2 = monomial (xyExp 2 0) 1 := by
    rw [sq, X_zero_eq_monomial, monomial_mul_monomial, xyExp_add, one_mul]
  rw [hX2, coeff_C_mul, coeff_monomial]
  simp

/-- In Case 1 of GGHV Proposition 4.3, `[P, Q] = κ x^2` with `κ ≠ 0` unconditionally forces both
lower vertices `(1, 0) ∈ supp(P)` and `(2, 1) ∈ supp(Q)`. -/
theorem support_one_zero_and_two_one_forced_caseOne {P Q : MvPolynomial (Fin 2) R} {κ : R}
    (hP : SupportedIn inCaseOnePolygonP P) (hQ : SupportedIn inCaseOnePolygonQ Q)
    (hJB : jacobianBracket P Q = C κ * (X (0 : Fin 2)) ^ 2) (hκ : κ ≠ 0) :
    xyExp 1 0 ∈ P.support ∧ xyExp 2 1 ∈ Q.support := by
  have hprod : coeffXY P 1 0 * coeffXY Q 2 1 = κ := by
    rw [← coeff_x_sq_jacobianBracket_caseOne hP hQ, hJB, coeffXY_X_zero_sq]
  refine ⟨mem_support_iff.mpr ?_, mem_support_iff.mpr ?_⟩
  · intro hp0
    apply hκ
    rw [← hprod]
    unfold coeffXY
    rw [hp0, zero_mul]
  · intro hq0
    apply hκ
    rw [← hprod]
    unfold coeffXY
    rw [hq0, mul_zero]

/-- In Case 2 of GGHV Proposition 4.3, `[P, Q] = κ x^2` with `κ ≠ 0` unconditionally forces both
lower vertices `(1, 0) ∈ supp(P)` and `(2, 1) ∈ supp(Q)`. -/
theorem support_one_zero_and_two_one_forced_caseTwo {P Q : MvPolynomial (Fin 2) R} {κ : R}
    (hP : SupportedIn inCaseTwoPolygonP P) (hQ : SupportedIn inCaseTwoPolygonQ Q)
    (hJB : jacobianBracket P Q = C κ * (X (0 : Fin 2)) ^ 2) (hκ : κ ≠ 0) :
    xyExp 1 0 ∈ P.support ∧ xyExp 2 1 ∈ Q.support :=
  support_one_zero_and_two_one_forced_caseOne
    (supportedIn_caseOneP_of_caseTwoP hP) (supportedIn_caseOneQ_of_caseTwoQ hQ) hJB hκ

/-- Sharpness of the upper-right vertex hypothesis `(8, 14) ∈ supp(P)` in GGHV Proposition 4.3:
the degenerate sub-polygon pair `(P, Q) = (x, x^2 y)` is supported in `inCaseTwoPolygonP` and
`inCaseTwoPolygonQ` (hence also in the Case 1 polygons) and satisfies `[P, Q] = x^2`. -/
theorem degenerate_subpolygon_witness [Nontrivial R] :
    SupportedIn inCaseTwoPolygonP (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ∧
    SupportedIn inCaseTwoPolygonQ ((X (0 : Fin 2)) ^ 2 * X (1 : Fin 2) : MvPolynomial (Fin 2) R) ∧
    jacobianBracket (X (0 : Fin 2) : MvPolynomial (Fin 2) R)
      ((X (0 : Fin 2)) ^ 2 * X (1 : Fin 2)) = (X (0 : Fin 2)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [X_zero_eq_monomial, mem_support_iff, coeff_monomial] at hd
    have hd_eq : d = xyExp 1 0 := by
      by_contra hne
      have h0 : (if xyExp 1 0 = d then (1 : R) else 0) = 0 := by simp [Ne.symm hne]
      exact hd h0
    rw [hd_eq, xyExp_zero, xyExp_one]
    unfold inCaseTwoPolygonP
    omega
  · intro d hd
    have hQ : ((X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ 2 * X (1 : Fin 2)) =
        monomial (xyExp 2 1) 1 := by
      rw [sq, X_zero_eq_monomial, X_one_eq_monomial, monomial_mul_monomial, monomial_mul_monomial,
          xyExp_add, xyExp_add, one_mul, one_mul]
    rw [hQ, mem_support_iff, coeff_monomial] at hd
    have hd_eq : d = xyExp 2 1 := by
      by_contra hne
      have h0 : (if xyExp 2 1 = d then (1 : R) else 0) = 0 := by simp [Ne.symm hne]
      exact hd h0
    rw [hd_eq, xyExp_zero, xyExp_one]
    unfold inCaseTwoPolygonQ
    omega
  · unfold jacobianBracket
    simp [sq, pderiv_X]

end VertexForcing

/-! ### Part 2: Right-edge `(1, 0)`-commutation square-cube factorization -/

section RightEdgeFactorization

open Polynomial

private theorem deriv_X_pow_succ {R : Type*} [CommRing R] :
    ∀ n : ℕ, derivative ((X : Polynomial R) ^ (n + 1)) = ((n + 1 : ℕ) : Polynomial R) * X ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, derivative_mul, deriv_X_pow_succ n, derivative_X]
      push_cast
      ring

/-- On the right vertical edges `(8, 14)..(8, 16)` of `N(P)` and `(12, 21)..(12, 24)` of `N(Q)`,
writing `P_8(y) = y^14 u(y)` and `Q_12(y) = y^21 v(y)` reduces `[P_8(y) x^8, Q_12(y) x^12] = 0`
to `2 u v' = 3 u' v`. Over any characteristic-zero field `K`, if `u_0 ≠ 0` (i.e. `(8, 14) ∈ supp P`),
`u_2 ≠ 0` (i.e. `(8, 16) ∈ supp P`), and `v ≠ 0` (i.e. `deg_x Q = 12`), then `u` and `v` share a
unique nonzero root `-α` of multiplicities `2` and `3`:
`u(y) = u_2 (y + α)^2` and `v(y) = v_3 (y + α)^3` with `α ≠ 0`, `v_0 ≠ 0`, and `v_3 ≠ 0`. -/
theorem rightEdge_square_cube_factorization {K : Type*} [Field K] [CharZero K]
    {u₀ u₁ u₂ v₀ v₁ v₂ v₃ : K}
    (hu₀ : u₀ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hv : (C v₀ + C v₁ * X + C v₂ * X ^ 2 + C v₃ * X ^ 3 : Polynomial K) ≠ 0)
    (hcomm :
      2 * (C u₀ + C u₁ * X + C u₂ * X ^ 2 : Polynomial K) *
        derivative (C v₀ + C v₁ * X + C v₂ * X ^ 2 + C v₃ * X ^ 3) =
      3 * derivative (C u₀ + C u₁ * X + C u₂ * X ^ 2) *
        (C v₀ + C v₁ * X + C v₂ * X ^ 2 + C v₃ * X ^ 3)) :
    v₀ ≠ 0 ∧ v₃ ≠ 0 ∧
      ∃ α : K, α ≠ 0 ∧
        (C u₀ + C u₁ * X + C u₂ * X ^ 2 : Polynomial K) = C u₂ * (X + C α) ^ 2 ∧
        (C v₀ + C v₁ * X + C v₂ * X ^ 2 + C v₃ * X ^ 3 : Polynomial K) =
          C v₃ * (X + C α) ^ 3 := by
  have hderiv_u :
      derivative (C u₀ + C u₁ * X + C u₂ * X ^ 2 : Polynomial K) =
        C u₁ + C (2 * u₂) * X := by
    simp only [map_add, derivative_C, derivative_mul, derivative_X, deriv_X_pow_succ 1, map_mul,
      map_ofNat]
    ring
  have hderiv_v :
      derivative (C v₀ + C v₁ * X + C v₂ * X ^ 2 + C v₃ * X ^ 3 : Polynomial K) =
        C v₁ + C (2 * v₂) * X + C (3 * v₃) * X ^ 2 := by
    simp only [map_add, derivative_C, derivative_mul, derivative_X, deriv_X_pow_succ 1,
      deriv_X_pow_succ 2, map_mul, map_ofNat]
    ring
  rw [hderiv_u, hderiv_v] at hcomm
  have hLHS :
      2 * (C u₀ + C u₁ * X + C u₂ * X ^ 2 : Polynomial K) *
        (C v₁ + C (2 * v₂) * X + C (3 * v₃) * X ^ 2) =
      C (2 * u₀ * v₁) + C (4 * u₀ * v₂ + 2 * u₁ * v₁) * X +
      C (6 * u₀ * v₃ + 4 * u₁ * v₂ + 2 * u₂ * v₁) * X ^ 2 +
      C (6 * u₁ * v₃ + 4 * u₂ * v₂) * X ^ 3 + C (6 * u₂ * v₃) * X ^ 4 := by
    simp only [map_add, map_mul, map_ofNat]
    ring
  have hRHS :
      3 * (C u₁ + C (2 * u₂) * X : Polynomial K) *
        (C v₀ + C v₁ * X + C v₂ * X ^ 2 + C v₃ * X ^ 3) =
      C (3 * u₁ * v₀) + C (3 * u₁ * v₁ + 6 * u₂ * v₀) * X +
      C (3 * u₁ * v₂ + 6 * u₂ * v₁) * X ^ 2 +
      C (3 * u₁ * v₃ + 6 * u₂ * v₂) * X ^ 3 + C (6 * u₂ * v₃) * X ^ 4 := by
    simp only [map_add, map_mul, map_ofNat]
    ring
  rw [hLHS, hRHS] at hcomm
  have hc0 : 2 * u₀ * v₁ = 3 * u₁ * v₀ := by
    have h := congrArg (fun p : Polynomial K => p.coeff 0) hcomm
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at h
    norm_num at h
    linear_combination h
  have hc1 : 4 * u₀ * v₂ + 2 * u₁ * v₁ = 3 * u₁ * v₁ + 6 * u₂ * v₀ := by
    have h := congrArg (fun p : Polynomial K => p.coeff 1) hcomm
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at h
    norm_num at h
    linear_combination h
  have hc2 : 6 * u₀ * v₃ + 4 * u₁ * v₂ + 2 * u₂ * v₁ = 3 * u₁ * v₂ + 6 * u₂ * v₁ := by
    have h := congrArg (fun p : Polynomial K => p.coeff 2) hcomm
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at h
    norm_num at h
    linear_combination h
  have hc3 : 6 * u₁ * v₃ + 4 * u₂ * v₂ = 3 * u₁ * v₃ + 6 * u₂ * v₂ := by
    have h := congrArg (fun p : Polynomial K => p.coeff 3) hcomm
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at h
    norm_num at h
    linear_combination h
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have hv₁ : v₁ = 0 := by
      have : 2 * u₀ * v₁ = 0 := by rw [hc0, h0, mul_zero]
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hu₀)
    have hv₂ : v₂ = 0 := by
      have : 4 * u₀ * v₂ = 0 := by linear_combination hc1 + u₁ * hv₁ + 6 * u₂ * h0
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hu₀)
    have hv₃ : v₃ = 0 := by
      have : 6 * u₀ * v₃ = 0 := by linear_combination hc2 - u₁ * hv₂ + 4 * u₂ * hv₁
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hu₀)
    apply hv
    simp [h0, hv₁, hv₂, hv₃]
  have hv₃ : v₃ ≠ 0 := by
    intro h3
    have hv₂ : v₂ = 0 := by
      have : 2 * u₂ * v₂ = 0 := by linear_combination -hc3 + 3 * u₁ * h3
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hu₂)
    have hv₁ : v₁ = 0 := by
      have : 4 * u₂ * v₁ = 0 := by linear_combination -hc2 + 6 * u₀ * h3 + u₁ * hv₂
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hu₂)
    have hv₀_eq : v₀ = 0 := by
      have : 6 * u₂ * v₀ = 0 := by linear_combination -hc1 + 4 * u₀ * hv₂ - u₁ * hv₁
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hu₂)
    exact hv₀ hv₀_eq
  have hdisc : -3 * (u₁ ^ 2 - 4 * u₀ * u₂) ^ 2 * v₀ = 0 := by
    linear_combination
      (u₁ ^ 3 - 12 * u₀ * u₁ * u₂) * hc0 +
      (2 * u₀ * u₁ ^ 2 + 8 * u₀ ^ 2 * u₂) * hc1 +
      (-8 * u₀ ^ 2 * u₁) * hc2 +
      (16 * u₀ ^ 3) * hc3
  have hu1_sq : u₁ ^ 2 = 4 * u₀ * u₂ := by
    have hsq0 : (u₁ ^ 2 - 4 * u₀ * u₂) ^ 2 = 0 := by
      have h1 := (mul_eq_zero.mp hdisc).resolve_right hv₀
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    linear_combination sq_eq_zero_iff.mp hsq0
  refine ⟨hv₀, hv₃, u₁ / (2 * u₂), ?_, ?_, ?_⟩
  · intro hα0
    have hu1_zero : u₁ = 0 :=
      (div_eq_zero_iff.mp hα0).resolve_right (mul_ne_zero two_ne_zero hu₂)
    rw [hu1_zero, zero_pow two_ne_zero] at hu1_sq
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu₀) hu₂ hu1_sq.symm
  · set α := u₁ / (2 * u₂)
    have hu0_eq : u₀ = u₂ * α ^ 2 := by
      dsimp [α]
      field_simp [hu₂]
      linear_combination -hu1_sq
    have hu1_eq : u₁ = 2 * u₂ * α := by
      dsimp [α]
      field_simp [hu₂]
    rw [hu0_eq, hu1_eq]
    simp only [map_mul, map_ofNat, map_pow]
    ring
  · set α := u₁ / (2 * u₂)
    have hα : α ≠ 0 := by
      intro hα0
      have hu1_zero : u₁ = 0 :=
        (div_eq_zero_iff.mp hα0).resolve_right (mul_ne_zero two_ne_zero hu₂)
      rw [hu1_zero, zero_pow two_ne_zero] at hu1_sq
      exact mul_ne_zero (mul_ne_zero (by norm_num) hu₀) hu₂ hu1_sq.symm
    have hu1_eq : u₁ = 2 * u₂ * α := by
      dsimp [α]
      field_simp [hu₂]
    have hu0_eq : u₀ = u₂ * α ^ 2 := by
      dsimp [α]
      field_simp [hu₂]
      linear_combination -hu1_sq
    rw [hu0_eq, hu1_eq] at hc0 hc1 hc2
    rw [hu1_eq] at hc3
    have hv2_eq : v₂ = 3 * v₃ * α := by
      have : 2 * u₂ * (v₂ - 3 * v₃ * α) = 0 := by linear_combination -hc3
      linear_combination (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hu₂)
    have hv1_eq : v₁ = 3 * v₃ * α ^ 2 := by
      rw [hv2_eq] at hc2
      have : 4 * u₂ * (v₁ - 3 * v₃ * α ^ 2) = 0 := by linear_combination -hc2
      linear_combination (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hu₂)
    have hv0_eq : v₀ = v₃ * α ^ 3 := by
      rw [hv1_eq] at hc0
      have : 6 * u₂ * α * (v₀ - v₃ * α ^ 3) = 0 := by linear_combination -hc0
      have h6uα : 6 * u₂ * α ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu₂) hα
      linear_combination (mul_eq_zero.mp this).resolve_left h6uα
    rw [hv0_eq, hv1_eq, hv2_eq]
    simp only [map_mul, map_ofNat, map_pow]
    ring

end RightEdgeFactorization

/-! ### Part 3: `(8, 28)` Laurent square-root tail ODE and `D`-series divisibility obstruction -/

section LaurentPuiseuxObstruction

open Polynomial

/-- Leading factor `C_4(y) = y^7 (y + 1)` of the monic `(1, 0)`-square root `C = P^{1/2}` in the
normalized `(8, 28)` configuration `P_8(y) = y^14 (y + 1)^2`. -/
noncomputable def puiseuxC4 (R : Type*) [CommRing R] : Polynomial R :=
  X ^ 7 * (X + 1)

/-- The separable quartic factor `g(y) = 2048 y^4 - 512 y^3 + 320 y^2 - 240 y + 195` of the unique
polynomial solution `f_1(y)` to the `(8, 28)` tail ODE `8 C_4 f_1' - 14 C_4' f_1 = C_4^2`. -/
noncomputable def puiseuxQuartic (R : Type*) [CommRing R] : Polynomial R :=
  C 2048 * X ^ 4 - C 512 * X ^ 3 + C 320 * X ^ 2 - C 240 * X + C 195

/-- The unique polynomial solution
`f_1(y) = -(1 / 6630) y^8 (y + 1)^2 (2048 y^4 - 512 y^3 + 320 y^2 - 240 y + 195)`
to `8 C_4 f_1' - 14 C_4' f_1 = C_4^2` over a field `K` of characteristic zero. -/
noncomputable def puiseuxTailF1 (K : Type*) [Field K] : Polynomial K :=
  C (-1 / 6630 : K) * X ^ 8 * (X + 1) ^ 2 * puiseuxQuartic K

theorem puiseuxQuartic_eval_zero (R : Type*) [CommRing R] :
    (puiseuxQuartic R).eval 0 = 195 := by
  simp [puiseuxQuartic]

theorem puiseuxQuartic_eval_neg_one (R : Type*) [CommRing R] :
    (puiseuxQuartic R).eval (-1) = 3315 := by
  unfold puiseuxQuartic
  simp
  ring

/-- The first-order inhomogeneous ODE satisfied by `puiseuxQuartic` directly yields an explicit
polynomial Bézout identity `(16 y + 17) g(y) - 4 y (y + 1) g'(y) = 3315`. -/
theorem puiseuxQuartic_ode_identity (R : Type*) [CommRing R] :
    (C 16 * X + C 17 : Polynomial R) * puiseuxQuartic R -
      C 4 * X * (X + 1) * derivative (puiseuxQuartic R) = C 3315 := by
  have hd : derivative (puiseuxQuartic R) =
      C 8192 * X ^ 3 - C 1536 * X ^ 2 + C 640 * X - C 240 := by
    unfold puiseuxQuartic
    simp only [map_add, map_sub, derivative_mul, derivative_C, derivative_X,
      deriv_X_pow_succ 1, deriv_X_pow_succ 2, deriv_X_pow_succ 3]
    simp only [map_ofNat]
    ring
  rw [hd]
  unfold puiseuxQuartic
  simp only [map_ofNat]
  ring

/-- Over any field `K` of characteristic zero, `puiseuxQuartic K` is separable (coprime to its
derivative). -/
theorem puiseuxQuartic_isCoprime_derivative (K : Type*) [Field K] [CharZero K] :
    IsCoprime (puiseuxQuartic K) (derivative (puiseuxQuartic K)) := by
  refine ⟨C ((3315 : K)⁻¹) * (C 16 * X + C 17), -C ((3315 : K)⁻¹) * (C 4 * X * (X + 1)), ?_⟩
  have hid :
      C ((3315 : K)⁻¹) * (C 16 * X + C 17) * puiseuxQuartic K +
        (-C ((3315 : K)⁻¹) * (C 4 * X * (X + 1))) * derivative (puiseuxQuartic K) =
      C ((3315 : K)⁻¹) * ((C 16 * X + C 17) * puiseuxQuartic K -
        C 4 * X * (X + 1) * derivative (puiseuxQuartic K)) := by
    ring
  rw [hid, puiseuxQuartic_ode_identity, ← C_mul,
      inv_mul_cancel₀ (by norm_num : (3315 : K) ≠ 0), C_1]

private theorem coeff_X_pow_mul_local {R : Type*} [CommRing R] (p : Polynomial R) (d n : ℕ) :
    (X ^ d * p).coeff n = if d ≤ n then p.coeff (n - d) else 0 := by
  rw [Polynomial.coeff_mul]
  split_ifs with hdn
  · rw [Finset.sum_eq_single (d, n - d)]
    · rw [coeff_X_pow]
      simp
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      have hxd : x.1 ≠ d := by
        intro heq
        apply hne
        ext
        · exact heq
        · simp [← hx, heq]
      rw [coeff_X_pow]
      simp [hxd]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_antidiagonal]
      omega
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hxd : x.1 ≠ d := by omega
    rw [coeff_X_pow]
    simp [hxd]

theorem puiseuxTailF1_solves_ode (K : Type*) [Field K] [CharZero K] :
    8 * puiseuxC4 K * derivative (puiseuxTailF1 K) -
      14 * derivative (puiseuxC4 K) * puiseuxTailF1 K = (puiseuxC4 K) ^ 2 := by
  have hdC4 : derivative (puiseuxC4 K) = 8 * X ^ 7 + 7 * X ^ 6 := by
    have hC4_exp : puiseuxC4 K = X ^ 8 + X ^ 7 := by unfold puiseuxC4; ring
    rw [hC4_exp, map_add, deriv_X_pow_succ 7, deriv_X_pow_succ 6]
    push_cast
    ring
  have hf1_exp : puiseuxTailF1 K =
      C (-1 / 6630 : K) *
        (C 2048 * X ^ 14 + C 3584 * X ^ 13 + C 1344 * X ^ 12 - C 112 * X ^ 11 +
         C 35 * X ^ 10 + C 150 * X ^ 9 + C 195 * X ^ 8) := by
    unfold puiseuxTailF1 puiseuxQuartic
    simp only [map_ofNat]
    ring
  have hdf1 : derivative (puiseuxTailF1 K) =
      C (-1 / 6630 : K) *
        (28672 * X ^ 13 + 46592 * X ^ 12 + 16128 * X ^ 11 -
         1232 * X ^ 10 + 350 * X ^ 9 + 1350 * X ^ 8 +
         1560 * X ^ 7) := by
    rw [hf1_exp, derivative_mul, derivative_C, zero_mul, zero_add]
    simp only [map_add, map_sub, derivative_mul, derivative_C,
      deriv_X_pow_succ 13, deriv_X_pow_succ 12, deriv_X_pow_succ 11, deriv_X_pow_succ 10,
      deriv_X_pow_succ 9, deriv_X_pow_succ 8, deriv_X_pow_succ 7]
    simp only [map_ofNat]
    push_cast
    ring
  rw [hdC4, hdf1, hf1_exp]
  unfold puiseuxC4
  simp only [map_ofNat]
  have hscalar : C (-1 / 6630 : K) * (-6630 : Polynomial K) = 1 := by
    have hcast : C (-6630 : K) = (-6630 : Polynomial K) := by
      simp only [map_neg, map_ofNat]
    rw [← hcast, ← C_mul]
    have hnum : (-1 / 6630 : K) * (-6630 : K) = 1 := by norm_num
    rw [hnum, C_1]
  have hlow :
      (8 : Polynomial K) * (X + 1) *
          (28672 * X ^ 6 + 46592 * X ^ 5 + 16128 * X ^ 4 - 1232 * X ^ 3 +
           350 * X ^ 2 + 1350 * X + 1560) -
        14 * (8 * X + 7) *
          (2048 * X ^ 6 + 3584 * X ^ 5 + 1344 * X ^ 4 - 112 * X ^ 3 +
           35 * X ^ 2 + 150 * X + 195) =
      (-6630 : Polynomial K) * (X + 1) ^ 2 := by
    ring
  calc
    8 * (X ^ 7 * (X + 1)) *
        (C (-1 / 6630 : K) *
          (28672 * X ^ 13 + 46592 * X ^ 12 + 16128 * X ^ 11 - 1232 * X ^ 10 +
           350 * X ^ 9 + 1350 * X ^ 8 + 1560 * X ^ 7)) -
      14 * (8 * X ^ 7 + 7 * X ^ 6) *
        (C (-1 / 6630 : K) *
          (2048 * X ^ 14 + 3584 * X ^ 13 + 1344 * X ^ 12 - 112 * X ^ 11 +
           35 * X ^ 10 + 150 * X ^ 9 + 195 * X ^ 8))
      = C (-1 / 6630 : K) * X ^ 14 *
          ((8 : Polynomial K) * (X + 1) *
            (28672 * X ^ 6 + 46592 * X ^ 5 + 16128 * X ^ 4 - 1232 * X ^ 3 +
             350 * X ^ 2 + 1350 * X + 1560) -
          14 * (8 * X + 7) *
            (2048 * X ^ 6 + 3584 * X ^ 5 + 1344 * X ^ 4 - 112 * X ^ 3 +
             35 * X ^ 2 + 150 * X + 195)) := by ring
    _ = (C (-1 / 6630 : K) * (-6630 : Polynomial K)) * (X ^ 7 * (X + 1)) ^ 2 := by
          rw [hlow]
          ring
    _ = (X ^ 7 * (X + 1)) ^ 2 := by rw [hscalar, one_mul]

/-- Over any characteristic-zero field `K`, `puiseuxTailF1 K` is the unique polynomial solution in
`K[y]` to the `(8, 28)` Laurent square-root tail ODE `8 C_4 f_1' - 14 C_4' f_1 = C_4^2`. -/
theorem puiseux_tail_ode_iff (K : Type*) [Field K] [CharZero K] (f : Polynomial K) :
    8 * puiseuxC4 K * derivative f - 14 * derivative (puiseuxC4 K) * f = (puiseuxC4 K) ^ 2 ↔
      f = puiseuxTailF1 K := by
  constructor
  · intro hf
    by_contra hne
    set h : Polynomial K := f - puiseuxTailF1 K
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
    have hh_ode : 8 * puiseuxC4 K * derivative h = 14 * derivative (puiseuxC4 K) * h := by
      have hsol := puiseuxTailF1_solves_ode K
      have hdiff :
          (8 * puiseuxC4 K * derivative f - 14 * derivative (puiseuxC4 K) * f) -
          (8 * puiseuxC4 K * derivative (puiseuxTailF1 K) -
            14 * derivative (puiseuxC4 K) * puiseuxTailF1 K) = 0 := by
        rw [hf, hsol, sub_self]
      have hlin :
          8 * puiseuxC4 K * derivative h - 14 * derivative (puiseuxC4 K) * h =
          (8 * puiseuxC4 K * derivative f - 14 * derivative (puiseuxC4 K) * f) -
          (8 * puiseuxC4 K * derivative (puiseuxTailF1 K) -
            14 * derivative (puiseuxC4 K) * puiseuxTailF1 K) := by
        dsimp [h]
        simp only [map_sub]
        ring
      rw [hdiff] at hlin
      exact sub_eq_zero.mp hlin
    have hex : ∃ n : ℕ, h.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hh_ne
      ext n
      simpa using hall n
    classical
    let m : ℕ := Nat.find hex
    have hm_ne : h.coeff m ≠ 0 := Nat.find_spec hex
    have hm_min : ∀ k < m, h.coeff k = 0 := fun k hk => by
      by_contra hkne
      exact Nat.find_min hex hk hkne
    have hdC4 : derivative (puiseuxC4 K) = 8 * X ^ 7 + 7 * X ^ 6 := by
      have hC4_exp : puiseuxC4 K = X ^ 8 + X ^ 7 := by unfold puiseuxC4; ring
      rw [hC4_exp, map_add, deriv_X_pow_succ 7, deriv_X_pow_succ 6]
      push_cast
      ring
    have hLHS_poly : 8 * puiseuxC4 K * derivative h =
        C (8 : K) * (X ^ 8 * derivative h) + C (8 : K) * (X ^ 7 * derivative h) := by
      unfold puiseuxC4
      simp only [map_ofNat]
      ring
    have hRHS_poly : 14 * derivative (puiseuxC4 K) * h =
        C (112 : K) * (X ^ 7 * h) + C (98 : K) * (X ^ 6 * h) := by
      rw [hdC4]
      simp only [map_ofNat]
      ring
    rw [hLHS_poly, hRHS_poly] at hh_ode
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff (m + 6)) hh_ode
    simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul_local] at hcoeff
    rcases m with _ | _ | m'
    · norm_num at hcoeff
      exact hm_ne hcoeff
    · have hc0 : h.coeff 0 = 0 := hm_min 0 (by omega)
      norm_num [coeff_derivative, hc0] at hcoeff
      exact hm_ne hcoeff
    · have hle8 : 8 ≤ m' + 2 + 6 := by omega
      have hle7 : 7 ≤ m' + 2 + 6 := by omega
      have hle6 : 6 ≤ m' + 2 + 6 := by omega
      simp only [hle8, hle7, hle6, ↓reduceIte] at hcoeff
      have hs8 : m' + 2 + 6 - 8 = m' := by omega
      have hs7 : m' + 2 + 6 - 7 = m' + 1 := by omega
      have hs6 : m' + 2 + 6 - 6 = m' + 2 := by omega
      rw [hs8, hs7, hs6, coeff_derivative, coeff_derivative,
          hm_min (m' + 1) (by omega)] at hcoeff
      push_cast at hcoeff
      have hm_eq : (8 * ((m' : K) + 2) - 98) * h.coeff (m' + 2) = 0 := by
        linear_combination hcoeff
      have h0 := (mul_eq_zero.mp hm_eq).resolve_right hm_ne
      have hnum : ((8 * (m' + 2) : ℕ) : K) = ((98 : ℕ) : K) := by
        push_cast
        linear_combination h0
      have hnat : 8 * (m' + 2) = 98 := Nat.cast_injective hnum
      omega
  · rintro rfl
    exact puiseuxTailF1_solves_ode K

/-- Universal `D`-series divisibility obstruction for the polynomialized `(8, 28)` Laurent square
root `D(z) = z^4 + d_3 z^3 + ... + d_{-13} z^{-13}` over any commutative ring `R`:
whenever `(D^2)_{-1} = ... = (D^2)_{-9} = 0`, `(D^3)_{-1} = (D^3)_{-2} = (D^3)_{-3} = 0`,
`(D^3)_{-4} + L = 0`, and `(D^3)_{-5} + W = 0`, we have
`2 (W + d_3 L) = d_{-1} (d_2 d_{-1}^2 + 3 d_3 d_{-1} d_{-2} + 3 d_{-1} d_{-3} + 3 d_{-2}^2)`. -/
theorem puiseux_d_series_divisibility_obstruction {R : Type*} [CommRing R]
    (d3 d2 d1 d0 dm1 dm2 dm3 dm4 dm5 dm6 dm7 dm8 dm9 dm10 dm11 dm12 dm13 L W : R)
    (hsq1 : 2*d0*dm1 + 2*d1*dm2 + 2*d2*dm3 + 2*d3*dm4 + 2*dm5 = 0)
    (hsq2 : 2*d0*dm2 + 2*d1*dm3 + 2*d2*dm4 + 2*d3*dm5 + dm1 ^ 2 + 2*dm6 = 0)
    (hsq3 : 2*d0*dm3 + 2*d1*dm4 + 2*d2*dm5 + 2*d3*dm6 + 2*dm1*dm2 + 2*dm7 = 0)
    (hsq4 : 2*d0*dm4 + 2*d1*dm5 + 2*d2*dm6 + 2*d3*dm7 + 2*dm1*dm3 + dm2 ^ 2 + 2*dm8 = 0)
    (hsq5 : 2*d0*dm5 + 2*d1*dm6 + 2*d2*dm7 + 2*d3*dm8 + 2*dm1*dm4 + 2*dm2*dm3 + 2*dm9 = 0)
    (hsq6 : 2*d0*dm6 + 2*d1*dm7 + 2*d2*dm8 + 2*d3*dm9 + 2*dm1*dm5 + 2*dm10 + 2*dm2*dm4 + dm3 ^ 2 = 0)
    (hsq7 : 2*d0*dm7 + 2*d1*dm8 + 2*d2*dm9 + 2*d3*dm10 + 2*dm1*dm6 + 2*dm11 + 2*dm2*dm5 + 2*dm3*dm4 = 0)
    (hsq8 : 2*d0*dm8 + 2*d1*dm9 + 2*d2*dm10 + 2*d3*dm11 + 2*dm1*dm7 + 2*dm12 + 2*dm2*dm6 + 2*dm3*dm5 + dm4 ^ 2 = 0)
    (hsq9 : 2*d0*dm9 + 2*d1*dm10 + 2*d2*dm11 + 2*d3*dm12 + 2*dm1*dm8 + 2*dm13 + 2*dm2*dm7 + 2*dm3*dm6 + 2*dm4*dm5 = 0)
    (hcb1 : 3*d0 ^ 2*dm1 + 6*d0*d1*dm2 + 6*d0*d2*dm3 + 6*d0*d3*dm4 + 6*d0*dm5 + 3*d1 ^ 2*dm3 + 6*d1*d2*dm4 + 6*d1*d3*dm5 + 3*d1*dm1 ^ 2 + 6*d1*dm6 + 3*d2 ^ 2*dm5 + 6*d2*d3*dm6 + 6*d2*dm1*dm2 + 6*d2*dm7 + 3*d3 ^ 2*dm7 + 6*d3*dm1*dm3 + 3*d3*dm2 ^ 2 + 6*d3*dm8 + 6*dm1*dm4 + 6*dm2*dm3 + 3*dm9 = 0)
    (hcb2 : 3*d0 ^ 2*dm2 + 6*d0*d1*dm3 + 6*d0*d2*dm4 + 6*d0*d3*dm5 + 3*d0*dm1 ^ 2 + 6*d0*dm6 + 3*d1 ^ 2*dm4 + 6*d1*d2*dm5 + 6*d1*d3*dm6 + 6*d1*dm1*dm2 + 6*d1*dm7 + 3*d2 ^ 2*dm6 + 6*d2*d3*dm7 + 6*d2*dm1*dm3 + 3*d2*dm2 ^ 2 + 6*d2*dm8 + 3*d3 ^ 2*dm8 + 6*d3*dm1*dm4 + 6*d3*dm2*dm3 + 6*d3*dm9 + 6*dm1*dm5 + 3*dm10 + 6*dm2*dm4 + 3*dm3 ^ 2 = 0)
    (hcb3 : 3*d0 ^ 2*dm3 + 6*d0*d1*dm4 + 6*d0*d2*dm5 + 6*d0*d3*dm6 + 6*d0*dm1*dm2 + 6*d0*dm7 + 3*d1 ^ 2*dm5 + 6*d1*d2*dm6 + 6*d1*d3*dm7 + 6*d1*dm1*dm3 + 3*d1*dm2 ^ 2 + 6*d1*dm8 + 3*d2 ^ 2*dm7 + 6*d2*d3*dm8 + 6*d2*dm1*dm4 + 6*d2*dm2*dm3 + 6*d2*dm9 + 3*d3 ^ 2*dm9 + 6*d3*dm1*dm5 + 6*d3*dm10 + 6*d3*dm2*dm4 + 3*d3*dm3 ^ 2 + dm1 ^ 3 + 6*dm1*dm6 + 3*dm11 + 6*dm2*dm5 + 6*dm3*dm4 = 0)
    (hcb4 : 3*d0 ^ 2*dm4 + 6*d0*d1*dm5 + 6*d0*d2*dm6 + 6*d0*d3*dm7 + 6*d0*dm1*dm3 + 3*d0*dm2 ^ 2 + 6*d0*dm8 + 3*d1 ^ 2*dm6 + 6*d1*d2*dm7 + 6*d1*d3*dm8 + 6*d1*dm1*dm4 + 6*d1*dm2*dm3 + 6*d1*dm9 + 3*d2 ^ 2*dm8 + 6*d2*d3*dm9 + 6*d2*dm1*dm5 + 6*d2*dm10 + 6*d2*dm2*dm4 + 3*d2*dm3 ^ 2 + 3*d3 ^ 2*dm10 + 6*d3*dm1*dm6 + 6*d3*dm11 + 6*d3*dm2*dm5 + 6*d3*dm3*dm4 + 3*dm1 ^ 2*dm2 + 6*dm1*dm7 + 3*dm12 + 6*dm2*dm6 + 6*dm3*dm5 + 3*dm4 ^ 2 + L = 0)
    (hcb5 : 3*d0 ^ 2*dm5 + 6*d0*d1*dm6 + 6*d0*d2*dm7 + 6*d0*d3*dm8 + 6*d0*dm1*dm4 + 6*d0*dm2*dm3 + 6*d0*dm9 + 3*d1 ^ 2*dm7 + 6*d1*d2*dm8 + 6*d1*d3*dm9 + 6*d1*dm1*dm5 + 6*d1*dm10 + 6*d1*dm2*dm4 + 3*d1*dm3 ^ 2 + 3*d2 ^ 2*dm9 + 6*d2*d3*dm10 + 6*d2*dm1*dm6 + 6*d2*dm11 + 6*d2*dm2*dm5 + 6*d2*dm3*dm4 + 3*d3 ^ 2*dm11 + 6*d3*dm1*dm7 + 6*d3*dm12 + 6*d3*dm2*dm6 + 6*d3*dm3*dm5 + 3*d3*dm4 ^ 2 + 3*dm1 ^ 2*dm3 + 3*dm1*dm2 ^ 2 + 6*dm1*dm8 + 3*dm13 + 6*dm2*dm7 + 6*dm3*dm6 + 6*dm4*dm5 + W = 0) :
    2 * (W + d3 * L) =
      dm1 * (d2 * dm1 ^ 2 + 3 * d3 * dm1 * dm2 + 3 * dm1 * dm3 + 3 * dm2 ^ 2) := by
  have hid :
      2 * ((3*d0 ^ 2*dm5 + 6*d0*d1*dm6 + 6*d0*d2*dm7 + 6*d0*d3*dm8 + 6*d0*dm1*dm4 + 6*d0*dm2*dm3 + 6*d0*dm9 + 3*d1 ^ 2*dm7 + 6*d1*d2*dm8 + 6*d1*d3*dm9 + 6*d1*dm1*dm5 + 6*d1*dm10 + 6*d1*dm2*dm4 + 3*d1*dm3 ^ 2 + 3*d2 ^ 2*dm9 + 6*d2*d3*dm10 + 6*d2*dm1*dm6 + 6*d2*dm11 + 6*d2*dm2*dm5 + 6*d2*dm3*dm4 + 3*d3 ^ 2*dm11 + 6*d3*dm1*dm7 + 6*d3*dm12 + 6*d3*dm2*dm6 + 6*d3*dm3*dm5 + 3*d3*dm4 ^ 2 + 3*dm1 ^ 2*dm3 + 3*dm1*dm2 ^ 2 + 6*dm1*dm8 + 3*dm13 + 6*dm2*dm7 + 6*dm3*dm6 + 6*dm4*dm5 + W) + d3 * (3*d0 ^ 2*dm4 + 6*d0*d1*dm5 + 6*d0*d2*dm6 + 6*d0*d3*dm7 + 6*d0*dm1*dm3 + 3*d0*dm2 ^ 2 + 6*d0*dm8 + 3*d1 ^ 2*dm6 + 6*d1*d2*dm7 + 6*d1*d3*dm8 + 6*d1*dm1*dm4 + 6*d1*dm2*dm3 + 6*d1*dm9 + 3*d2 ^ 2*dm8 + 6*d2*d3*dm9 + 6*d2*dm1*dm5 + 6*d2*dm10 + 6*d2*dm2*dm4 + 3*d2*dm3 ^ 2 + 3*d3 ^ 2*dm10 + 6*d3*dm1*dm6 + 6*d3*dm11 + 6*d3*dm2*dm5 + 6*d3*dm3*dm4 + 3*dm1 ^ 2*dm2 + 6*dm1*dm7 + 3*dm12 + 6*dm2*dm6 + 6*dm3*dm5 + 3*dm4 ^ 2 + L) +
           d2 * (3*d0 ^ 2*dm3 + 6*d0*d1*dm4 + 6*d0*d2*dm5 + 6*d0*d3*dm6 + 6*d0*dm1*dm2 + 6*d0*dm7 + 3*d1 ^ 2*dm5 + 6*d1*d2*dm6 + 6*d1*d3*dm7 + 6*d1*dm1*dm3 + 3*d1*dm2 ^ 2 + 6*d1*dm8 + 3*d2 ^ 2*dm7 + 6*d2*d3*dm8 + 6*d2*dm1*dm4 + 6*d2*dm2*dm3 + 6*d2*dm9 + 3*d3 ^ 2*dm9 + 6*d3*dm1*dm5 + 6*d3*dm10 + 6*d3*dm2*dm4 + 3*d3*dm3 ^ 2 + dm1 ^ 3 + 6*dm1*dm6 + 3*dm11 + 6*dm2*dm5 + 6*dm3*dm4) + d1 * (3*d0 ^ 2*dm2 + 6*d0*d1*dm3 + 6*d0*d2*dm4 + 6*d0*d3*dm5 + 3*d0*dm1 ^ 2 + 6*d0*dm6 + 3*d1 ^ 2*dm4 + 6*d1*d2*dm5 + 6*d1*d3*dm6 + 6*d1*dm1*dm2 + 6*d1*dm7 + 3*d2 ^ 2*dm6 + 6*d2*d3*dm7 + 6*d2*dm1*dm3 + 3*d2*dm2 ^ 2 + 6*d2*dm8 + 3*d3 ^ 2*dm8 + 6*d3*dm1*dm4 + 6*d3*dm2*dm3 + 6*d3*dm9 + 6*dm1*dm5 + 3*dm10 + 6*dm2*dm4 + 3*dm3 ^ 2) + d0 * (3*d0 ^ 2*dm1 + 6*d0*d1*dm2 + 6*d0*d2*dm3 + 6*d0*d3*dm4 + 6*d0*dm5 + 3*d1 ^ 2*dm3 + 6*d1*d2*dm4 + 6*d1*d3*dm5 + 3*d1*dm1 ^ 2 + 6*d1*dm6 + 3*d2 ^ 2*dm5 + 6*d2*d3*dm6 + 6*d2*dm1*dm2 + 6*d2*dm7 + 3*d3 ^ 2*dm7 + 6*d3*dm1*dm3 + 3*d3*dm2 ^ 2 + 6*d3*dm8 + 6*dm1*dm4 + 6*dm2*dm3 + 3*dm9)) -
      (3 * (2*d0*dm9 + 2*d1*dm10 + 2*d2*dm11 + 2*d3*dm12 + 2*dm1*dm8 + 2*dm13 + 2*dm2*dm7 + 2*dm3*dm6 + 2*dm4*dm5) +
       (6 * d3) * (2*d0*dm8 + 2*d1*dm9 + 2*d2*dm10 + 2*d3*dm11 + 2*dm1*dm7 + 2*dm12 + 2*dm2*dm6 + 2*dm3*dm5 + dm4 ^ 2) +
       (6 * d2 + 3 * d3 ^ 2) * (2*d0*dm7 + 2*d1*dm8 + 2*d2*dm9 + 2*d3*dm10 + 2*dm1*dm6 + 2*dm11 + 2*dm2*dm5 + 2*dm3*dm4) +
       (6 * d1 + 6 * d2 * d3) * (2*d0*dm6 + 2*d1*dm7 + 2*d2*dm8 + 2*d3*dm9 + 2*dm1*dm5 + 2*dm10 + 2*dm2*dm4 + dm3 ^ 2) +
       (6 * d0 + 6 * d1 * d3 + 3 * d2 ^ 2) * (2*d0*dm5 + 2*d1*dm6 + 2*d2*dm7 + 2*d3*dm8 + 2*dm1*dm4 + 2*dm2*dm3 + 2*dm9) +
       (6 * d0 * d3 + 6 * d1 * d2 + 3 * dm1) * (2*d0*dm4 + 2*d1*dm5 + 2*d2*dm6 + 2*d3*dm7 + 2*dm1*dm3 + dm2 ^ 2 + 2*dm8) +
       (6 * d0 * d2 + 3 * d1 ^ 2 + 3 * d3 * dm1 + 3 * dm2) * (2*d0*dm3 + 2*d1*dm4 + 2*d2*dm5 + 2*d3*dm6 + 2*dm1*dm2 + 2*dm7) +
       (6 * d0 * d1 + 3 * d2 * dm1 + 3 * d3 * dm2 + 3 * dm3) * (2*d0*dm2 + 2*d1*dm3 + 2*d2*dm4 + 2*d3*dm5 + dm1 ^ 2 + 2*dm6) +
       (3 * d0 ^ 2 + 3 * d1 * dm1 + 3 * d2 * dm2 + 3 * d3 * dm3 + 3 * dm4) * (2*d0*dm1 + 2*d1*dm2 + 2*d2*dm3 + 2*d3*dm4 + 2*dm5)) =
      2 * (W + d3 * L) -
        dm1 * (d2 * dm1 ^ 2 + 3 * d3 * dm1 * dm2 + 3 * dm1 * dm3 + 3 * dm2 ^ 2) := by
    ring
  rw [hcb5, hcb4, hcb3, hcb2, hcb1, hsq9, hsq8, hsq7, hsq6, hsq5, hsq4, hsq3, hsq2, hsq1] at hid
  linear_combination -hid

end LaurentPuiseuxObstruction

end TruthMines.JacobianConjecture
