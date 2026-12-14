import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.JacobianConjecture.Defs
import TruthMines.JacobianConjecture.SupportAndPuiseux
import TruthMines.JacobianConjecture.DarbouxBands

/-!
# Unconditional Finite-Polynomial Proof of GGHV Theorem 5.1 (`(9, 27)` and `(9, 24)`)

Over every field `K` of characteristic zero, there exist no bivariate polynomials
`P, Q ∈ K[x, y]`, nonzero scalar `c ∈ K`, and univariate polynomial `g_Y ∈ K[y]` satisfying
`SupportedIn inSectionFivePolygonP P`, `SupportedIn inSectionFivePolygonQ Q`,
`coeffXY P 6 16 ≠ 0`, `coeffXY P 6 18 ≠ 0`, `∃ j ∈ Finset.Icc 24 27, coeffXY Q 9 j ≠ 0`, and
`jacobianBracket P Q = C c * X 0 + liftY g_Y`.

This settles Theorem 5.1 of Guccione, Guccione, Horruitiner, and Valqui (`arXiv:2204.14178`, §5)
**unconditionally** in the Lean 4 kernel over arbitrary characteristic-zero fields — simultaneously
closing the shifted normal-form core for both the second degree-`(72, 108)` root-corner case
`(9, 27)` (`(m, n) = (2, 3)`) and the degree-`(66, 99)` case `(9, 24)` without formal Laurent
series `K[y, C_3^{-1}]((x^{-1}))`, uninstantiable valuation extensions, or carried premises.
-/

set_option autoImplicit false

namespace TruthMines.JacobianConjecture

open scoped Classical

/-! ### 1. Section 5 Support Regions and Universal `R[y][x]` Wronskian Slice Representation -/

/-- Support region of `P` in GGHV Theorem 5.1 (`v_{1,0}(P) = 6`, `v_{3,-1}(P) ≤ 2`,
`v_{-1,1}(P) ≤ 12`). -/
def inSectionFivePolygonP (i j : ℕ) : Prop :=
  i ≤ 6 ∧ 3 * (i : ℤ) ≤ (j : ℤ) + 2 ∧ (j : ℤ) ≤ (i : ℤ) + 12

/-- Support region of `Q` in GGHV Theorem 5.1 (`v_{1,0}(Q) = 9`, `v_{3,-1}(Q) ≤ 3`,
`v_{-1,1}(Q) ≤ 18`). -/
def inSectionFivePolygonQ (i j : ℕ) : Prop :=
  i ≤ 9 ∧ 3 * (i : ℤ) ≤ (j : ℤ) + 3 ∧ (j : ℤ) ≤ (i : ℤ) + 18

theorem inSectionFivePolygonP_zero_zero : inSectionFivePolygonP 0 0 := by
  unfold inSectionFivePolygonP; omega

theorem inSectionFivePolygonQ_zero_zero : inSectionFivePolygonQ 0 0 := by
  unfold inSectionFivePolygonQ; omega

theorem inSectionFivePolygonP_subset_Q {i j : ℕ} (h : inSectionFivePolygonP i j) :
    inSectionFivePolygonQ i j := by
  unfold inSectionFivePolygonP inSectionFivePolygonQ at *; omega

section PolyXRepresentation

variable {R : Type*} [CommRing R]

/-- Canonical `R`-algebra homomorphism `R[x, y] →+* R[y][x]` sending `x = X 0 ↦ X` and
`y = X 1 ↦ C X`. -/
noncomputable def toPolyX : MvPolynomial (Fin 2) R →+* Polynomial (Polynomial R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X, Polynomial.C Polynomial.X]

@[simp]
theorem toPolyX_C (c : R) :
    toPolyX (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  unfold toPolyX; simp

@[simp]
theorem toPolyX_X_zero :
    toPolyX (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = Polynomial.X := by
  unfold toPolyX; simp

@[simp]
theorem toPolyX_X_one :
    toPolyX (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = Polynomial.C Polynomial.X := by
  unfold toPolyX; simp

theorem toPolyX_liftY (g : Polynomial R) :
    toPolyX (liftY g) = Polynomial.C g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.C_add]
  | monomial j r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftY_C, liftY_X,
      map_mul, map_pow, toPolyX_C, toPolyX_X_one, ← Polynomial.C_pow, ← Polynomial.C_mul]

theorem toPolyX_monomial_xyExp (i j : ℕ) (r : R) :
    toPolyX (MvPolynomial.monomial (xyExp i j) r) =
      Polynomial.C (Polynomial.C r * Polynomial.X ^ j) * Polynomial.X ^ i := by
  have hmon : MvPolynomial.monomial (xyExp i j) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
    rw [mul_assoc, X_zero_pow_mul_X_one_pow, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, map_mul, map_pow, map_pow, toPolyX_C, toPolyX_X_zero, toPolyX_X_one,
    ← Polynomial.C_pow]
  have hcomm : Polynomial.C (Polynomial.C r) * Polynomial.X ^ i *
      Polynomial.C (Polynomial.X ^ j) =
      (Polynomial.C (Polynomial.C r) * Polynomial.C (Polynomial.X ^ j)) * Polynomial.X ^ i := by
    ring
  rw [hcomm, ← Polynomial.C_mul]

theorem coeff_coeff_toPolyX (A : MvPolynomial (Fin 2) R) (i j : ℕ) :
    ((toPolyX A).coeff i).coeff j = coeffXY A i j := by
  induction A using MvPolynomial.induction_on' with
  | monomial d r =>
    have hd : d = xyExp (d 0) (d 1) := by apply Finsupp.ext; intro k; fin_cases k <;> simp [xyExp]
    rw [hd, toPolyX_monomial_xyExp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    unfold coeffXY
    rw [MvPolynomial.coeff_monomial]
    by_cases hi : i = d 0
    · subst hi
      simp only [↓reduceIte, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
        mul_one, mul_zero]
      by_cases hj : j = d 1
      · subst hj; simp
      · have hne : xyExp (d 0) (d 1) ≠ xyExp (d 0) j := fun h => hj (xyExp_inj h).2.symm
        simp only [hj, hne, ↓reduceIte]
    · have hne : xyExp (d 0) (d 1) ≠ xyExp i j := fun h => hi (xyExp_inj h).1.symm
      simp only [hi, hne, ↓reduceIte, mul_zero, Polynomial.coeff_zero]
  | add P Q ihP ihQ =>
    unfold coeffXY at *
    simp [ihP, ihQ]

theorem toPolyX_injective : Function.Injective (toPolyX (R := R)) := by
  intro A B h
  refine MvPolynomial.ext _ _ fun d => ?_
  have hd : d = xyExp (d 0) (d 1) := by apply Finsupp.ext; intro k; fin_cases k <;> simp [xyExp]
  rw [hd]
  change coeffXY A (d 0) (d 1) = coeffXY B (d 0) (d 1)
  rw [← coeff_coeff_toPolyX A, ← coeff_coeff_toPolyX B, h]

theorem coeff_toPolyX_eq_zero_of_gt {M : ℕ} {A : MvPolynomial (Fin 2) R}
    (hA : ∀ d ∈ A.support, d 0 ≤ M) {i : ℕ} (hi : M < i) :
    (toPolyX A).coeff i = 0 := by
  ext j
  rw [Polynomial.coeff_zero, coeff_coeff_toPolyX]
  unfold coeffXY
  by_contra hne
  have hmem : xyExp i j ∈ A.support := MvPolynomial.mem_support_iff.mpr hne
  have hle := hA _ hmem
  simp only [xyExp_zero] at hle
  omega

theorem toPolyX_pderiv_zero (A : MvPolynomial (Fin 2) R) :
    toPolyX (MvPolynomial.pderiv (0 : Fin 2) A) = (toPolyX A).derivative := by
  induction A using MvPolynomial.induction_on with
  | C r => simp
  | add P Q ihP ihQ => simp [ihP, ihQ]
  | mul_X P k ihP =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, ihP]
    fin_cases k
    · dsimp
      simp [toPolyX_X_zero]
    · dsimp
      have h01 : MvPolynomial.pderiv (0 : Fin 2)
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp [h01, toPolyX_X_one]

theorem coeff_toPolyX_pderiv_one (A : MvPolynomial (Fin 2) R) (i : ℕ) :
    (toPolyX (MvPolynomial.pderiv (1 : Fin 2) A)).coeff i =
      ((toPolyX A).coeff i).derivative := by
  induction A using MvPolynomial.induction_on' with
  | monomial d r =>
    have hd : d = xyExp (d 0) (d 1) := by apply Finsupp.ext; intro k; fin_cases k <;> simp [xyExp]
    rw [hd, toPolyX_monomial_xyExp, MvPolynomial.pderiv_monomial]
    simp only [xyExp_one]
    by_cases hj0 : d 1 = 0
    · rw [hj0]
      simp only [Nat.cast_zero, map_zero, Polynomial.coeff_zero, pow_zero, mul_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_zero]
      split_ifs <;> simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hsub : xyExp (d 0) (d 1) - Finsupp.single (1 : Fin 2) 1 = xyExp (d 0) m := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp [xyExp, hm]
      rw [hsub, hm, toPolyX_monomial_xyExp]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi : i = d 0
      · subst hi
        simp only [↓reduceIte, mul_one, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_X_pow]
        push_cast
        rw [Polynomial.C_mul, mul_assoc]
      · simp [hi]
  | add P Q ihP ihQ =>
    simp [ihP, ihQ]

/-- **Universal `x^n`-slice formula for the bivariate Jacobian bracket `[A, B]`**:
over any commutative ring `R`, the `x^n`-coefficient of `toPolyX [A, B]` in `R[y]` is
`∑_{(i, k) ∈ antidiagonal (n + 1)} (i · A_i · B_k' - k · A_i' · B_k)`. -/
theorem coeff_toPolyX_jacobianBracket (A B : MvPolynomial (Fin 2) R) (n : ℕ) :
    (toPolyX (jacobianBracket A B)).coeff n =
      ∑ p ∈ Finset.antidiagonal (n + 1),
        (Polynomial.C (p.1 : R) * (toPolyX A).coeff p.1 * ((toPolyX B).coeff p.2).derivative -
          Polynomial.C (p.2 : R) * ((toPolyX A).coeff p.1).derivative * (toPolyX B).coeff p.2) := by
  unfold jacobianBracket
  rw [map_sub, map_mul, map_mul, toPolyX_pderiv_zero, toPolyX_pderiv_zero,
    Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
  have h1 : ∑ x ∈ Finset.antidiagonal n,
      (toPolyX A).derivative.coeff x.1 *
        (toPolyX (MvPolynomial.pderiv (1 : Fin 2) B)).coeff x.2 =
      ∑ p ∈ Finset.antidiagonal (n + 1),
        Polynomial.C (p.1 : R) * (toPolyX A).coeff p.1 *
          ((toPolyX B).coeff p.2).derivative := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_derivative, coeff_toPolyX_pderiv_one]
    have hcast : ((x.1 : Polynomial R) + 1) = Polynomial.C ((x.1 + 1 : ℕ) : R) := by
      push_cast; simp
    rw [hcast]
    ring
  have h2 : ∑ x ∈ Finset.antidiagonal n,
      (toPolyX (MvPolynomial.pderiv (1 : Fin 2) A)).coeff x.1 *
        (toPolyX B).derivative.coeff x.2 =
      ∑ p ∈ Finset.antidiagonal (n + 1),
        Polynomial.C (p.2 : R) * ((toPolyX A).coeff p.1).derivative *
          (toPolyX B).coeff p.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_derivative, coeff_toPolyX_pderiv_one]
    have hcast : ((x.2 : Polynomial R) + 1) = Polynomial.C ((x.2 + 1 : ℕ) : R) := by
      push_cast; simp
    rw [hcast]
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]

theorem coeff_top_toPolyX_jacobianBracket {A B : MvPolynomial (Fin 2) R} {a b : ℕ}
    (ha_pos : 1 ≤ a + b)
    (hA : ∀ i, a < i → (toPolyX A).coeff i = 0)
    (hB : ∀ k, b < k → (toPolyX B).coeff k = 0) :
    (toPolyX (jacobianBracket A B)).coeff (a + b - 1) =
      Polynomial.C (a : R) * (toPolyX A).coeff a * ((toPolyX B).coeff b).derivative -
        Polynomial.C (b : R) * ((toPolyX A).coeff a).derivative * (toPolyX B).coeff b := by
  have hsucc : a + b - 1 + 1 = a + b := by omega
  rw [coeff_toPolyX_jacobianBracket, hsucc]
  refine Finset.sum_eq_single_of_mem (a, b) (Finset.mem_antidiagonal.mpr rfl) fun p hp hne => ?_
  have hsum : p.1 + p.2 = a + b := Finset.mem_antidiagonal.mp hp
  by_cases hp1 : a < p.1
  · rw [hA p.1 hp1, Polynomial.derivative_zero]; ring
  · have hp2 : b < p.2 := by
      by_contra hle
      apply hne
      ext <;> omega
    rw [hB p.2 hp2, Polynomial.derivative_zero]; ring

end PolyXRepresentation

/-! ### 2. Separable Quartic `g_4`, ODE Polynomial `f_1`, and Homogeneous `C_3`-Wronskian Lemma -/

/-- The right-edge base polynomial `C_3(y) = y^8 (y + 1)` of GGHV §5. -/
noncomputable def polyC3 (R : Type*) [CommRing R] : Polynomial R :=
  Polynomial.X ^ 8 * (Polynomial.X + 1)

/-- The separable quartic polynomial `g_4(y) = 35 - 42 y + 54 y^2 - 81 y^3 + 243 y^4` of GGHV §5. -/
noncomputable def sectionFiveQuartic (R : Type*) [CommRing R] : Polynomial R :=
  35 - 42 * Polynomial.X + 54 * Polynomial.X ^ 2 - 81 * Polynomial.X ^ 3 + 243 * Polynomial.X ^ 4

/-- The unique polynomial solution `f_1(y) = -(1 / 910) y^9 (y + 1)^2 g_4(y)` of
`6 C_3 f_1' - 10 C_3' f_1 = C_3^2` (GGHV §5, Proposition 5.4). -/
noncomputable def sectionFiveF1 {K : Type*} [Field K] : Polynomial K :=
  Polynomial.C (-1 / 910 : K) * (Polynomial.X ^ 9 * (Polynomial.X + 1) ^ 2 * sectionFiveQuartic K)

section ODEAndQuartic

variable {K : Type*} [Field K] [CharZero K]

theorem polyC3_ne_zero : (polyC3 K) ≠ 0 := by
  intro h0
  have hc9 : (polyC3 K).coeff 9 = 0 := by rw [h0]; simp
  have hc9_eq : (polyC3 K).coeff 9 = 1 := by
    unfold polyC3
    rw [show (Polynomial.X : Polynomial K) ^ 8 * (Polynomial.X + 1) =
        Polynomial.X ^ 9 + Polynomial.X ^ 8 by ring]
    simp [Polynomial.coeff_X_pow]
  exact one_ne_zero (hc9_eq.symm.trans hc9)

theorem polyC3_natDegree : (polyC3 K).natDegree = 9 := by
  unfold polyC3
  rw [show (Polynomial.X : Polynomial K) ^ 8 * (Polynomial.X + 1) =
      Polynomial.X ^ 9 + Polynomial.X ^ 8 by ring]
  compute_degree!

omit [CharZero K] in
theorem sectionFiveQuartic_bezout :
    (12 * Polynomial.X + 13 : Polynomial K) * sectionFiveQuartic K -
      (3 * Polynomial.X ^ 2 + 3 * Polynomial.X) * (sectionFiveQuartic K).derivative =
      Polynomial.C 455 := by
  unfold sectionFiveQuartic
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Polynomial.derivative_ofNat, Polynomial.C_ofNat, Nat.cast_ofNat]
  ring

theorem sectionFiveQuartic_isCoprime_derivative :
    IsCoprime (sectionFiveQuartic K) (sectionFiveQuartic K).derivative := by
  refine ⟨Polynomial.C (1 / 455 : K) * (12 * Polynomial.X + 13),
    -(Polynomial.C (1 / 455 : K) * (3 * Polynomial.X ^ 2 + 3 * Polynomial.X)), ?_⟩
  have h455 : (455 : K) ≠ 0 := by norm_num
  have hb := congrArg (fun p => Polynomial.C (1 / 455 : K) * p) (sectionFiveQuartic_bezout (K := K))
  have hrhs : Polynomial.C (1 / 455 : K) * Polynomial.C (455 : K) = 1 := by
    rw [← Polynomial.C_mul, one_div_mul_cancel h455, Polynomial.C_1]
  rw [hrhs] at hb
  linear_combination hb

omit [CharZero K] in
theorem sectionFiveQuartic_eval_neg_one :
    (sectionFiveQuartic K).eval (-1) = 455 := by
  unfold sectionFiveQuartic
  simp
  norm_num

theorem sectionFiveQuartic_natDegree : (sectionFiveQuartic K).natDegree = 4 := by
  unfold sectionFiveQuartic
  compute_degree!

theorem sectionFiveF1_ode :
    6 * polyC3 K * (sectionFiveF1 (K := K)).derivative -
      10 * (polyC3 K).derivative * sectionFiveF1 (K := K) = (polyC3 K) ^ 2 := by
  let U : Polynomial K := Polynomial.X ^ 9 * (Polynomial.X + 1) ^ 2 * sectionFiveQuartic K
  have hint : 6 * polyC3 K * U.derivative - 10 * (polyC3 K).derivative * U =
      Polynomial.C (-910 : K) * (polyC3 K) ^ 2 := by
    dsimp only [U]
    unfold polyC3 sectionFiveQuartic
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_ofNat, Polynomial.C_neg,
      Polynomial.C_ofNat, Nat.cast_ofNat]
    ring
  have hdef : sectionFiveF1 (K := K) = Polynomial.C (-1 / 910 : K) * U := rfl
  rw [hdef, Polynomial.derivative_C_mul]
  calc 6 * polyC3 K * (Polynomial.C (-1 / 910 : K) * U.derivative) -
        10 * (polyC3 K).derivative * (Polynomial.C (-1 / 910 : K) * U)
      = Polynomial.C (-1 / 910 : K) *
          (6 * polyC3 K * U.derivative - 10 * (polyC3 K).derivative * U) := by ring
    _ = (Polynomial.C (-1 / 910 : K) * Polynomial.C (-910 : K)) * (polyC3 K) ^ 2 := by
          rw [hint]; ring
    _ = (polyC3 K) ^ 2 := by
          rw [← Polynomial.C_mul]
          have h1 : (-1 / 910 : K) * (-910 : K) = 1 := by norm_num
          rw [h1, Polynomial.C_1, one_mul]

/-- **Homogeneous `C_3`-Wronskian ODE Classification**:
for `C_3(y) = y^8 (y + 1)` over any characteristic-zero field `K` and any `m ≥ 1`, any polynomial
`H ∈ K[y]` satisfying `3 C_3 H' = m C_3' H` either vanishes (`H = 0`) or has `3 ∣ m` and
`H = C c * C_3 ^ (m / 3)` for some scalar `c ∈ K`. -/
theorem eq_zero_or_div_three_of_wronskian_C3 {m : ℕ} (hm : 1 ≤ m) {H : Polynomial K}
    (hode : 3 * polyC3 K * H.derivative =
      Polynomial.C (m : K) * (polyC3 K).derivative * H) :
    (¬ (3 ∣ m) → H = 0) ∧
      (3 ∣ m → ∃ c : K, H = Polynomial.C c * (polyC3 K) ^ (m / 3)) := by
  have hC3_expand : polyC3 K = Polynomial.X ^ 9 + Polynomial.X ^ 8 := by
    unfold polyC3; ring
  have hC3_deriv : (polyC3 K).derivative =
      Polynomial.C 9 * Polynomial.X ^ 8 + Polynomial.C 8 * Polynomial.X ^ 7 := by
    rw [hC3_expand]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow]
    push_cast
    ext k; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have h_nonzero_props : ∀ {G : Polynomial K}, G ≠ 0 →
      3 * polyC3 K * G.derivative = Polynomial.C (m : K) * (polyC3 K).derivative * G →
      G.natDegree = 3 * m ∧ (3 ∣ m) := by
    intro G hG hGode
    obtain ⟨d, hd_def⟩ : ∃ d, G.natDegree = d := ⟨G.natDegree, rfl⟩
    have hlead : G.coeff d ≠ 0 := hd_def ▸ Polynomial.leadingCoeff_ne_zero.mpr hG
    have htop := congrArg (fun p : Polynomial K => p.coeff (d + 8)) hGode
    rw [hC3_deriv, hC3_expand] at htop
    have hL_top : ((3 * (Polynomial.X ^ 9 + Polynomial.X ^ 8) * G.derivative : Polynomial K)).coeff
        (d + 8) = 3 * (d : K) * G.coeff d := by
      have hexpL : (3 * (Polynomial.X ^ 9 + Polynomial.X ^ 8) * G.derivative : Polynomial K) =
          Polynomial.C 3 * (G.derivative * Polynomial.X ^ 9) +
            Polynomial.C 3 * (G.derivative * Polynomial.X ^ 8) := by
        simp only [Polynomial.C_ofNat]; ring
      rw [hexpL, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases d with
      | zero =>
        simp only [Nat.zero_add, Polynomial.coeff_mul_X_pow',
          Nat.not_le_of_gt (by decide : 8 < 9), ↓reduceIte, le_refl, Nat.sub_self,
          Polynomial.coeff_derivative, Nat.cast_zero]
        have hgt : G.coeff 1 = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hgt]
      | succ d' =>
        rw [show d' + 1 + 8 = d' + 9 by omega, Polynomial.coeff_mul_X_pow,
          show d' + 9 = (d' + 1) + 8 by omega, Polynomial.coeff_mul_X_pow,
          Polynomial.coeff_derivative, Polynomial.coeff_derivative]
        have hgt : G.coeff (d' + 1 + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hgt]
        push_cast
        ring
    have hR_top : ((Polynomial.C (m : K) *
        (Polynomial.C 9 * Polynomial.X ^ 8 + Polynomial.C 8 * Polynomial.X ^ 7) * G :
          Polynomial K)).coeff (d + 8) = 9 * (m : K) * G.coeff d := by
      have hexpR : (Polynomial.C (m : K) *
          (Polynomial.C 9 * Polynomial.X ^ 8 + Polynomial.C 8 * Polynomial.X ^ 7) * G :
            Polynomial K) =
          Polynomial.C (9 * (m : K)) * (G * Polynomial.X ^ 8) +
            Polynomial.C (8 * (m : K)) * (G * Polynomial.X ^ 7) := by
        simp only [Polynomial.C_mul, Polynomial.C_ofNat]; ring
      rw [hexpR, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow,
        show d + 8 = (d + 1) + 7 by omega, Polynomial.coeff_mul_X_pow]
      have hgt : G.coeff (d + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hgt]
      ring
    rw [hL_top, hR_top] at htop
    have hd_eq : d = 3 * m := by
      have hsub : (3 * (d : K) - 9 * (m : K)) * G.coeff d = 0 := by linear_combination htop
      have hlin := (mul_eq_zero.mp hsub).resolve_right hlead
      have hnat : ((3 * d : ℕ) : K) = ((9 * m : ℕ) : K) := by
        push_cast; linear_combination hlin
      have : 3 * d = 9 * m := Nat.cast_injective hnat
      omega
    have hsupp_ne : G.support.Nonempty := Polynomial.support_nonempty.mpr hG
    obtain ⟨r, hr_def⟩ : ∃ r, G.support.min' hsupp_ne = r := ⟨G.support.min' hsupp_ne, rfl⟩
    have hr_mem : r ∈ G.support := hr_def ▸ Finset.min'_mem G.support hsupp_ne
    have hr_ne : G.coeff r ≠ 0 := Polynomial.mem_support_iff.mp hr_mem
    have hr_min : ∀ s < r, G.coeff s = 0 := by
      intro s hs
      by_contra hs_ne
      have hle := Finset.min'_le G.support s (Polynomial.mem_support_iff.mpr hs_ne)
      omega
    have hbot := congrArg (fun p : Polynomial K => p.coeff (r + 7)) hGode
    rw [hC3_deriv, hC3_expand] at hbot
    have hL_bot : ((3 * (Polynomial.X ^ 9 + Polynomial.X ^ 8) * G.derivative : Polynomial K)).coeff
        (r + 7) = 3 * (r : K) * G.coeff r := by
      have hexpL : (3 * (Polynomial.X ^ 9 + Polynomial.X ^ 8) * G.derivative : Polynomial K) =
          Polynomial.C 3 * (G.derivative * Polynomial.X ^ 9) +
            Polynomial.C 3 * (G.derivative * Polynomial.X ^ 8) := by
        simp only [Polynomial.C_ofNat]; ring
      rw [hexpL, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases r with
      | zero =>
        simp [Polynomial.coeff_mul_X_pow']
      | succ r' =>
        cases r' with
        | zero =>
          simp only [Nat.reduceAdd, Polynomial.coeff_mul_X_pow',
            Nat.not_le_of_gt (by decide : 8 < 9), ↓reduceIte, le_refl, Nat.sub_self,
            Polynomial.coeff_derivative, Nat.cast_zero, zero_add, mul_one, mul_zero]
          push_cast; ring
        | succ r'' =>
          rw [show r'' + 1 + 1 + 7 = r'' + 9 by omega, Polynomial.coeff_mul_X_pow,
            show r'' + 9 = (r'' + 1) + 8 by omega, Polynomial.coeff_mul_X_pow,
            Polynomial.coeff_derivative, Polynomial.coeff_derivative]
          have hlow : G.coeff (r'' + 1) = 0 := hr_min (r'' + 1) (by omega)
          rw [hlow]
          push_cast; ring
    have hR_bot : ((Polynomial.C (m : K) *
        (Polynomial.C 9 * Polynomial.X ^ 8 + Polynomial.C 8 * Polynomial.X ^ 7) * G :
          Polynomial K)).coeff (r + 7) = 8 * (m : K) * G.coeff r := by
      have hexpR : (Polynomial.C (m : K) *
          (Polynomial.C 9 * Polynomial.X ^ 8 + Polynomial.C 8 * Polynomial.X ^ 7) * G :
            Polynomial K) =
          Polynomial.C (9 * (m : K)) * (G * Polynomial.X ^ 8) +
            Polynomial.C (8 * (m : K)) * (G * Polynomial.X ^ 7) := by
        simp only [Polynomial.C_mul, Polynomial.C_ofNat]; ring
      rw [hexpR, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow]
      cases r with
      | zero =>
        simp [Polynomial.coeff_mul_X_pow']
      | succ r' =>
        rw [show r' + 1 + 7 = r' + 8 by omega, Polynomial.coeff_mul_X_pow]
        have hlow : G.coeff r' = 0 := hr_min r' (by omega)
        rw [hlow]; ring
    rw [hL_bot, hR_bot] at hbot
    have h3r : 3 * r = 8 * m := by
      have hsub : (3 * (r : K) - 8 * (m : K)) * G.coeff r = 0 := by linear_combination hbot
      have hlin := (mul_eq_zero.mp hsub).resolve_right hr_ne
      have hnat : ((3 * r : ℕ) : K) = ((8 * m : ℕ) : K) := by
        push_cast; linear_combination hlin
      exact Nat.cast_injective hnat
    exact ⟨hd_def.trans hd_eq, ⟨3 * m - r, by omega⟩⟩
  refine ⟨fun hnot => ?_, fun hdvd => ?_⟩
  · by_contra hH
    exact hnot (h_nonzero_props hH hode).2
  · rcases hdvd with ⟨q, hmq⟩
    have hq_div : m / 3 = q := by omega
    rw [hq_div]
    let c := H.coeff (9 * q)
    refine ⟨c, ?_⟩
    let G := H - Polynomial.C c * (polyC3 K) ^ q
    by_contra hne
    have hG_ne : G ≠ 0 := sub_ne_zero.mpr hne
    have hC3q_ode : 3 * polyC3 K * (Polynomial.C c * (polyC3 K) ^ q).derivative =
        Polynomial.C (m : K) * (polyC3 K).derivative * (Polynomial.C c * (polyC3 K) ^ q) := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, hmq]
      push_cast
      have hq_pos : 1 ≤ q := by omega
      have hpow_split : polyC3 K * (polyC3 K) ^ (q - 1) = (polyC3 K) ^ q := by
        rw [← pow_succ', Nat.sub_add_cancel hq_pos]
      calc 3 * polyC3 K * (Polynomial.C c * (Polynomial.C (q : K) * (polyC3 K) ^ (q - 1) *
              (polyC3 K).derivative))
          = Polynomial.C c * (3 * Polynomial.C (q : K)) * (polyC3 K).derivative *
              (polyC3 K * (polyC3 K) ^ (q - 1)) := by ring
        _ = Polynomial.C (3 * (q : K)) * (polyC3 K).derivative *
              (Polynomial.C c * (polyC3 K) ^ q) := by
            rw [hpow_split, Polynomial.C_mul, Polynomial.C_ofNat]; ring
    have hG_ode : 3 * polyC3 K * G.derivative =
        Polynomial.C (m : K) * (polyC3 K).derivative * G := by
      dsimp only [G]
      rw [Polynomial.derivative_sub, mul_sub, mul_sub, hode, hC3q_ode]
    have hG_deg : G.natDegree = 3 * m := (h_nonzero_props hG_ne hG_ode).1
    have hC3q_coeff : ((polyC3 K) ^ q).coeff (9 * q) = 1 := by
      have hdeg_pow : ((polyC3 K) ^ q).natDegree = 9 * q := by
        rw [Polynomial.natDegree_pow, polyC3_natDegree]; ring
      rw [← hdeg_pow]
      change ((polyC3 K) ^ q).leadingCoeff = 1
      rw [Polynomial.leadingCoeff_pow]
      have hlc : (polyC3 K).leadingCoeff = 1 := by
        unfold Polynomial.leadingCoeff
        rw [polyC3_natDegree, hC3_expand]
        simp [Polynomial.coeff_X_pow]
      rw [hlc, one_pow]
    have hG_coeff_top : G.coeff (3 * m) = 0 := by
      have h3m : 3 * m = 9 * q := by omega
      rw [h3m]
      dsimp only [G, c]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hC3q_coeff, mul_one, sub_self]
    have hG_lead_ne : G.coeff G.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
    rw [hG_deg] at hG_lead_ne
    exact hG_lead_ne hG_coeff_top

end ODEAndQuartic

/-! ### 3. Right-Edge `y`-Rescaling Normalization and the 13-Step `Q^2 - P^3` Wronskian Cascade -/

section NormalizationAndCascade

/-- Diagonal `y`-coordinate rescaling `(x, y) ↦ (x, α y)` on `MvPolynomial (Fin 2) R`. -/
noncomputable def scaleY {R : Type*} [CommRing R] (α : R) :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.C α * MvPolynomial.X 1]

@[simp]
theorem scaleY_C {R : Type*} [CommRing R] (α r : R) :
    scaleY α (MvPolynomial.C r) = MvPolynomial.C r := by
  unfold scaleY; simp

@[simp]
theorem scaleY_X_zero {R : Type*} [CommRing R] (α : R) :
    scaleY α (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = MvPolynomial.X 0 := by
  unfold scaleY; simp

@[simp]
theorem scaleY_X_one {R : Type*} [CommRing R] (α : R) :
    scaleY α (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
      MvPolynomial.C α * MvPolynomial.X 1 := by
  unfold scaleY; simp

theorem coeffXY_scaleY {R : Type*} [CommRing R] (α : R) (P : MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (scaleY α P) i j = α ^ j * coeffXY P i j := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    have h1 : d = xyExp (d 0) (d 1) := by
      apply Finsupp.ext; intro k; fin_cases k <;> simp [xyExp]
    have hd : MvPolynomial.monomial d r =
        MvPolynomial.C r * MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
      conv_lhs => rw [h1]
      rw [mul_assoc, X_zero_pow_mul_X_one_pow, MvPolynomial.C_mul_monomial, mul_one]
    have hd_scaled : scaleY α (MvPolynomial.monomial d r) =
        MvPolynomial.monomial d (α ^ (d 1) * r) := by
      rw [hd, map_mul, map_mul, map_pow, map_pow, scaleY_C, scaleY_X_zero, scaleY_X_one,
        mul_pow, ← MvPolynomial.C_pow]
      calc MvPolynomial.C r * MvPolynomial.X 0 ^ d 0 *
            (MvPolynomial.C (α ^ d 1) * MvPolynomial.X 1 ^ d 1)
          = MvPolynomial.C (α ^ d 1 * r) *
              (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) := by
            rw [MvPolynomial.C_mul]; ring
        _ = MvPolynomial.monomial d (α ^ d 1 * r) := by
            rw [X_zero_pow_mul_X_one_pow, MvPolynomial.C_mul_monomial, mul_one, ← h1]
    rw [hd_scaled]
    unfold coeffXY
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have hj : d 1 = j := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      rw [hj]
    · ring
  | add A B ihA ihB =>
    have hL : coeffXY (scaleY α (A + B)) i j =
        coeffXY (scaleY α A) i j + coeffXY (scaleY α B) i j := by
      unfold coeffXY; rw [map_add]; rfl
    have hR : coeffXY (A + B) i j = coeffXY A i j + coeffXY B i j := rfl
    rw [hL, hR, ihA, ihB]
    ring

theorem scaleY_liftY {R : Type*} [CommRing R] (α : R) (g : Polynomial R) :
    scaleY α (liftY g) = liftY (g.comp (Polynomial.C α * Polynomial.X)) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.add_comp, map_add]
  | monomial j r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftY_C, liftY_X,
      map_mul, map_pow, scaleY_C, scaleY_X_one, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, liftY_C, map_mul, liftY_C, liftY_X]

theorem pderiv_zero_scaleY {R : Type*} [CommRing R] (α : R) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv (0 : Fin 2) (scaleY α P) =
      scaleY α (MvPolynomial.pderiv (0 : Fin 2) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add A B ihA ihB => simp [ihA, ihB]
  | mul_X A k ihA =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ihA]
    fin_cases k
    · dsimp; simp
    · dsimp
      have h01 : MvPolynomial.pderiv (0 : Fin 2)
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp [h01]

theorem pderiv_one_scaleY {R : Type*} [CommRing R] (α : R) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv (1 : Fin 2) (scaleY α P) =
      MvPolynomial.C α * scaleY α (MvPolynomial.pderiv (1 : Fin 2) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add A B ihA ihB => simp [ihA, ihB, mul_add]
  | mul_X A k ihA =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ihA]
    fin_cases k
    · dsimp
      have h10 : MvPolynomial.pderiv (1 : Fin 2)
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp [h10]; ring
    · dsimp; simp; ring

theorem jacobianBracket_C_mul_scaleY {R : Type*} [CommRing R] (M_P M_Q α : R)
    (P Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (MvPolynomial.C M_P * scaleY α P) (MvPolynomial.C M_Q * scaleY α Q) =
      MvPolynomial.C (M_P * M_Q * α) * scaleY α (jacobianBracket P Q) := by
  unfold jacobianBracket
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    pderiv_zero_scaleY, pderiv_one_scaleY, map_sub, map_mul]
  ring

private theorem coeffXY_C_mul_scaleY {R : Type*} [CommRing R] (M α : R)
    (P : MvPolynomial (Fin 2) R) (i j : ℕ) :
    coeffXY (MvPolynomial.C M * scaleY α P) i j = M * α ^ j * coeffXY P i j := by
  calc coeffXY (MvPolynomial.C M * scaleY α P) i j
      = M * coeffXY (scaleY α P) i j := MvPolynomial.coeff_C_mul (xyExp i j) M (scaleY α P)
    _ = M * α ^ j * coeffXY P i j := by rw [coeffXY_scaleY]; ring

variable {K : Type*} [Field K] [CharZero K]

/-- **Right-edge factorization and `y`-rescaling normalization**:
normalizes `P_6(y) = C_3(y)^2` and `Q_9(y) = C_3(y)^3` over `K` while preserving exact support. -/
theorem sectionFive_rightEdge_normalization {P Q : MvPolynomial (Fin 2) K}
    {c : K} {g_Y : Polynomial K} (hc : c ≠ 0)
    (hPx : ∀ d ∈ P.support, d 0 ≤ 6)
    (hP6 : ∀ j, coeffXY P 6 j ≠ 0 → 16 ≤ j ∧ j ≤ 18)
    (h616 : coeffXY P 6 16 ≠ 0) (h618 : coeffXY P 6 18 ≠ 0)
    (hQx : ∀ d ∈ Q.support, d 0 ≤ 9)
    (hQ9 : ∀ j, coeffXY Q 9 j ≠ 0 → 24 ≤ j ∧ j ≤ 27)
    (hQ9_ne : ∃ j ∈ Finset.Icc 24 27, coeffXY Q 9 j ≠ 0)
    (hBr : jacobianBracket P Q = MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y) :
    ∃ (α M_P M_Q cn : K) (gn : Polynomial K),
      α ≠ 0 ∧ M_P ≠ 0 ∧ M_Q ≠ 0 ∧ cn ≠ 0 ∧
      let Pn := MvPolynomial.C M_P * scaleY α P
      let Qn := MvPolynomial.C M_Q * scaleY α Q
      (∀ i j, coeffXY Pn i j ≠ 0 ↔ coeffXY P i j ≠ 0) ∧
      (∀ i j, coeffXY Qn i j ≠ 0 ↔ coeffXY Q i j ≠ 0) ∧
      (toPolyX Pn).coeff 6 = (polyC3 K) ^ 2 ∧
      (toPolyX Qn).coeff 9 = (polyC3 K) ^ 3 ∧
      jacobianBracket Pn Qn = MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn := by
  let u₀ := coeffXY P 6 16
  let u₁ := coeffXY P 6 17
  let u₂ := coeffXY P 6 18
  let v₀ := coeffXY Q 9 24
  let v₁ := coeffXY Q 9 25
  let v₂ := coeffXY Q 9 26
  let v₃ := coeffXY Q 9 27
  let u : Polynomial K := Polynomial.C u₀ + Polynomial.C u₁ * Polynomial.X +
    Polynomial.C u₂ * Polynomial.X ^ 2
  let v : Polynomial K := Polynomial.C v₀ + Polynomial.C v₁ * Polynomial.X +
    Polynomial.C v₂ * Polynomial.X ^ 2 + Polynomial.C v₃ * Polynomial.X ^ 3
  have hP6_eq : (toPolyX P).coeff 6 = Polynomial.X ^ 16 * u := by
    ext j
    rw [coeff_coeff_toPolyX]
    dsimp only [u]
    have hmul : Polynomial.X ^ 16 * (Polynomial.C u₀ + Polynomial.C u₁ * Polynomial.X +
        Polynomial.C u₂ * Polynomial.X ^ 2) =
        Polynomial.C u₀ * Polynomial.X ^ 16 + Polynomial.C u₁ * Polynomial.X ^ 17 +
          Polynomial.C u₂ * Polynomial.X ^ 18 := by ring
    rw [hmul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h16 : j = 16
    · subst h16; simp [u₀]
    · by_cases h17 : j = 17
      · subst h17; simp [u₁]
      · by_cases h18 : j = 18
        · subst h18; simp [u₂]
        · have h0 : coeffXY P 6 j = 0 := by
            by_contra hne
            have ⟨hlo, hhi⟩ := hP6 j hne
            omega
          rw [h0]
          have : 16 ≠ j := Ne.symm h16
          have : 17 ≠ j := Ne.symm h17
          have : 18 ≠ j := Ne.symm h18
          simp [*]
  have hQ9_eq : (toPolyX Q).coeff 9 = Polynomial.X ^ 24 * v := by
    ext j
    rw [coeff_coeff_toPolyX]
    dsimp only [v]
    have hmul : Polynomial.X ^ 24 * (Polynomial.C v₀ + Polynomial.C v₁ * Polynomial.X +
        Polynomial.C v₂ * Polynomial.X ^ 2 + Polynomial.C v₃ * Polynomial.X ^ 3) =
        Polynomial.C v₀ * Polynomial.X ^ 24 + Polynomial.C v₁ * Polynomial.X ^ 25 +
          Polynomial.C v₂ * Polynomial.X ^ 26 + Polynomial.C v₃ * Polynomial.X ^ 27 := by ring
    rw [hmul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h24 : j = 24
    · subst h24; simp [v₀]
    · by_cases h25 : j = 25
      · subst h25; simp [v₁]
      · by_cases h26 : j = 26
        · subst h26; simp [v₂]
        · by_cases h27 : j = 27
          · subst h27; simp [v₃]
          · have h0 : coeffXY Q 9 j = 0 := by
              by_contra hne
              have ⟨hlo, hhi⟩ := hQ9 j hne
              omega
            rw [h0]
            have : 24 ≠ j := Ne.symm h24
            have : 25 ≠ j := Ne.symm h25
            have : 26 ≠ j := Ne.symm h26
            have : 27 ≠ j := Ne.symm h27
            simp [*]
  have hv_ne : v ≠ 0 := by
    rcases hQ9_ne with ⟨j, _, hj_ne⟩
    intro hv0
    have h0 : ((toPolyX Q).coeff 9).coeff j = 0 := by rw [hQ9_eq, hv0]; simp
    rw [coeff_coeff_toPolyX] at h0
    exact hj_ne h0
  have hbr14 : (toPolyX (jacobianBracket P Q)).coeff 14 = 0 := by
    rw [hBr, map_add, map_mul, toPolyX_C, toPolyX_X_zero, toPolyX_liftY,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have htop14 := coeff_top_toPolyX_jacobianBracket (a := 6) (b := 9) (by omega)
    (fun i hi => coeff_toPolyX_eq_zero_of_gt hPx hi)
    (fun k hk => coeff_toPolyX_eq_zero_of_gt hQx hk)
  change (toPolyX (jacobianBracket P Q)).coeff 14 = _ at htop14
  rw [hbr14, hP6_eq, hQ9_eq] at htop14
  have hfactor :
      Polynomial.C ((6 : ℕ) : K) * (Polynomial.X ^ 16 * u) * (Polynomial.X ^ 24 * v).derivative -
        Polynomial.C ((9 : ℕ) : K) * (Polynomial.X ^ 16 * u).derivative * (Polynomial.X ^ 24 * v) =
      3 * Polynomial.X ^ 40 * (2 * u * v.derivative - 3 * u.derivative * v) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X_pow]
    norm_num
    simp only [Polynomial.C_ofNat]
    ring
  rw [hfactor] at htop14
  have h3x40_ne : (3 * Polynomial.X ^ 40 : Polynomial K) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 40 Polynomial.X_ne_zero)
  have h2uv : 2 * u * v.derivative = 3 * u.derivative * v :=
    sub_eq_zero.mp ((mul_eq_zero.mp htop14.symm).resolve_left h3x40_ne)
  obtain ⟨_, hv₃, α, hα, hu_fac, hv_fac⟩ :=
    rightEdge_square_cube_factorization h616 h618 hv_ne h2uv
  let M_P := (u₂ * α ^ 18)⁻¹
  let M_Q := (v₃ * α ^ 27)⁻¹
  have hMP : M_P ≠ 0 := inv_ne_zero (mul_ne_zero h618 (pow_ne_zero 18 hα))
  have hMQ : M_Q ≠ 0 := inv_ne_zero (mul_ne_zero hv₃ (pow_ne_zero 27 hα))
  let cn := M_P * M_Q * α * c
  have hcn : cn ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hMP hMQ) hα) hc
  let gn := Polynomial.C (M_P * M_Q * α) * g_Y.comp (Polynomial.C α * Polynomial.X)
  refine ⟨α, M_P, M_Q, cn, gn, hα, hMP, hMQ, hcn, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [coeffXY_C_mul_scaleY]
    have hmul_ne : M_P * α ^ j ≠ 0 := mul_ne_zero hMP (pow_ne_zero j hα)
    exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hmul_ne h⟩
  · intro i j
    rw [coeffXY_C_mul_scaleY]
    have hmul_ne : M_Q * α ^ j ≠ 0 := mul_ne_zero hMQ (pow_ne_zero j hα)
    exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hmul_ne h⟩
  · ext j
    rw [coeff_coeff_toPolyX, coeffXY_C_mul_scaleY, ← coeff_coeff_toPolyX, hP6_eq]
    dsimp only [u]; rw [hu_fac]
    have hexp1 : Polynomial.X ^ 16 * (Polynomial.C u₂ * (Polynomial.X + Polynomial.C α) ^ 2) =
        Polynomial.C u₂ * Polynomial.X ^ 18 + Polynomial.C (2 * u₂ * α) * Polynomial.X ^ 17 +
          Polynomial.C (u₂ * α ^ 2) * Polynomial.X ^ 16 := by
      simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]; ring
    have hexp2 : (polyC3 K) ^ 2 =
        Polynomial.X ^ 18 + Polynomial.C 2 * Polynomial.X ^ 17 + Polynomial.X ^ 16 := by
      unfold polyC3; simp only [Polynomial.C_ofNat]; ring
    rw [hexp1, hexp2]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hu₂ : u₂ ≠ 0 := h618
    by_cases h18 : j = 18
    · subst h18; dsimp only [M_P]; simp; field_simp
    · by_cases h17 : j = 17
      · subst h17; dsimp only [M_P]; simp; field_simp
      · by_cases h16 : j = 16
        · subst h16; dsimp only [M_P]; simp; field_simp
        · simp only [h18, h17, h16, ↓reduceIte, add_zero, mul_zero]
  · ext j
    rw [coeff_coeff_toPolyX, coeffXY_C_mul_scaleY, ← coeff_coeff_toPolyX, hQ9_eq]
    dsimp only [v]; rw [hv_fac]
    have hexp1 : Polynomial.X ^ 24 * (Polynomial.C v₃ * (Polynomial.X + Polynomial.C α) ^ 3) =
        Polynomial.C v₃ * Polynomial.X ^ 27 + Polynomial.C (3 * v₃ * α) * Polynomial.X ^ 26 +
          Polynomial.C (3 * v₃ * α ^ 2) * Polynomial.X ^ 25 +
          Polynomial.C (v₃ * α ^ 3) * Polynomial.X ^ 24 := by
      simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]; ring
    have hexp2 : (polyC3 K) ^ 3 =
        Polynomial.X ^ 27 + Polynomial.C 3 * Polynomial.X ^ 26 +
          Polynomial.C 3 * Polynomial.X ^ 25 + Polynomial.X ^ 24 := by
      unfold polyC3; simp only [Polynomial.C_ofNat]; ring
    rw [hexp1, hexp2]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h27 : j = 27
    · subst h27; dsimp only [M_Q]; simp; field_simp
    · by_cases h26 : j = 26
      · subst h26; dsimp only [M_Q]; simp; field_simp
      · by_cases h25 : j = 25
        · subst h25; dsimp only [M_Q]; simp; field_simp
        · by_cases h24 : j = 24
          · subst h24; dsimp only [M_Q]; simp; field_simp
          · simp only [h27, h26, h25, h24, ↓reduceIte, add_zero, mul_zero]
  · rw [jacobianBracket_C_mul_scaleY, hBr, (scaleY α).map_add, (scaleY α).map_mul,
      scaleY_C, scaleY_X_zero, scaleY_liftY, mul_add]
    dsimp only [cn, gn]
    rw [← mul_assoc, ← MvPolynomial.C_mul, liftY.map_mul, liftY_C]

private theorem bracket_P_quad_eq {R : Type*} [CommRing R]
    (P Q : MvPolynomial (Fin 2) R) (a b : R) :
    jacobianBracket P (Q ^ 2 - P ^ 3 - MvPolynomial.C a * P - MvPolynomial.C b) =
      2 * Q * jacobianBracket P Q := by
  unfold jacobianBracket
  simp only [map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C]
  ring

private theorem wronskian_step_of_bracket_le_ten
    {P' H : MvPolynomial (Fin 2) K} {M : ℕ} (hM : 6 ≤ M)
    (hP_hi : ∀ i, 6 < i → (toPolyX P').coeff i = 0)
    (hP6 : (toPolyX P').coeff 6 = (polyC3 K) ^ 2)
    (hH_hi : ∀ k, M < k → (toPolyX H).coeff k = 0)
    (hBr_hi : (toPolyX (jacobianBracket P' H)).coeff (M + 5) = 0) :
    (¬ (3 ∣ M) → ∀ k, M - 1 < k → (toPolyX H).coeff k = 0) ∧
      (3 ∣ M → ∃ γ : K, (toPolyX H).coeff M = Polynomial.C γ * (polyC3 K) ^ (M / 3)) := by
  have htop := coeff_top_toPolyX_jacobianBracket (a := 6) (b := M) (by omega) hP_hi hH_hi
  rw [show 6 + M - 1 = M + 5 by omega, hBr_hi, hP6] at htop
  have hfactor :
      Polynomial.C ((6 : ℕ) : K) * (polyC3 K) ^ 2 * ((toPolyX H).coeff M).derivative -
        Polynomial.C (M : K) * ((polyC3 K) ^ 2).derivative * (toPolyX H).coeff M =
      2 * polyC3 K *
        (3 * polyC3 K * ((toPolyX H).coeff M).derivative -
          Polynomial.C (M : K) * (polyC3 K).derivative * (toPolyX H).coeff M) := by
    rw [Polynomial.derivative_pow]
    norm_num
    simp only [Polynomial.C_ofNat]
    ring
  rw [hfactor] at htop
  have h2C3 : 2 * polyC3 K ≠ 0 := mul_ne_zero two_ne_zero polyC3_ne_zero
  have hode : 3 * polyC3 K * ((toPolyX H).coeff M).derivative =
      Polynomial.C (M : K) * (polyC3 K).derivative * (toPolyX H).coeff M :=
    sub_eq_zero.mp ((mul_eq_zero.mp htop.symm).resolve_left h2C3)
  have ⟨hnot3, hdiv3⟩ := eq_zero_or_div_three_of_wronskian_C3 (by omega) hode
  refine ⟨fun hn k hk => ?_, hdiv3⟩
  by_cases hkM : k = M
  · subst hkM; exact hnot3 hn
  · exact hH_hi k (by omega)

private theorem coeff_mul_eq_zero_of_gt {S : Type*} [CommRing S] {A B : Polynomial S}
    {a b k : ℕ} (hA : ∀ i, a < i → A.coeff i = 0) (hB : ∀ j, b < j → B.coeff j = 0)
    (hk : a + b < k) : (A * B).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  by_cases hp1 : a < p.1
  · rw [hA p.1 hp1, zero_mul]
  · rw [hB p.2 (by omega), mul_zero]

private theorem coeff_top_mul {S : Type*} [CommRing S] {A B : Polynomial S}
    {a b : ℕ} (hA : ∀ i, a < i → A.coeff i = 0) (hB : ∀ j, b < j → B.coeff j = 0) :
    (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single_of_mem (a, b) (Finset.mem_antidiagonal.mpr rfl) fun p hp hne => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  by_cases hp1 : a < p.1
  · rw [hA p.1 hp1, zero_mul]
  · have hp2 : b < p.2 := by
      by_contra hle; apply hne; ext <;> omega
    rw [hB p.2 hp2, mul_zero]

/-- **13-step finite polynomial Wronskian cascade on `Q^2 - P^3`** (eliminating `α_2, α_1, α_0, λ`
and proving `Δ_5 = 2 c_n f_1(y)` purely inside `K[x, y]` without Laurent power series). -/
theorem sectionFive_delta_cascade {Pn Qn : MvPolynomial (Fin 2) K}
    {cn : K} {gn : Polynomial K}
    (hPn_hi : ∀ i, 6 < i → (toPolyX Pn).coeff i = 0)
    (hPn6 : (toPolyX Pn).coeff 6 = (polyC3 K) ^ 2)
    (hQn_hi : ∀ i, 9 < i → (toPolyX Qn).coeff i = 0)
    (hQn9 : (toPolyX Qn).coeff 9 = (polyC3 K) ^ 3)
    (hBr : jacobianBracket Pn Qn = MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn) :
    ∃ (β_P α_2 α_0 lam : K),
      let P₁ := Pn + MvPolynomial.C β_P
      let Q₂ := Qn - MvPolynomial.C α_2 * Pn - MvPolynomial.C α_0
      let Δ := Q₂ ^ 2 - P₁ ^ 3 - MvPolynomial.C (2 * lam) * P₁
      (∀ i, 6 < i → (toPolyX P₁).coeff i = 0) ∧
      (toPolyX P₁).coeff 6 = (polyC3 K) ^ 2 ∧
      (∀ i, 1 ≤ i → (toPolyX P₁).coeff i = (toPolyX Pn).coeff i) ∧
      (∀ i, 9 < i → (toPolyX Q₂).coeff i = 0) ∧
      (toPolyX Q₂).coeff 9 = (polyC3 K) ^ 3 ∧
      (toPolyX Q₂).coeff 8 =
        Polynomial.C (3 / 2 : K) * polyC3 K * (toPolyX P₁).coeff 5 ∧
      (∀ k, 5 < k → (toPolyX Δ).coeff k = 0) ∧
      (toPolyX Δ).coeff 5 = Polynomial.C (2 * cn) * sectionFiveF1 (K := K) ∧
      jacobianBracket P₁ Q₂ = MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn ∧
      jacobianBracket P₁ Δ =
        2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn) := by
  let pX := toPolyX Pn
  let qX := toPolyX Qn
  have hp2_hi : ∀ i, 12 < i → (pX ^ 2).coeff i = 0 := by
    intro i hi; rw [sq]; exact coeff_mul_eq_zero_of_gt hPn_hi hPn_hi (by omega)
  have hp2_12 : (pX ^ 2).coeff 12 = (polyC3 K) ^ 4 := by
    rw [sq, show (12 : ℕ) = 6 + 6 from rfl, coeff_top_mul hPn_hi hPn_hi, hPn6]; ring
  have hp3_hi : ∀ i, 18 < i → (pX ^ 3).coeff i = 0 := by
    intro i hi; rw [pow_succ]; exact coeff_mul_eq_zero_of_gt hp2_hi hPn_hi (by omega)
  have hp3_18 : (pX ^ 3).coeff 18 = (polyC3 K) ^ 6 := by
    rw [pow_succ, show (18 : ℕ) = 12 + 6 from rfl, coeff_top_mul hp2_hi hPn_hi, hp2_12, hPn6]
    ring
  have h2coeff : ∀ (U : Polynomial (Polynomial K)) (k : ℕ), (2 * U).coeff k = 2 * U.coeff k := by
    intro U k; rw [two_mul, Polynomial.coeff_add, two_mul]
  have hRHS_hi : ∀ (Q' : MvPolynomial (Fin 2) K),
      (∀ i, 9 < i → (toPolyX Q').coeff i = 0) →
      ∀ n, 10 < n →
        (toPolyX (2 * Q' * (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn))).coeff n = 0 := by
    intro Q' hQ' n hn
    rw [toPolyX.map_mul, toPolyX.map_mul, map_ofNat toPolyX]
    have h1 : ∀ i, 9 < i → (2 * toPolyX Q').coeff i = 0 := by
      intro i hi; rw [h2coeff, hQ' i hi, mul_zero]
    have h2 : ∀ j, 1 < j →
        (toPolyX (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn)).coeff j = 0 := by
      intro j hj
      rw [map_add, map_mul, toPolyX_C, toPolyX_X_zero, toPolyX_liftY,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      have h1j : 1 ≠ j := by omega
      have hj0 : j ≠ 0 := by omega
      simp [h1j, hj0]
    exact coeff_mul_eq_zero_of_gt h1 h2 (by omega)
  let H₀ := Qn ^ 2 - Pn ^ 3
  have hBr₀ : jacobianBracket Pn H₀ =
      2 * Qn * (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn) := by
    have := bracket_P_quad_eq Pn Qn 0 0
    simp only [map_zero, zero_mul, sub_zero] at this
    rw [this, hBr]
  have hH₀_17 : ∀ k, 17 < k → (toPolyX H₀).coeff k = 0 := by
    intro k hk
    dsimp only [H₀]
    rw [map_sub, map_pow, map_pow, Polynomial.coeff_sub]
    by_cases hk18 : k = 18
    · subst hk18
      have hq2_18 : (qX ^ 2).coeff 18 = (polyC3 K) ^ 6 := by
        rw [sq, show (18 : ℕ) = 9 + 9 from rfl, coeff_top_mul hQn_hi hQn_hi, hQn9]; ring
      change (qX ^ 2).coeff 18 - (pX ^ 3).coeff 18 = 0
      rw [hq2_18, hp3_18, sub_self]
    · have hq2_hi : (qX ^ 2).coeff k = 0 := by
        rw [sq]; exact coeff_mul_eq_zero_of_gt hQn_hi hQn_hi (by omega)
      change (qX ^ 2).coeff k - (pX ^ 3).coeff k = 0
      rw [hq2_hi, hp3_hi k (by omega), sub_self]
  have hH₀_16 := (wronskian_step_of_bracket_le_ten (M := 17) (by omega) hPn_hi hPn6 hH₀_17
    (by rw [hBr₀]; exact hRHS_hi Qn hQn_hi 22 (by omega))).1 (by omega)
  have hH₀_15 := (wronskian_step_of_bracket_le_ten (M := 16) (by omega) hPn_hi hPn6 hH₀_16
    (by rw [hBr₀]; exact hRHS_hi Qn hQn_hi 21 (by omega))).1 (by omega)
  obtain ⟨c15, hc15⟩ := (wronskian_step_of_bracket_le_ten (M := 15) (by omega) hPn_hi hPn6 hH₀_15
    (by rw [hBr₀]; exact hRHS_hi Qn hQn_hi 20 (by omega))).2 ⟨5, rfl⟩
  let α_2 : K := c15 / 2
  let Q₁ := Qn - MvPolynomial.C α_2 * Pn
  have hQ₁_hi : ∀ i, 9 < i → (toPolyX Q₁).coeff i = 0 := by
    intro i hi
    dsimp only [Q₁]
    rw [map_sub, map_mul, toPolyX_C, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      hQn_hi i hi, hPn_hi i (by omega), mul_zero, sub_self]
  have hQ₁_9 : (toPolyX Q₁).coeff 9 = (polyC3 K) ^ 3 := by
    dsimp only [Q₁]
    rw [map_sub, map_mul, toPolyX_C, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      hQn9, hPn_hi 9 (by omega), mul_zero, sub_zero]
  have hBr_Q₁ : jacobianBracket Pn Q₁ =
      MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn := by
    dsimp only [Q₁]
    unfold jacobianBracket at *
    simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    linear_combination hBr
  let H₁ := Q₁ ^ 2 - Pn ^ 3
  have hBr₁ : jacobianBracket Pn H₁ =
      2 * Q₁ * (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn) := by
    have := bracket_P_quad_eq Pn Q₁ 0 0
    simp only [map_zero, zero_mul, sub_zero] at this
    rw [this, hBr_Q₁]
  have hH₁_id : H₁ = H₀ - MvPolynomial.C (2 * α_2) * (Pn * Qn) +
      MvPolynomial.C (α_2 ^ 2) * Pn ^ 2 := by
    dsimp only [H₁, H₀, Q₁]
    rw [MvPolynomial.C_mul, MvPolynomial.C_pow, map_ofNat]
    ring
  have hH₁_14 : ∀ k, 14 < k → (toPolyX H₁).coeff k = 0 := by
    intro k hk
    rw [hH₁_id, toPolyX.map_add, toPolyX.map_sub, toPolyX.map_mul, toPolyX.map_mul,
      toPolyX.map_mul, toPolyX_C, toPolyX_C, toPolyX.map_pow,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hp2_k : (pX ^ 2).coeff k = 0 := hp2_hi k (by omega)
    change (toPolyX H₀).coeff k - Polynomial.C (2 * α_2) * (pX * qX).coeff k +
      Polynomial.C (α_2 ^ 2) * (pX ^ 2).coeff k = 0
    rw [hp2_k, mul_zero, add_zero]
    by_cases hk15 : k = 15
    · subst hk15
      have hpq15 : (pX * qX).coeff 15 = (polyC3 K) ^ 5 := by
        rw [show (15 : ℕ) = 6 + 9 from rfl, coeff_top_mul hPn_hi hQn_hi, hPn6, hQn9]; ring
      rw [hc15, hpq15]
      dsimp only [α_2]
      have h2 : (2 : K) * (c15 / 2) = c15 := by ring
      rw [h2]; norm_num
    · rw [hH₀_15 k (by omega), coeff_mul_eq_zero_of_gt hPn_hi hQn_hi (by omega), mul_zero, sub_self]
  have hH₁_13 := (wronskian_step_of_bracket_le_ten (M := 14) (by omega) hPn_hi hPn6 hH₁_14
    (by rw [hBr₁]; exact hRHS_hi Q₁ hQ₁_hi 19 (by omega))).1 (by omega)
  have hH₁_12 := (wronskian_step_of_bracket_le_ten (M := 13) (by omega) hPn_hi hPn6 hH₁_13
    (by rw [hBr₁]; exact hRHS_hi Q₁ hQ₁_hi 18 (by omega))).1 (by omega)
  obtain ⟨c12, hc12⟩ := (wronskian_step_of_bracket_le_ten (M := 12) (by omega) hPn_hi hPn6 hH₁_12
    (by rw [hBr₁]; exact hRHS_hi Q₁ hQ₁_hi 17 (by omega))).2 ⟨4, rfl⟩
  let β_P : K := c12 / 3
  let P₁ := Pn + MvPolynomial.C β_P
  have hP₁_hi : ∀ i, 6 < i → (toPolyX P₁).coeff i = 0 := by
    intro i hi
    dsimp only [P₁]
    rw [map_add, toPolyX_C, Polynomial.coeff_add, hPn_hi i hi, Polynomial.coeff_C]
    have hi0 : i ≠ 0 := by omega
    simp [hi0]
  have hP₁_pos : ∀ i, 1 ≤ i → (toPolyX P₁).coeff i = (toPolyX Pn).coeff i := by
    intro i hi
    dsimp only [P₁]
    rw [map_add, toPolyX_C, Polynomial.coeff_add, Polynomial.coeff_C]
    have hi0 : i ≠ 0 := by omega
    simp [hi0]
  have hP₁_6 : (toPolyX P₁).coeff 6 = (polyC3 K) ^ 2 := by
    rw [hP₁_pos 6 (by omega), hPn6]
  have hBr_P₁Q₁ : jacobianBracket P₁ Q₁ =
      MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn := by
    dsimp only [P₁]
    rw [jacobianBracket_add_left, jacobianBracket_C_left, add_zero, hBr_Q₁]
  let H₂ := Q₁ ^ 2 - P₁ ^ 3
  have hBr₂ : jacobianBracket P₁ H₂ =
      2 * Q₁ * (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn) := by
    have := bracket_P_quad_eq P₁ Q₁ 0 0
    simp only [map_zero, zero_mul, sub_zero] at this
    rw [this, hBr_P₁Q₁]
  have hH₂_id : H₂ = H₁ - MvPolynomial.C (3 * β_P) * Pn ^ 2 -
      MvPolynomial.C (3 * β_P ^ 2) * Pn - MvPolynomial.C (β_P ^ 3) := by
    dsimp only [H₂, H₁, P₁]
    rw [MvPolynomial.C_mul, MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_pow,
      map_ofNat]
    ring
  have hH₂_11 : ∀ k, 11 < k → (toPolyX H₂).coeff k = 0 := by
    intro k hk
    rw [hH₂_id, toPolyX.map_sub, toPolyX.map_sub, toPolyX.map_sub,
      toPolyX.map_mul, toPolyX.map_mul, toPolyX_C, toPolyX_C, toPolyX_C,
      toPolyX.map_pow, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, sub_zero, hPn_hi k (by omega), mul_zero]
    change (toPolyX H₁).coeff k - Polynomial.C (3 * β_P) * (pX ^ 2).coeff k = 0
    by_cases hk12 : k = 12
    · subst hk12
      rw [hc12, hp2_12]
      dsimp only [β_P]
      have h3 : (3 : K) * (c12 / 3) = c12 := by ring
      rw [h3]; norm_num
    · rw [hH₁_12 k (by omega), hp2_hi k (by omega), mul_zero, sub_self]
  have hH₂_10 := (wronskian_step_of_bracket_le_ten (M := 11) (by omega) hP₁_hi hP₁_6 hH₂_11
    (by rw [hBr₂]; exact hRHS_hi Q₁ hQ₁_hi 16 (by omega))).1 (by omega)
  have hH₂_9 := (wronskian_step_of_bracket_le_ten (M := 10) (by omega) hP₁_hi hP₁_6 hH₂_10
    (by rw [hBr₂]; exact hRHS_hi Q₁ hQ₁_hi 15 (by omega))).1 (by omega)
  obtain ⟨c9, hc9⟩ := (wronskian_step_of_bracket_le_ten (M := 9) (by omega) hP₁_hi hP₁_6 hH₂_9
    (by rw [hBr₂]; exact hRHS_hi Q₁ hQ₁_hi 14 (by omega))).2 ⟨3, rfl⟩
  let α_0 : K := c9 / 2
  let Q₂ := Q₁ - MvPolynomial.C α_0
  have hQ₂_hi : ∀ i, 9 < i → (toPolyX Q₂).coeff i = 0 := by
    intro i hi
    dsimp only [Q₂]
    rw [map_sub, toPolyX_C, Polynomial.coeff_sub, hQ₁_hi i hi, Polynomial.coeff_C]
    have hi0 : i ≠ 0 := by omega
    simp [hi0]
  have hQ₂_pos : ∀ i, 1 ≤ i → (toPolyX Q₂).coeff i = (toPolyX Q₁).coeff i := by
    intro i hi
    dsimp only [Q₂]
    rw [map_sub, toPolyX_C, Polynomial.coeff_sub, Polynomial.coeff_C]
    have hi0 : i ≠ 0 := by omega
    simp [hi0]
  have hQ₂_9 : (toPolyX Q₂).coeff 9 = (polyC3 K) ^ 3 := by
    rw [hQ₂_pos 9 (by omega), hQ₁_9]
  have hBr_P₁Q₂ : jacobianBracket P₁ Q₂ =
      MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn := by
    dsimp only [Q₂]
    rw [sub_eq_add_neg, jacobianBracket_add_right, ← map_neg, jacobianBracket_C_right,
      add_zero, hBr_P₁Q₁]
  let H₃ := Q₂ ^ 2 - P₁ ^ 3
  have hBr₃ : jacobianBracket P₁ H₃ =
      2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn) := by
    have := bracket_P_quad_eq P₁ Q₂ 0 0
    simp only [map_zero, zero_mul, sub_zero] at this
    rw [this, hBr_P₁Q₂]
  have hH₃_id : H₃ = H₂ - MvPolynomial.C (2 * α_0) * Q₁ + MvPolynomial.C (α_0 ^ 2) := by
    dsimp only [H₃, H₂, Q₂]
    rw [MvPolynomial.C_mul, MvPolynomial.C_pow, map_ofNat]
    ring
  have hH₃_8 : ∀ k, 8 < k → (toPolyX H₃).coeff k = 0 := by
    intro k hk
    rw [hH₃_id, toPolyX.map_add, toPolyX.map_sub, toPolyX.map_mul, toPolyX_C, toPolyX_C,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, add_zero]
    by_cases hk9 : k = 9
    · subst hk9
      rw [hc9, hQ₁_9]
      dsimp only [α_0]
      have h2 : (2 : K) * (c9 / 2) = c9 := by ring
      rw [h2]; norm_num
    · rw [hH₂_9 k (by omega), hQ₁_hi k (by omega), mul_zero, sub_self]
  have hH₃_7 := (wronskian_step_of_bracket_le_ten (M := 8) (by omega) hP₁_hi hP₁_6 hH₃_8
    (by rw [hBr₃]; exact hRHS_hi Q₂ hQ₂_hi 13 (by omega))).1 (by omega)
  have hH₃_6 := (wronskian_step_of_bracket_le_ten (M := 7) (by omega) hP₁_hi hP₁_6 hH₃_7
    (by rw [hBr₃]; exact hRHS_hi Q₂ hQ₂_hi 12 (by omega))).1 (by omega)
  obtain ⟨c6, hc6⟩ := (wronskian_step_of_bracket_le_ten (M := 6) (by omega) hP₁_hi hP₁_6 hH₃_6
    (by rw [hBr₃]; exact hRHS_hi Q₂ hQ₂_hi 11 (by omega))).2 ⟨2, rfl⟩
  let lam : K := c6 / 2
  let Δ := Q₂ ^ 2 - P₁ ^ 3 - MvPolynomial.C (2 * lam) * P₁
  have hBrΔ : jacobianBracket P₁ Δ =
      2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn) := by
    have := bracket_P_quad_eq P₁ Q₂ (2 * lam) 0
    simp only [map_zero, sub_zero] at this
    rw [this, hBr_P₁Q₂]
  have hΔ_5 : ∀ k, 5 < k → (toPolyX Δ).coeff k = 0 := by
    intro k hk
    change (toPolyX (H₃ - MvPolynomial.C (2 * lam) * P₁)).coeff k = 0
    rw [map_sub, map_mul, toPolyX_C, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hk6 : k = 6
    · subst hk6
      rw [hc6, hP₁_6]
      dsimp only [lam]
      have h2 : (2 : K) * (c6 / 2) = c6 := by ring
      rw [h2]; norm_num
    · rw [hH₃_6 k (by omega), hP₁_hi k (by omega), mul_zero, sub_self]
  have hQ₂_8 : (toPolyX Q₂).coeff 8 =
      Polynomial.C (3 / 2 : K) * polyC3 K * (toPolyX P₁).coeff 5 := by
    have h17 : (toPolyX Δ).coeff 17 = 0 := hΔ_5 17 (by omega)
    change (toPolyX (Q₂ ^ 2 - P₁ ^ 3 - MvPolynomial.C (2 * lam) * P₁)).coeff 17 = 0 at h17
    rw [map_sub, map_sub, map_pow, map_pow, map_mul, toPolyX_C,
      Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      hP₁_hi 17 (by omega), mul_zero, sub_zero] at h17
    have hq2_17 : ((toPolyX Q₂) ^ 2).coeff 17 = 2 * (polyC3 K) ^ 3 * (toPolyX Q₂).coeff 8 := by
      rw [sq, Polynomial.coeff_mul]
      have hsub : ∀ p ∈ Finset.antidiagonal 17,
          p ≠ (9, 8) → p ≠ (8, 9) →
          (toPolyX Q₂).coeff p.1 * (toPolyX Q₂).coeff p.2 = 0 := by
        intro p hp h1 h2
        have hsum := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : 9 < p.1
        · rw [hQ₂_hi p.1 hp1, zero_mul]
        · have hp2 : 9 < p.2 := by
            by_contra hle
            by_cases heq9 : p.1 = 9
            · exact h1 (Prod.ext heq9 (by omega))
            · exact h2 (Prod.ext (by omega) (by omega))
          rw [hQ₂_hi p.2 hp2, mul_zero]
      have hm1 : ((9 : ℕ), (8 : ℕ)) ∈ Finset.antidiagonal 17 := Finset.mem_antidiagonal.mpr rfl
      have hm2 : ((8 : ℕ), (9 : ℕ)) ∈ (Finset.antidiagonal 17).erase (9, 8) :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_antidiagonal.mpr rfl⟩
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
        Finset.sum_eq_zero fun p hp =>
          hsub p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp),
        add_zero, hQ₂_9]
      ring
    have hp1_2_hi : ∀ i, 12 < i → ((toPolyX P₁) ^ 2).coeff i = 0 := by
      intro i hi; rw [sq]; exact coeff_mul_eq_zero_of_gt hP₁_hi hP₁_hi (by omega)
    have hp1_2_12 : ((toPolyX P₁) ^ 2).coeff 12 = (polyC3 K) ^ 4 := by
      rw [sq, show (12 : ℕ) = 6 + 6 from rfl, coeff_top_mul hP₁_hi hP₁_hi, hP₁_6]; ring
    have hp1_2_11 : ((toPolyX P₁) ^ 2).coeff 11 = 2 * (polyC3 K) ^ 2 * (toPolyX P₁).coeff 5 := by
      rw [sq, Polynomial.coeff_mul]
      have hsub : ∀ p ∈ Finset.antidiagonal 11,
          p ≠ (6, 5) → p ≠ (5, 6) →
          (toPolyX P₁).coeff p.1 * (toPolyX P₁).coeff p.2 = 0 := by
        intro p hp h1 h2
        have hsum := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : 6 < p.1
        · rw [hP₁_hi p.1 hp1, zero_mul]
        · have hp2 : 6 < p.2 := by
            by_contra hle
            by_cases heq6 : p.1 = 6
            · exact h1 (Prod.ext heq6 (by omega))
            · exact h2 (Prod.ext (by omega) (by omega))
          rw [hP₁_hi p.2 hp2, mul_zero]
      have hm1 : ((6 : ℕ), (5 : ℕ)) ∈ Finset.antidiagonal 11 := Finset.mem_antidiagonal.mpr rfl
      have hm2 : ((5 : ℕ), (6 : ℕ)) ∈ (Finset.antidiagonal 11).erase (6, 5) :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_antidiagonal.mpr rfl⟩
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
        Finset.sum_eq_zero fun p hp =>
          hsub p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp),
        add_zero, hP₁_6]
      ring
    have hp1_3_17 : ((toPolyX P₁) ^ 3).coeff 17 = 3 * (polyC3 K) ^ 4 * (toPolyX P₁).coeff 5 := by
      rw [pow_succ, Polynomial.coeff_mul]
      have hsub : ∀ p ∈ Finset.antidiagonal 17,
          p ≠ (12, 5) → p ≠ (11, 6) →
          ((toPolyX P₁) ^ 2).coeff p.1 * (toPolyX P₁).coeff p.2 = 0 := by
        intro p hp h1 h2
        have hsum := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : 12 < p.1
        · rw [hp1_2_hi p.1 hp1, zero_mul]
        · have hp2 : 6 < p.2 := by
            by_contra hle
            by_cases heq12 : p.1 = 12
            · exact h1 (Prod.ext heq12 (by omega))
            · exact h2 (Prod.ext (by omega) (by omega))
          rw [hP₁_hi p.2 hp2, mul_zero]
      have hm1 : ((12 : ℕ), (5 : ℕ)) ∈ Finset.antidiagonal 17 := Finset.mem_antidiagonal.mpr rfl
      have hm2 : ((11 : ℕ), (6 : ℕ)) ∈ (Finset.antidiagonal 17).erase (12, 5) :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_antidiagonal.mpr rfl⟩
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
        Finset.sum_eq_zero fun p hp =>
          hsub p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp),
        add_zero, hp1_2_12, hp1_2_11, hP₁_6]
      ring
    rw [hq2_17, hp1_3_17] at h17
    have hfac : (2 * (polyC3 K) ^ 3) *
        ((toPolyX Q₂).coeff 8 - Polynomial.C (3 / 2 : K) * polyC3 K * (toPolyX P₁).coeff 5) = 0 := by
      have h23 : Polynomial.C (2 : K) * Polynomial.C (3 / 2 : K) = Polynomial.C 3 := by
        rw [← Polynomial.C_mul]; congr 1; norm_num
      have hrew : (2 : Polynomial K) * Polynomial.C (3 / 2 : K) = 3 := by
        simpa [Polynomial.C_ofNat] using h23
      calc (2 * (polyC3 K) ^ 3) *
            ((toPolyX Q₂).coeff 8 - Polynomial.C (3 / 2 : K) * polyC3 K * (toPolyX P₁).coeff 5)
          = 2 * (polyC3 K) ^ 3 * (toPolyX Q₂).coeff 8 -
              ((2 : Polynomial K) * Polynomial.C (3 / 2 : K)) *
                (polyC3 K) ^ 4 * (toPolyX P₁).coeff 5 := by ring
        _ = 2 * (polyC3 K) ^ 3 * (toPolyX Q₂).coeff 8 -
              3 * (polyC3 K) ^ 4 * (toPolyX P₁).coeff 5 := by rw [hrew]
        _ = 0 := h17
    have hne0 : 2 * (polyC3 K) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 polyC3_ne_zero)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne0)
  have hΔ5_eq : (toPolyX Δ).coeff 5 = Polynomial.C (2 * cn) * sectionFiveF1 (K := K) := by
    have htop10 := coeff_top_toPolyX_jacobianBracket (a := 6) (b := 5) (by omega) hP₁_hi hΔ_5
    change (toPolyX (jacobianBracket P₁ Δ)).coeff 10 = _ at htop10
    have hRHS10 :
        (toPolyX (2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn))).coeff 10 =
        Polynomial.C (2 * cn) * (polyC3 K) ^ 3 := by
      rw [toPolyX.map_mul, toPolyX.map_mul, map_ofNat toPolyX]
      have h1 : ∀ i, 9 < i → (2 * toPolyX Q₂).coeff i = 0 := by
        intro i hi; rw [h2coeff, hQ₂_hi i hi, mul_zero]
      have h2 : ∀ j, 1 < j →
          (toPolyX (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn)).coeff j = 0 := by
        intro j hj
        rw [toPolyX.map_add, toPolyX.map_mul, toPolyX_C, toPolyX_X_zero, toPolyX_liftY,
          Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        have h1j : 1 ≠ j := by omega
        have hj0 : j ≠ 0 := by omega
        simp [h1j, hj0]
      change ((2 * toPolyX Q₂) *
          toPolyX (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn)).coeff (9 + 1) =
        Polynomial.C (2 * cn) * (polyC3 K) ^ 3
      rw [coeff_top_mul h1 h2, h2coeff, hQ₂_9,
        toPolyX.map_add, toPolyX.map_mul, toPolyX_C, toPolyX_X_zero, toPolyX_liftY,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simp only [↓reduceIte, mul_one, one_ne_zero, add_zero]
      rw [Polynomial.C_mul, Polynomial.C_ofNat]
      ring
    rw [hBrΔ, hRHS10, hP₁_6] at htop10
    have hdiff_ode :
        3 * polyC3 K * ((toPolyX Δ).coeff 5 - Polynomial.C (2 * cn) * sectionFiveF1).derivative =
        Polynomial.C (5 : K) * (polyC3 K).derivative *
          ((toPolyX Δ).coeff 5 - Polynomial.C (2 * cn) * sectionFiveF1) := by
      have hf1 := congrArg (fun p => Polynomial.C cn * p) (sectionFiveF1_ode (K := K))
      have hmul_c3 :
          2 * polyC3 K *
            (3 * polyC3 K * ((toPolyX Δ).coeff 5 -
              Polynomial.C (2 * cn) * sectionFiveF1).derivative -
            Polynomial.C (5 : K) * (polyC3 K).derivative *
              ((toPolyX Δ).coeff 5 - Polynomial.C (2 * cn) * sectionFiveF1)) = 0 := by
        rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
        have hhtop :
            6 * (polyC3 K) ^ 2 * ((toPolyX Δ).coeff 5).derivative -
              10 * polyC3 K * (polyC3 K).derivative * (toPolyX Δ).coeff 5 =
            Polynomial.C (2 * cn) * (polyC3 K) ^ 3 := by
          rw [Polynomial.derivative_pow, Polynomial.C_mul, Polynomial.C_ofNat] at htop10
          norm_num at htop10
          simp only [Polynomial.C_ofNat] at htop10
          rw [Polynomial.C_mul, Polynomial.C_ofNat]
          linear_combination -htop10
        simp only [Polynomial.C_mul, Polynomial.C_ofNat] at hhtop ⊢
        linear_combination hhtop - 2 * polyC3 K * hf1
      have h2c3 : 2 * polyC3 K ≠ 0 := mul_ne_zero two_ne_zero polyC3_ne_zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_c3).resolve_left h2c3)
    have hzero := (eq_zero_or_div_three_of_wronskian_C3 (m := 5) (by omega) hdiff_ode).1 (by omega)
    exact sub_eq_zero.mp hzero
  exact ⟨β_P, α_2, α_0, lam, hP₁_hi, hP₁_6, hP₁_pos, hQ₂_hi, hQ₂_9, hQ₂_8, hΔ_5, hΔ5_eq,
    hBr_P₁Q₂, hBrΔ⟩

end NormalizationAndCascade

/-! ### 4. Polynomialized `D`-Series, Modulo-`t^{14}` 9-Equation Derivation, and Principal Elimination -/

section NineEquationsAndElimination

/-- **Explicit algebraic elimination certificate for GGHV §5 (and §6)**
(valid over **every** commutative ring `R`):
from the 9 shifted truncated-series equations `E_{D_1..D_5, D_7}` and `E_{Q_1, Q_2, Q_4}`, explicit
linear combinations yield `2 F = 3 d_{-1}^2 d_{-2}` and
`3 * (18 F d_1 d_{-1}^6 + 8 F^3 + 27 d_0 d_{-1}^9) = 0`. -/
theorem sectionFive_principal_elimination {R : Type*} [CommRing R]
    {d₁ d₀ dm1 dm2 dm3 dm4 dm5 dm6 dm7 dm8 dm10 F : R}
    (hD1 : 2 * d₀ * dm1 + 2 * d₁ * dm2 + 2 * dm4 = 0)
    (hD2 : dm1 ^ 2 + 2 * d₀ * dm2 + 2 * d₁ * dm3 + 2 * dm5 = 0)
    (hD3 : 2 * dm1 * dm2 + 2 * d₀ * dm3 + 2 * d₁ * dm4 + 2 * dm6 = 0)
    (hD4 : dm2 ^ 2 + 2 * dm1 * dm3 + 2 * d₀ * dm4 + 2 * d₁ * dm5 + 2 * dm7 = 0)
    (hD5 : 2 * dm2 * dm3 + 2 * dm1 * dm4 + 2 * d₀ * dm5 + 2 * d₁ * dm6 + 2 * dm8 = 0)
    (hD7 : 2 * dm10 + 2 * dm3 * dm4 + 2 * dm2 * dm5 + 2 * dm1 * dm6 + 2 * d₀ * dm7 +
      2 * d₁ * dm8 = 0)
    (hQ1 : 3 * d₀ ^ 2 * dm1 + 3 * d₁ * dm1 ^ 2 + 6 * d₀ * d₁ * dm2 + 3 * dm2 ^ 2 +
      3 * d₁ ^ 2 * dm3 + 6 * dm1 * dm3 + 6 * d₀ * dm4 + 6 * d₁ * dm5 + 3 * dm7 = 0)
    (hQ2 : 3 * d₀ * dm1 ^ 2 + 3 * d₀ ^ 2 * dm2 + 6 * d₁ * dm1 * dm2 + 6 * d₀ * d₁ * dm3 +
      6 * dm2 * dm3 + 3 * d₁ ^ 2 * dm4 + 6 * dm1 * dm4 + 6 * d₀ * dm5 + 6 * d₁ * dm6 +
      3 * dm8 = 0)
    (hQ4 : 3 * dm10 + 3 * dm1 ^ 2 * dm2 + 3 * d₀ * dm2 ^ 2 + 6 * d₀ * dm1 * dm3 +
      6 * d₁ * dm2 * dm3 + 3 * d₀ ^ 2 * dm4 + 6 * d₁ * dm1 * dm4 + 6 * dm3 * dm4 +
      6 * d₀ * d₁ * dm5 + 6 * dm2 * dm5 + 3 * d₁ ^ 2 * dm6 + 6 * dm1 * dm6 +
      6 * d₀ * dm7 + 6 * d₁ * dm8 + F = 0) :
    (2 * F = 3 * dm1 ^ 2 * dm2) ∧
      (3 * (18 * F * d₁ * dm1 ^ 6 + 8 * F ^ 3 + 27 * d₀ * dm1 ^ 9) = 0) := by
  have hR1 : 3 * (d₁ * dm1 ^ 2 + 2 * dm1 * dm3 + dm2 ^ 2) = 0 := by
    linear_combination 2 * hQ1 - 3 * hD4 - 3 * d₀ * hD1 - 3 * d₁ * hD2
  have hR2 : -3 * (d₀ * dm1 ^ 2 - 2 * dm2 * dm3) = 0 := by
    linear_combination 2 * hQ2 - 3 * hD5 - 3 * d₀ * hD2 - 3 * d₁ * hD3 - 3 * dm1 * hD1
  have hS : 2 * F - 6 * d₀ * dm1 * dm3 - 3 * d₀ * dm2 ^ 2 - 6 * d₁ * dm2 * dm3 -
      3 * dm1 ^ 2 * dm2 = 0 := by
    linear_combination 2 * hQ4 - 3 * hD7 - 3 * d₁ * hD5 - 3 * d₀ * hD4 -
      3 * dm1 * hD3 - 3 * dm2 * hD2 - 3 * dm3 * hD1
  have h2F : 2 * F - 3 * dm1 ^ 2 * dm2 = 0 := by
    linear_combination hS + d₀ * hR1 + d₁ * hR2
  refine ⟨by linear_combination h2F, ?_⟩
  have h4Fdm3 : 3 * (4 * F * dm3 - 3 * d₀ * dm1 ^ 4) = 0 := by
    linear_combination 6 * dm3 * h2F + 3 * dm1 ^ 2 * hR2
  linear_combination
    18 * F * dm1 ^ 4 * hR1 - 9 * dm1 ^ 5 * h4Fdm3 +
      6 * F * (2 * F + 3 * dm1 ^ 2 * dm2) * h2F

/-- Polynomial degree-reversal `revPoly n U = ∑_{j = 0}^n U_{n - j} t^j` (`t = X⁻¹`). -/
noncomputable def revPoly {S : Type*} [CommRing S] (n : ℕ) (U : Polynomial S) : Polynomial S :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (U.coeff (n - j)) * Polynomial.X ^ j

theorem coeff_revPoly {S : Type*} [CommRing S] (n : ℕ) (U : Polynomial S) (j : ℕ) :
    (revPoly n U).coeff j = if j ≤ n then U.coeff (n - j) else 0 := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp [hj]
    · intro b _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have : j ≠ b := hne.symm
      simp [this]
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro b hb
      have : j ≠ b := by have := Finset.mem_range.mp hb; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [this]

theorem revPoly_mul {S : Type*} [CommRing S] {m n : ℕ} {U V : Polynomial S}
    (hU : ∀ i, m < i → U.coeff i = 0) (hV : ∀ k, n < k → V.coeff k = 0) :
    revPoly m U * revPoly n V = revPoly (m + n) (U * V) := by
  ext j
  rw [Polynomial.coeff_mul, coeff_revPoly]
  split_ifs with hj
  · rw [Polynomial.coeff_mul]
    have hL : ∑ p ∈ Finset.antidiagonal j, (revPoly m U).coeff p.1 * (revPoly n V).coeff p.2 =
        ∑ p ∈ (Finset.antidiagonal j).filter (fun p : ℕ × ℕ => p.1 ≤ m ∧ p.2 ≤ n),
          U.coeff (m - p.1) * V.coeff (n - p.2) := by
      rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 ≤ m ∧ p.2 ≤ n)]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
        rw [coeff_revPoly, coeff_revPoly]
        simp [h1, h2]
      · intro p _ hne
        rw [coeff_revPoly, coeff_revPoly] at hne
        by_cases h1 : p.1 ≤ m
        · by_cases h2 : p.2 ≤ n
          · exact ⟨h1, h2⟩
          · simp [h1, h2] at hne
        · simp [h1] at hne
    have hR : ∑ q ∈ Finset.antidiagonal (m + n - j), U.coeff q.1 * V.coeff q.2 =
        ∑ q ∈ (Finset.antidiagonal (m + n - j)).filter (fun q : ℕ × ℕ => q.1 ≤ m ∧ q.2 ≤ n),
          U.coeff q.1 * V.coeff q.2 := by
      rw [← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => q.1 ≤ m ∧ q.2 ≤ n)]
      intro q _ hne
      by_cases h1 : q.1 ≤ m
      · by_cases h2 : q.2 ≤ n
        · exact ⟨h1, h2⟩
        · exact absurd (by rw [hV q.2 (by omega), mul_zero]) hne
      · exact absurd (by rw [hU q.1 (by omega), zero_mul]) hne
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (m - p.1, n - p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hanti, h1, h2⟩
      have hsum := Finset.mem_antidiagonal.mp hanti
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_filter.mp hp₁ with ⟨_, h1a, h1b⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, h2a, h2b⟩
      have e1 : m - p₁.1 = m - p₂.1 := (Prod.mk.inj heq).1
      have e2 : n - p₁.2 = n - p₂.2 := (Prod.mk.inj heq).2
      ext <;> omega
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hanti, h1, h2⟩
      have hsum := Finset.mem_antidiagonal.mp hanti
      refine ⟨(m - q.1, n - q.2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega, by omega⟩
      · ext <;> dsimp <;> omega
    · intros; rfl
  · refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rw [coeff_revPoly, coeff_revPoly]
    by_cases h1 : p.1 ≤ m
    · have h2 : ¬ (p.2 ≤ n) := by omega
      simp [h2]
    · simp [h1]

theorem revPoly_one {S : Type*} [CommRing S] (n : ℕ) :
    revPoly n (1 : Polynomial S) = Polynomial.X ^ n := by
  ext j
  rw [coeff_revPoly, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases hj : j = n
  · subst hj; simp
  · by_cases hle : j ≤ n
    · have hsub : ¬ (n - j = 0) := by omega
      have hne : ¬ (j = n) := hj
      simp [hle, hsub, hne]
    · simp [hle, hj]

/-- Truncated modulo-`t^{14}` congruence on `Polynomial S`. -/
def Mod14 {S : Type*} [CommRing S] (A B : Polynomial S) : Prop :=
  ∀ j < 14, A.coeff j = B.coeff j

private theorem mod14_refl {S : Type*} [CommRing S] (A : Polynomial S) : Mod14 A A :=
  fun _ _ => rfl

private theorem mod14_mul {S : Type*} [CommRing S] {A₁ A₂ B₁ B₂ : Polynomial S}
    (hA : Mod14 A₁ A₂) (hB : Mod14 B₁ B₂) : Mod14 (A₁ * B₁) (A₂ * B₂) := by
  intro j hj
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

private theorem mod14_pow {S : Type*} [CommRing S] {A₁ A₂ : Polynomial S}
    (hA : Mod14 A₁ A₂) : ∀ k : ℕ, Mod14 (A₁ ^ k) (A₂ ^ k)
  | 0 => by rw [pow_zero, pow_zero]; exact mod14_refl 1
  | k + 1 => by rw [pow_succ, pow_succ]; exact mod14_mul (mod14_pow hA k) hA

private theorem mod14_eq_of_sq {K : Type*} [Field K] [CharZero K]
    {A B : Polynomial (Polynomial K)}
    (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1) (hsq : Mod14 (A ^ 2) (B ^ 2)) :
    Mod14 A B := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj0 : j = 0
    · subst hj0; rw [hA0, hB0]
    · have h2 := hsq j hj
      rw [sq, sq, Polynomial.coeff_mul, Polynomial.coeff_mul] at h2
      have hm1 : ((0 : ℕ), j) ∈ Finset.antidiagonal j := Finset.mem_antidiagonal.mpr (Nat.zero_add j)
      have hm2 : (j, (0 : ℕ)) ∈ (Finset.antidiagonal j).erase (0, j) :=
        Finset.mem_erase.mpr ⟨fun h => hj0 (Prod.mk.inj h).1, Finset.mem_antidiagonal.mpr (Nat.add_zero j)⟩
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2] at h2
      conv_rhs at h2 =>
        rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
      have hmid_eq :
          ∑ p ∈ ((Finset.antidiagonal j).erase (0, j)).erase (j, 0), A.coeff p.1 * A.coeff p.2 =
          ∑ p ∈ ((Finset.antidiagonal j).erase (0, j)).erase (j, 0), B.coeff p.1 * B.coeff p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne2 : p ≠ (j, 0) := Finset.ne_of_mem_erase hp
        have hne1 : p ≠ (0, j) := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
        have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        have hp1 : p.1 < j := by
          by_contra hge
          exact hne2 (Prod.ext (by omega) (by omega))
        have hp2 : p.2 < j := by
          by_contra hge
          exact hne1 (Prod.ext (by omega) (by omega))
        rw [ih p.1 hp1 (by omega), ih p.2 hp2 (by omega)]
      rw [hmid_eq, hA0, hB0] at h2
      have hlin : (2 : Polynomial K) * (A.coeff j - B.coeff j) = 0 := by
        linear_combination h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left two_ne_zero)

/-- Recursive polynomialized square-root coefficients `dSeq pBar` (`d_3 = 1, d_2, d_1, ...`). -/
noncomputable def dSeq {K : Type*} [Field K] (pBar : Polynomial (Polynomial K)) :
    ℕ → Polynomial K
  | 0 => 1
  | n + 1 =>
      Polynomial.C (1 / 2 : K) *
        (pBar.coeff (n + 1) -
          ∑ a ∈ (Finset.Ico 1 (n + 1)).attach,
            have : a.1 < n + 1 := (Finset.mem_Ico.mp a.2).2
            have : n + 1 - a.1 < n + 1 :=
              Nat.sub_lt (Nat.succ_pos n) (Finset.mem_Ico.mp a.2).1
            dSeq pBar a.1 * dSeq pBar (n + 1 - a.1))

theorem dSeq_zero {K : Type*} [Field K] (pBar : Polynomial (Polynomial K)) :
    dSeq pBar 0 = 1 := by
  unfold dSeq; rfl

theorem dSeq_succ {K : Type*} [Field K] (pBar : Polynomial (Polynomial K)) (n : ℕ) :
    dSeq pBar (n + 1) =
      Polynomial.C (1 / 2 : K) *
        (pBar.coeff (n + 1) -
          ∑ a ∈ Finset.Ico 1 (n + 1), dSeq pBar a * dSeq pBar (n + 1 - a)) := by
  conv_lhs => unfold dSeq
  congr 2
  exact Finset.sum_attach (Finset.Ico 1 (n + 1)) (fun a => dSeq pBar a * dSeq pBar (n + 1 - a))

/-- Truncated polynomial square root `dBar pBar = ∑_{j < 14} dSeq(j) t^j`. -/
noncomputable def dBar {K : Type*} [Field K] (pBar : Polynomial (Polynomial K)) :
    Polynomial (Polynomial K) :=
  ∑ j ∈ Finset.range 14, Polynomial.C (dSeq pBar j) * Polynomial.X ^ j

theorem coeff_dBar {K : Type*} [Field K] (pBar : Polynomial (Polynomial K)) (j : ℕ) :
    (dBar pBar).coeff j = if j < 14 then dSeq pBar j else 0 := by
  unfold dBar
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < 14
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · simp [hj]
    · intro b _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have : j ≠ b := hne.symm
      simp [this]
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro b hb
      have : j ≠ b := by have := Finset.mem_range.mp hb; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [this]

theorem mod14_dBar_sq {K : Type*} [Field K] [CharZero K] {pBar : Polynomial (Polynomial K)}
    (hp0 : pBar.coeff 0 = 1) :
    Mod14 ((dBar pBar) ^ 2) pBar := by
  intro j hj
  rw [sq, Polynomial.coeff_mul]
  cases j with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_dBar, hp0]
    simp [dSeq_zero]
  | succ n =>
    have hm1 : ((0 : ℕ), n + 1) ∈ Finset.antidiagonal (n + 1) :=
      Finset.mem_antidiagonal.mpr (Nat.zero_add _)
    have hm2 : (n + 1, (0 : ℕ)) ∈ (Finset.antidiagonal (n + 1)).erase (0, n + 1) :=
      Finset.mem_erase.mpr ⟨fun h => by have := (Prod.mk.inj h).1; omega,
        Finset.mem_antidiagonal.mpr (Nat.add_zero _)⟩
    rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
    have hmid :
        ∑ p ∈ ((Finset.antidiagonal (n + 1)).erase (0, n + 1)).erase (n + 1, 0),
          (dBar pBar).coeff p.1 * (dBar pBar).coeff p.2 =
        ∑ a ∈ Finset.Ico 1 (n + 1), dSeq pBar a * dSeq pBar (n + 1 - a) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hne2 := Finset.ne_of_mem_erase hp
        have hne1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
        have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        have hp1_pos : 1 ≤ p.1 := by
          by_contra h0; exact hne1 (Prod.ext (by omega) (by omega))
        have hp1_lt : p.1 < n + 1 := by
          by_contra hge; exact hne2 (Prod.ext (by omega) (by omega))
        exact Finset.mem_Ico.mpr ⟨hp1_pos, hp1_lt⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hs1 := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₁))
        have hs2 := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₂))
        ext <;> omega
      · intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨ha1, ha2⟩
        refine ⟨(a, n + 1 - a), ?_, rfl⟩
        refine Finset.mem_erase.mpr ⟨fun h => by have := (Prod.mk.inj h).1; omega, ?_⟩
        refine Finset.mem_erase.mpr ⟨fun h => by have := (Prod.mk.inj h).1; omega, ?_⟩
        exact Finset.mem_antidiagonal.mpr (by omega)
      · intro p hp
        have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        rw [coeff_dBar, coeff_dBar]
        have h1 : p.1 < 14 := by omega
        have h2 : p.2 < 14 := by omega
        have hp2_eq : p.2 = n + 1 - p.1 := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [hp2_eq]
    rw [hmid, coeff_dBar, coeff_dBar]
    have h0_lt : 0 < 14 := by omega
    simp only [h0_lt, hj, ↓reduceIte, dSeq_zero, one_mul, mul_one, dSeq_succ]
    have h2 : Polynomial.C (1 / 2 : K) + Polynomial.C (1 / 2 : K) = 1 := by
      rw [← Polynomial.C_add]; norm_num
    calc Polynomial.C (1 / 2 : K) * (pBar.coeff (n + 1) -
            ∑ a ∈ Finset.Ico 1 (n + 1), dSeq pBar a * dSeq pBar (n + 1 - a)) +
          (Polynomial.C (1 / 2 : K) * (pBar.coeff (n + 1) -
            ∑ a ∈ Finset.Ico 1 (n + 1), dSeq pBar a * dSeq pBar (n + 1 - a)) +
            ∑ a ∈ Finset.Ico 1 (n + 1), dSeq pBar a * dSeq pBar (n + 1 - a))
        = (Polynomial.C (1 / 2 : K) + Polynomial.C (1 / 2 : K)) * pBar.coeff (n + 1) +
            (1 - (Polynomial.C (1 / 2 : K) + Polynomial.C (1 / 2 : K))) *
              ∑ a ∈ Finset.Ico 1 (n + 1), dSeq pBar a * dSeq pBar (n + 1 - a) := by ring
      _ = pBar.coeff (n + 1) := by rw [h2]; ring

private theorem coeff_mul_eq_sum_range {S : Type*} [CommRing S] (A B : Polynomial S) (n : ℕ) :
    (A * B).coeff n = ∑ i ∈ Finset.range (n + 1), A.coeff i * B.coeff (n - i) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem principal_of_truncated_D {S : Type*} [CommRing S]
    (D : Polynomial S) (F : S)
    (hD0 : D.coeff 0 = 1) (hD1 : D.coeff 1 = 0)
    (hDsq_zero : ∀ j, 6 < j → j < 14 → (D ^ 2).coeff j = 0)
    (hD3_10 : (D ^ 3).coeff 10 = 0)
    (hD3_11 : (D ^ 3).coeff 11 = 0)
    (hD3_13 : (D ^ 3).coeff 13 + F = 0) :
    (2 * F = 3 * (D.coeff 4) ^ 2 * D.coeff 5) ∧
      (3 * (18 * F * D.coeff 2 * (D.coeff 4) ^ 6 + 8 * F ^ 3 +
        27 * D.coeff 3 * (D.coeff 4) ^ 9) = 0) := by
  have hD2_eval : ∀ k, (D ^ 2).coeff k = ∑ i ∈ Finset.range (k + 1), D.coeff i * D.coeff (k - i) :=
    fun k => by rw [sq, coeff_mul_eq_sum_range]
  have hD3_eval : ∀ k, (D ^ 3).coeff k =
      ∑ i ∈ Finset.range (k + 1), (D ^ 2).coeff i * D.coeff (k - i) :=
    fun k => by rw [pow_succ, coeff_mul_eq_sum_range]
  have hD2_0 : (D ^ 2).coeff 0 = 1 := by
    rw [hD2_eval 0, Finset.sum_range_one, Nat.sub_zero, hD0, mul_one]
  have hD2_1 : (D ^ 2).coeff 1 = 0 := by
    rw [hD2_eval 1, Finset.sum_range_succ, Finset.sum_range_one]; simp [hD0, hD1]
  have hDsq_2 : (D ^ 2).coeff 2 = 2 * D.coeff 2 := by
    rw [hD2_eval 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, hD0, hD1]; ring
  have hDsq_3 : (D ^ 2).coeff 3 = 2 * D.coeff 3 := by
    rw [hD2_eval 3]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, hD0, hD1]; ring
  have hDsq_4 : (D ^ 2).coeff 4 = (D.coeff 2) ^ 2 + 2 * D.coeff 4 := by
    rw [hD2_eval 4]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, hD0, hD1]; ring
  have hDsq_5 : (D ^ 2).coeff 5 = 2 * D.coeff 2 * D.coeff 3 + 2 * D.coeff 5 := by
    rw [hD2_eval 5]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, hD0, hD1]; ring
  have hDsq_6 : (D ^ 2).coeff 6 = (D.coeff 3) ^ 2 + 2 * D.coeff 2 * D.coeff 4 + 2 * D.coeff 6 := by
    rw [hD2_eval 6]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceSub, hD0, hD1]; ring
  have eqD1 : 2 * D.coeff 3 * D.coeff 4 + 2 * D.coeff 2 * D.coeff 5 + 2 * D.coeff 7 = 0 := by
    have h0 := hDsq_zero 7 (by omega) (by omega); rw [hD2_eval 7] at h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, hD0, hD1] at h0
    linear_combination h0
  have eqD2 : (D.coeff 4) ^ 2 + 2 * D.coeff 3 * D.coeff 5 + 2 * D.coeff 2 * D.coeff 6 +
      2 * D.coeff 8 = 0 := by
    have h0 := hDsq_zero 8 (by omega) (by omega); rw [hD2_eval 8] at h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, hD0, hD1] at h0
    linear_combination h0
  have eqD3 : 2 * D.coeff 4 * D.coeff 5 + 2 * D.coeff 3 * D.coeff 6 + 2 * D.coeff 2 * D.coeff 7 +
      2 * D.coeff 9 = 0 := by
    have h0 := hDsq_zero 9 (by omega) (by omega); rw [hD2_eval 9] at h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, hD0, hD1] at h0
    linear_combination h0
  have eqD4 : (D.coeff 5) ^ 2 + 2 * D.coeff 4 * D.coeff 6 + 2 * D.coeff 3 * D.coeff 7 +
      2 * D.coeff 2 * D.coeff 8 + 2 * D.coeff 10 = 0 := by
    have h0 := hDsq_zero 10 (by omega) (by omega); rw [hD2_eval 10] at h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, hD0, hD1] at h0
    linear_combination h0
  have eqD5 : 2 * D.coeff 5 * D.coeff 6 + 2 * D.coeff 4 * D.coeff 7 + 2 * D.coeff 3 * D.coeff 8 +
      2 * D.coeff 2 * D.coeff 9 + 2 * D.coeff 11 = 0 := by
    have h0 := hDsq_zero 11 (by omega) (by omega); rw [hD2_eval 11] at h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, hD0, hD1] at h0
    linear_combination h0
  have eqD7 : 2 * D.coeff 13 + 2 * D.coeff 6 * D.coeff 7 + 2 * D.coeff 5 * D.coeff 8 +
      2 * D.coeff 4 * D.coeff 9 + 2 * D.coeff 3 * D.coeff 10 + 2 * D.coeff 2 * D.coeff 11 = 0 := by
    have h0 := hDsq_zero 13 (by omega) (by omega); rw [hD2_eval 13] at h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, hD0, hD1] at h0
    linear_combination h0
  have h7 := hDsq_zero 7 (by omega) (by omega)
  have h8 := hDsq_zero 8 (by omega) (by omega)
  have h9 := hDsq_zero 9 (by omega) (by omega)
  have h10 := hDsq_zero 10 (by omega) (by omega)
  have h11 := hDsq_zero 11 (by omega) (by omega)
  have h12 := hDsq_zero 12 (by omega) (by omega)
  have h13 := hDsq_zero 13 (by omega) (by omega)
  have eqQ1 : 3 * (D.coeff 3) ^ 2 * D.coeff 4 + 3 * D.coeff 2 * (D.coeff 4) ^ 2 +
      6 * D.coeff 3 * D.coeff 2 * D.coeff 5 + 3 * (D.coeff 5) ^ 2 +
      3 * (D.coeff 2) ^ 2 * D.coeff 6 + 6 * D.coeff 4 * D.coeff 6 +
      6 * D.coeff 3 * D.coeff 7 + 6 * D.coeff 2 * D.coeff 8 + 3 * D.coeff 10 = 0 := by
    have hr := hD3_10; rw [hD3_eval 10] at hr
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hD2_0, hD2_1, hDsq_2, hDsq_3, hDsq_4, hDsq_5, hDsq_6, h7, h8, h9, h10, hD0, hD1] at hr
    linear_combination hr + eqD4 + D.coeff 2 * eqD2 + D.coeff 3 * eqD1
  have eqQ2 : 3 * D.coeff 3 * (D.coeff 4) ^ 2 + 3 * (D.coeff 3) ^ 2 * D.coeff 5 +
      6 * D.coeff 2 * D.coeff 4 * D.coeff 5 + 6 * D.coeff 3 * D.coeff 2 * D.coeff 6 +
      6 * D.coeff 5 * D.coeff 6 + 3 * (D.coeff 2) ^ 2 * D.coeff 7 + 6 * D.coeff 4 * D.coeff 7 +
      6 * D.coeff 3 * D.coeff 8 + 6 * D.coeff 2 * D.coeff 9 + 3 * D.coeff 11 = 0 := by
    have hr := hD3_11; rw [hD3_eval 11] at hr
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hD2_0, hD2_1, hDsq_2, hDsq_3, hDsq_4, hDsq_5, hDsq_6, h7, h8, h9, h10, h11, hD0, hD1] at hr
    linear_combination hr + eqD5 + D.coeff 2 * eqD3 + D.coeff 3 * eqD2 + D.coeff 4 * eqD1
  have eqQ4 : 3 * D.coeff 13 + 3 * (D.coeff 4) ^ 2 * D.coeff 5 +
      3 * D.coeff 3 * (D.coeff 5) ^ 2 + 6 * D.coeff 3 * D.coeff 4 * D.coeff 6 +
      6 * D.coeff 2 * D.coeff 5 * D.coeff 6 + 3 * (D.coeff 3) ^ 2 * D.coeff 7 +
      6 * D.coeff 2 * D.coeff 4 * D.coeff 7 + 6 * D.coeff 6 * D.coeff 7 +
      6 * D.coeff 3 * D.coeff 2 * D.coeff 8 + 6 * D.coeff 5 * D.coeff 8 +
      3 * (D.coeff 2) ^ 2 * D.coeff 9 + 6 * D.coeff 4 * D.coeff 9 +
      6 * D.coeff 3 * D.coeff 10 + 6 * D.coeff 2 * D.coeff 11 + F = 0 := by
    have hr := hD3_13; rw [hD3_eval 13] at hr
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      hD2_0, hD2_1, hDsq_2, hDsq_3, hDsq_4, hDsq_5, hDsq_6, h7, h8, h9, h10, h11, h12, h13,
      hD0, hD1] at hr
    linear_combination hr + eqD7 + D.coeff 2 * eqD5 + D.coeff 3 * eqD4 +
      D.coeff 4 * eqD3 + D.coeff 5 * eqD2 + D.coeff 6 * eqD1
  exact sectionFive_principal_elimination eqD1 eqD2 eqD3 eqD4 eqD5 eqD7 eqQ1 eqQ2 eqQ4

/-- **Unconditional finite-polynomial derivation of the 9 equations and principal identity**:
given `(P₁, Q₂, Δ)` from `sectionFive_delta_cascade`, constructing `hatP, hatQ ∈ K[y][X]`, shifting
`X ↦ X - P_{1,5} / 6`, and applying `mod14_eq_of_sq` yields `d₁, d₀, d_{-1}, d_{-2} ∈ K[y]`
satisfying both the explicit closed forms in `q_5 = (1/6) P_{1,5}, P_{1,4}, P_{1,3}, P_{1,2}` and
the eliminated principal equations with `F = C cn * sectionFiveF1 * (polyC3 K) ^ 20`. -/
theorem sectionFive_nine_equations {K : Type*} [Field K] [CharZero K]
    {P₁ Q₂ : MvPolynomial (Fin 2) K} {cn lam : K}
    (hP₁_hi : ∀ i, 6 < i → (toPolyX P₁).coeff i = 0)
    (hP₁_6 : (toPolyX P₁).coeff 6 = (polyC3 K) ^ 2)
    (hQ₂_hi : ∀ i, 9 < i → (toPolyX Q₂).coeff i = 0)
    (hQ₂_9 : (toPolyX Q₂).coeff 9 = (polyC3 K) ^ 3)
    (hQ₂_8 : (toPolyX Q₂).coeff 8 =
      Polynomial.C (3 / 2 : K) * polyC3 K * (toPolyX P₁).coeff 5)
    (hΔ_hi : ∀ k, 5 < k →
      (toPolyX (Q₂ ^ 2 - P₁ ^ 3 - MvPolynomial.C (2 * lam) * P₁)).coeff k = 0)
    (hΔ_5 : (toPolyX (Q₂ ^ 2 - P₁ ^ 3 - MvPolynomial.C (2 * lam) * P₁)).coeff 5 =
      Polynomial.C (2 * cn) * sectionFiveF1 (K := K)) :
    let q5 := Polynomial.C (1 / 6 : K) * (toPolyX P₁).coeff 5
    let p4 := (toPolyX P₁).coeff 4
    let p3 := (toPolyX P₁).coeff 3
    let p2 := (toPolyX P₁).coeff 2
    let C3 := polyC3 K
    let F := Polynomial.C cn * sectionFiveF1 (K := K) * C3 ^ 20
    let v := Polynomial.C (1 / 2 : K)
    ∃ (d₁ d₀ dm1 dm2 : Polynomial K),
      d₁ = v * (C3 ^ 2 * p4 - 15 * q5 ^ 2) ∧
      d₀ = v * (C3 ^ 4 * p3 - 4 * (C3 ^ 2 * p4 * q5) + 40 * q5 ^ 3) ∧
      dm1 = v * (C3 ^ 6 * p2 - 3 * (C3 ^ 4 * p3 * q5) + 6 * (C3 ^ 2 * p4 * q5 ^ 2) -
        45 * q5 ^ 4 - d₁ ^ 2) ∧
      (2 * F = 3 * dm1 ^ 2 * dm2) ∧
      (18 * F * d₁ * dm1 ^ 6 + 8 * F ^ 3 + 27 * d₀ * dm1 ^ 9 = 0) := by
  let R := Polynomial K
  let C3 : R := polyC3 K
  let pX := toPolyX P₁
  let qX := toPolyX Q₂
  let Δ := Q₂ ^ 2 - P₁ ^ 3 - MvPolynomial.C (2 * lam) * P₁
  let dX := toPolyX Δ
  let F : R := Polynomial.C cn * sectionFiveF1 (K := K) * C3 ^ 20
  let hatP : Polynomial R :=
    Polynomial.X ^ 6 + ∑ i ∈ Finset.range 6,
      Polynomial.C (C3 ^ (10 - 2 * i) * pX.coeff i) * Polynomial.X ^ i
  let hatQ : Polynomial R :=
    Polynomial.X ^ 9 + Polynomial.C (Polynomial.C (3 / 2 : K) * pX.coeff 5) * Polynomial.X ^ 8 +
      ∑ i ∈ Finset.range 8, Polynomial.C (C3 ^ (15 - 2 * i) * qX.coeff i) * Polynomial.X ^ i
  let hatΔ : Polynomial R :=
    ∑ i ∈ Finset.range 6, Polynomial.C (C3 ^ (30 - 2 * i) * dX.coeff i) * Polynomial.X ^ i
  let scaleHom : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (C3 ^ 2) * Polynomial.X)
  have hscale_coeff : ∀ (U : Polynomial R) (k : ℕ),
      (scaleHom U).coeff k = C3 ^ (2 * k) * U.coeff k := by
    intro U k
    induction U using Polynomial.induction_on' with
    | add A B ihA ihB =>
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihA, ihB, mul_add]
    | monomial m r =>
      have hscC : ∀ s : R, scaleHom (Polynomial.C s) = Polynomial.C s := fun s => by
        dsimp only [scaleHom]; simp
      have hscX : scaleHom Polynomial.X = Polynomial.C (C3 ^ 2) * Polynomial.X := by
        dsimp only [scaleHom]; simp
      rw [← Polynomial.C_mul_X_pow_eq_monomial, scaleHom.map_mul, scaleHom.map_pow,
        hscC, hscX, mul_pow, ← Polynomial.C_pow]
      have hc : Polynomial.C r * (Polynomial.C ((C3 ^ 2) ^ m) * Polynomial.X ^ m) =
          Polynomial.C (((C3 ^ 2) ^ m) * r) * Polynomial.X ^ m := by
        rw [Polynomial.C_mul]; ring
      rw [hc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hkm
      · subst hkm; rw [← pow_mul]; ring
      · ring
  have hscale_inj : Function.Injective scaleHom := by
    intro A B h
    refine Polynomial.ext fun k => ?_
    have hk := congrArg (fun p => p.coeff k) h
    rw [hscale_coeff, hscale_coeff] at hk
    exact mul_left_cancel₀ (pow_ne_zero (2 * k) polyC3_ne_zero) hk
  have hscale_P : scaleHom hatP = Polynomial.C (C3 ^ 10) * pX := by
    refine Polynomial.ext fun k => ?_
    rw [hscale_coeff, Polynomial.coeff_C_mul]
    dsimp only [hatP]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    by_cases hk6 : k < 6
    · have hne6 : ¬ (k = 6) := by omega
      simp only [hne6, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk6)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp only [↓reduceIte, mul_one, ← mul_assoc, ← pow_add,
          show 2 * k + (10 - 2 * k) = 10 by omega]
      · intro b _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hkb : ¬ (k = b) := hne.symm
        simp only [hkb, ↓reduceIte, mul_zero]
    · rw [Finset.sum_eq_zero fun b hb => by
          have hkb : ¬ (k = b) := by have := Finset.mem_range.mp hb; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp only [hkb, ↓reduceIte, mul_zero],
        add_zero]
      by_cases heq6 : k = 6
      · subst heq6
        simp only [↓reduceIte, mul_one]
        change C3 ^ 12 = C3 ^ 10 * (toPolyX P₁).coeff 6
        rw [hP₁_6]; ring
      · simp only [heq6, ↓reduceIte, mul_zero]
        change 0 = C3 ^ 10 * (toPolyX P₁).coeff k
        rw [hP₁_hi k (by omega), mul_zero]
  have hscale_Q : scaleHom hatQ = Polynomial.C (C3 ^ 15) * qX := by
    refine Polynomial.ext fun k => ?_
    rw [hscale_coeff, Polynomial.coeff_C_mul]
    dsimp only [hatQ]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    by_cases hk8 : k < 8
    · have hne9 : ¬ (k = 9) := by omega
      have hne8 : ¬ (k = 8) := by omega
      simp only [hne9, hne8, ↓reduceIte, mul_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk8)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp only [↓reduceIte, mul_one, ← mul_assoc, ← pow_add,
          show 2 * k + (15 - 2 * k) = 15 by omega]
      · intro b _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hkb : ¬ (k = b) := hne.symm
        simp only [hkb, ↓reduceIte, mul_zero]
    · rw [Finset.sum_eq_zero fun b hb => by
          have hkb : ¬ (k = b) := by have := Finset.mem_range.mp hb; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp only [hkb, ↓reduceIte, mul_zero],
        add_zero]
      by_cases heq8 : k = 8
      · subst heq8
        have h89 : ¬ (8 = 9) := by decide
        simp only [h89, ↓reduceIte, zero_add, mul_one]
        change C3 ^ 16 * (Polynomial.C (3 / 2 : K) * pX.coeff 5) = C3 ^ 15 * (toPolyX Q₂).coeff 8
        rw [hQ₂_8]; ring
      · by_cases heq9 : k = 9
        · subst heq9
          have h98 : ¬ (9 = 8) := by decide
          simp only [h98, ↓reduceIte, mul_zero, add_zero, mul_one]
          change C3 ^ 18 = C3 ^ 15 * (toPolyX Q₂).coeff 9
          rw [hQ₂_9]; ring
        · simp only [heq9, heq8, ↓reduceIte, mul_zero, add_zero]
          change 0 = C3 ^ 15 * (toPolyX Q₂).coeff k
          rw [hQ₂_hi k (by omega), mul_zero]
  have hscale_Δ : scaleHom hatΔ = Polynomial.C (C3 ^ 30) * dX := by
    refine Polynomial.ext fun k => ?_
    rw [hscale_coeff, Polynomial.coeff_C_mul]
    dsimp only [hatΔ]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk6 : k < 6
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk6)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp only [↓reduceIte, mul_one, ← mul_assoc, ← pow_add,
          show 2 * k + (30 - 2 * k) = 30 by omega]
      · intro b _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hkb : ¬ (k = b) := hne.symm
        simp only [hkb, ↓reduceIte, mul_zero]
    · rw [Finset.sum_eq_zero fun b hb => by
          have hkb : ¬ (k = b) := by have := Finset.mem_range.mp hb; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp only [hkb, ↓reduceIte, mul_zero],
        mul_zero, hΔ_hi k (by omega), mul_zero]
  have hhat_id :
      hatQ ^ 2 - hatP ^ 3 - Polynomial.C (Polynomial.C (2 * lam) * C3 ^ 20) * hatP = hatΔ := by
    apply hscale_inj
    have hscC : ∀ r : R, scaleHom (Polynomial.C r) = Polynomial.C r := fun r => by
      dsimp only [scaleHom]; simp
    rw [map_sub, map_sub, map_pow, map_pow, map_mul, hscC, hscale_P, hscale_Q, hscale_Δ]
    have hdX_def : dX = qX ^ 2 - pX ^ 3 - Polynomial.C (Polynomial.C (2 * lam)) * pX := by
      dsimp only [dX, Δ, qX, pX]
      rw [toPolyX.map_sub, toPolyX.map_sub, toPolyX.map_pow, toPolyX.map_pow,
        toPolyX.map_mul, toPolyX_C]
    rw [hdX_def]
    have h10 : C3 ^ 10 = (C3 ^ 5) ^ 2 := by rw [← pow_mul]
    have h15 : C3 ^ 15 = (C3 ^ 5) ^ 3 := by rw [← pow_mul]
    have h20 : C3 ^ 20 = (C3 ^ 5) ^ 4 := by rw [← pow_mul]
    have h30 : C3 ^ 30 = (C3 ^ 5) ^ 6 := by rw [← pow_mul]
    rw [h10, h15, h20, h30]
    generalize (C3 ^ 5 : R) = u5
    simp only [Polynomial.C_mul, Polynomial.C_pow]
    ring
  let q5 : R := Polynomial.C (1 / 6 : K) * pX.coeff 5
  let shiftHom : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C q5)
  have hshC : ∀ r : R, shiftHom (Polynomial.C r) = Polynomial.C r := fun r => by
    dsimp only [shiftHom]; simp
  have hshX : shiftHom Polynomial.X = Polynomial.X - Polynomial.C q5 := by
    dsimp only [shiftHom]; simp
  have hsh_mon : ∀ (r : R) (i : ℕ),
      shiftHom (Polynomial.C r * Polynomial.X ^ i) =
        Polynomial.C r * (Polynomial.X - Polynomial.C q5) ^ i := fun r i => by
    rw [shiftHom.map_mul, shiftHom.map_pow, hshC, hshX]
  let tildeP : Polynomial R := shiftHom hatP
  let tildeQ : Polynomial R := shiftHom hatQ
  let tildeΔ : Polynomial R := shiftHom hatΔ
  have htilde_id :
      tildeQ ^ 2 - tildeP ^ 3 -
        Polynomial.C (Polynomial.C (2 * lam) * C3 ^ 20) * tildeP = tildeΔ := by
    have := congrArg shiftHom hhat_id
    rwa [map_sub, map_sub, map_pow, map_pow, map_mul, hshC] at this
  have h6q5 : pX.coeff 5 = 6 * q5 := by
    dsimp only [q5]
    rw [← mul_assoc]
    have h6 : (6 : R) * Polynomial.C (1 / 6 : K) = 1 := by
      rw [show (6 : R) = Polynomial.C (6 : K) by rw [Polynomial.C_ofNat], ← Polynomial.C_mul]
      norm_num
    rw [h6, one_mul]
  let p4 := pX.coeff 4
  let p3 := pX.coeff 3
  let p2 := pX.coeff 2
  let p1 := pX.coeff 1
  let p0 := pX.coeff 0
  have htildeP_explicit :
      tildeP =
        Polynomial.X ^ 6 +
        Polynomial.C (C3 ^ 2 * p4 - 15 * q5 ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (C3 ^ 4 * p3 - 4 * (C3 ^ 2 * p4 * q5) + 40 * q5 ^ 3) * Polynomial.X ^ 3 +
        Polynomial.C (C3 ^ 6 * p2 - 3 * (C3 ^ 4 * p3 * q5) + 6 * (C3 ^ 2 * p4 * q5 ^ 2) -
          45 * q5 ^ 4) * Polynomial.X ^ 2 +
        Polynomial.C (C3 ^ 8 * p1 - 2 * (C3 ^ 6 * p2 * q5) + 3 * (C3 ^ 4 * p3 * q5 ^ 2) -
          4 * (C3 ^ 2 * p4 * q5 ^ 3) + 24 * q5 ^ 5) * Polynomial.X +
        Polynomial.C (C3 ^ 10 * p0 - C3 ^ 8 * p1 * q5 + C3 ^ 6 * p2 * q5 ^ 2 -
          C3 ^ 4 * p3 * q5 ^ 3 + C3 ^ 2 * p4 * q5 ^ 4 - 5 * q5 ^ 6) := by
    dsimp only [tildeP, hatP, p4, p3, p2, p1, p0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.reduceMul, Nat.reduceSub, pow_zero, mul_one, pow_one]
    simp only [shiftHom.map_add, shiftHom.map_pow, shiftHom.map_mul, hshC, hshX]
    rw [h6q5]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.C_ofNat, Polynomial.C_1]
    ring
  have hpow_shift_hi : ∀ (m k : ℕ), m < k →
      ((Polynomial.X - Polynomial.C q5 : Polynomial R) ^ m).coeff k = 0 := by
    intro m k hmk
    refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hmk)
    have hdeg1 : (Polynomial.X - Polynomial.C q5 : Polynomial R).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp
    calc ((Polynomial.X - Polynomial.C q5 : Polynomial R) ^ m).natDegree
        ≤ m * (Polynomial.X - Polynomial.C q5 : Polynomial R).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m hdeg1
      _ = m := Nat.mul_one m
  have hpow_shift_diag : ∀ (m : ℕ),
      ((Polynomial.X - Polynomial.C q5 : Polynomial R) ^ m).coeff m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Polynomial.coeff_mul]
      have hm_in : (m, (1 : ℕ)) ∈ Finset.antidiagonal (m + 1) :=
        Finset.mem_antidiagonal.mpr rfl
      rw [Finset.sum_eq_single_of_mem (m, 1) hm_in]
      · rw [ih, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      · intro p hp hne
        have hsum := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : m < p.1
        · rw [hpow_shift_hi m p.1 hp1, zero_mul]
        · have hp2 : 1 < p.2 := by
            by_contra hle; exact hne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          have h1 : ¬ (1 = p.2) := by omega
          have h0 : ¬ (p.2 = 0) := by omega
          simp only [h1, h0, ↓reduceIte, sub_self, mul_zero]
  have htildeP_hi : ∀ k, 6 < k → tildeP.coeff k = 0 := by
    intro k hk
    rw [htildeP_explicit]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    have h6 : ¬ (k = 6) := by omega
    have h4 : ¬ (k = 4) := by omega
    have h3 : ¬ (k = 3) := by omega
    have h2 : ¬ (k = 2) := by omega
    have h1 : ¬ (1 = k) := by omega
    have h0 : ¬ (k = 0) := by omega
    simp only [h6, h4, h3, h2, h1, h0, ↓reduceIte, mul_zero, add_zero]
  have htildeQ_hi : ∀ k, 9 < k → tildeQ.coeff k = 0 := by
    intro k hk
    dsimp only [tildeQ, hatQ]
    rw [shiftHom.map_add, shiftHom.map_add, shiftHom.map_pow, hshX, hsh_mon, map_sum shiftHom,
      Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      hpow_shift_hi 9 k hk, hpow_shift_hi 8 k (by omega), mul_zero, add_zero, zero_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi8 := Finset.mem_range.mp hi
    rw [hsh_mon, Polynomial.coeff_C_mul, hpow_shift_hi i k (by omega), mul_zero]
  have htildeQ_9 : tildeQ.coeff 9 = 1 := by
    dsimp only [tildeQ, hatQ]
    rw [shiftHom.map_add, shiftHom.map_add, shiftHom.map_pow, hshX, hsh_mon, map_sum shiftHom,
      Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      hpow_shift_diag 9, hpow_shift_hi 8 9 (by omega), mul_zero, add_zero,
      Finset.sum_eq_zero fun i hi => by
        have hi8 := Finset.mem_range.mp hi
        rw [hsh_mon, Polynomial.coeff_C_mul, hpow_shift_hi i 9 (by omega), mul_zero],
      add_zero]
  have htildeΔ_hi : ∀ k, 5 < k → tildeΔ.coeff k = 0 := by
    intro k hk
    dsimp only [tildeΔ, hatΔ]
    rw [map_sum shiftHom, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi6 := Finset.mem_range.mp hi
    rw [hsh_mon, Polynomial.coeff_C_mul, hpow_shift_hi i k (by omega), mul_zero]
  have htildeΔ_5 : tildeΔ.coeff 5 = 2 * F := by
    dsimp only [tildeΔ, hatΔ]
    rw [map_sum shiftHom, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem 5 (Finset.mem_range.mpr (by decide))]
    · rw [hsh_mon, Polynomial.coeff_C_mul, hpow_shift_diag 5, mul_one]
      change C3 ^ 20 * dX.coeff 5 = 2 * F
      rw [hΔ_5]
      dsimp only [F]
      simp only [Polynomial.C_mul, Polynomial.C_ofNat]
      ring
    · intro i hi hne
      have hi6 := Finset.mem_range.mp hi
      rw [hsh_mon, Polynomial.coeff_C_mul, hpow_shift_hi i 5 (by omega), mul_zero]
  let pBar := revPoly 6 tildeP
  let qBar := revPoly 9 tildeQ
  have hpBar_0 : pBar.coeff 0 = 1 := by
    dsimp only [pBar]; rw [coeff_revPoly]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, htildeP_explicit,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hpBar_1 : pBar.coeff 1 = 0 := by
    dsimp only [pBar]; rw [coeff_revPoly]
    simp only [show (1 ≤ 6) by decide, ↓reduceIte, show 6 - 1 = 5 from rfl, htildeP_explicit,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hqBar_0 : qBar.coeff 0 = 1 := by
    dsimp only [qBar]; rw [coeff_revPoly]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, htildeQ_9]
  have hrev_id :
      qBar ^ 2 - pBar ^ 3 -
        Polynomial.C (Polynomial.C (2 * lam) * C3 ^ 20) * Polynomial.X ^ 12 * pBar =
      revPoly 18 tildeΔ := by
    have hq2 : qBar ^ 2 = revPoly 18 (tildeQ ^ 2) := by
      rw [sq, sq, ← revPoly_mul htildeQ_hi htildeQ_hi]
    have hp2_hi' : ∀ k, 12 < k → (tildeP ^ 2).coeff k = 0 := by
      intro k hk; rw [sq]; exact coeff_mul_eq_zero_of_gt htildeP_hi htildeP_hi (by omega)
    have hp2 : pBar ^ 2 = revPoly 12 (tildeP ^ 2) := by
      rw [sq, sq, ← revPoly_mul htildeP_hi htildeP_hi]
    have hp3 : pBar ^ 3 = revPoly 18 (tildeP ^ 3) := by
      rw [pow_succ pBar 2, pow_succ tildeP 2, hp2, revPoly_mul hp2_hi' htildeP_hi]
    have h1_hi : ∀ k, 12 < k → (1 : Polynomial R).coeff k = 0 := by
      intro k hk
      rw [← Polynomial.C_1, Polynomial.coeff_C]
      have hk0 : ¬ (k = 0) := by omega
      simp only [hk0, ↓reduceIte]
    have hp12 : Polynomial.X ^ 12 * pBar = revPoly 18 tildeP := by
      rw [← revPoly_one (S := R) 12, revPoly_mul h1_hi htildeP_hi, one_mul]
    have hrev_lin : ∀ (A B : Polynomial R), revPoly 18 (A - B) = revPoly 18 A - revPoly 18 B := by
      intro A B
      refine Polynomial.ext fun j => ?_
      simp only [Polynomial.coeff_sub, coeff_revPoly]; split_ifs <;> ring
    have hrev_C : ∀ (c : R) (A : Polynomial R),
        revPoly 18 (Polynomial.C c * A) = Polynomial.C c * revPoly 18 A := by
      intro c A
      refine Polynomial.ext fun j => ?_
      simp only [Polynomial.coeff_C_mul, coeff_revPoly]; split_ifs <;> ring
    rw [hq2, hp3, mul_assoc, hp12, ← hrev_C, ← hrev_lin, ← hrev_lin, htilde_id]
  let D := dBar pBar
  let v := Polynomial.C (1 / 2 : K)
  have hd_1 : dSeq pBar 1 = 0 := by
    rw [dSeq_succ pBar 0, hpBar_1]
    simp
  have hd_2 : dSeq pBar 2 = v * (C3 ^ 2 * p4 - 15 * q5 ^ 2) := by
    rw [dSeq_succ pBar 1]
    have hsum : ∑ a ∈ Finset.Ico 1 2, dSeq pBar a * dSeq pBar (2 - a) = 0 := by
      rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, hd_1, zero_mul]
    rw [hsum, sub_zero]
    dsimp only [pBar, v]
    rw [coeff_revPoly]
    simp only [show (2 ≤ 6) by decide, ↓reduceIte, show 6 - 2 = 4 from rfl, htildeP_explicit,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hd_3 : dSeq pBar 3 = v * (C3 ^ 4 * p3 - 4 * (C3 ^ 2 * p4 * q5) + 40 * q5 ^ 3) := by
    rw [dSeq_succ pBar 2]
    have hsum : ∑ a ∈ Finset.Ico 1 3, dSeq pBar a * dSeq pBar (3 - a) = 0 := by
      rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide), hd_1]
      simp
    rw [hsum, sub_zero]
    dsimp only [pBar, v]
    rw [coeff_revPoly]
    simp only [show (3 ≤ 6) by decide, ↓reduceIte, show 6 - 3 = 3 from rfl, htildeP_explicit,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hpBar_4 : pBar.coeff 4 =
      C3 ^ 6 * p2 - 3 * (C3 ^ 4 * p3 * q5) + 6 * (C3 ^ 2 * p4 * q5 ^ 2) - 45 * q5 ^ 4 := by
    dsimp only [pBar]
    rw [coeff_revPoly]
    simp only [show (4 ≤ 6) by decide, ↓reduceIte, show 6 - 4 = 2 from rfl, htildeP_explicit,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hsum4 : ∑ a ∈ Finset.Ico 1 4, dSeq pBar a * dSeq pBar (4 - a) = (dSeq pBar 2) ^ 2 := by
    have h123 : (Finset.Ico 1 4 : Finset ℕ) = insert 1 (insert 2 {3}) := by decide
    rw [h123, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl,
      hd_1, zero_mul, mul_zero, zero_add, add_zero, sq]
  have hd_4 : dSeq pBar 4 = v * (C3 ^ 6 * p2 - 3 * (C3 ^ 4 * p3 * q5) +
      6 * (C3 ^ 2 * p4 * q5 ^ 2) - 45 * q5 ^ 4 - (dSeq pBar 2) ^ 2) := by
    dsimp only [v]
    rw [dSeq_succ pBar 3, hpBar_4, hsum4]
  have hD0 : (dBar pBar).coeff 0 = 1 := by rw [coeff_dBar]; simp [dSeq_zero]
  have hD1 : (dBar pBar).coeff 1 = 0 := by rw [coeff_dBar]; simp [hd_1]
  have hD2_val : (dBar pBar).coeff 2 = v * (C3 ^ 2 * p4 - 15 * q5 ^ 2) := by
    rw [coeff_dBar]; simp only [show (2 < 14) by decide, ↓reduceIte]; exact hd_2
  have hD3_val : (dBar pBar).coeff 3 = v * (C3 ^ 4 * p3 - 4 * (C3 ^ 2 * p4 * q5) + 40 * q5 ^ 3) := by
    rw [coeff_dBar]; simp only [show (3 < 14) by decide, ↓reduceIte]; exact hd_3
  have hD4_val : (dBar pBar).coeff 4 = v * (C3 ^ 6 * p2 - 3 * (C3 ^ 4 * p3 * q5) +
      6 * (C3 ^ 2 * p4 * q5 ^ 2) - 45 * q5 ^ 4 - ((dBar pBar).coeff 2) ^ 2) := by
    rw [coeff_dBar, coeff_dBar]
    simp only [show (4 < 14) by decide, show (2 < 14) by decide, ↓reduceIte]
    exact hd_4
  have hD2_mod : Mod14 ((dBar pBar) ^ 2) pBar := mod14_dBar_sq hpBar_0
  clear D hd_1 hd_2 hd_3 hd_4 hpBar_4 hsum4
  generalize dBar pBar = D at hD0 hD1 hD2_val hD3_val hD4_val hD2_mod
  let Lc : R := Polynomial.C lam * C3 ^ 20
  let rBar : Polynomial R := D ^ 3 + Polynomial.C Lc * Polynomial.X ^ 12 +
    Polynomial.C F * Polynomial.X ^ 13
  have hD2_0 : (D ^ 2).coeff 0 = 1 := by rw [hD2_mod 0 (by omega), hpBar_0]
  have hD2_1 : (D ^ 2).coeff 1 = 0 := by rw [hD2_mod 1 (by omega), hpBar_1]
  have hD3_0 : (D ^ 3).coeff 0 = 1 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_one, Nat.sub_zero, hD2_0, hD0, mul_one]
  have hD3_1 : (D ^ 3).coeff 1 = 0 := by
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hD2_0, hD2_1, hD0, hD1]
  have hrBar_0 : rBar.coeff 0 = 1 := by
    dsimp only [rBar]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hD3_0]
    norm_num
  have hrBar_sq_mod : Mod14 (rBar ^ 2) (qBar ^ 2) := by
    have hq2_eq : qBar ^ 2 = pBar ^ 3 +
        Polynomial.C (2 * Lc) * Polynomial.X ^ 12 * pBar + revPoly 18 tildeΔ := by
      have h2Lc : Polynomial.C (2 * lam) * C3 ^ 20 = 2 * Lc := by
        dsimp only [Lc]; simp only [Polynomial.C_mul, Polynomial.C_ofNat]; ring
      rw [← h2Lc]
      linear_combination hrev_id
    rw [hq2_eq]
    have hD6 : Mod14 (D ^ 6) (pBar ^ 3) := by
      have : D ^ 6 = (D ^ 2) ^ 3 := by ring
      rw [this]; exact mod14_pow hD2_mod 3
    intro j hj
    have hexp_r2 : rBar ^ 2 = D ^ 6 +
        (Polynomial.C (2 * Lc) * (D ^ 3 * Polynomial.X ^ 12) +
          Polynomial.C (2 * F) * (D ^ 3 * Polynomial.X ^ 13)) +
        (Polynomial.C (Lc ^ 2) * Polynomial.X ^ 24 +
          Polynomial.C (2 * Lc * F) * Polynomial.X ^ 25 +
          Polynomial.C (F ^ 2) * Polynomial.X ^ 26) := by
      dsimp only [rBar]
      simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    rw [hexp_r2]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    have h24 : ¬ (24 ≤ j) := by omega
    have h25 : ¬ (25 ≤ j) := by omega
    have h26 : ¬ (26 ≤ j) := by omega
    simp only [h24, h25, h26, ↓reduceIte, add_zero]
    rw [hD6 j hj]
    have hRHS_split :
        (Polynomial.C (2 * Lc) * Polynomial.X ^ 12 * pBar).coeff j =
        2 * Lc * (if 12 ≤ j then pBar.coeff (j - 12) else 0) := by
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ 12) pBar,
        Polynomial.coeff_mul_X_pow']
    rw [hRHS_split, show (revPoly 18 tildeΔ).coeff j =
        if j ≤ 18 then tildeΔ.coeff (18 - j) else 0 by rw [coeff_revPoly]]
    have hj18 : j ≤ 18 := by omega
    simp only [hj18, ↓reduceIte]
    by_cases hj12 : j < 12
    · have hn12 : ¬ (12 ≤ j) := by omega
      have hn13 : ¬ (13 ≤ j) := by omega
      simp only [hn12, hn13, ↓reduceIte, mul_zero, add_zero, htildeΔ_hi (18 - j) (by omega)]
    · by_cases heq12 : j = 12
      · subst heq12
        have hn13 : ¬ (13 ≤ 12) := by decide
        simp only [le_refl, Nat.sub_self, hn13, ↓reduceIte, mul_zero, add_zero, hD3_0, hpBar_0,
          show 18 - 12 = 6 from rfl, htildeΔ_hi 6 (by omega)]
      · have heq13 : j = 13 := by omega
        subst heq13
        simp only [show (12 ≤ 13) by decide, show 13 - 12 = 1 from rfl, le_refl, Nat.sub_self,
          ↓reduceIte, hD3_1, hpBar_1, mul_zero, zero_add, add_zero, hD3_0, mul_one,
          show 18 - 13 = 5 from rfl, htildeΔ_5]
  have hrq_mod : Mod14 rBar qBar := mod14_eq_of_sq hrBar_0 hqBar_0 hrBar_sq_mod
  have hpBar_gt6 : ∀ j, 6 < j → pBar.coeff j = 0 := by
    intro j hj; dsimp only [pBar]; rw [coeff_revPoly]; simp [show ¬ (j ≤ 6) by omega]
  have hqBar_gt9 : ∀ j, 9 < j → qBar.coeff j = 0 := by
    intro j hj; dsimp only [qBar]; rw [coeff_revPoly]; simp [show ¬ (j ≤ 9) by omega]
  have hDsq_zero : ∀ j, 6 < j → j < 14 → (D ^ 2).coeff j = 0 := by
    intro j hj6 hj14; rw [hD2_mod j hj14, hpBar_gt6 j hj6]
  have hr10 : (D ^ 3).coeff 10 = 0 := by
    have hr : rBar.coeff 10 = 0 := by rw [hrq_mod 10 (by omega), hqBar_gt9 10 (by omega)]
    dsimp only [rBar] at hr
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hr
    have h12 : ¬ (10 = 12) := by decide
    have h13 : ¬ (10 = 13) := by decide
    simpa only [h12, h13, ↓reduceIte, mul_zero, add_zero] using hr
  have hr11 : (D ^ 3).coeff 11 = 0 := by
    have hr : rBar.coeff 11 = 0 := by rw [hrq_mod 11 (by omega), hqBar_gt9 11 (by omega)]
    dsimp only [rBar] at hr
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hr
    have h12 : ¬ (11 = 12) := by decide
    have h13 : ¬ (11 = 13) := by decide
    simpa only [h12, h13, ↓reduceIte, mul_zero, add_zero] using hr
  have hr13 : (D ^ 3).coeff 13 + F = 0 := by
    have hr : rBar.coeff 13 = 0 := by rw [hrq_mod 13 (by omega), hqBar_gt9 13 (by omega)]
    dsimp only [rBar] at hr
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hr
    have h12 : ¬ (13 = 12) := by decide
    simpa only [h12, ↓reduceIte, mul_zero, add_zero, mul_one] using hr
  obtain ⟨h2F_D, h3prin_D⟩ := principal_of_truncated_D D F hD0 hD1 hDsq_zero hr10 hr11 hr13
  have h3_ne : (3 : R) ≠ 0 := by norm_num
  have hprin := (mul_eq_zero.mp h3prin_D).resolve_left h3_ne
  exact ⟨D.coeff 2, D.coeff 3, D.coeff 4, D.coeff 5, hD2_val, hD3_val, hD4_val, h2F_D, hprin⟩

end NineEquationsAndElimination

/-! ### 5. Degree/`y`-Divisibility Bounds, UFD `(y + 1)^k` Forcing, and Main GGHV Theorem 5.1 -/

section MainSectionFiveExclusion

variable {K : Type*} [Field K]

private theorem X_pow_dvd_of_coeff_zero_lt {p : Polynomial K} :
    ∀ {m : ℕ}, (∀ j < m, p.coeff j = 0) → Polynomial.X ^ m ∣ p
  | 0, _ => by simp
  | m + 1, h => by
    obtain ⟨q, hq⟩ := X_pow_dvd_of_coeff_zero_lt (m := m) (fun j hj => h j (by omega))
    have hq0 : q.coeff 0 = 0 := by
      have hm : p.coeff (0 + m) = 0 := by simpa using h m (by omega)
      rw [hq, mul_comm, Polynomial.coeff_mul_X_pow] at hm
      exact hm
    rcases Polynomial.X_dvd_iff.mpr hq0 with ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    rw [hq, hq', pow_succ]
    ring

private theorem X_pow_mod_X_add_one :
    ∀ n : ℕ, ∃ q : Polynomial K,
      (Polynomial.X : Polynomial K) ^ n =
        q * (Polynomial.X + 1) + Polynomial.C ((-1 : K) ^ n)
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
    rcases X_pow_mod_X_add_one n with ⟨q, hq⟩
    refine ⟨q * Polynomial.X + Polynomial.C ((-1 : K) ^ n), ?_⟩
    rw [pow_succ, pow_succ, hq]
    simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1]
    ring

private theorem mod_X_add_one_decomp (w : Polynomial K) :
    ∃ q : Polynomial K, w = q * (Polynomial.X + 1) + Polynomial.C (w.eval (-1)) := by
  induction w using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, h₁⟩
    rcases ih₂ with ⟨q₂, h₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    rw [Polynomial.eval_add, Polynomial.C_add]
    linear_combination h₁ + h₂
  | monomial n r =>
    rcases X_pow_mod_X_add_one (K := K) n with ⟨q, hq⟩
    refine ⟨Polynomial.C r * q, ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.C_mul, hq]
    ring

private theorem isCoprime_X_add_one_of_not_dvd {w : Polynomial K}
    (hnot : ¬ ((Polynomial.X + 1 : Polynomial K) ∣ w)) :
    IsCoprime w (Polynomial.X + 1) := by
  rcases mod_X_add_one_decomp w with ⟨q, hw⟩
  have hev : w.eval (-1) ≠ 0 := by
    intro h0
    apply hnot
    refine ⟨q, ?_⟩
    rw [hw, h0, map_zero, add_zero, mul_comm]
  refine ⟨Polynomial.C ((w.eval (-1))⁻¹), -(Polynomial.C ((w.eval (-1))⁻¹) * q), ?_⟩
  have hinv : Polynomial.C ((w.eval (-1))⁻¹) * Polynomial.C (w.eval (-1)) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hev, Polynomial.C_1]
  calc Polynomial.C ((w.eval (-1))⁻¹) * w +
        -(Polynomial.C ((w.eval (-1))⁻¹) * q) * (Polynomial.X + 1)
      = Polynomial.C ((w.eval (-1))⁻¹) * (w - q * (Polynomial.X + 1)) := by ring
    _ = Polynomial.C ((w.eval (-1))⁻¹) * Polynomial.C (w.eval (-1)) := by
          rw [show w - q * (Polynomial.X + 1) = Polynomial.C (w.eval (-1)) by linear_combination hw]
    _ = 1 := hinv

private theorem peel_X_add_one :
    ∀ (d : ℕ) {u : Polynomial K}, u ≠ 0 → u.natDegree ≤ d →
      ∃ (k : ℕ) (w : Polynomial K),
        w ≠ 0 ∧ u = (Polynomial.X + 1) ^ k * w ∧ ¬ ((Polynomial.X + 1 : Polynomial K) ∣ w)
  | 0, u, hu, hdeg => by
    refine ⟨0, u, hu, by simp, ?_⟩
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 => hu (by rw [hq, h0, mul_zero])
    have hdeg1 : (Polynomial.X + 1 : Polynomial K).natDegree = 1 := by compute_degree!
    have h1 : (Polynomial.X + 1 : Polynomial K) ≠ 0 := fun h0 => by
      have := congrArg Polynomial.natDegree h0; simp [hdeg1] at this
    have hmul_deg := Polynomial.natDegree_mul h1 hq_ne
    rw [← hq, hdeg1] at hmul_deg
    omega
  | d + 1, u, hu, hdeg => by
    by_cases hdvd : (Polynomial.X + 1 : Polynomial K) ∣ u
    · rcases hdvd with ⟨u', hu'⟩
      have hX1_deg : (Polynomial.X + 1 : Polynomial K).natDegree = 1 := by compute_degree!
      have hX1_ne : (Polynomial.X + 1 : Polynomial K) ≠ 0 := fun h0 => by
        have := congrArg Polynomial.natDegree h0; simp [hX1_deg] at this
      have hu'_ne : u' ≠ 0 := fun h0 => hu (by rw [hu', h0, mul_zero])
      have hu'_deg : u'.natDegree ≤ d := by
        have := Polynomial.natDegree_mul hX1_ne hu'_ne
        rw [← hu', hX1_deg] at this
        omega
      obtain ⟨k, w, hw_ne, hu'_eq, hw_not⟩ := peel_X_add_one d hu'_ne hu'_deg
      refine ⟨k + 1, w, hw_ne, ?_, hw_not⟩
      rw [hu', hu'_eq, pow_succ]
      ring
    · exact ⟨0, u, hu, by simp, hdvd⟩

private theorem natDegree_C_mul_le (c : K) (p : Polynomial K) :
    (Polynomial.C c * p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_C_mul_le c p

variable [CharZero K]

private theorem eq_C_mul_X_add_one_pow_of_pow_six_dvd {u : Polynomial K} (hu : u ≠ 0)
    {γ : K} (hγ : γ ≠ 0)
    (hdvd : u ^ 6 ∣ (Polynomial.X + 1) ^ 66 *
      (Polynomial.C (8 * γ ^ 3) * (sectionFiveQuartic K) ^ 3)) :
    ∃ (β : K) (k : ℕ), β ≠ 0 ∧ u = Polynomial.C β * (Polynomial.X + 1) ^ k := by
  obtain ⟨k, w, hw_ne, hu_eq, hw_not⟩ := peel_X_add_one u.natDegree hu (le_refl _)
  have hw_cop : IsCoprime w (Polynomial.X + 1) := isCoprime_X_add_one_of_not_dvd hw_not
  have hw6_dvd : w ^ 6 ∣ (Polynomial.X + 1) ^ 66 *
      (Polynomial.C (8 * γ ^ 3) * (sectionFiveQuartic K) ^ 3) :=
    dvd_trans ⟨(Polynomial.X + 1) ^ (6 * k), by rw [hu_eq, mul_pow, ← pow_mul]; ring⟩ hdvd
  have hw6_g : w ^ 6 ∣ Polynomial.C (8 * γ ^ 3) * (sectionFiveQuartic K) ^ 3 :=
    (hw_cop.pow (m := 6) (n := 66)).dvd_of_dvd_mul_left hw6_dvd
  have h8γ : 8 * γ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hγ)
  have hw_unit : IsUnit w := by
    by_contra hnot_unit
    obtain ⟨p, hp_irr, hp_dvd_w⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hw_ne
    have hp_prime : Prime p := hp_irr.prime
    have hp6_dvd : p ^ 6 ∣ Polynomial.C (8 * γ ^ 3) * (sectionFiveQuartic K) ^ 3 :=
      dvd_trans (pow_dvd_pow_of_dvd hp_dvd_w 6) hw6_g
    have hp_dvd_prod : p ∣ Polynomial.C (8 * γ ^ 3) * (sectionFiveQuartic K) ^ 3 :=
      dvd_trans ⟨p ^ 5, by ring⟩ hp6_dvd
    have hp_not_C : ¬ (p ∣ Polynomial.C (8 * γ ^ 3)) := fun hdC =>
      hp_irr.not_isUnit (isUnit_of_dvd_unit hdC (Polynomial.isUnit_C.mpr (Ne.isUnit h8γ)))
    have hp_dvd_g3 : p ∣ (sectionFiveQuartic K) ^ 3 :=
      (hp_prime.dvd_or_dvd hp_dvd_prod).resolve_left hp_not_C
    have hp_dvd_g : p ∣ sectionFiveQuartic K := hp_prime.dvd_of_dvd_pow hp_dvd_g3
    rcases hp_dvd_g with ⟨h, hg_eq⟩
    have hp6_p3 : p ^ 6 ∣ p ^ 3 * (Polynomial.C (8 * γ ^ 3) * h ^ 3) := by
      have : Polynomial.C (8 * γ ^ 3) * (sectionFiveQuartic K) ^ 3 =
          p ^ 3 * (Polynomial.C (8 * γ ^ 3) * h ^ 3) := by rw [hg_eq]; ring
      rwa [← this]
    rcases hp6_p3 with ⟨q, hq⟩
    have hp3_ne : p ^ 3 ≠ 0 := pow_ne_zero 3 hp_irr.ne_zero
    have hp3_h : p ^ 3 ∣ Polynomial.C (8 * γ ^ 3) * h ^ 3 := by
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hp3_ne
      calc p ^ 3 * (Polynomial.C (8 * γ ^ 3) * h ^ 3) = p ^ 6 * q := hq
        _ = p ^ 3 * (p ^ 3 * q) := by ring
    have hp_dvd_h3 : p ∣ h ^ 3 :=
      (hp_prime.dvd_or_dvd (dvd_trans ⟨p ^ 2, by ring⟩ hp3_h)).resolve_left hp_not_C
    have hp_dvd_h : p ∣ h := hp_prime.dvd_of_dvd_pow hp_dvd_h3
    rcases hp_dvd_h with ⟨h', hh'⟩
    have hg_sq : sectionFiveQuartic K = p ^ 2 * h' := by rw [hg_eq, hh']; ring
    have hp_dvd_deriv : p ∣ (sectionFiveQuartic K).derivative := by
      rw [hg_sq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      refine ⟨2 * p.derivative * h' + p * h'.derivative, ?_⟩
      simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    have hp_dvd_g_again : p ∣ sectionFiveQuartic K := ⟨p * h', by rw [hg_sq]; ring⟩
    rcases sectionFiveQuartic_isCoprime_derivative (K := K) with ⟨u_b, v_b, hbez⟩
    have hp_dvd_one : p ∣ 1 := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hp_dvd_g_again u_b)
        (dvd_mul_of_dvd_right hp_dvd_deriv v_b)
    exact hp_irr.not_isUnit (isUnit_of_dvd_one hp_dvd_one)
  have hw_deg0 : w.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr
      (le_of_eq (Polynomial.isUnit_iff_degree_eq_zero.mp hw_unit))
  rcases Polynomial.natDegree_eq_zero.mp hw_deg0 with ⟨β, hβ⟩
  have hβ_ne : β ≠ 0 := fun h0 => hw_ne (by rw [← hβ, h0, map_zero])
  refine ⟨β, k, hβ_ne, ?_⟩
  rw [hu_eq, ← hβ]
  ring

/-- **Unconditional GGHV Theorem 5.1 (`arXiv:2204.14178`, Section 5, Theorem 5.1)**:
over every field `K` of characteristic zero, there exist no bivariate polynomials
`P, Q ∈ K[x, y]`, nonzero scalar `c ∈ K`, and univariate polynomial `g_Y ∈ K[y]` satisfying
`SupportedIn inSectionFivePolygonP P`, `SupportedIn inSectionFivePolygonQ Q`,
`coeffXY P 6 16 ≠ 0`, `coeffXY P 6 18 ≠ 0`, `∃ j ∈ Finset.Icc 24 27, coeffXY Q 9 j ≠ 0`, and
`jacobianBracket P Q = C c * X 0 + liftY g_Y`. -/
theorem not_exists_sectionFive_shifted_pair :
    ¬ ∃ (P Q : MvPolynomial (Fin 2) K) (c : K) (g_Y : Polynomial K),
        c ≠ 0 ∧
        SupportedIn inSectionFivePolygonP P ∧
        SupportedIn inSectionFivePolygonQ Q ∧
        coeffXY P 6 16 ≠ 0 ∧
        coeffXY P 6 18 ≠ 0 ∧
        (∃ j ∈ Finset.Icc 24 27, coeffXY Q 9 j ≠ 0) ∧
        jacobianBracket P Q = MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y := by
  rintro ⟨P, Q, c, g_Y, hc, hPsupp, hQsupp, h616, h618, hQ9_ne, hBr⟩
  have hPx : ∀ d ∈ P.support, d 0 ≤ 6 := fun d hd => (hPsupp d hd).1
  have hP6 : ∀ j, coeffXY P 6 j ≠ 0 → 16 ≤ j ∧ j ≤ 18 := by
    intro j hj
    have hmem : xyExp 6 j ∈ P.support := MvPolynomial.mem_support_iff.mpr hj
    have ⟨_, h2, h3⟩ := hPsupp _ hmem
    simp only [xyExp_zero, xyExp_one] at h2 h3
    omega
  have hQx : ∀ d ∈ Q.support, d 0 ≤ 9 := fun d hd => (hQsupp d hd).1
  have hQ9 : ∀ j, coeffXY Q 9 j ≠ 0 → 24 ≤ j ∧ j ≤ 27 := by
    intro j hj
    have hmem : xyExp 9 j ∈ Q.support := MvPolynomial.mem_support_iff.mpr hj
    have ⟨_, h2, h3⟩ := hQsupp _ hmem
    simp only [xyExp_zero, xyExp_one] at h2 h3
    omega
  obtain ⟨α, M_P, M_Q, cn, gn, _, _, _, hcn, hPn_supp_iff, hQn_supp_iff, hPn6, hQn9, hBr_n⟩ :=
    sectionFive_rightEdge_normalization hc hPx hP6 h616 h618 hQx hQ9 hQ9_ne hBr
  let Pn := MvPolynomial.C M_P * scaleY α P
  let Qn := MvPolynomial.C M_Q * scaleY α Q
  have hPn_supp : SupportedIn inSectionFivePolygonP Pn := by
    intro d hd
    have hne : coeffXY Pn (d 0) (d 1) ≠ 0 := by
      unfold coeffXY
      have hd_eq : xyExp (d 0) (d 1) = d := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp [xyExp]
      rw [hd_eq]; exact MvPolynomial.mem_support_iff.mp hd
    have hPne := (hPn_supp_iff (d 0) (d 1)).mp hne
    have hmem : xyExp (d 0) (d 1) ∈ P.support := MvPolynomial.mem_support_iff.mpr hPne
    have hS := hPsupp _ hmem
    simpa only [xyExp_zero, xyExp_one] using hS
  have hPn_hi : ∀ i, 6 < i → (toPolyX Pn).coeff i = 0 :=
    fun i hi => coeff_toPolyX_eq_zero_of_gt (fun d hd => (hPn_supp d hd).1) hi
  have hQn_hi : ∀ i, 9 < i → (toPolyX Qn).coeff i = 0 := by
    intro i hi
    refine coeff_toPolyX_eq_zero_of_gt (fun d hd => ?_) hi
    have hne : coeffXY Qn (d 0) (d 1) ≠ 0 := by
      unfold coeffXY
      have hd_eq : xyExp (d 0) (d 1) = d := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp [xyExp]
      rw [hd_eq]; exact MvPolynomial.mem_support_iff.mp hd
    have hQne := (hQn_supp_iff (d 0) (d 1)).mp hne
    have hmem := MvPolynomial.mem_support_iff.mpr hQne
    simpa only [xyExp_zero] using hQx _ hmem
  obtain ⟨β_P, α_2, α_0, lam, hP₁_hi, hP₁_6, hP₁_pos, hQ₂_hi, hQ₂_9, hQ₂_8, hΔ_hi, hΔ_5, _, _⟩ :=
    sectionFive_delta_cascade hPn_hi hPn6 hQn_hi hQn9 hBr_n
  let P₁ := Pn + MvPolynomial.C β_P
  let Q₂ := Qn - MvPolynomial.C α_2 * Pn - MvPolynomial.C α_0
  obtain ⟨d₁, d₀, dm1, dm2, hd₁_eq, hd₀_eq, hdm1_eq, h2F, hprin⟩ :=
    sectionFive_nine_equations hP₁_hi hP₁_6 hQ₂_hi hQ₂_9 hQ₂_8 hΔ_hi hΔ_5
  -- Establish degree and `y`-divisibility bounds on `q5, p4, p3, p2` from `hPn_supp`:
  have hslice_bounds : ∀ i : ℕ, 1 ≤ i → i ≤ 5 →
      Polynomial.X ^ (3 * i - 2) ∣ (toPolyX P₁).coeff i ∧
        ((toPolyX P₁).coeff i).natDegree ≤ i + 12 := by
    intro i hi1 _
    rw [hP₁_pos i hi1]
    refine ⟨X_pow_dvd_of_coeff_zero_lt fun j hj => ?_,
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · rw [coeff_coeff_toPolyX]
      refine coeffXY_eq_zero_of_not_mem hPn_supp ?_
      unfold inSectionFivePolygonP; omega
    · rw [coeff_coeff_toPolyX]
      refine coeffXY_eq_zero_of_not_mem hPn_supp ?_
      unfold inSectionFivePolygonP; omega
  let q5 := Polynomial.C (1 / 6 : K) * (toPolyX P₁).coeff 5
  let p4 := (toPolyX P₁).coeff 4
  let p3 := (toPolyX P₁).coeff 3
  let p2 := (toPolyX P₁).coeff 2
  let C3 := polyC3 K
  have ⟨hdvd_p5, hdeg_p5⟩ := hslice_bounds 5 (by omega) (by omega)
  have ⟨hdvd_p4, hdeg_p4⟩ := hslice_bounds 4 (by omega) (by omega)
  have ⟨hdvd_p3, hdeg_p3⟩ := hslice_bounds 3 (by omega) (by omega)
  have ⟨hdvd_p2, _⟩ := hslice_bounds 2 (by omega) (by omega)
  have hdvd_q5 : Polynomial.X ^ 13 ∣ q5 := dvd_mul_of_dvd_right hdvd_p5 _
  have hdeg_q5 : q5.natDegree ≤ 17 := le_trans (natDegree_C_mul_le _ _) hdeg_p5
  have hdvd_C3 : Polynomial.X ^ 8 ∣ C3 := ⟨Polynomial.X + 1, rfl⟩
  have hdeg_C3 : C3.natDegree = 9 := polyC3_natDegree
  -- `d₁`: `X ^ 26 ∣ d₁` and `d₁.natDegree ≤ 34`
  have hdvd_d₁ : Polynomial.X ^ 26 ∣ d₁ := by
    rw [hd₁_eq]
    refine dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _
    · have h1 : Polynomial.X ^ 16 * Polynomial.X ^ 10 ∣ C3 ^ 2 * p4 :=
        mul_dvd_mul (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_C3 2) hdvd_p4
      simpa only [← pow_add] using h1
    · refine dvd_mul_of_dvd_right ?_ _
      simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_q5 2
  have hd₁_eq' : d₁ = Polynomial.C (1 / 2 : K) * (C3 ^ 2 * p4 - 15 * q5 ^ 2) := hd₁_eq
  have hd₀_eq' : d₀ = Polynomial.C (1 / 2 : K) *
      (C3 ^ 4 * p3 - 4 * (C3 ^ 2 * p4 * q5) + 40 * q5 ^ 3) := hd₀_eq
  have hdeg_d₁ : d₁.natDegree ≤ 34 := by
    rw [hd₁_eq']
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_))
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (C3 ^ 2).natDegree ≤ 18 := by rw [Polynomial.natDegree_pow, hdeg_C3]
      have h2 : p4.natDegree ≤ 16 := hdeg_p4
      omega
    · rw [show (15 : Polynomial K) = Polynomial.C 15 by rw [Polynomial.C_ofNat]]
      refine le_trans (natDegree_C_mul_le _ _) ?_
      have h1 : (q5 ^ 2).natDegree ≤ 2 * q5.natDegree := Polynomial.natDegree_pow_le
      omega
  -- `d₀`: `X ^ 39 ∣ d₀` and `d₀.natDegree ≤ 51`
  have hdvd_d₀ : Polynomial.X ^ 39 ∣ d₀ := by
    rw [hd₀_eq]
    refine dvd_mul_of_dvd_right (dvd_add (dvd_sub ?_ ?_) ?_) _
    · have h1 : Polynomial.X ^ 32 * Polynomial.X ^ 7 ∣ C3 ^ 4 * p3 :=
        mul_dvd_mul (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_C3 4) hdvd_p3
      simpa only [← pow_add] using h1
    · refine dvd_mul_of_dvd_right ?_ _
      have h1 : (Polynomial.X ^ 16 * Polynomial.X ^ 10) * Polynomial.X ^ 13 ∣ C3 ^ 2 * p4 * q5 :=
        mul_dvd_mul (mul_dvd_mul (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_C3 2) hdvd_p4)
          hdvd_q5
      simpa only [← pow_add] using h1
    · refine dvd_mul_of_dvd_right ?_ _
      simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_q5 3
  have hdeg_d₀ : d₀.natDegree ≤ 51 := by
    rw [hd₀_eq']
    refine le_trans (natDegree_C_mul_le _ _)
      (le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)) ?_))
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (C3 ^ 4).natDegree ≤ 36 := by rw [Polynomial.natDegree_pow, hdeg_C3]
      have h2 : p3.natDegree ≤ 15 := hdeg_p3
      omega
    · rw [show (4 : Polynomial K) = Polynomial.C 4 by rw [Polynomial.C_ofNat]]
      refine le_trans (natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_mul_le ?_)
      have h1 : (C3 ^ 2 * p4).natDegree ≤ 34 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hc2 : (C3 ^ 2).natDegree ≤ 18 := by rw [Polynomial.natDegree_pow, hdeg_C3]
        have hp4' : p4.natDegree ≤ 16 := hdeg_p4
        omega
      omega
    · rw [show (40 : Polynomial K) = Polynomial.C 40 by rw [Polynomial.C_ofNat]]
      refine le_trans (natDegree_C_mul_le _ _) ?_
      have h1 : (q5 ^ 3).natDegree ≤ 3 * q5.natDegree := Polynomial.natDegree_pow_le
      omega
  -- `dm1`: `X ^ 52 ∣ dm1`
  have hdvd_dm1 : Polynomial.X ^ 52 ∣ dm1 := by
    rw [hdm1_eq]
    refine dvd_mul_of_dvd_right (dvd_sub (dvd_sub (dvd_add (dvd_sub ?_ ?_) ?_) ?_) ?_) _
    · have h1 : Polynomial.X ^ 48 * Polynomial.X ^ 4 ∣ C3 ^ 6 * p2 :=
        mul_dvd_mul (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_C3 6) hdvd_p2
      simpa only [← pow_add] using h1
    · refine dvd_mul_of_dvd_right ?_ _
      have h1 : (Polynomial.X ^ 32 * Polynomial.X ^ 7) * Polynomial.X ^ 13 ∣ C3 ^ 4 * p3 * q5 :=
        mul_dvd_mul (mul_dvd_mul (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_C3 4) hdvd_p3)
          hdvd_q5
      simpa only [← pow_add] using h1
    · refine dvd_mul_of_dvd_right ?_ _
      have h1 : (Polynomial.X ^ 16 * Polynomial.X ^ 10) * Polynomial.X ^ 26 ∣ C3 ^ 2 * p4 * q5 ^ 2 :=
        mul_dvd_mul (mul_dvd_mul (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_C3 2) hdvd_p4)
          (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_q5 2)
      simpa only [← pow_add] using h1
    · refine dvd_mul_of_dvd_right ?_ _
      simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_q5 4
    · simpa only [← pow_mul] using pow_dvd_pow_of_dvd hdvd_d₁ 2
  -- Extract `td₁, td₀, tdm1` and cancel `X ^ 507` from the principal equation:
  rcases hdvd_d₁ with ⟨td₁, htd₁⟩
  rcases hdvd_d₀ with ⟨td₀, htd₀⟩
  rcases hdvd_dm1 with ⟨tdm1, htdm1⟩
  let γ : K := cn * (-1 / 910 : K)
  have hγ_ne : γ ≠ 0 := mul_ne_zero hcn (by norm_num)
  let g4 := sectionFiveQuartic K
  have hg4_ne : g4 ≠ 0 := by
    intro h0
    have hev4 := sectionFiveQuartic_eval_neg_one (K := K)
    change g4.eval (-1) = 455 at hev4
    rw [h0, Polynomial.eval_zero] at hev4
    norm_num at hev4
  let F := Polynomial.C cn * sectionFiveF1 (K := K) * C3 ^ 20
  have hF_fac : F = Polynomial.C γ * (Polynomial.X ^ 13) ^ 13 * (Polynomial.X + 1) ^ 22 * g4 := by
    have hC3_20 : C3 ^ 20 = Polynomial.X ^ 160 * (Polynomial.X + 1) ^ 20 := by
      dsimp only [C3]; unfold polyC3; rw [mul_pow, ← pow_mul]
    have hf1_eq : sectionFiveF1 (K := K) =
        Polynomial.C (-1 / 910 : K) * Polynomial.X ^ 9 * (Polynomial.X + 1) ^ 2 * g4 := by
      unfold sectionFiveF1; dsimp only [g4]; simp only [mul_assoc]
    dsimp only [F, γ]
    rw [hf1_eq, hC3_20, Polynomial.C_mul]
    have hX : (Polynomial.X : Polynomial K) ^ 9 * Polynomial.X ^ 160 = (Polynomial.X ^ 13) ^ 13 := by
      rw [← pow_add, ← pow_mul]
    have hY : (Polynomial.X + 1 : Polynomial K) ^ 2 * (Polynomial.X + 1) ^ 20 =
        (Polynomial.X + 1) ^ 22 := by
      rw [← pow_add]
    have hcomm : ∀ (a b X9 Y2 X160 Y20 G : Polynomial K),
        a * (b * X9 * Y2 * G) * (X160 * Y20) =
        (a * b) * (X9 * X160) * (Y2 * Y20) * G := by intros; ring
    rw [hcomm, hX, hY]
  have hX1_deg : (Polynomial.X + 1 : Polynomial K).natDegree = 1 := by compute_degree!
  have hX1_ne : (Polynomial.X + 1 : Polynomial K) ≠ 0 := fun h0 => by
    have := congrArg Polynomial.natDegree h0; simp [hX1_deg] at this
  have hF_ne : F ≠ 0 := by
    rw [hF_fac]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hγ_ne)
        (pow_ne_zero 13 (pow_ne_zero 13 Polynomial.X_ne_zero))) (pow_ne_zero 22 hX1_ne)) hg4_ne
  have hdm1_ne : dm1 ≠ 0 := by
    intro h0
    have h2F' : (2 : Polynomial K) * F = 3 * dm1 ^ 2 * dm2 := h2F
    rw [h0, zero_pow (by decide), mul_zero, zero_mul] at h2F'
    exact mul_ne_zero two_ne_zero hF_ne h2F'
  have htdm1_ne : tdm1 ≠ 0 := fun h0 => hdm1_ne (by rw [htdm1, h0, mul_zero])
  have hprin_reduced :
      18 * Polynomial.C γ * (Polynomial.X + 1) ^ 22 * td₁ * tdm1 ^ 6 * g4 +
        8 * Polynomial.C (γ ^ 3) * (Polynomial.X + 1) ^ 66 * g4 ^ 3 +
        27 * td₀ * tdm1 ^ 9 = 0 := by
    have hsrc : 18 * F * d₁ * dm1 ^ 6 + 8 * F ^ 3 + 27 * d₀ * dm1 ^ 9 = 0 := hprin
    have htd₁' : d₁ = (Polynomial.X ^ 13) ^ 2 * td₁ := by rw [htd₁, ← pow_mul]
    have htd₀' : d₀ = (Polynomial.X ^ 13) ^ 3 * td₀ := by rw [htd₀, ← pow_mul]
    have htdm1' : dm1 = (Polynomial.X ^ 13) ^ 4 * tdm1 := by rw [htdm1, ← pow_mul]
    rw [hF_fac, htd₁', htd₀', htdm1'] at hsrc
    have halg : ∀ (Z Y1 : Polynomial K),
        18 * (Polynomial.C γ * Z ^ 13 * Y1 ^ 22 * g4) * (Z ^ 2 * td₁) * (Z ^ 4 * tdm1) ^ 6 +
          8 * (Polynomial.C γ * Z ^ 13 * Y1 ^ 22 * g4) ^ 3 +
          27 * (Z ^ 3 * td₀) * (Z ^ 4 * tdm1) ^ 9 =
        Z ^ 39 * (18 * Polynomial.C γ * Y1 ^ 22 * td₁ * tdm1 ^ 6 * g4 +
          8 * Polynomial.C (γ ^ 3) * Y1 ^ 66 * g4 ^ 3 +
          27 * td₀ * tdm1 ^ 9) := by
      intro Z Y1; rw [Polynomial.C_pow]; ring
    rw [halg (Polynomial.X ^ 13) (Polynomial.X + 1)] at hsrc
    exact (mul_eq_zero.mp hsrc).resolve_left
      (pow_ne_zero 39 (pow_ne_zero 13 Polynomial.X_ne_zero))
  -- Deduce `tdm1 ^ 6 ∣ (X + 1)^66 * (C (8 * γ^3) * g4^3)` and `tdm1 = C β * (X + 1)^k`:
  have htdm1_pow6_dvd :
      tdm1 ^ 6 ∣ (Polynomial.X + 1) ^ 66 * (Polynomial.C (8 * γ ^ 3) * g4 ^ 3) := by
    refine ⟨-(18 * Polynomial.C γ * (Polynomial.X + 1) ^ 22 * td₁ * g4 +
        27 * td₀ * tdm1 ^ 3), ?_⟩
    have halg : ∀ (Y22 Y66 : Polynomial K),
        Y66 * (Polynomial.C (8 * γ ^ 3) * g4 ^ 3) -
          tdm1 ^ 6 * -(18 * Polynomial.C γ * Y22 * td₁ * g4 + 27 * td₀ * tdm1 ^ 3) =
        18 * Polynomial.C γ * Y22 * td₁ * tdm1 ^ 6 * g4 +
          8 * Polynomial.C (γ ^ 3) * Y66 * g4 ^ 3 +
          27 * td₀ * tdm1 ^ 9 := by
      intro Y22 Y66; rw [Polynomial.C_mul, Polynomial.C_ofNat]; ring
    exact sub_eq_zero.mp (by rw [halg]; exact hprin_reduced)
  obtain ⟨β, k, hβ_ne, htdm1_eq⟩ :=
    eq_C_mul_X_add_one_pow_of_pow_six_dvd htdm1_ne hγ_ne htdm1_pow6_dvd
  -- Final contradiction: `k ≥ 8` fails `(y + 1)`-multiplicity at `y = -1`, while `k ≤ 7` fails degree `78`!
  by_cases hk8 : 8 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m, k = 8 + m := ⟨k - 8, by omega⟩
    have hdvd67 : (Polynomial.X + 1) ^ 67 ∣
        8 * Polynomial.C (γ ^ 3) * (Polynomial.X + 1) ^ 66 * g4 ^ 3 := by
      rw [htdm1_eq] at hprin_reduced
      refine ⟨-(18 * Polynomial.C γ * Polynomial.C (β ^ 6) *
          (Polynomial.X + 1) ^ (3 + 6 * m) * td₁ * g4 +
        27 * Polynomial.C (β ^ 9) * (Polynomial.X + 1) ^ (5 + 9 * m) * td₀), ?_⟩
      have hexp1 : (Polynomial.X + 1 : Polynomial K) ^ 22 *
          (Polynomial.C β * (Polynomial.X + 1) ^ (8 + m)) ^ 6 =
          Polynomial.C (β ^ 6) * ((Polynomial.X + 1) ^ 67 * (Polynomial.X + 1) ^ (3 + 6 * m)) := by
        rw [Polynomial.C_pow, mul_pow, ← pow_mul]
        have : 22 + (8 + m) * 6 = 67 + (3 + 6 * m) := by omega
        calc (Polynomial.X + 1) ^ 22 * (Polynomial.C β ^ 6 * (Polynomial.X + 1) ^ ((8 + m) * 6))
            = Polynomial.C β ^ 6 * ((Polynomial.X + 1) ^ 22 * (Polynomial.X + 1) ^ ((8 + m) * 6)) := by ring
          _ = Polynomial.C β ^ 6 * (Polynomial.X + 1) ^ (22 + (8 + m) * 6) := by rw [← pow_add]
          _ = Polynomial.C β ^ 6 * ((Polynomial.X + 1) ^ 67 * (Polynomial.X + 1) ^ (3 + 6 * m)) := by
                rw [this, pow_add]
      have hexp2 : (Polynomial.C β * (Polynomial.X + 1 : Polynomial K) ^ (8 + m)) ^ 9 =
          Polynomial.C (β ^ 9) * ((Polynomial.X + 1) ^ 67 * (Polynomial.X + 1) ^ (5 + 9 * m)) := by
        rw [Polynomial.C_pow, mul_pow, ← pow_mul]
        have : (8 + m) * 9 = 67 + (5 + 9 * m) := by omega
        rw [this, pow_add]
      have hsub_p :
          18 * Polynomial.C γ *
              (Polynomial.C (β ^ 6) * ((Polynomial.X + 1) ^ 67 * (Polynomial.X + 1) ^ (3 + 6 * m))) *
              td₁ * g4 +
            8 * Polynomial.C (γ ^ 3) * (Polynomial.X + 1) ^ 66 * g4 ^ 3 +
            27 * td₀ *
              (Polynomial.C (β ^ 9) * ((Polynomial.X + 1) ^ 67 * (Polynomial.X + 1) ^ (5 + 9 * m))) = 0 := by
        have hrew :
            18 * Polynomial.C γ * (Polynomial.X + 1) ^ 22 * td₁ *
                (Polynomial.C β * (Polynomial.X + 1) ^ (8 + m)) ^ 6 * g4 =
            18 * Polynomial.C γ *
                ((Polynomial.X + 1) ^ 22 * (Polynomial.C β * (Polynomial.X + 1) ^ (8 + m)) ^ 6) *
                td₁ * g4 := by
          generalize (Polynomial.X + 1 : Polynomial K) ^ 22 = A
          generalize (Polynomial.C β * (Polynomial.X + 1) ^ (8 + m)) ^ 6 = B
          ring
        rw [hrew, hexp1, hexp2] at hprin_reduced
        exact hprin_reduced
      generalize (Polynomial.X + 1 : Polynomial K) ^ 67 = Y67 at hsub_p ⊢
      generalize (Polynomial.X + 1 : Polynomial K) ^ 66 = Y66 at hsub_p ⊢
      generalize (Polynomial.X + 1 : Polynomial K) ^ (3 + 6 * m) = Ym1 at hsub_p ⊢
      generalize (Polynomial.X + 1 : Polynomial K) ^ (5 + 9 * m) = Ym2 at hsub_p ⊢
      linear_combination hsub_p
    rcases hdvd67 with ⟨q, hq⟩
    have hcancel : (Polynomial.X + 1 : Polynomial K) ^ 66 *
        (8 * Polynomial.C (γ ^ 3) * g4 ^ 3 - (Polynomial.X + 1) * q) = 0 := by
      have h67 : (Polynomial.X + 1 : Polynomial K) ^ 67 =
          (Polynomial.X + 1) ^ 66 * (Polynomial.X + 1) := by rw [← pow_succ]
      rw [h67] at hq
      generalize (Polynomial.X + 1 : Polynomial K) ^ 66 = Y66 at hq ⊢
      generalize (Polynomial.X + 1 : Polynomial K) = Y1 at hq ⊢
      linear_combination hq
    have hrem0 := sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (pow_ne_zero 66 hX1_ne))
    have hev := congrArg (fun p : Polynomial K => p.eval (-1)) hrem0
    dsimp only [g4] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_ofNat, sectionFiveQuartic_eval_neg_one] at hev
    have hγ3 : γ ^ 3 = 0 := by
      have hlin : (8 * 455 ^ 3 : K) * γ ^ 3 = 0 := by linear_combination hev
      exact (mul_eq_zero.mp hlin).resolve_left (by norm_num)
    exact pow_ne_zero 3 hγ_ne hγ3
  · have hk7 : k ≤ 7 := by omega
    have hdeg_td₁ : td₁.natDegree ≤ 8 := by
      by_cases htd₁0 : td₁ = 0
      · subst htd₁0; simp
      · have hmul := Polynomial.natDegree_mul (pow_ne_zero 26 Polynomial.X_ne_zero) htd₁0
        rw [← htd₁, Polynomial.natDegree_X_pow] at hmul
        omega
    have hdeg_td₀ : td₀.natDegree ≤ 12 := by
      by_cases htd₀0 : td₀ = 0
      · subst htd₀0; simp
      · have hmul := Polynomial.natDegree_mul (pow_ne_zero 39 Polynomial.X_ne_zero) htd₀0
        rw [← htd₀, Polynomial.natDegree_X_pow] at hmul
        omega
    have hdeg_tdm1 : tdm1.natDegree = k := by
      rw [htdm1_eq, Polynomial.natDegree_C_mul hβ_ne, Polynomial.natDegree_pow, hX1_deg, mul_one]
    have hdeg_g4 : g4.natDegree = 4 := sectionFiveQuartic_natDegree
    let T1 := 18 * Polynomial.C γ * (Polynomial.X + 1) ^ 22 * td₁ * tdm1 ^ 6 * g4
    let T3 := 27 * td₀ * tdm1 ^ 9
    have hdeg_T1 : T1.natDegree ≤ 76 := by
      dsimp only [T1]
      rw [show 18 * Polynomial.C γ = Polynomial.C (18 * γ) by
        rw [Polynomial.C.map_mul (18 : K) γ, Polynomial.C_ofNat]]
      have h1 : (Polynomial.C (18 * γ) * (Polynomial.X + 1) ^ 22).natDegree ≤ 22 := by
        refine le_trans (natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_pow, hX1_deg]
      have h2 : (Polynomial.C (18 * γ) * (Polynomial.X + 1) ^ 22 * td₁).natDegree ≤ 30 :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      have h3 : (tdm1 ^ 6).natDegree ≤ 42 := by
        rw [Polynomial.natDegree_pow, hdeg_tdm1]; omega
      have h4 : (Polynomial.C (18 * γ) * (Polynomial.X + 1) ^ 22 * td₁ * tdm1 ^ 6).natDegree ≤ 72 :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      exact le_trans Polynomial.natDegree_mul_le (by omega)
    have hdeg_T3 : T3.natDegree ≤ 75 := by
      dsimp only [T3]
      rw [show (27 : Polynomial K) = Polynomial.C 27 by rw [Polynomial.C_ofNat]]
      have h1 : (Polynomial.C (27 : K) * td₀).natDegree ≤ 12 :=
        le_trans (natDegree_C_mul_le _ _) hdeg_td₀
      have h2 : (tdm1 ^ 9).natDegree ≤ 63 := by
        rw [Polynomial.natDegree_pow, hdeg_tdm1]; omega
      exact le_trans Polynomial.natDegree_mul_le (by omega)
    have hdeg_sum : (T1 + T3).natDegree ≤ 76 :=
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le hdeg_T1 (le_trans hdeg_T3 (by omega)))
    have hc78_zero : (T1 + T3).coeff 78 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let T2 := 8 * Polynomial.C (γ ^ 3) * (Polynomial.X + 1) ^ 66 * g4 ^ 3
    have hT13_eq : T1 + T3 = -T2 := by
      rw [eq_neg_iff_add_eq_zero]
      dsimp only [T1, T2, T3]
      rw [add_right_comm]
      exact hprin_reduced
    have hT2_ne : T2 ≠ 0 := by
      dsimp only [T2]
      rw [show 8 * Polynomial.C (γ ^ 3) = Polynomial.C (8 * γ ^ 3) by
        rw [Polynomial.C_mul, Polynomial.C_ofNat]]
      exact mul_ne_zero (mul_ne_zero
        (Polynomial.C_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 3 hγ_ne)))
        (pow_ne_zero 66 hX1_ne)) (pow_ne_zero 3 hg4_ne)
    have hT2_deg : T2.natDegree = 78 := by
      dsimp only [T2]
      rw [show 8 * Polynomial.C (γ ^ 3) = Polynomial.C (8 * γ ^ 3) by
        rw [Polynomial.C_mul, Polynomial.C_ofNat]]
      have h8γ : 8 * γ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hγ_ne)
      rw [mul_assoc, Polynomial.natDegree_C_mul h8γ,
        Polynomial.natDegree_mul (pow_ne_zero 66 hX1_ne) (pow_ne_zero 3 hg4_ne),
        Polynomial.natDegree_pow, Polynomial.natDegree_pow, hX1_deg, hdeg_g4]
    have hc78_ne : (-T2).coeff 78 ≠ 0 := by
      rw [Polynomial.coeff_neg, neg_ne_zero, ← hT2_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hT2_ne
    rw [hT13_eq] at hc78_zero
    exact hc78_ne hc78_zero

end MainSectionFiveExclusion

end TruthMines.JacobianConjecture
