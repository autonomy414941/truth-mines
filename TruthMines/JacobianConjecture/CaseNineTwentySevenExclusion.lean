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
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.JacobianConjecture.Defs
import TruthMines.JacobianConjecture.SupportAndPuiseux
import TruthMines.JacobianConjecture.DarbouxBands
import TruthMines.JacobianConjecture.LaurentWeightedAlgebra
import TruthMines.JacobianConjecture.JosephCentralTheorem
import TruthMines.JacobianConjecture.Proposition43LaurentReduction
import TruthMines.JacobianConjecture.SectionFiveExclusion

/-!
# Unconditional GGHV Corollary 5.7, Automatic `Q_9 ≠ 0` Forcing, and Polynomial-Laurent Propositions 4.1 & 4.2 (`Case (9, 27)` at `(72, 108)` and `Case (9, 24)` at `(66, 99)`)

Machine-checked Lean 4 proofs over arbitrary fields `K` of characteristic zero (`[Field K]
[CharZero K]`) eliminating the second root-corner normal-form family `Case (9, 27)` at degree pair
`(72, 108)` (`(m, n) = (2, 3)`, Guccione–Guccione–Horruitiner–Valqui, `arXiv:2204.14178`,
Proposition 4.1 and Corollary 5.7) as well as all three normal-form subcases of `Case (9, 24)` at
degree pair `(66, 99)` (`arXiv:2204.14178`, Proposition 4.2), together with their polynomial-Laurent
reductions and pre-inversion / pre-`φ₃` exclusions in `L^{(1)} = K[x^{±1}, y]`:

1. **Universal bivariate Jacobian bracket coefficient expansion & lower-vertex support forcing**
   (`coeffXY_jacobianBracket`, `coeff_x_jacobianBracket_case927`,
   `support_one_one_and_one_zero_forced_case927`, `degenerate_case927_witness`,
   `coeffXY_jacobianBracket_extreme_max`, `coeffXY_jacobianBracket_extreme_min`):
   for every `(P, Q)` supported in `inCase927PolygonP` and `inCase927PolygonQ`,
   `coeffXY [P, Q] 1 0 = -(coeffXY P 1 1 * coeffXY Q 1 0)`, automatically forcing
   `coeffXY P 1 1 ≠ 0` and `coeffXY Q 1 0 ≠ 0` whenever `[P, Q] = κ x` (`κ ≠ 0`), while the
   explicit witness `(-x y, x)` shows that the right-edge corner hypotheses `p_{6, 16} ≠ 0` and
   `p_{6, 18} ≠ 0` are sharp.
2. **Automatic right-edge `Q_9 ≠ 0` forcing & unconditional two-corner GGHV Theorem 5.1**
   (`exists_Q9_ne_zero_of_P6_corners`, `not_exists_sectionFive_twoCorner_shifted_pair`):
   discharges `∃ j ∈ Finset.Icc 24 27, coeffXY Q 9 j ≠ 0` automatically from `p_{6, 16} ≠ 0` and
   `p_{6, 18} ≠ 0` alone via a trailing-degree Wronskian cascade (`3 r = 8 M`, `Q - α P`, and
   `P - γ Q₁^2`).
3. **25-term Nullstellensatz Wronskian sixth-power lemma** (`eq_X_sub_C_pow_six_of_wronskian`):
   proves that over any characteristic-zero field `K`, any degree-`6` monic polynomial `A ∈ K[x]`
   and nonzero polynomial `D ∈ K[x]` of degree `≤ 5` satisfying `6 A D' = 5 A' D` must satisfy
   `A(x) = (x - μ)^6` via an explicit 25-monomial identity `3458 b_4^{11} ∈ (r_3, s_2, s_1, s_0)`.
4. **Unconditional two-corner GGHV Corollary 5.7 & Proposition 4.2 Subcases (1)–(3) exclusion**
   (`not_exists_case927_twoCorner_counterexample`, `not_exists_case924_subcases_counterexample`):
   eliminates `[P, Q] = κ x` (`κ ≠ 0`) on `inCase927PolygonP × inCase927PolygonQ` assuming only
   `p_{6, 16} ≠ 0` and `p_{6, 18} ≠ 0` — purely inside `K[x, y]` without passing to fractional
   Laurent rings `L^{(2)} = K[x^{±1/2}, y]` or invoking `[GGV1]` Corollary 7.2 — via the `(0, 1)`
   `Δ`-commutation `6 A D' = 5 A' D`, horizontal shift `x ↦ x + μ`, and a `2520`-cleared steepest-face
   strong induction reducing to `not_exists_sectionFive_shifted_pair`.
5. **Polynomial-Laurent GGHV Propositions 4.1 & 4.2 reductions and pre-inversion / pre-`φ₃`
   `(9, 27)` Laurent Keller exclusion in `L^{(1)} = K[x^{±1}, y]`**
   (`prop41_phi3_top_edge_cut`, `prop41_aligned_candidate_iff`,
   `prop41_laurent_face_endpoint_determination`, `exists_preInversion927_laurentKeller_iff_case927`,
   `not_exists_preInversion927_laurentKeller_pair`, `not_exists_preShear927_laurentKeller_pair`).
-/

set_option autoImplicit false

namespace TruthMines.JacobianConjecture

open scoped Classical
open LaurentPolyY

/-! ### 1. Polygons of Corollary 5.7 / Propositions 4.1–4.2 and Universal Bracket Expansion -/

/-- Exact lattice convex hull `conv{(0, 0), (1, 1), (6, 16), (6, 18), (0, 18)}` of `P` in GGHV
Proposition 4.1 (`Case (9, 27)` at degree `(72, 108)`) and GGHV Corollary 5.7. -/
def inCase927PolygonP (i j : ℕ) : Prop :=
  i ≤ 6 ∧ j ≤ 18 ∧ 3 * (i : ℤ) ≤ (j : ℤ) + 2

/-- Exact lattice convex hull `conv{(0, 0), (1, 0), (9, 24), (9, 27), (0, 27)}` of `Q` in GGHV
Proposition 4.1 (`Case (9, 27)` at degree `(72, 108)`) and GGHV Corollary 5.7. -/
def inCase927PolygonQ (i j : ℕ) : Prop :=
  i ≤ 9 ∧ j ≤ 27 ∧ 3 * (i : ℤ) ≤ (j : ℤ) + 3

/-- Subcase (1) polygons of GGHV Proposition 4.2 (`Case (9, 24)` at degree `(66, 99)`):
`conv{(0, 0), (1, 1), (6, 16), (6, 18), (0, 12)}` and
`conv{(0, 0), (1, 0), (9, 24), (9, 27), (0, 18)}`. -/
def inProp42Subcase1P (i j : ℕ) : Prop :=
  inCase927PolygonP i j ∧ (j : ℤ) ≤ (i : ℤ) + 12

def inProp42Subcase1Q (i j : ℕ) : Prop :=
  inCase927PolygonQ i j ∧ (j : ℤ) ≤ (i : ℤ) + 18

/-- Subcase (2) polygons of GGHV Proposition 4.2 (`Case (9, 24)` at degree `(66, 99)`):
`conv{(0, 0), (1, 1), (6, 16), (6, 18), (0, 6)}` and
`conv{(0, 0), (1, 0), (9, 24), (9, 27), (0, 9)}`. -/
def inProp42Subcase2P (i j : ℕ) : Prop :=
  inCase927PolygonP i j ∧ (j : ℤ) ≤ 2 * (i : ℤ) + 6

def inProp42Subcase2Q (i j : ℕ) : Prop :=
  inCase927PolygonQ i j ∧ (j : ℤ) ≤ 2 * (i : ℤ) + 9

/-- Subcase (3) polygons of GGHV Proposition 4.2 (`Case (9, 24)` at degree `(66, 99)`):
`conv{(0, 0), (1, 1), (6, 16), (6, 18)}` and `conv{(0, 0), (1, 0), (9, 24), (9, 27)}`. -/
def inProp42Subcase3P (i j : ℕ) : Prop :=
  inCase927PolygonP i j ∧ j ≤ 3 * i

def inProp42Subcase3Q (i j : ℕ) : Prop :=
  inCase927PolygonQ i j ∧ j ≤ 3 * i

theorem inCase927PolygonP_zero_zero : inCase927PolygonP 0 0 := by
  unfold inCase927PolygonP; omega

theorem inCase927PolygonQ_zero_zero : inCase927PolygonQ 0 0 := by
  unfold inCase927PolygonQ; omega

theorem inCase927PolygonP_subset_Q {i j : ℕ} (h : inCase927PolygonP i j) :
    inCase927PolygonQ i j := by
  unfold inCase927PolygonP inCase927PolygonQ at *; omega

section UniversalBracketExpansion

variable {R : Type*} [CommRing R]

/-- **Universal lattice-pair formula for `coeffXY (jacobianBracket A B) m n`** over any commutative
ring `R`:
`coeffXY [A, B] m n = ∑_{(i, i') ∈ antidiagonal (m + 1)} ∑_{(j, j') ∈ antidiagonal (n + 1)}
  (i j' - j i') A_{i, j} B_{i', j'}`. -/
theorem coeffXY_jacobianBracket (A B : MvPolynomial (Fin 2) R) (m n : ℕ) :
    coeffXY (jacobianBracket A B) m n =
      ∑ p ∈ Finset.antidiagonal (m + 1),
        ∑ q ∈ Finset.antidiagonal (n + 1),
          (((p.1 : R) * (q.2 : R) - (q.1 : R) * (p.2 : R)) *
            coeffXY A p.1 q.1 * coeffXY B p.2 q.2) := by
  rw [← coeff_coeff_toPolyX, coeff_toPolyX_jacobianBracket, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Polynomial.coeff_sub, mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul, Polynomial.coeff_mul]
  have h1 : (p.1 : R) * ∑ r ∈ Finset.antidiagonal n,
        ((toPolyX A).coeff p.1).coeff r.1 * ((toPolyX B).coeff p.2).derivative.coeff r.2 =
      ∑ q ∈ Finset.antidiagonal (n + 1),
        (p.1 : R) * (q.2 : R) * coeffXY A p.1 q.1 * coeffXY B p.2 q.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_derivative, coeff_coeff_toPolyX, coeff_coeff_toPolyX]
    push_cast
    ring
  have h2 : (p.2 : R) * ∑ r ∈ Finset.antidiagonal n,
        ((toPolyX A).coeff p.1).derivative.coeff r.1 * ((toPolyX B).coeff p.2).coeff r.2 =
      ∑ q ∈ Finset.antidiagonal (n + 1),
        (q.1 : R) * (p.2 : R) * coeffXY A p.1 q.1 * coeffXY B p.2 q.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_derivative, coeff_coeff_toPolyX, coeff_coeff_toPolyX]
    push_cast
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

private theorem coeffXY_eq_zero_of_not_in {S : ℕ → ℕ → Prop} {A : MvPolynomial (Fin 2) R}
    (hsupp : SupportedIn S A) {i j : ℕ} (hnot : ¬ S i j) :
    coeffXY A i j = 0 := by
  by_contra hne
  have hm : xyExp i j ∈ A.support := MvPolynomial.mem_support_iff.mpr hne
  have hS := hsupp _ hm
  simp only [xyExp_zero, xyExp_one] at hS
  exact hnot hS

/-- **Exact `x`-monomial coefficient of `[P, Q]` on `inCase927PolygonP × inCase927PolygonQ`**:
because `(1, 0), (2, 0), (2, 1) ∉ inCase927PolygonP` and `(2, 0), (2, 1) ∉ inCase927PolygonQ`, the
only lattice pair `(p.1, q.1) + (p.2, q.2) = (2, 1)` with nonzero determinant is
`(1, 1) + (1, 0) = (2, 1)`, yielding `coeffXY [P, Q] 1 0 = -(coeffXY P 1 1 * coeffXY Q 1 0)`. -/
theorem coeff_x_jacobianBracket_case927 {P Q : MvPolynomial (Fin 2) R}
    (hP : SupportedIn inCase927PolygonP P)
    (hQ : SupportedIn inCase927PolygonQ Q) :
    coeffXY (jacobianBracket P Q) 1 0 = -(coeffXY P 1 1 * coeffXY Q 1 0) := by
  rw [coeffXY_jacobianBracket]
  refine (Finset.sum_eq_single_of_mem ((1 : ℕ), (1 : ℕ))
    (Finset.mem_antidiagonal.mpr rfl) fun p hp hne => ?_).trans ?_
  · have hp_sum : p.1 + p.2 = 2 := Finset.mem_antidiagonal.mp hp
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_sum : q.1 + q.2 = 1 := Finset.mem_antidiagonal.mp hq
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 = 2 := by omega
      have hQ0 : coeffXY Q p.2 q.2 = 0 :=
        coeffXY_eq_zero_of_not_in hQ (by unfold inCase927PolygonQ; omega)
      rw [hQ0, mul_zero]
    · have hp1_eq : p.1 = 2 := by
        by_contra h2
        apply hne
        ext <;> omega
      have hP0 : coeffXY P p.1 q.1 = 0 :=
        coeffXY_eq_zero_of_not_in hP (by unfold inCase927PolygonP; omega)
      rw [hP0, mul_zero, zero_mul]
  · refine (Finset.sum_eq_single_of_mem ((1 : ℕ), (0 : ℕ))
      (Finset.mem_antidiagonal.mpr rfl) fun q hq hne => ?_).trans ?_
    · have hq_sum : q.1 + q.2 = 1 := Finset.mem_antidiagonal.mp hq
      have hq1 : q.1 = 0 := by
        by_contra h1
        apply hne
        ext <;> omega
      have hP0 : coeffXY P 1 q.1 = 0 :=
        coeffXY_eq_zero_of_not_in hP (by unfold inCase927PolygonP; omega)
      rw [hP0, mul_zero, zero_mul]
    · simp

/-- **Lower-vertex support forcing for `Case (9, 27)`**:
any solution `[P, Q] = κ x` (`κ ≠ 0`) over a domain `R` supported in
`inCase927PolygonP × inCase927PolygonQ` automatically satisfies both `coeffXY P 1 1 ≠ 0` and
`coeffXY Q 1 0 ≠ 0`. -/
theorem support_one_one_and_one_zero_forced_case927 {R : Type*} [CommRing R] [NoZeroDivisors R]
    {P Q : MvPolynomial (Fin 2) R} {κ : R} (hκ : κ ≠ 0)
    (hP : SupportedIn inCase927PolygonP P)
    (hQ : SupportedIn inCase927PolygonQ Q)
    (hBr : jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0) :
    coeffXY P 1 1 ≠ 0 ∧ coeffXY Q 1 0 ≠ 0 := by
  have h10 : coeffXY (jacobianBracket P Q) 1 0 = κ := by
    rw [hBr, ← coeff_coeff_toPolyX, map_mul, toPolyX_C, toPolyX_X_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_zero]
  rw [coeff_x_jacobianBracket_case927 hP hQ] at h10
  have hprod : coeffXY P 1 1 * coeffXY Q 1 0 ≠ 0 := fun h0 =>
    hκ (by rw [← h10, h0, neg_zero])
  exact ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩

/-- **Sharpness witness for the right-edge corner hypotheses in Corollary 5.7**:
`(P, Q) = (-x y, x)` is supported in `inCase927PolygonP × inCase927PolygonQ` and satisfies
`[P, Q] = x`, showing that `coeffXY P 6 16 ≠ 0 ∧ coeffXY P 6 18 ≠ 0` cannot be omitted. -/
theorem degenerate_case927_witness (R : Type*) [CommRing R] :
    SupportedIn inCase927PolygonP (-(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R)) ∧
      SupportedIn inCase927PolygonQ (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∧
      jacobianBracket (-(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R))
        (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have h1 : d ∈ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R).support := by
      rwa [MvPolynomial.support_neg] at hd
    have hmem := MvPolynomial.mem_support_iff.mp h1
    rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
        monomXY 1 1 1 by
      unfold monomXY
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      have hexp : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) =
          xyExp 1 1 := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp [xyExp]
      rw [hexp]] at hmem
    unfold monomXY at hmem
    rw [MvPolynomial.coeff_monomial] at hmem
    by_cases heq : xyExp 1 1 = d
    · subst heq; unfold inCase927PolygonP; simp [xyExp]
    · simp [heq] at hmem
  · intro d hd
    have hmem := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hmem
    by_cases heq : Finsupp.single (0 : Fin 2) 1 = d
    · subst heq; unfold inCase927PolygonQ; simp
    · simp [heq] at hmem
  · unfold jacobianBracket
    have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    simp only [map_neg, Derivation.leibniz, MvPolynomial.pderiv_X_self, h01, h10]
    ring

/-- **Extreme maximum-`x` weighted corner bracket formula** (`0 < σ`). -/
theorem coeffXY_jacobianBracket_extreme_max
    {A B : MvPolynomial (Fin 2) R} {ρ σ W_A W_B : ℤ} (hσ : 0 < σ)
    {i₀ j₀ i₁ j₁ : ℕ} (hi : 1 ≤ i₀ + i₁) (hj : 1 ≤ j₀ + j₁)
    (hwA0 : ρ * (i₀ : ℤ) + σ * (j₀ : ℤ) = W_A)
    (hwB0 : ρ * (i₁ : ℤ) + σ * (j₁ : ℤ) = W_B)
    (hA_le : ∀ i j, coeffXY A i j ≠ 0 → ρ * (i : ℤ) + σ * (j : ℤ) ≤ W_A)
    (hB_le : ∀ i j, coeffXY B i j ≠ 0 → ρ * (i : ℤ) + σ * (j : ℤ) ≤ W_B)
    (hA_max : ∀ i j, coeffXY A i j ≠ 0 → ρ * (i : ℤ) + σ * (j : ℤ) = W_A → i ≤ i₀)
    (hB_max : ∀ i j, coeffXY B i j ≠ 0 → ρ * (i : ℤ) + σ * (j : ℤ) = W_B → i ≤ i₁) :
    coeffXY (jacobianBracket A B) (i₀ + i₁ - 1) (j₀ + j₁ - 1) =
      (((i₀ : R) * (j₁ : R) - (j₀ : R) * (i₁ : R)) * coeffXY A i₀ j₀ * coeffXY B i₁ j₁) := by
  rw [coeffXY_jacobianBracket, show i₀ + i₁ - 1 + 1 = i₀ + i₁ by omega,
    show j₀ + j₁ - 1 + 1 = j₀ + j₁ by omega]
  refine (Finset.sum_eq_single_of_mem (i₀, i₁) (Finset.mem_antidiagonal.mpr rfl)
    fun p hp hne_p => ?_).trans ?_
  · have hp_sum : p.1 + p.2 = i₀ + i₁ := Finset.mem_antidiagonal.mp hp
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_sum : q.1 + q.2 = j₀ + j₁ := Finset.mem_antidiagonal.mp hq
    by_cases hAc : coeffXY A p.1 q.1 = 0
    · rw [hAc, mul_zero, zero_mul]
    · by_cases hBc : coeffXY B p.2 q.2 = 0
      · rw [hBc, mul_zero]
      · exfalso
        have hw1 := hA_le p.1 q.1 hAc
        have hw2 := hB_le p.2 q.2 hBc
        have hsum_w : (ρ * (p.1 : ℤ) + σ * (q.1 : ℤ)) + (ρ * (p.2 : ℤ) + σ * (q.2 : ℤ)) =
            W_A + W_B := by
          have hiZ : (p.1 : ℤ) + (p.2 : ℤ) = (i₀ : ℤ) + (i₁ : ℤ) := by exact_mod_cast hp_sum
          have hjZ : (q.1 : ℤ) + (q.2 : ℤ) = (j₀ : ℤ) + (j₁ : ℤ) := by exact_mod_cast hq_sum
          rw [← hwA0, ← hwB0]
          linear_combination ρ * hiZ + σ * hjZ
        have hm1 := hA_max p.1 q.1 hAc (by linarith)
        have hm2 := hB_max p.2 q.2 hBc (by linarith)
        apply hne_p
        ext <;> omega
  · refine Finset.sum_eq_single_of_mem (j₀, j₁) (Finset.mem_antidiagonal.mpr rfl)
      fun q hq hne_q => ?_
    have hq_sum : q.1 + q.2 = j₀ + j₁ := Finset.mem_antidiagonal.mp hq
    by_cases hAc : coeffXY A i₀ q.1 = 0
    · rw [hAc, mul_zero, zero_mul]
    · by_cases hBc : coeffXY B i₁ q.2 = 0
      · rw [hBc, mul_zero]
      · exfalso
        have hw1 := hA_le i₀ q.1 hAc
        have hw2 := hB_le i₁ q.2 hBc
        have hsum_w : (ρ * (i₀ : ℤ) + σ * (q.1 : ℤ)) + (ρ * (i₁ : ℤ) + σ * (q.2 : ℤ)) =
            W_A + W_B := by
          have hjZ : (q.1 : ℤ) + (q.2 : ℤ) = (j₀ : ℤ) + (j₁ : ℤ) := by exact_mod_cast hq_sum
          rw [← hwA0, ← hwB0]
          linear_combination σ * hjZ
        have hw1_eq : ρ * (i₀ : ℤ) + σ * (q.1 : ℤ) = W_A := by linarith
        have hq1_eq : σ * ((q.1 : ℤ) - (j₀ : ℤ)) = 0 := by
          linear_combination hw1_eq - hwA0
        have hq1 : (q.1 : ℤ) - (j₀ : ℤ) = 0 :=
          (mul_eq_zero.mp hq1_eq).resolve_left (by omega)
        apply hne_q
        ext <;> omega

/-- **Extreme minimum-`x` weighted corner bracket formula** (`0 < σ`). -/
theorem coeffXY_jacobianBracket_extreme_min
    {A B : MvPolynomial (Fin 2) R} {ρ σ W_A W_B : ℤ} (hσ : 0 < σ)
    {i₀ j₀ i₁ j₁ : ℕ} (hi : 1 ≤ i₀ + i₁) (hj : 1 ≤ j₀ + j₁)
    (hwA0 : ρ * (i₀ : ℤ) + σ * (j₀ : ℤ) = W_A)
    (hwB0 : ρ * (i₁ : ℤ) + σ * (j₁ : ℤ) = W_B)
    (hA_le : ∀ i j, coeffXY A i j ≠ 0 → ρ * (i : ℤ) + σ * (j : ℤ) ≤ W_A)
    (hB_le : ∀ i j, coeffXY B i j ≠ 0 → ρ * (i : ℤ) + σ * (j : ℤ) ≤ W_B)
    (hA_min : ∀ i j, coeffXY A i j ≠ 0 → ρ * (i : ℤ) + σ * (j : ℤ) = W_A → i₀ ≤ i)
    (hB_min : ∀ i j, coeffXY B i j ≠ 0 → ρ * (i : ℤ) + σ * (j : ℤ) = W_B → i₁ ≤ i) :
    coeffXY (jacobianBracket A B) (i₀ + i₁ - 1) (j₀ + j₁ - 1) =
      (((i₀ : R) * (j₁ : R) - (j₀ : R) * (i₁ : R)) * coeffXY A i₀ j₀ * coeffXY B i₁ j₁) := by
  rw [coeffXY_jacobianBracket, show i₀ + i₁ - 1 + 1 = i₀ + i₁ by omega,
    show j₀ + j₁ - 1 + 1 = j₀ + j₁ by omega]
  refine (Finset.sum_eq_single_of_mem (i₀, i₁) (Finset.mem_antidiagonal.mpr rfl)
    fun p hp hne_p => ?_).trans ?_
  · have hp_sum : p.1 + p.2 = i₀ + i₁ := Finset.mem_antidiagonal.mp hp
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_sum : q.1 + q.2 = j₀ + j₁ := Finset.mem_antidiagonal.mp hq
    by_cases hAc : coeffXY A p.1 q.1 = 0
    · rw [hAc, mul_zero, zero_mul]
    · by_cases hBc : coeffXY B p.2 q.2 = 0
      · rw [hBc, mul_zero]
      · exfalso
        have hw1 := hA_le p.1 q.1 hAc
        have hw2 := hB_le p.2 q.2 hBc
        have hsum_w : (ρ * (p.1 : ℤ) + σ * (q.1 : ℤ)) + (ρ * (p.2 : ℤ) + σ * (q.2 : ℤ)) =
            W_A + W_B := by
          have hiZ : (p.1 : ℤ) + (p.2 : ℤ) = (i₀ : ℤ) + (i₁ : ℤ) := by exact_mod_cast hp_sum
          have hjZ : (q.1 : ℤ) + (q.2 : ℤ) = (j₀ : ℤ) + (j₁ : ℤ) := by exact_mod_cast hq_sum
          rw [← hwA0, ← hwB0]
          linear_combination ρ * hiZ + σ * hjZ
        have hm1 := hA_min p.1 q.1 hAc (by linarith)
        have hm2 := hB_min p.2 q.2 hBc (by linarith)
        apply hne_p
        ext <;> omega
  · refine Finset.sum_eq_single_of_mem (j₀, j₁) (Finset.mem_antidiagonal.mpr rfl)
      fun q hq hne_q => ?_
    have hq_sum : q.1 + q.2 = j₀ + j₁ := Finset.mem_antidiagonal.mp hq
    by_cases hAc : coeffXY A i₀ q.1 = 0
    · rw [hAc, mul_zero, zero_mul]
    · by_cases hBc : coeffXY B i₁ q.2 = 0
      · rw [hBc, mul_zero]
      · exfalso
        have hw1 := hA_le i₀ q.1 hAc
        have hw2 := hB_le i₁ q.2 hBc
        have hsum_w : (ρ * (i₀ : ℤ) + σ * (q.1 : ℤ)) + (ρ * (i₁ : ℤ) + σ * (q.2 : ℤ)) =
            W_A + W_B := by
          have hjZ : (q.1 : ℤ) + (q.2 : ℤ) = (j₀ : ℤ) + (j₁ : ℤ) := by exact_mod_cast hq_sum
          rw [← hwA0, ← hwB0]
          linear_combination σ * hjZ
        have hw1_eq : ρ * (i₀ : ℤ) + σ * (q.1 : ℤ) = W_A := by linarith
        have hq1_eq : σ * ((q.1 : ℤ) - (j₀ : ℤ)) = 0 := by
          linear_combination hw1_eq - hwA0
        have hq1 : (q.1 : ℤ) - (j₀ : ℤ) = 0 :=
          (mul_eq_zero.mp hq1_eq).resolve_left (by omega)
        apply hne_q
        ext <;> omega

theorem coeff_toPolyX_linear_eq_zero (c : R) (g_Y : Polynomial R) {k : ℕ} (hk : 2 ≤ k) :
    (toPolyX (MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y)).coeff k = 0 := by
  rw [map_add, map_mul, toPolyX_C, toPolyX_X_zero, toPolyX_liftY,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  have h1 : ¬ (1 = k) := by omega
  have h0 : ¬ (k = 0) := by omega
  simp only [h1, h0, ↓reduceIte, mul_zero, add_zero]

theorem bracket_sub_C_mul_right (A B : MvPolynomial (Fin 2) R) (α : R) :
    jacobianBracket A (B - MvPolynomial.C α * A) = jacobianBracket A B := by
  unfold jacobianBracket
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C]
  ring

theorem bracket_sub_C_mul_sq_left (A B : MvPolynomial (Fin 2) R) (γ : R) :
    jacobianBracket (A - MvPolynomial.C γ * B ^ 2) B = jacobianBracket A B := by
  unfold jacobianBracket
  simp only [map_sub, sq, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C]
  ring

theorem bracket_sub_C_mul_left (A B : MvPolynomial (Fin 2) R) (δ : R) :
    jacobianBracket (A - MvPolynomial.C δ * B) B = jacobianBracket A B := by
  unfold jacobianBracket
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C]
  ring

end UniversalBracketExpansion

/-! ### 2. Automatic Right-Edge `Q_9 ≠ 0` Forcing and Two-Corner GGHV Theorem 5.1 -/

section AutomaticQ9Forcing

variable {K : Type*} [Field K]

private theorem peel_X_pow :
    ∀ (d : ℕ) {p : Polynomial K}, p ≠ 0 → p.natDegree ≤ d →
      ∃ (r : ℕ) (w : Polynomial K), w.coeff 0 ≠ 0 ∧ p = Polynomial.X ^ r * w
  | 0, p, hp, hdeg => by
    refine ⟨0, p, ?_, by simp⟩
    have hd0 : p.natDegree = 0 := by omega
    rcases Polynomial.natDegree_eq_zero.mp hd0 with ⟨c, rfl⟩
    rw [Polynomial.coeff_C_zero]
    exact fun h0 => hp (by rw [h0, map_zero])
  | d + 1, p, hp, hdeg => by
    by_cases hc0 : p.coeff 0 = 0
    · rcases Polynomial.X_dvd_iff.mpr hc0 with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 => hp (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree ≤ d := by
        have hm := Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne
        rw [← hq, Polynomial.natDegree_X] at hm
        omega
      obtain ⟨r, w, hw0, hqw⟩ := peel_X_pow d hq_ne hq_deg
      refine ⟨r + 1, w, hw0, ?_⟩
      rw [hq, hqw, pow_succ]
      ring
    · exact ⟨0, p, hc0, by simp⟩

variable [CharZero K]

private theorem wronskian_order_and_natDegree {m n a b : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : 1 ≤ a) {u w : Polynomial K} (hu0 : u.coeff 0 ≠ 0) (hw0 : w.coeff 0 ≠ 0)
    (hode : Polynomial.C (m : K) * (Polynomial.X ^ a * u) *
        (Polynomial.X ^ b * w).derivative =
      Polynomial.C (n : K) * (Polynomial.X ^ a * u).derivative * (Polynomial.X ^ b * w)) :
    m * b = n * a ∧
      m * (Polynomial.X ^ b * w).natDegree = n * (Polynomial.X ^ a * u).natDegree := by
  have hu_ne : u ≠ 0 := fun h0 => hu0 (by rw [h0, Polynomial.coeff_zero])
  have hw_ne : w ≠ 0 := fun h0 => hw0 (by rw [h0, Polynomial.coeff_zero])
  let A := Polynomial.X ^ a * u
  let B := Polynomial.X ^ b * w
  have hA_ne : A ≠ 0 := mul_ne_zero (pow_ne_zero a Polynomial.X_ne_zero) hu_ne
  have hB_ne : B ≠ 0 := mul_ne_zero (pow_ne_zero b Polynomial.X_ne_zero) hw_ne
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hderivA : (Polynomial.X ^ (a' + 1) * u).derivative =
      Polynomial.X ^ a' * (Polynomial.C ((a' + 1 : ℕ) : K) * u + Polynomial.X * u.derivative) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  have htrail : m * b = n * (a' + 1) := by
    cases b with
    | zero =>
      exfalso
      have hc := congrArg (fun p : Polynomial K => p.coeff a') hode
      have hL : (Polynomial.C (m : K) * (Polynomial.X ^ (a' + 1) * u) *
          (Polynomial.X ^ 0 * w).derivative).coeff a' = 0 := by
        rw [pow_zero, one_mul]
        have : Polynomial.C (m : K) * (Polynomial.X ^ (a' + 1) * u) * w.derivative =
            (Polynomial.C (m : K) * u * w.derivative) * Polynomial.X ^ (a' + 1) := by ring
        rw [this, Polynomial.coeff_mul_X_pow']
        have hnot : ¬ (a' + 1 ≤ a') := by omega
        simp [hnot]
      have hR : (Polynomial.C (n : K) * (Polynomial.X ^ (a' + 1) * u).derivative *
          (Polynomial.X ^ 0 * w)).coeff a' =
          (n : K) * ((a' + 1 : ℕ) : K) * u.coeff 0 * w.coeff 0 := by
        rw [pow_zero, one_mul, hderivA]
        have : Polynomial.C (n : K) *
              (Polynomial.X ^ a' *
                (Polynomial.C ((a' + 1 : ℕ) : K) * u + Polynomial.X * u.derivative)) * w =
            (Polynomial.C (n : K) *
              (Polynomial.C ((a' + 1 : ℕ) : K) * u + Polynomial.X * u.derivative) * w) *
              Polynomial.X ^ a' := by ring
        rw [this, Polynomial.coeff_mul_X_pow']
        simp only [le_refl, Nat.sub_self, ↓reduceIte, Polynomial.mul_coeff_zero,
          Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero]
        push_cast
        ring
      rw [hL, hR] at hc
      have hne : (n : K) * ((a' + 1 : ℕ) : K) * u.coeff 0 * w.coeff 0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (Nat.cast_ne_zero.mpr (by omega))) hu0) hw0
      exact hne hc.symm
    | succ b' =>
      have hderivB : (Polynomial.X ^ (b' + 1) * w).derivative =
          Polynomial.X ^ b' *
            (Polynomial.C ((b' + 1 : ℕ) : K) * w + Polynomial.X * w.derivative) := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
      have hc := congrArg (fun p : Polynomial K => p.coeff (a' + b' + 1)) hode
      have hL : (Polynomial.C (m : K) * (Polynomial.X ^ (a' + 1) * u) *
          (Polynomial.X ^ (b' + 1) * w).derivative).coeff (a' + b' + 1) =
          (m : K) * ((b' + 1 : ℕ) : K) * u.coeff 0 * w.coeff 0 := by
        rw [hderivB]
        have : Polynomial.C (m : K) * (Polynomial.X ^ (a' + 1) * u) *
              (Polynomial.X ^ b' *
                (Polynomial.C ((b' + 1 : ℕ) : K) * w + Polynomial.X * w.derivative)) =
            (Polynomial.C (m : K) * u *
              (Polynomial.C ((b' + 1 : ℕ) : K) * w + Polynomial.X * w.derivative)) *
              Polynomial.X ^ (a' + b' + 1) := by
          rw [show a' + b' + 1 = (a' + 1) + b' by omega, pow_add]; ring
        rw [this, Polynomial.coeff_mul_X_pow']
        simp only [le_refl, Nat.sub_self, ↓reduceIte, Polynomial.mul_coeff_zero,
          Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero]
        push_cast
        ring
      have hR : (Polynomial.C (n : K) * (Polynomial.X ^ (a' + 1) * u).derivative *
          (Polynomial.X ^ (b' + 1) * w)).coeff (a' + b' + 1) =
          (n : K) * ((a' + 1 : ℕ) : K) * u.coeff 0 * w.coeff 0 := by
        rw [hderivA]
        have : Polynomial.C (n : K) *
              (Polynomial.X ^ a' *
                (Polynomial.C ((a' + 1 : ℕ) : K) * u + Polynomial.X * u.derivative)) *
              (Polynomial.X ^ (b' + 1) * w) =
            (Polynomial.C (n : K) *
              (Polynomial.C ((a' + 1 : ℕ) : K) * u + Polynomial.X * u.derivative) * w) *
              Polynomial.X ^ (a' + b' + 1) := by
          rw [show a' + b' + 1 = a' + (b' + 1) by omega, pow_add]; ring
        rw [this, Polynomial.coeff_mul_X_pow']
        simp only [le_refl, Nat.sub_self, ↓reduceIte, Polynomial.mul_coeff_zero,
          Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero]
        push_cast
        ring
      rw [hL, hR] at hc
      have hcancel : (m : K) * ((b' + 1 : ℕ) : K) = (n : K) * ((a' + 1 : ℕ) : K) := by
        apply mul_right_cancel₀ hw0
        apply mul_right_cancel₀ hu0
        linear_combination hc
      exact_mod_cast hcancel
  refine ⟨htrail, ?_⟩
  let dA := A.natDegree
  let dB := B.natDegree
  have hdA_pos : 1 ≤ dA := by
    dsimp only [dA, A]
    rw [Polynomial.natDegree_mul (pow_ne_zero (a' + 1) Polynomial.X_ne_zero) hu_ne,
      Polynomial.natDegree_X_pow]
    omega
  have hdB_pos : 1 ≤ dB := by
    have hb_pos : 1 ≤ b := by
      by_contra hb0
      have h0 : b = 0 := by omega
      rw [h0, mul_zero] at htrail
      exact Nat.mul_ne_zero (by omega) (by omega) htrail.symm
    dsimp only [dB, B]
    rw [Polynomial.natDegree_mul (pow_ne_zero b Polynomial.X_ne_zero) hw_ne,
      Polynomial.natDegree_X_pow]
    omega
  have htop_mul : ∀ {U V : Polynomial K} {u_d v_d : ℕ},
      (∀ k > u_d, U.coeff k = 0) → (∀ k > v_d, V.coeff k = 0) →
      (U * V).coeff (u_d + v_d) = U.coeff u_d * V.coeff v_d := by
    intro U V u_d v_d hU hV
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_single_of_mem (u_d, v_d) (Finset.mem_antidiagonal.mpr rfl)
      fun p hp hne => ?_
    have hsum : p.1 + p.2 = u_d + v_d := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : u_d < p.1
    · rw [hU p.1 hp1, zero_mul]
    · have hp2 : v_d < p.2 := by
        by_contra hle; apply hne; ext <;> omega
      rw [hV p.2 hp2, mul_zero]
  have hA_hi : ∀ k > dA, A.coeff k = 0 := fun _ hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk
  have hB_hi : ∀ k > dB, B.coeff k = 0 := fun _ hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk
  have hA'_hi : ∀ k > dA - 1, A.derivative.coeff k = 0 := by
    intro k hk; rw [Polynomial.coeff_derivative, hA_hi (k + 1) (by omega), zero_mul]
  have hB'_hi : ∀ k > dB - 1, B.derivative.coeff k = 0 := by
    intro k hk; rw [Polynomial.coeff_derivative, hB_hi (k + 1) (by omega), zero_mul]
  have hode_AB : Polynomial.C (m : K) * (A * B.derivative) =
      Polynomial.C (n : K) * (A.derivative * B) := by
    dsimp only [A, B]; linear_combination hode
  have hc_top := congrArg (fun p : Polynomial K => p.coeff (dA + dB - 1)) hode_AB
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    show dA + dB - 1 = dA + (dB - 1) by omega, htop_mul hA_hi hB'_hi,
    show dA + (dB - 1) = (dA - 1) + dB by omega, htop_mul hA'_hi hB_hi,
    Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    show dB - 1 + 1 = dB by omega, show dA - 1 + 1 = dA by omega] at hc_top
  have hdA_cast : ((dA - 1 : ℕ) : K) + 1 = (dA : K) := by
    have : (dA - 1) + 1 = dA := by omega
    exact_mod_cast this
  have hdB_cast : ((dB - 1 : ℕ) : K) + 1 = (dB : K) := by
    have : (dB - 1) + 1 = dB := by omega
    exact_mod_cast this
  rw [hdA_cast, hdB_cast] at hc_top
  have hA_lc : A.coeff dA ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA_ne
  have hB_lc : B.coeff dB ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB_ne
  have hcancel : (m : K) * (dB : K) = (n : K) * (dA : K) := by
    apply mul_right_cancel₀ hB_lc
    apply mul_right_cancel₀ hA_lc
    linear_combination hc_top
  exact_mod_cast hcancel

omit [CharZero K] in
private theorem poly_C_mul_cancel {c : K} (hc : c ≠ 0) {U V : Polynomial K}
    (h : Polynomial.C c * U = Polynomial.C c * V) : U = V := by
  have h1 := congrArg (fun p => Polynomial.C c⁻¹ * p) h
  simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1
  exact h1

private theorem eq_C_mul_of_wronskian_same {a : ℕ} (ha : 1 ≤ a) {u : Polynomial K}
    (hu0 : u.coeff 0 ≠ 0) {B : Polynomial K}
    (hode : (Polynomial.X ^ a * u) * B.derivative =
      (Polynomial.X ^ a * u).derivative * B) :
    ∃ α : K, B = Polynomial.C α * (Polynomial.X ^ a * u) := by
  have hu_ne : u ≠ 0 := fun h0 => hu0 (by rw [h0, Polynomial.coeff_zero])
  have hA_ne : Polynomial.X ^ a * u ≠ 0 :=
    mul_ne_zero (pow_ne_zero a Polynomial.X_ne_zero) hu_ne
  generalize hdA : (Polynomial.X ^ a * u).natDegree = dA
  have hA_lc : (Polynomial.X ^ a * u).coeff dA ≠ 0 := by
    rw [← hdA]; exact Polynomial.leadingCoeff_ne_zero.mpr hA_ne
  let α : K := B.coeff dA / (Polynomial.X ^ a * u).coeff dA
  refine ⟨α, ?_⟩
  generalize hW_def : B - Polynomial.C α * (Polynomial.X ^ a * u) = W
  suffices hW0 : W = 0 by
    rw [← hW_def] at hW0
    exact sub_eq_zero.mp hW0
  by_contra hW_ne
  have hW_ode : Polynomial.C ((1 : ℕ) : K) * (Polynomial.X ^ a * u) * W.derivative =
      Polynomial.C ((1 : ℕ) : K) * (Polynomial.X ^ a * u).derivative * W := by
    rw [← hW_def, Nat.cast_one, map_one, one_mul, one_mul, Polynomial.derivative_sub,
      Polynomial.derivative_C_mul, mul_sub, mul_sub, hode]
    ring
  have hW_top_zero : W.coeff dA = 0 := by
    rw [← hW_def]
    dsimp only [α]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, div_mul_cancel₀ _ hA_lc, sub_self]
  clear hW_def α
  obtain ⟨r, w, hw0, hW_eq⟩ := peel_X_pow W.natDegree hW_ne (le_refl _)
  rw [hW_eq] at hW_ode
  have ⟨_, hdeg⟩ := wronskian_order_and_natDegree (le_refl 1) (le_refl 1) ha hu0 hw0 hW_ode
  rw [one_mul, one_mul, ← hW_eq, hdA] at hdeg
  have hW_top_ne : W.coeff dA ≠ 0 := by
    rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hW_ne
  exact hW_top_ne hW_top_zero

private theorem eq_C_mul_sq_of_wronskian_two_one {b : ℕ} (hb : 1 ≤ b) {w : Polynomial K}
    (hw0 : w.coeff 0 ≠ 0) {A : Polynomial K}
    (hode : Polynomial.C ((2 : ℕ) : K) * A * (Polynomial.X ^ b * w).derivative =
      Polynomial.C ((1 : ℕ) : K) * A.derivative * (Polynomial.X ^ b * w)) :
    ∃ γ : K, A = Polynomial.C γ * (Polynomial.X ^ b * w) ^ 2 := by
  have hw_ne : w ≠ 0 := fun h0 => hw0 (by rw [h0, Polynomial.coeff_zero])
  have hB_ne : Polynomial.X ^ b * w ≠ 0 :=
    mul_ne_zero (pow_ne_zero b Polynomial.X_ne_zero) hw_ne
  generalize hdB : (Polynomial.X ^ b * w).natDegree = dB
  have hB_lc : (Polynomial.X ^ b * w).coeff dB ≠ 0 := by
    rw [← hdB]; exact Polynomial.leadingCoeff_ne_zero.mpr hB_ne
  have hB2_lc : ((Polynomial.X ^ b * w) ^ 2).coeff (2 * dB) =
      ((Polynomial.X ^ b * w).coeff dB) ^ 2 := by
    have hdeg2 : ((Polynomial.X ^ b * w) ^ 2).natDegree = 2 * dB := by
      rw [Polynomial.natDegree_pow, hdB]
    rw [← hdeg2]
    change ((Polynomial.X ^ b * w) ^ 2).leadingCoeff =
      ((Polynomial.X ^ b * w).coeff dB) ^ 2
    rw [Polynomial.leadingCoeff_pow, ← hdB]
    rfl
  let γ : K := A.coeff (2 * dB) / ((Polynomial.X ^ b * w).coeff dB) ^ 2
  refine ⟨γ, ?_⟩
  generalize hW_def : A - Polynomial.C γ * (Polynomial.X ^ b * w) ^ 2 = W
  suffices hW0 : W = 0 by
    rw [← hW_def] at hW0
    exact sub_eq_zero.mp hW0
  by_contra hW_ne
  have hsym : Polynomial.C ((1 : ℕ) : K) * (Polynomial.X ^ b * w) * W.derivative =
      Polynomial.C ((2 : ℕ) : K) * (Polynomial.X ^ b * w).derivative * W := by
    have h2W : (2 : Polynomial K) * W * (Polynomial.X ^ b * w).derivative =
        1 * W.derivative * (Polynomial.X ^ b * w) := by
      rw [← hW_def, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
        Polynomial.derivative_pow]
      simp only [Nat.cast_ofNat, Nat.cast_one, Polynomial.C_ofNat, map_one] at hode ⊢
      linear_combination hode
    simp only [Nat.cast_ofNat, Nat.cast_one, Polynomial.C_ofNat, map_one]
    linear_combination -h2W
  have hW_top_zero : W.coeff (2 * dB) = 0 := by
    rw [← hW_def]
    dsimp only [γ]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hB2_lc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hB_lc), sub_self]
  clear hW_def γ
  obtain ⟨r, u, hu0, hW_eq⟩ := peel_X_pow W.natDegree hW_ne (le_refl _)
  rw [hW_eq] at hsym
  have ⟨_, hdeg⟩ := wronskian_order_and_natDegree (le_refl 1) (by decide : 1 ≤ 2) hb hw0 hu0 hsym
  rw [one_mul, ← hW_eq, hdB] at hdeg
  have hW_top_ne : W.coeff (2 * dB) ≠ 0 := by
    rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hW_ne
  exact hW_top_ne hW_top_zero

omit [CharZero K] in
private theorem max_x_deg_le {M : ℕ} {A : MvPolynomial (Fin 2) K}
    (hhi : ∀ k > M, (toPolyX A).coeff k = 0) :
    ((∀ k ≥ 1, (toPolyX A).coeff k = 0) ∨
      ∃ k, 1 ≤ k ∧ k ≤ M ∧ (toPolyX A).coeff k ≠ 0 ∧ ∀ m > k, (toPolyX A).coeff m = 0) := by
  induction M with
  | zero =>
    left
    intro k hk
    exact hhi k (by omega)
  | succ M ih =>
    by_cases hM1 : (toPolyX A).coeff (M + 1) = 0
    · rcases ih (fun k hk => by
        by_cases heq : k = M + 1
        · subst heq; exact hM1
        · exact hhi k (by omega)) with h0 | ⟨k, hk1, hkM, hkne, hkhi⟩
      · left; exact h0
      · right; exact ⟨k, hk1, by omega, hkne, hkhi⟩
    · right
      exact ⟨M + 1, by omega, le_refl _, hM1, hhi⟩

private theorem not_bracket_const_x_left {A B : MvPolynomial (Fin 2) K} {m : ℕ} (hm : 3 ≤ m)
    (hA0 : ∀ k ≥ 1, (toPolyX A).coeff k = 0)
    (hB_hi : ∀ k > m, (toPolyX B).coeff k = 0)
    (hBm : (toPolyX B).coeff m ≠ 0)
    {c : K} {g_Y : Polynomial K} (hc : c ≠ 0) :
    jacobianBracket A B ≠ MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y := by
  intro hBr
  have htop := congrArg (fun P => (toPolyX P).coeff (0 + m - 1)) hBr
  rw [coeff_top_toPolyX_jacobianBracket (by omega) (fun i hi => hA0 i (by omega)) hB_hi,
    coeff_toPolyX_linear_eq_zero c g_Y (by omega),
    Nat.cast_zero, map_zero, zero_mul, zero_mul, zero_sub, neg_eq_zero] at htop
  have hm_ne : Polynomial.C (m : K) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hA0_deriv : ((toPolyX A).coeff 0).derivative = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp htop).resolve_right hBm)).resolve_left hm_ne)
  have hc1 := congrArg (fun P => (toPolyX P).coeff 1) hBr
  rw [coeff_toPolyX_jacobianBracket] at hc1
  have hLHS1 : (∑ p ∈ Finset.antidiagonal (1 + 1 : ℕ),
      (Polynomial.C (p.1 : K) * (toPolyX A).coeff p.1 * ((toPolyX B).coeff p.2).derivative -
        Polynomial.C (p.2 : K) * ((toPolyX A).coeff p.1).derivative * (toPolyX B).coeff p.2)) =
      0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hp0 : p.1 = 0
    · rw [hp0, Nat.cast_zero, map_zero, zero_mul, zero_mul, hA0_deriv, mul_zero, zero_mul,
        sub_zero]
    · rw [hA0 p.1 (by omega), Polynomial.derivative_zero, mul_zero, zero_mul, mul_zero,
        zero_mul, sub_zero]
  have hRHS1 :
      (toPolyX (MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y)).coeff 1 = Polynomial.C c := by
    rw [map_add, map_mul, toPolyX_C, toPolyX_X_zero, toPolyX_liftY,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, add_zero]
  rw [hLHS1, hRHS1] at hc1
  exact Polynomial.C_ne_zero.mpr hc hc1.symm

/-- **Automatic right-edge `Q_9 ≠ 0` forcing**:
if `[P, Q] = c x + g_Y(y)` (`c ≠ 0`), `deg_x(P) ≤ 6` with `P_6` supported in `[16, 18]` and
`coeffXY P 6 16 ≠ 0`, `coeffXY P 6 18 ≠ 0`, and `deg_x(Q) ≤ 9` with `Q_9` supported in `[24, 27]`,
then `∃ j ∈ Finset.Icc 24 27, coeffXY Q 9 j ≠ 0`. -/
theorem exists_Q9_ne_zero_of_P6_corners {P Q : MvPolynomial (Fin 2) K}
    {c : K} {g_Y : Polynomial K} (hc : c ≠ 0)
    (hPx : ∀ d ∈ P.support, d 0 ≤ 6)
    (hP6 : ∀ j, coeffXY P 6 j ≠ 0 → 16 ≤ j ∧ j ≤ 18)
    (h616 : coeffXY P 6 16 ≠ 0)
    (h618 : coeffXY P 6 18 ≠ 0)
    (hQx : ∀ d ∈ Q.support, d 0 ≤ 9)
    (hQ9 : ∀ j, coeffXY Q 9 j ≠ 0 → 24 ≤ j ∧ j ≤ 27)
    (hBr : jacobianBracket P Q = MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y) :
    ∃ j ∈ Finset.Icc 24 27, coeffXY Q 9 j ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hP_hi : ∀ i > 6, (toPolyX P).coeff i = 0 :=
    fun _ hi => coeff_toPolyX_eq_zero_of_gt hPx hi
  have hQ_hi9 : ∀ i > 9, (toPolyX Q).coeff i = 0 :=
    fun _ hi => coeff_toPolyX_eq_zero_of_gt hQx hi
  have hQ9_zero : (toPolyX Q).coeff 9 = 0 := by
    ext j
    rw [coeff_coeff_toPolyX, Polynomial.coeff_zero]
    by_cases hj : 24 ≤ j ∧ j ≤ 27
    · exact hnone j (Finset.mem_Icc.mpr hj)
    · by_contra hne
      exact hj (hQ9 j hne)
  have hQ_hi8 : ∀ i > 8, (toPolyX Q).coeff i = 0 := by
    intro i hi
    by_cases heq : i = 9
    · subst heq; exact hQ9_zero
    · exact hQ_hi9 i (by omega)
  let u : Polynomial K :=
    Polynomial.C (coeffXY P 6 16) + Polynomial.C (coeffXY P 6 17) * Polynomial.X +
      Polynomial.C (coeffXY P 6 18) * Polynomial.X ^ 2
  have hu0 : u.coeff 0 ≠ 0 := by
    dsimp only [u]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, Polynomial.coeff_X_pow, mul_zero, add_zero,
      show ¬ ((0 : ℕ) = 2) by decide, ↓reduceIte]
    exact h616
  have hP6_eq : (toPolyX P).coeff 6 = Polynomial.X ^ 16 * u := by
    have hexp_u : Polynomial.X ^ 16 * u =
        Polynomial.C (coeffXY P 6 16) * Polynomial.X ^ 16 +
        Polynomial.C (coeffXY P 6 17) * Polynomial.X ^ 17 +
        Polynomial.C (coeffXY P 6 18) * Polynomial.X ^ 18 := by
      dsimp only [u]; ring
    rw [hexp_u]
    ext j
    rw [coeff_coeff_toPolyX]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h16 : j = 16
    · subst h16; simp
    · by_cases h17 : j = 17
      · subst h17; simp
      · by_cases h18 : j = 18
        · subst h18; simp
        · have h0 : coeffXY P 6 j = 0 := by
            by_contra hne; have := hP6 j hne; omega
          simp [h0, h16, h17, h18]
  dsimp only [u] at hu0 hP6_eq
  generalize hu_def : Polynomial.C (coeffXY P 6 16) +
      Polynomial.C (coeffXY P 6 17) * Polynomial.X +
      Polynomial.C (coeffXY P 6 18) * Polynomial.X ^ 2 = u_op at hu0 hP6_eq
  clear hu_def u
  rename' u_op => u
  have hP6_ne : (toPolyX P).coeff 6 ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 18) h0
    rw [coeff_coeff_toPolyX, Polynomial.coeff_zero] at this
    exact h618 this
  -- Eliminate possible `deg_x(Q) = 6` component via `Q₁ = Q - C α * P`:
  have hstep6 : ∃ Q₁ : MvPolynomial (Fin 2) K,
      (∀ i > 5, (toPolyX Q₁).coeff i = 0) ∧
      jacobianBracket P Q₁ = MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y := by
    rcases max_x_deg_le hQ_hi8 with hQ0 | ⟨M, hM1, hM8, hQM_ne, hQM_hi⟩
    · refine ⟨Q, fun i hi => hQ0 i (by omega), hBr⟩
    · have htop := congrArg (fun R => (toPolyX R).coeff (6 + M - 1)) hBr
      rw [coeff_top_toPolyX_jacobianBracket (by omega) hP_hi hQM_hi,
        coeff_toPolyX_linear_eq_zero c g_Y (by omega), sub_eq_zero] at htop
      obtain ⟨r, w, hw0, hQM_eq⟩ := peel_X_pow ((toPolyX Q).coeff M).natDegree hQM_ne (le_refl _)
      have htop' := htop
      rw [hP6_eq, hQM_eq] at htop'
      have ⟨htrail, _⟩ :=
        wronskian_order_and_natDegree (by decide : 1 ≤ 6) hM1 (by decide : 1 ≤ 16) hu0 hw0 htop'
      by_cases hM6 : M = 6
      · subst hM6
        have hsame : (Polynomial.X ^ 16 * u) * (Polynomial.X ^ r * w).derivative =
            (Polynomial.X ^ 16 * u).derivative * (Polynomial.X ^ r * w) := by
          apply poly_C_mul_cancel (c := ((6 : ℕ) : K)) (by norm_num)
          simpa only [mul_assoc] using htop'
        obtain ⟨α, hprop⟩ := eq_C_mul_of_wronskian_same (by decide : 1 ≤ 16) hu0 hsame
        rw [← hP6_eq, ← hQM_eq] at hprop
        refine ⟨Q - MvPolynomial.C α * P, ?_, ?_⟩
        · intro i hi
          rw [map_sub, map_mul, toPolyX_C, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases heq6 : i = 6
          · subst heq6
            rw [hprop, sub_self]
          · rw [hQM_hi i (by omega), hP_hi i (by omega), mul_zero, sub_zero]
        · rw [bracket_sub_C_mul_right]; exact hBr
      · have hM_le5 : M ≤ 5 := by omega
        refine ⟨Q, fun i hi => hQM_hi i (by omega), hBr⟩
  rcases hstep6 with ⟨Q₁, hQ₁_hi5, hBr₁⟩
  -- Check max `x`-degree of `Q₁`: must be `0` or `3`!
  rcases max_x_deg_le hQ₁_hi5 with hQ₁0 | ⟨M₁, hM₁1, hM₁5, hQ₁M_ne, hQ₁M_hi⟩
  · -- `Q₁` depends only on `y`: `[P, Q₁] = -[Q₁, P]` cannot be `c x + g_Y`!
    have hBr_neg : jacobianBracket Q₁ P =
        MvPolynomial.C (-c) * MvPolynomial.X 0 + liftY (-g_Y) := by
      have hskew : jacobianBracket Q₁ P = -jacobianBracket P Q₁ := by
        unfold jacobianBracket; ring
      rw [hskew, hBr₁, map_neg, map_neg]
      ring
    exact not_bracket_const_x_left (by decide : 3 ≤ 6) hQ₁0 hP_hi hP6_ne
      (neg_ne_zero.mpr hc) hBr_neg
  · have htop := congrArg (fun R => (toPolyX R).coeff (6 + M₁ - 1)) hBr₁
    rw [coeff_top_toPolyX_jacobianBracket (by omega) hP_hi hQ₁M_hi,
      coeff_toPolyX_linear_eq_zero c g_Y (by omega), sub_eq_zero] at htop
    obtain ⟨r, w, hw0, hQ₁M_eq⟩ := peel_X_pow ((toPolyX Q₁).coeff M₁).natDegree hQ₁M_ne (le_refl _)
    have htop' := htop
    rw [hP6_eq, hQ₁M_eq] at htop'
    have ⟨htrail, _⟩ :=
      wronskian_order_and_natDegree (by decide : 1 ≤ 6) hM₁1 (by decide : 1 ≤ 16) hu0 hw0 htop'
    have hM₁3 : M₁ = 3 ∧ r = 8 := by omega
    rcases hM₁3 with ⟨rfl, rfl⟩
    have h21 : Polynomial.C ((2 : ℕ) : K) * (toPolyX P).coeff 6 *
          (Polynomial.X ^ 8 * w).derivative =
        Polynomial.C ((1 : ℕ) : K) * ((toPolyX P).coeff 6).derivative *
          (Polynomial.X ^ 8 * w) := by
      rw [hP6_eq]
      apply poly_C_mul_cancel (c := ((3 : ℕ) : K)) (by norm_num)
      have hc6 : Polynomial.C ((3 : ℕ) : K) * Polynomial.C ((2 : ℕ) : K) =
          Polynomial.C ((6 : ℕ) : K) := by rw [← Polynomial.C_mul]; norm_num
      have hc3 : Polynomial.C ((3 : ℕ) : K) * Polynomial.C ((1 : ℕ) : K) =
          Polynomial.C ((3 : ℕ) : K) := by rw [← Polynomial.C_mul]; norm_num
      simpa only [← mul_assoc, hc6, hc3] using htop'
    obtain ⟨γ, hP6_sq⟩ := eq_C_mul_sq_of_wronskian_two_one (by decide : 1 ≤ 8) hw0 h21
    rw [← hQ₁M_eq] at hP6_sq
    let R : MvPolynomial (Fin 2) K := P - MvPolynomial.C γ * Q₁ ^ 2
    have hBr_R : jacobianBracket R Q₁ = MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y := by
      dsimp only [R]; rw [bracket_sub_C_mul_sq_left]; exact hBr₁
    have hQ₁_sq_hi : ∀ i > 6, (toPolyX (Q₁ ^ 2)).coeff i = 0 := by
      intro i hi
      rw [map_pow, sq, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : 3 < p.1
      · rw [hQ₁M_hi p.1 hp1, zero_mul]
      · rw [hQ₁M_hi p.2 (by omega), mul_zero]
    have hQ₁_sq_6 : (toPolyX (Q₁ ^ 2)).coeff 6 = ((toPolyX Q₁).coeff 3) ^ 2 := by
      rw [map_pow, sq, Polynomial.coeff_mul]
      refine (Finset.sum_eq_single_of_mem ((3 : ℕ), (3 : ℕ))
        (Finset.mem_antidiagonal.mpr rfl) fun p hp hne => ?_).trans (by rw [sq])
      have hsum : p.1 + p.2 = 6 := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : 3 < p.1
      · rw [hQ₁M_hi p.1 hp1, zero_mul]
      · have hp2 : 3 < p.2 := by by_contra hle; apply hne; ext <;> omega
        rw [hQ₁M_hi p.2 hp2, mul_zero]
    have hR_hi5 : ∀ i > 5, (toPolyX R).coeff i = 0 := by
      intro i hi
      dsimp only [R]
      rw [map_sub, map_mul, toPolyX_C, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases heq6 : i = 6
      · subst heq6
        rw [hQ₁_sq_6, hP6_sq, sub_self]
      · rw [hP_hi i (by omega), hQ₁_sq_hi i (by omega), mul_zero, sub_zero]
    -- Eliminate possible `deg_x(R) = 3` component via `R₁ = R - C δ * Q₁`:
    have hstep3 : ∃ R₁ : MvPolynomial (Fin 2) K,
        (∀ i > 2, (toPolyX R₁).coeff i = 0) ∧
        jacobianBracket R₁ Q₁ = MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y := by
      rcases max_x_deg_le hR_hi5 with hR0 | ⟨N, hN1, hN5, hRN_ne, hRN_hi⟩
      · exact ⟨R, fun i hi => hR0 i (by omega), hBr_R⟩
      · have htopR := congrArg (fun S => (toPolyX S).coeff (N + 3 - 1)) hBr_R
        rw [coeff_top_toPolyX_jacobianBracket (by omega) hRN_hi hQ₁M_hi,
          coeff_toPolyX_linear_eq_zero c g_Y (by omega), sub_eq_zero] at htopR
        obtain ⟨s, v, hv0, hRN_eq⟩ := peel_X_pow ((toPolyX R).coeff N).natDegree hRN_ne (le_refl _)
        have hsymR : Polynomial.C ((3 : ℕ) : K) * (Polynomial.X ^ 8 * w) *
              (Polynomial.X ^ s * v).derivative =
            Polynomial.C (N : K) * (Polynomial.X ^ 8 * w).derivative * (Polynomial.X ^ s * v) := by
          rw [hRN_eq, hQ₁M_eq] at htopR
          linear_combination -htopR
        have ⟨htrailR, _⟩ :=
          wronskian_order_and_natDegree (by decide : 1 ≤ 3) hN1 (by decide : 1 ≤ 8) hw0 hv0 hsymR
        have hN3 : N = 3 := by omega
        subst hN3
        have hsameR : (Polynomial.X ^ 8 * w) * (Polynomial.X ^ s * v).derivative =
            (Polynomial.X ^ 8 * w).derivative * (Polynomial.X ^ s * v) := by
          apply poly_C_mul_cancel (c := ((3 : ℕ) : K)) (by norm_num)
          simpa only [mul_assoc] using hsymR
        obtain ⟨δ, hpropR⟩ := eq_C_mul_of_wronskian_same (by decide : 1 ≤ 8) hw0 hsameR
        rw [← hQ₁M_eq, ← hRN_eq] at hpropR
        refine ⟨R - MvPolynomial.C δ * Q₁, ?_, ?_⟩
        · intro i hi
          rw [map_sub, map_mul, toPolyX_C, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases heq3 : i = 3
          · subst heq3; rw [hpropR, sub_self]
          · rw [hRN_hi i (by omega), hQ₁M_hi i (by omega), mul_zero, sub_zero]
        · rw [bracket_sub_C_mul_left]; exact hBr_R
    rcases hstep3 with ⟨R₁, hR₁_hi2, hBr_R₁⟩
    rcases max_x_deg_le hR₁_hi2 with hR₁0 | ⟨N₁, hN₁1, hN₁2, hR₁N_ne, hR₁N_hi⟩
    · exact not_bracket_const_x_left (by decide : 3 ≤ 3) hR₁0 hQ₁M_hi hQ₁M_ne hc hBr_R₁
    · have htopR₁ := congrArg (fun S => (toPolyX S).coeff (N₁ + 3 - 1)) hBr_R₁
      rw [coeff_top_toPolyX_jacobianBracket (by omega) hR₁N_hi hQ₁M_hi,
        coeff_toPolyX_linear_eq_zero c g_Y (by omega), sub_eq_zero] at htopR₁
      obtain ⟨s, v, hv0, hR₁N_eq⟩ :=
        peel_X_pow ((toPolyX R₁).coeff N₁).natDegree hR₁N_ne (le_refl _)
      have hsymR₁ : Polynomial.C ((3 : ℕ) : K) * (Polynomial.X ^ 8 * w) *
            (Polynomial.X ^ s * v).derivative =
          Polynomial.C (N₁ : K) * (Polynomial.X ^ 8 * w).derivative * (Polynomial.X ^ s * v) := by
        rw [hR₁N_eq, hQ₁M_eq] at htopR₁
        linear_combination -htopR₁
      have ⟨htrailR₁, _⟩ :=
        wronskian_order_and_natDegree (by decide : 1 ≤ 3) hN₁1 (by decide : 1 ≤ 8) hw0 hv0 hsymR₁
      omega

/-- **Unconditional two-corner GGHV Theorem 5.1**:
strengthens `not_exists_sectionFive_shifted_pair` by discharging
`∃ j ∈ Finset.Icc 24 27, coeffXY Q 9 j ≠ 0` automatically from `coeffXY P 6 16 ≠ 0` and
`coeffXY P 6 18 ≠ 0` alone. -/
theorem not_exists_sectionFive_twoCorner_shifted_pair :
    ¬ ∃ (P Q : MvPolynomial (Fin 2) K) (c : K) (g_Y : Polynomial K),
        c ≠ 0 ∧
        SupportedIn inSectionFivePolygonP P ∧
        SupportedIn inSectionFivePolygonQ Q ∧
        coeffXY P 6 16 ≠ 0 ∧
        coeffXY P 6 18 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y := by
  rintro ⟨P, Q, c, g_Y, hc, hPsupp, hQsupp, h616, h618, hBr⟩
  have hPx : ∀ d ∈ P.support, d 0 ≤ 6 := fun d hd => (hPsupp d hd).1
  have hP6 : ∀ j, coeffXY P 6 j ≠ 0 → 16 ≤ j ∧ j ≤ 18 := by
    intro j hj
    have hm := hPsupp (xyExp 6 j) (MvPolynomial.mem_support_iff.mpr hj)
    simp only [inSectionFivePolygonP, xyExp_zero, xyExp_one] at hm
    omega
  have hQx : ∀ d ∈ Q.support, d 0 ≤ 9 := fun d hd => (hQsupp d hd).1
  have hQ9 : ∀ j, coeffXY Q 9 j ≠ 0 → 24 ≤ j ∧ j ≤ 27 := by
    intro j hj
    have hm := hQsupp (xyExp 9 j) (MvPolynomial.mem_support_iff.mpr hj)
    simp only [inSectionFivePolygonQ, xyExp_zero, xyExp_one] at hm
    omega
  have hQ9_ne := exists_Q9_ne_zero_of_P6_corners hc hPx hP6 h616 h618 hQx hQ9 hBr
  exact not_exists_sectionFive_shifted_pair
    ⟨P, Q, c, g_Y, hc, hPsupp, hQsupp, h616, h618, hQ9_ne, hBr⟩

end AutomaticQ9Forcing

/-! ### 3. 25-Term Nullstellensatz Certificate for `6 A D' = 5 A' D` (`A(x) = (x - μ)^6`) -/

section WronskianSixFiveNullstellensatz

variable {K : Type*} [Field K] [CharZero K]

/-- Exact 25-monomial Hilbert Nullstellensatz certificate proving that any depressed monic
degree-`6` polynomial `B(t) = t^6 + b_4 t^4 + b_3 t^3 + b_2 t^2 + b_1 t + b_0` and monic degree-`5`
polynomial `E(t) = t^5 + e_4 t^4 + e_3 t^3 + e_2 t^2 + e_1 t + e_0` over a characteristic-zero
field `K` satisfying `6 B E' = 5 B' E` must satisfy `b_4 = b_3 = b_2 = b_1 = b_0 = 0`. -/
private theorem depressed_wronskian_six_five_zero
    {b4 b3 b2 b1 b0 e4 e3 e2 e1 e0 : K}
    (h9 : -6 * e4 = 0)
    (h8 : 10 * b4 - 12 * e3 = 0)
    (h7 : 15 * b3 + 4 * b4 * e4 - 18 * e2 = 0)
    (h6 : 20 * b2 + 9 * b3 * e4 - 2 * b4 * e3 - 24 * e1 = 0)
    (h5 : 25 * b1 + 14 * b2 * e4 + 3 * b3 * e3 - 8 * b4 * e2 - 30 * e0 = 0)
    (h4 : 30 * b0 + 19 * b1 * e4 + 8 * b2 * e3 - 3 * b3 * e2 - 14 * b4 * e1 = 0)
    (h3 : 24 * b0 * e4 + 13 * b1 * e3 + 2 * b2 * e2 - 9 * b3 * e1 - 20 * b4 * e0 = 0)
    (h2 : 18 * b0 * e3 + 7 * b1 * e2 - 4 * b2 * e1 - 15 * b3 * e0 = 0)
    (h1 : 12 * b0 * e2 + b1 * e1 - 10 * b2 * e0 = 0)
    (h0 : 6 * b0 * e1 - 5 * b1 * e0 = 0) :
    b4 = 0 ∧ b3 = 0 ∧ b2 = 0 ∧ b1 = 0 ∧ b0 = 0 := by
  have he4 : e4 = 0 := by linear_combination -(1 / 6 : K) * h9
  have he3 : e3 = (5 / 6 : K) * b4 := by linear_combination -(1 / 12 : K) * h8
  have he2 : e2 = (5 / 6 : K) * b3 := by
    linear_combination -(1 / 18 : K) * h7 + (4 / 18 : K) * b4 * he4
  have he1 : e1 = (5 / 6 : K) * b2 - (5 / 72 : K) * b4 ^ 2 := by
    linear_combination -(1 / 24 : K) * h6 + (9 / 24 : K) * b3 * he4 - (2 / 24 : K) * b4 * he3
  have he0 : e0 = (5 / 6 : K) * b1 - (5 / 36 : K) * b3 * b4 := by
    linear_combination -(1 / 30 : K) * h5 + (14 / 30 : K) * b2 * he4 +
      (3 / 30 : K) * b3 * he3 - (8 / 30 : K) * b4 * he2
  have r4 : 216 * b0 - 36 * b2 * b4 - 18 * b3 ^ 2 + 7 * b4 ^ 3 = 0 := by
    linear_combination (36 / 5 : K) * h4 - (36 / 5 : K) * (19 * b1 * he4 + 8 * b2 * he3 -
      3 * b3 * he2 - 14 * b4 * he1)
  have r3 : 12 * b1 * b4 + 12 * b2 * b3 - 7 * b3 * b4 ^ 2 = 0 := by
    linear_combination -(72 / 35 : K) * h3 + (72 / 35 : K) * (24 * b0 * he4 + 13 * b1 * he3 +
      2 * b2 * he2 - 9 * b3 * he1 - 20 * b4 * he0)
  have r2 : 108 * b0 * b4 - 48 * b1 * b3 - 24 * b2 ^ 2 + 2 * b2 * b4 ^ 2 +
      15 * b3 ^ 2 * b4 = 0 := by
    linear_combination (36 / 5 : K) * h2 - (36 / 5 : K) * (18 * b0 * he3 + 7 * b1 * he2 -
      4 * b2 * he1 - 15 * b3 * he0)
  have r1 : 144 * b0 * b3 - 108 * b1 * b2 - b1 * b4 ^ 2 + 20 * b2 * b3 * b4 = 0 := by
    linear_combination (72 / 5 : K) * h1 - (72 / 5 : K) * (12 * b0 * he2 + b1 * he1 - 10 * b2 * he0)
  have r0 : 36 * b0 * b2 - 3 * b0 * b4 ^ 2 - 30 * b1 ^ 2 + 5 * b1 * b3 * b4 = 0 := by
    linear_combination (36 / 5 : K) * h0 - (36 / 5 : K) * (6 * b0 * he1 - 5 * b1 * he0)
  have s2 : -96 * b1 * b3 - 48 * b2 ^ 2 + 40 * b2 * b4 ^ 2 + 48 * b3 ^ 2 * b4 - 7 * b4 ^ 4 = 0 := by
    linear_combination 2 * r2 - b4 * r4
  have s1 : -324 * b1 * b2 - 3 * b1 * b4 ^ 2 + 132 * b2 * b3 * b4 + 36 * b3 ^ 3 -
      14 * b3 * b4 ^ 3 = 0 := by
    linear_combination 3 * r1 - 2 * b3 * r4
  have s0 : -2160 * b1 ^ 2 + 360 * b1 * b3 * b4 + 432 * b2 ^ 2 * b4 + 216 * b2 * b3 ^ 2 -
      120 * b2 * b4 ^ 3 - 18 * b3 ^ 2 * b4 ^ 2 + 7 * b4 ^ 5 = 0 := by
    linear_combination 72 * r0 - (12 * b2 - b4 ^ 2) * r4
  have hb4_pow : (3458 : K) * b4 ^ 11 = 0 := by
    linear_combination
      (4762800 * b1 * b2 * b3 ^ 2 - 444600 * b1 * b2 * b4 ^ 3 +
        195300 * b1 * b3 ^ 2 * b4 ^ 2 + 266760 * b1 * b4 ^ 5 +
        428400 * b2 ^ 2 * b3 * b4 ^ 2 - 917280 * b2 * b3 ^ 3 * b4 -
        970740 * b2 * b3 * b4 ^ 4 - 105840 * b3 ^ 5 -
        453480 * b3 ^ 3 * b4 ^ 3 + 115899 * b3 * b4 ^ 6) * r3 +
      (340200 * b1 * b3 ^ 3 + 345240 * b2 * b3 ^ 2 * b4 ^ 2 -
        22230 * b2 * b4 ^ 5 + 100170 * b3 ^ 4 * b4 -
        86610 * b3 ^ 2 * b4 ^ 4 + 988 * b4 ^ 7) * s2 +
      (126000 * b2 * b3 ^ 3 - 600 * b2 * b3 * b4 ^ 3 -
        161700 * b3 ^ 3 * b4 ^ 2 - 12620 * b3 * b4 ^ 5) * s1 +
      (26460 * b2 * b3 ^ 2 * b4 - 2470 * b2 * b4 ^ 4 -
        15120 * b3 ^ 4 + 1085 * b3 ^ 2 * b4 ^ 3 + 1482 * b4 ^ 6) * s0
  have hb4 : b4 = 0 := by
    have h11 : b4 ^ 11 = 0 := (mul_eq_zero.mp hb4_pow).resolve_left (by norm_num)
    exact eq_zero_of_pow_eq_zero h11
  have hr3' : b2 * b3 = 0 := by
    have h12 : (12 : K) * (b2 * b3) = 0 := by rw [hb4] at r3; linear_combination r3
    exact (mul_eq_zero.mp h12).resolve_left (by norm_num)
  have hb3 : b3 = 0 := by
    rcases mul_eq_zero.mp hr3' with hb2 | hb3
    · have hs1' : (36 : K) * b3 ^ 3 = 0 := by rw [hb4, hb2] at s1; linear_combination s1
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs1').resolve_left (by norm_num))
    · exact hb3
  have hb2 : b2 = 0 := by
    have hs2' : (-48 : K) * b2 ^ 2 = 0 := by rw [hb4, hb3] at s2; linear_combination s2
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs2').resolve_left (by norm_num))
  have hb1 : b1 = 0 := by
    have hs0' : (-2160 : K) * b1 ^ 2 = 0 := by rw [hb4, hb3, hb2] at s0; linear_combination s0
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs0').resolve_left (by norm_num))
  have hb0 : b0 = 0 := by
    rw [hb4, hb3, hb2] at r4; linear_combination (1 / 216 : K) * r4
  exact ⟨hb4, hb3, hb2, hb1, hb0⟩

/-- **Unconditional sixth-power classification for `6 A D' = 5 A' D`**:
over every characteristic-zero field `K`, if `A, D ∈ K[x]` satisfy `A.natDegree = 6`,
`A.coeff 6 = 1`, `D ≠ 0`, `D.natDegree ≤ 5`, and `6 * A * D.derivative = 5 * A.derivative * D`,
then `∃ μ : K, A = (Polynomial.X - Polynomial.C μ) ^ 6`. -/
theorem eq_X_sub_C_pow_six_of_wronskian {A D : Polynomial K}
    (hA_deg : A.natDegree = 6) (hA6 : A.coeff 6 = 1)
    (hD_ne : D ≠ 0) (hD_deg_le : D.natDegree ≤ 5)
    (hode : 6 * A * D.derivative = 5 * A.derivative * D) :
    ∃ μ : K, A = (Polynomial.X - Polynomial.C μ) ^ 6 := by
  have hA_ne : A ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hA6; exact one_ne_zero hA6.symm
  -- First establish `D.natDegree = 5`:
  have hD_deg : D.natDegree = 5 := by
    let dD := D.natDegree
    have hdD_pos : 1 ≤ dD := by
      by_contra h0
      have hd0 : dD = 0 := by omega
      rcases Polynomial.natDegree_eq_zero.mp hd0 with ⟨c, hDc⟩
      have hc_ne : c ≠ 0 := fun hc0 => hD_ne (by rw [← hDc, hc0, map_zero])
      have hode0 := hode
      rw [← hDc, Polynomial.derivative_C, mul_zero] at hode0
      have hc5 := congrArg (fun p => p.coeff 5) hode0.symm
      rw [mul_assoc, show (5 : Polynomial K) = Polynomial.C 5 by rw [Polynomial.C_ofNat],
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_derivative,
        hA6, Polynomial.coeff_zero] at hc5
      push_cast at hc5
      have h30 : (5 : K) * (1 * (5 + 1 : K) * c) = 30 * c := by ring
      rw [h30] at hc5
      exact mul_ne_zero (by norm_num) hc_ne hc5
    have htop_mul : ∀ {U V : Polynomial K} {u_d v_d : ℕ},
        (∀ k > u_d, U.coeff k = 0) → (∀ k > v_d, V.coeff k = 0) →
        (U * V).coeff (u_d + v_d) = U.coeff u_d * V.coeff v_d := by
      intro U V u_d v_d hU hV
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_single_of_mem (u_d, v_d) (Finset.mem_antidiagonal.mpr rfl)
        fun p hp hne => ?_
      have hsum : p.1 + p.2 = u_d + v_d := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : u_d < p.1
      · rw [hU p.1 hp1, zero_mul]
      · have hp2 : v_d < p.2 := by by_contra hle; apply hne; ext <;> omega
        rw [hV p.2 hp2, mul_zero]
    have hA_hi : ∀ k > 6, A.coeff k = 0 := fun _ hk =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hD_hi : ∀ k > dD, D.coeff k = 0 := fun _ hk =>
      Polynomial.coeff_eq_zero_of_natDegree_lt hk
    have hA'_hi : ∀ k > 5, A.derivative.coeff k = 0 := by
      intro k hk; rw [Polynomial.coeff_derivative, hA_hi (k + 1) (by omega), zero_mul]
    have hD'_hi : ∀ k > dD - 1, D.derivative.coeff k = 0 := by
      intro k hk; rw [Polynomial.coeff_derivative, hD_hi (k + 1) (by omega), zero_mul]
    have hc_top := congrArg (fun p => p.coeff (5 + dD)) hode
    rw [show (6 : Polynomial K) = Polynomial.C 6 by rw [Polynomial.C_ofNat],
      show (5 : Polynomial K) = Polynomial.C 5 by rw [Polynomial.C_ofNat],
      mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      show 5 + dD = 6 + (dD - 1) by omega, htop_mul hA_hi hD'_hi,
      show 6 + (dD - 1) = 5 + dD by omega, htop_mul hA'_hi hD_hi,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      show dD - 1 + 1 = dD by omega, hA6] at hc_top
    have hdD_cast : ((dD - 1 : ℕ) : K) + 1 = (dD : K) := by
      have : (dD - 1) + 1 = dD := by omega
      exact_mod_cast this
    rw [hdD_cast] at hc_top
    have hD_lc : D.coeff dD ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    have hcancel : (6 : K) * (dD : K) = 30 := by
      apply mul_right_cancel₀ hD_lc
      push_cast at hc_top ⊢
      linear_combination hc_top
    have hnat : 6 * dD = 30 := by exact_mod_cast hcancel
    omega
  have hd5_ne : D.coeff 5 ≠ 0 := by
    rw [← hD_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne
  let ν : K := -(1 / 6 : K) * A.coeff 5
  let B : Polynomial K := A.comp (Polynomial.X + Polynomial.C ν)
  let E : Polynomial K := Polynomial.C (D.coeff 5)⁻¹ * D.comp (Polynomial.X + Polynomial.C ν)
  have hA_exp : A = Polynomial.X ^ 6 + Polynomial.C (A.coeff 5) * Polynomial.X ^ 5 +
      Polynomial.C (A.coeff 4) * Polynomial.X ^ 4 + Polynomial.C (A.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (A.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (A.coeff 1) * Polynomial.X +
      Polynomial.C (A.coeff 0) := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hk : k ≤ 6
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hA6]
    · have h0 : A.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h6 : ¬ (k = 6) := by omega
      have h5 : ¬ (k = 5) := by omega
      have h4 : ¬ (k = 4) := by omega
      have h3 : ¬ (k = 3) := by omega
      have h2 : ¬ (k = 2) := by omega
      have h1 : ¬ (1 = k) := by omega
      have h0' : ¬ (k = 0) := by omega
      simp [h0, h6, h5, h4, h3, h2, h1, h0']
  have hD_exp : D = Polynomial.C (D.coeff 5) * Polynomial.X ^ 5 +
      Polynomial.C (D.coeff 4) * Polynomial.X ^ 4 + Polynomial.C (D.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (D.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (D.coeff 1) * Polynomial.X +
      Polynomial.C (D.coeff 0) := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hk : k ≤ 5
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have h0 : D.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h5 : ¬ (k = 5) := by omega
      have h4 : ¬ (k = 4) := by omega
      have h3 : ¬ (k = 3) := by omega
      have h2 : ¬ (k = 2) := by omega
      have h1 : ¬ (1 = k) := by omega
      have h0' : ¬ (k = 0) := by omega
      simp [h0, h5, h4, h3, h2, h1, h0']
  have hB_hi : ∀ k > 6, B.coeff k = 0 := by
    intro k hk
    dsimp only [B]
    have hdeg_le : (A.comp (Polynomial.X + Polynomial.C ν)).natDegree ≤ 6 := by
      have h1 : (Polynomial.X + Polynomial.C ν).natDegree ≤ 1 := by compute_degree
      refine le_trans Polynomial.natDegree_comp_le ?_
      rw [hA_deg]; omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hk)
  have hB6 : B.coeff 6 = 1 := by
    dsimp only [B]
    conv_lhs => rw [hA_exp]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    have hexp : (Polynomial.X + Polynomial.C ν) ^ 6 +
        Polynomial.C (A.coeff 5) * (Polynomial.X + Polynomial.C ν) ^ 5 +
        Polynomial.C (A.coeff 4) * (Polynomial.X + Polynomial.C ν) ^ 4 +
        Polynomial.C (A.coeff 3) * (Polynomial.X + Polynomial.C ν) ^ 3 +
        Polynomial.C (A.coeff 2) * (Polynomial.X + Polynomial.C ν) ^ 2 +
        Polynomial.C (A.coeff 1) * (Polynomial.X + Polynomial.C ν) +
        Polynomial.C (A.coeff 0) =
        Polynomial.X ^ 6 +
        Polynomial.C (6 * ν + A.coeff 5) * Polynomial.X ^ 5 +
        Polynomial.C (15 * ν ^ 2 + 5 * A.coeff 5 * ν + A.coeff 4) * Polynomial.X ^ 4 +
        Polynomial.C (20 * ν ^ 3 + 10 * A.coeff 5 * ν ^ 2 + 4 * A.coeff 4 * ν + A.coeff 3) *
          Polynomial.X ^ 3 +
        Polynomial.C (15 * ν ^ 4 + 10 * A.coeff 5 * ν ^ 3 + 6 * A.coeff 4 * ν ^ 2 +
          3 * A.coeff 3 * ν + A.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (6 * ν ^ 5 + 5 * A.coeff 5 * ν ^ 4 + 4 * A.coeff 4 * ν ^ 3 +
          3 * A.coeff 3 * ν ^ 2 + 2 * A.coeff 2 * ν + A.coeff 1) * Polynomial.X +
        Polynomial.C (ν ^ 6 + A.coeff 5 * ν ^ 5 + A.coeff 4 * ν ^ 4 + A.coeff 3 * ν ^ 3 +
          A.coeff 2 * ν ^ 2 + A.coeff 1 * ν + A.coeff 0) := by
      simp only [map_add, map_mul, map_pow, Polynomial.C_ofNat]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hB5 : B.coeff 5 = 0 := by
    dsimp only [B]
    conv_lhs => rw [hA_exp]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    have hexp : (Polynomial.X + Polynomial.C ν) ^ 6 +
        Polynomial.C (A.coeff 5) * (Polynomial.X + Polynomial.C ν) ^ 5 +
        Polynomial.C (A.coeff 4) * (Polynomial.X + Polynomial.C ν) ^ 4 +
        Polynomial.C (A.coeff 3) * (Polynomial.X + Polynomial.C ν) ^ 3 +
        Polynomial.C (A.coeff 2) * (Polynomial.X + Polynomial.C ν) ^ 2 +
        Polynomial.C (A.coeff 1) * (Polynomial.X + Polynomial.C ν) +
        Polynomial.C (A.coeff 0) =
        Polynomial.X ^ 6 +
        Polynomial.C (6 * ν + A.coeff 5) * Polynomial.X ^ 5 +
        Polynomial.C (15 * ν ^ 2 + 5 * A.coeff 5 * ν + A.coeff 4) * Polynomial.X ^ 4 +
        Polynomial.C (20 * ν ^ 3 + 10 * A.coeff 5 * ν ^ 2 + 4 * A.coeff 4 * ν + A.coeff 3) *
          Polynomial.X ^ 3 +
        Polynomial.C (15 * ν ^ 4 + 10 * A.coeff 5 * ν ^ 3 + 6 * A.coeff 4 * ν ^ 2 +
          3 * A.coeff 3 * ν + A.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (6 * ν ^ 5 + 5 * A.coeff 5 * ν ^ 4 + 4 * A.coeff 4 * ν ^ 3 +
          3 * A.coeff 3 * ν ^ 2 + 2 * A.coeff 2 * ν + A.coeff 1) * Polynomial.X +
        Polynomial.C (ν ^ 6 + A.coeff 5 * ν ^ 5 + A.coeff 4 * ν ^ 4 + A.coeff 3 * ν ^ 3 +
          A.coeff 2 * ν ^ 2 + A.coeff 1 * ν + A.coeff 0) := by
      simp only [map_add, map_mul, map_pow, Polynomial.C_ofNat]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    dsimp only [ν]
    norm_num
    ring
  have hE_hi : ∀ k > 5, E.coeff k = 0 := by
    intro k hk
    dsimp only [E]
    rw [Polynomial.coeff_C_mul]
    have hdeg_le : (D.comp (Polynomial.X + Polynomial.C ν)).natDegree ≤ 5 := by
      have h1 : (Polynomial.X + Polynomial.C ν).natDegree ≤ 1 := by compute_degree
      refine le_trans Polynomial.natDegree_comp_le ?_
      rw [hD_deg]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hk), mul_zero]
  have hE5 : E.coeff 5 = 1 := by
    dsimp only [E]
    rw [Polynomial.coeff_C_mul]
    conv in D.comp _ => rw [hD_exp]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    have hexp : Polynomial.C (D.coeff 5) * (Polynomial.X + Polynomial.C ν) ^ 5 +
        Polynomial.C (D.coeff 4) * (Polynomial.X + Polynomial.C ν) ^ 4 +
        Polynomial.C (D.coeff 3) * (Polynomial.X + Polynomial.C ν) ^ 3 +
        Polynomial.C (D.coeff 2) * (Polynomial.X + Polynomial.C ν) ^ 2 +
        Polynomial.C (D.coeff 1) * (Polynomial.X + Polynomial.C ν) +
        Polynomial.C (D.coeff 0) =
        Polynomial.C (D.coeff 5) * Polynomial.X ^ 5 +
        Polynomial.C (5 * D.coeff 5 * ν + D.coeff 4) * Polynomial.X ^ 4 +
        Polynomial.C (10 * D.coeff 5 * ν ^ 2 + 4 * D.coeff 4 * ν + D.coeff 3) * Polynomial.X ^ 3 +
        Polynomial.C (10 * D.coeff 5 * ν ^ 3 + 6 * D.coeff 4 * ν ^ 2 + 3 * D.coeff 3 * ν +
          D.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (5 * D.coeff 5 * ν ^ 4 + 4 * D.coeff 4 * ν ^ 3 + 3 * D.coeff 3 * ν ^ 2 +
          2 * D.coeff 2 * ν + D.coeff 1) * Polynomial.X +
        Polynomial.C (D.coeff 5 * ν ^ 5 + D.coeff 4 * ν ^ 4 + D.coeff 3 * ν ^ 3 +
          D.coeff 2 * ν ^ 2 + D.coeff 1 * ν + D.coeff 0) := by
      simp only [map_add, map_mul, map_pow, Polynomial.C_ofNat]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    exact inv_mul_cancel₀ hd5_ne
  let b4 := B.coeff 4; let b3 := B.coeff 3; let b2 := B.coeff 2
  let b1 := B.coeff 1; let b0 := B.coeff 0
  let e4 := E.coeff 4; let e3 := E.coeff 3; let e2 := E.coeff 2
  let e1 := E.coeff 1; let e0 := E.coeff 0
  have hB_eq : B = Polynomial.X ^ 6 + Polynomial.C b4 * Polynomial.X ^ 4 +
      Polynomial.C b3 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
      Polynomial.C b1 * Polynomial.X + Polynomial.C b0 := by
    ext k
    dsimp only [b4, b3, b2, b1, b0]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hk : k ≤ 6
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hB6, hB5]
    · have h0 := hB_hi k (by omega)
      have h6 : ¬ (k = 6) := by omega
      have h4 : ¬ (k = 4) := by omega
      have h3 : ¬ (k = 3) := by omega
      have h2 : ¬ (k = 2) := by omega
      have h1 : ¬ (1 = k) := by omega
      have h0' : ¬ (k = 0) := by omega
      simp [h0, h6, h4, h3, h2, h1, h0']
  have hE_eq : E = Polynomial.X ^ 5 + Polynomial.C e4 * Polynomial.X ^ 4 +
      Polynomial.C e3 * Polynomial.X ^ 3 + Polynomial.C e2 * Polynomial.X ^ 2 +
      Polynomial.C e1 * Polynomial.X + Polynomial.C e0 := by
    ext k
    dsimp only [e4, e3, e2, e1, e0]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hk : k ≤ 5
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hE5]
    · have h0 := hE_hi k (by omega)
      have h5 : ¬ (k = 5) := by omega
      have h4 : ¬ (k = 4) := by omega
      have h3 : ¬ (k = 3) := by omega
      have h2 : ¬ (k = 2) := by omega
      have h1 : ¬ (1 = k) := by omega
      have h0' : ¬ (k = 0) := by omega
      simp [h0, h5, h4, h3, h2, h1, h0']
  have hBE_ode : 6 * B * E.derivative - 5 * B.derivative * E = 0 := by
    dsimp only [B, E]
    have hd_shift : (Polynomial.X + Polynomial.C ν).derivative = 1 := by
      rw [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero]
    simp only [Polynomial.derivative_C_mul, Polynomial.derivative_comp, hd_shift, one_mul]
    have hcomp0 : (6 * A * D.derivative - 5 * A.derivative * D).comp
        (Polynomial.X + Polynomial.C ν) = 0 := by
      rw [sub_eq_zero.mpr hode, Polynomial.zero_comp]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
      Nat.cast_ofNat] at hcomp0
    calc 6 * A.comp (Polynomial.X + Polynomial.C ν) *
            (Polynomial.C (D.coeff 5)⁻¹ * D.derivative.comp (Polynomial.X + Polynomial.C ν)) -
          5 * A.derivative.comp (Polynomial.X + Polynomial.C ν) *
            (Polynomial.C (D.coeff 5)⁻¹ * D.comp (Polynomial.X + Polynomial.C ν))
        = Polynomial.C (D.coeff 5)⁻¹ *
            (6 * A.comp (Polynomial.X + Polynomial.C ν) *
              D.derivative.comp (Polynomial.X + Polynomial.C ν) -
             5 * A.derivative.comp (Polynomial.X + Polynomial.C ν) *
              D.comp (Polynomial.X + Polynomial.C ν)) := by ring
      _ = 0 := by rw [hcomp0, mul_zero]
  have hBE_exp : 6 * B * E.derivative - 5 * B.derivative * E =
      Polynomial.C (-6 * e4) * Polynomial.X ^ 9 +
      Polynomial.C (10 * b4 - 12 * e3) * Polynomial.X ^ 8 +
      Polynomial.C (15 * b3 + 4 * b4 * e4 - 18 * e2) * Polynomial.X ^ 7 +
      Polynomial.C (20 * b2 + 9 * b3 * e4 - 2 * b4 * e3 - 24 * e1) * Polynomial.X ^ 6 +
      Polynomial.C (25 * b1 + 14 * b2 * e4 + 3 * b3 * e3 - 8 * b4 * e2 - 30 * e0) *
        Polynomial.X ^ 5 +
      Polynomial.C (30 * b0 + 19 * b1 * e4 + 8 * b2 * e3 - 3 * b3 * e2 - 14 * b4 * e1) *
        Polynomial.X ^ 4 +
      Polynomial.C (24 * b0 * e4 + 13 * b1 * e3 + 2 * b2 * e2 - 9 * b3 * e1 - 20 * b4 * e0) *
        Polynomial.X ^ 3 +
      Polynomial.C (18 * b0 * e3 + 7 * b1 * e2 - 4 * b2 * e1 - 15 * b3 * e0) *
        Polynomial.X ^ 2 +
      Polynomial.C (12 * b0 * e2 + b1 * e1 - 10 * b2 * e0) * Polynomial.X +
      Polynomial.C (6 * b0 * e1 - 5 * b1 * e0) := by
    rw [hB_eq, hE_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C]
    simp only [Nat.reduceSub, pow_one, mul_one, add_zero,
      Nat.cast_ofNat, map_add, map_sub, map_neg, map_mul, Polynomial.C_ofNat]
    ring
  rw [hBE_exp] at hBE_ode
  have hc_get : ∀ k, (Polynomial.C (-6 * e4) * Polynomial.X ^ 9 +
      Polynomial.C (10 * b4 - 12 * e3) * Polynomial.X ^ 8 +
      Polynomial.C (15 * b3 + 4 * b4 * e4 - 18 * e2) * Polynomial.X ^ 7 +
      Polynomial.C (20 * b2 + 9 * b3 * e4 - 2 * b4 * e3 - 24 * e1) * Polynomial.X ^ 6 +
      Polynomial.C (25 * b1 + 14 * b2 * e4 + 3 * b3 * e3 - 8 * b4 * e2 - 30 * e0) *
        Polynomial.X ^ 5 +
      Polynomial.C (30 * b0 + 19 * b1 * e4 + 8 * b2 * e3 - 3 * b3 * e2 - 14 * b4 * e1) *
        Polynomial.X ^ 4 +
      Polynomial.C (24 * b0 * e4 + 13 * b1 * e3 + 2 * b2 * e2 - 9 * b3 * e1 - 20 * b4 * e0) *
        Polynomial.X ^ 3 +
      Polynomial.C (18 * b0 * e3 + 7 * b1 * e2 - 4 * b2 * e1 - 15 * b3 * e0) *
        Polynomial.X ^ 2 +
      Polynomial.C (12 * b0 * e2 + b1 * e1 - 10 * b2 * e0) * Polynomial.X +
      Polynomial.C (6 * b0 * e1 - 5 * b1 * e0)).coeff k = 0 := fun k => by
    rw [hBE_ode, Polynomial.coeff_zero]
  have eq9 : -6 * e4 = 0 := by
    have h := hc_get 9
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    rw [h, mul_zero]
  have eq8 : 10 * b4 - 12 * e3 = 0 := by
    have h := hc_get 8
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have eq7 : 15 * b3 + 4 * b4 * e4 - 18 * e2 = 0 := by
    have h := hc_get 7
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have eq6 : 20 * b2 + 9 * b3 * e4 - 2 * b4 * e3 - 24 * e1 = 0 := by
    have h := hc_get 6
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have eq5 : 25 * b1 + 14 * b2 * e4 + 3 * b3 * e3 - 8 * b4 * e2 - 30 * e0 = 0 := by
    have h := hc_get 5
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have eq4 : 30 * b0 + 19 * b1 * e4 + 8 * b2 * e3 - 3 * b3 * e2 - 14 * b4 * e1 = 0 := by
    have h := hc_get 4
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have eq3 : 24 * b0 * e4 + 13 * b1 * e3 + 2 * b2 * e2 - 9 * b3 * e1 - 20 * b4 * e0 = 0 := by
    have h := hc_get 3
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have eq2 : 18 * b0 * e3 + 7 * b1 * e2 - 4 * b2 * e1 - 15 * b3 * e0 = 0 := by
    have h := hc_get 2
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have eq1 : 12 * b0 * e2 + b1 * e1 - 10 * b2 * e0 = 0 := by
    have h := hc_get 1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  have eq0 : 6 * b0 * e1 - 5 * b1 * e0 = 0 := by
    have h := hc_get 0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  obtain ⟨hb4, hb3, hb2, hb1, hb0⟩ :=
    depressed_wronskian_six_five_zero eq9 eq8 eq7 eq6 eq5 eq4 eq3 eq2 eq1 eq0
  have hB_pow : B = Polynomial.X ^ 6 := by
    rw [hB_eq, hb4, hb3, hb2, hb1, hb0]
    simp
  refine ⟨ν, ?_⟩
  have hinv_comp : A = B.comp (Polynomial.X - Polynomial.C ν) := by
    dsimp only [B]
    rw [Polynomial.comp_assoc]
    have hid : (Polynomial.X + Polynomial.C ν).comp (Polynomial.X - Polynomial.C ν) =
        Polynomial.X := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    rw [hid, Polynomial.comp_X]
  rw [hinv_comp, hB_pow, Polynomial.pow_comp, Polynomial.X_comp]

private theorem eq_X_pow_nine_of_wronskian_X_pow_six {B : Polynomial K}
    (hB9 : B.coeff 9 = 1) (hB_hi : ∀ k > 9, B.coeff k = 0)
    (hode : Polynomial.C (18 : K) * Polynomial.X ^ 6 * B.derivative =
      Polynomial.C (27 : K) * (Polynomial.X ^ 6 : Polynomial K).derivative * B) :
    B = Polynomial.X ^ 9 := by
  ext k
  rw [Polynomial.coeff_X_pow]
  by_cases hk9 : k = 9
  · subst hk9; simp [hB9]
  · simp only [hk9, ↓reduceIte]
    by_cases hgt : 9 < k
    · exact hB_hi k hgt
    · have hc := congrArg (fun p : Polynomial K => p.coeff (k + 5)) hode
      rw [Polynomial.derivative_X_pow, show (6 - 1 : ℕ) = 5 from rfl] at hc
      push_cast at hc
      have hL : (Polynomial.C (18 : K) * Polynomial.X ^ 6 * B.derivative).coeff (k + 5) =
          18 * (k : K) * B.coeff k := by
        have : Polynomial.C (18 : K) * Polynomial.X ^ 6 * B.derivative =
            (Polynomial.C (18 : K) * B.derivative) * Polynomial.X ^ 6 := by ring
        rw [this, Polynomial.coeff_mul_X_pow']
        cases k with
        | zero =>
          have hnot : ¬ (6 ≤ 5) := by decide
          simp [hnot]
        | succ k' =>
          have hle : 6 ≤ k' + 1 + 5 := by omega
          simp only [hle, ↓reduceIte, show k' + 1 + 5 - 6 = k' by omega,
            Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
          push_cast; ring
      have hR : (Polynomial.C (27 : K) * (Polynomial.C (6 : K) * Polynomial.X ^ 5) * B).coeff
          (k + 5) = 162 * B.coeff k := by
        have : Polynomial.C (27 : K) * (Polynomial.C (6 : K) * Polynomial.X ^ 5) * B =
            (Polynomial.C (162 : K) * B) * Polynomial.X ^ 5 := by
          rw [← mul_assoc, ← Polynomial.C_mul]; norm_num; ring
        rw [this, Polynomial.coeff_mul_X_pow']
        have hle : 5 ≤ k + 5 := by omega
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_C_mul]
      rw [hL, hR] at hc
      have hdiff : (18 * (k : K) - 162) * B.coeff k = 0 := by linear_combination hc
      have hne : (18 * (k : K) - 162 : K) ≠ 0 := by
        intro h0
        have hk_cast : (k : K) = 9 := by linear_combination (1 / 18 : K) * h0
        have hk_nat : k = 9 := by exact_mod_cast hk_cast
        exact hk9 hk_nat
      exact (mul_eq_zero.mp hdiff).resolve_left hne

end WronskianSixFiveNullstellensatz

/-! ### 4. Horizontal Shift `shiftX μ` and Steepest-Face Proof of Two-Corner Corollary 5.7 -/

section HorizontalShiftAndCorollary52

/-- Horizontal translation `K`-algebra endomorphism `ϕ_μ(x, y) = (x + μ, y)` on `R[x, y]`. -/
noncomputable def shiftX {R : Type*} [CommRing R] (μ : R) :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0 + MvPolynomial.C μ, MvPolynomial.X 1]

@[simp]
theorem shiftX_C {R : Type*} [CommRing R] (μ r : R) :
    shiftX μ (MvPolynomial.C r) = MvPolynomial.C r := by
  unfold shiftX; simp

@[simp]
theorem shiftX_X_zero {R : Type*} [CommRing R] (μ : R) :
    shiftX μ (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C μ := by
  unfold shiftX; simp

@[simp]
theorem shiftX_X_one {R : Type*} [CommRing R] (μ : R) :
    shiftX μ (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  unfold shiftX; simp

theorem pderiv_zero_shiftX {R : Type*} [CommRing R] (μ : R) (A : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv (0 : Fin 2) (shiftX μ A) =
      shiftX μ (MvPolynomial.pderiv (0 : Fin 2) A) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp
  | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]
  | mul_X P i ihP =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ihP]
    fin_cases i
    · dsimp
      simp only [shiftX_X_zero, map_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C,
        add_zero, map_one]
    · dsimp
      have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp only [shiftX_X_one, h01, map_zero]

theorem pderiv_one_shiftX {R : Type*} [CommRing R] (μ : R) (A : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv (1 : Fin 2) (shiftX μ A) =
      shiftX μ (MvPolynomial.pderiv (1 : Fin 2) A) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp
  | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]
  | mul_X P i ihP =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ihP]
    fin_cases i
    · dsimp
      have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      simp only [shiftX_X_zero, map_add, h10, MvPolynomial.pderiv_C, add_zero, map_zero]
    · dsimp
      simp only [shiftX_X_one, MvPolynomial.pderiv_X_self, map_one]

theorem jacobianBracket_shiftX {R : Type*} [CommRing R] (μ : R)
    (A B : MvPolynomial (Fin 2) R) :
    jacobianBracket (shiftX μ A) (shiftX μ B) = shiftX μ (jacobianBracket A B) := by
  unfold jacobianBracket
  rw [pderiv_zero_shiftX, pderiv_one_shiftX, pderiv_zero_shiftX, pderiv_one_shiftX,
    map_sub, map_mul, map_mul]

theorem toPolyX_swapPoly_shiftX {R : Type*} [CommRing R] (μ : R) (A : MvPolynomial (Fin 2) R) :
    toPolyX (swapPoly (shiftX μ A)) =
      (toPolyX (swapPoly A)).map
        (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C μ)) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp
  | add P Q ihP ihQ => simp only [map_add, Polynomial.map_add, ihP, ihQ]
  | mul_X P i ihP =>
    simp only [map_mul, Polynomial.map_mul, ihP]
    congr 1
    fin_cases i
    · dsimp
      simp only [shiftX_X_zero, map_add, swapPoly_X_zero, swapPoly_C, toPolyX_X_one, toPolyX_C,
        Polynomial.map_C]
      rw [← Polynomial.C_add]
      congr 1
      simp
    · dsimp
      simp only [shiftX_X_one, swapPoly_X_one, toPolyX_X_zero, Polynomial.map_X]

theorem coeff_toPolyX_swapPoly_shiftX {R : Type*} [CommRing R] (μ : R)
    (A : MvPolynomial (Fin 2) R) (j : ℕ) :
    (toPolyX (swapPoly (shiftX μ A))).coeff j =
      ((toPolyX (swapPoly A)).coeff j).comp (Polynomial.X + Polynomial.C μ) := by
  rw [toPolyX_swapPoly_shiftX, Polynomial.coeff_map]
  rfl

theorem toPolyX_shiftX {R : Type*} [CommRing R] (μ : R) (A : MvPolynomial (Fin 2) R) :
    toPolyX (shiftX μ A) =
      (toPolyX A).comp (Polynomial.X + Polynomial.C (Polynomial.C μ)) := by
  induction A using MvPolynomial.induction_on with
  | C r => simp
  | add P Q ihP ihQ => simp only [map_add, Polynomial.add_comp, ihP, ihQ]
  | mul_X P i ihP =>
    simp only [map_mul, Polynomial.mul_comp, ihP]
    congr 1
    fin_cases i
    · dsimp; simp
    · dsimp; simp

private theorem coeff_comp_X_add_C_top {S : Type*} [CommRing S] {U : Polynomial S} {M : ℕ}
    (hhi : ∀ i > M, U.coeff i = 0) (c : S) :
    (∀ i > M, (U.comp (Polynomial.X + Polynomial.C c)).coeff i = 0) ∧
      (U.comp (Polynomial.X + Polynomial.C c)).coeff M = U.coeff M := by
  have hU_sum : U = ∑ k ∈ Finset.range (M + 1), Polynomial.C (U.coeff k) * Polynomial.X ^ k := by
    ext m
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m ≤ M
    · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
      · simp
      · intro k _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have : ¬ (m = k) := hne.symm
        simp [this]
    · rw [Finset.sum_eq_zero]
      · exact hhi m (by omega)
      · intro k hk
        have : ¬ (m = k) := by have := Finset.mem_range.mp hk; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [this]
  have hpow_deg : ∀ k : ℕ, ((Polynomial.X + Polynomial.C c) ^ k).natDegree ≤ k := by
    intro k
    have h1 : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 := by compute_degree
    exact le_trans Polynomial.natDegree_pow_le
      (by simpa only [mul_one] using Nat.mul_le_mul_left k h1)
  have hpow_top : ∀ k : ℕ, ((Polynomial.X + Polynomial.C c) ^ k).coeff k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Polynomial.coeff_mul]
      refine (Finset.sum_eq_single_of_mem (n, 1) (Finset.mem_antidiagonal.mpr rfl)
        fun p hp hne => ?_).trans ?_
      · have hsum : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : n < p.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_deg n) hp1),
            zero_mul]
        · have hp2 : 1 < p.2 := by by_contra hle; apply hne; ext <;> omega
          have h1 : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 := by compute_degree
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hp2), mul_zero]
      · rw [ih, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_one,
          Polynomial.coeff_C_succ, add_zero]
  refine ⟨fun i hi => ?_, ?_⟩
  · conv_lhs => rw [hU_sum]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ M := by have := Finset.mem_range.mp hk; omega
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_deg k) (by omega)),
      mul_zero]
  · conv_lhs => rw [hU_sum]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine (Finset.sum_eq_single_of_mem M (Finset.mem_range.mpr (by omega))
      fun k hk hne => ?_).trans ?_
    · have hk_lt : k < M := by have := Finset.mem_range.mp hk; omega
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_deg k) hk_lt),
        mul_zero]
    · simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul, hpow_top M, mul_one]

private theorem supportedIn_case927P_shiftX {K : Type*} [CommRing K] (μ : K)
    {A : MvPolynomial (Fin 2) K} (hA : SupportedIn inCase927PolygonP A) :
    SupportedIn inCase927PolygonP (shiftX μ A) := by
  intro d hd
  have hcd : coeffXY (shiftX μ A) (d 0) (d 1) ≠ 0 := by
    unfold coeffXY
    have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
    rw [this]; exact MvPolynomial.mem_support_iff.mp hd
  rw [← coeffXY_swapPoly, ← coeff_coeff_toPolyX, coeff_toPolyX_swapPoly_shiftX] at hcd
  set U := (toPolyX (swapPoly A)).coeff (d 1)
  have hU_ne : U ≠ 0 := fun h0 => hcd (by rw [h0, Polynomial.zero_comp, Polynomial.coeff_zero])
  have hi_le : d 0 ≤ U.natDegree := by
    have hdeg : (U.comp (Polynomial.X + Polynomial.C μ)).natDegree ≤ U.natDegree := by
      have h1 : (Polynomial.X + Polynomial.C μ).natDegree ≤ 1 := by compute_degree
      exact le_trans Polynomial.natDegree_comp_le
        (by simpa only [mul_one] using Nat.mul_le_mul_left U.natDegree h1)
    by_contra hgt
    exact hcd (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)))
  have hU_top : U.coeff U.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hU_ne
  dsimp only [U] at hU_top
  rw [coeff_coeff_toPolyX, coeffXY_swapPoly] at hU_top
  have hm := hA (xyExp U.natDegree (d 1)) (MvPolynomial.mem_support_iff.mpr hU_top)
  simp only [inCase927PolygonP, xyExp_zero, xyExp_one] at hm ⊢
  omega

private theorem supportedIn_case927Q_shiftX {K : Type*} [CommRing K] (μ : K)
    {A : MvPolynomial (Fin 2) K} (hA : SupportedIn inCase927PolygonQ A) :
    SupportedIn inCase927PolygonQ (shiftX μ A) := by
  intro d hd
  have hcd : coeffXY (shiftX μ A) (d 0) (d 1) ≠ 0 := by
    unfold coeffXY
    have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
    rw [this]; exact MvPolynomial.mem_support_iff.mp hd
  rw [← coeffXY_swapPoly, ← coeff_coeff_toPolyX, coeff_toPolyX_swapPoly_shiftX] at hcd
  set U := (toPolyX (swapPoly A)).coeff (d 1)
  have hU_ne : U ≠ 0 := fun h0 => hcd (by rw [h0, Polynomial.zero_comp, Polynomial.coeff_zero])
  have hi_le : d 0 ≤ U.natDegree := by
    have hdeg : (U.comp (Polynomial.X + Polynomial.C μ)).natDegree ≤ U.natDegree := by
      have h1 : (Polynomial.X + Polynomial.C μ).natDegree ≤ 1 := by compute_degree
      exact le_trans Polynomial.natDegree_comp_le
        (by simpa only [mul_one] using Nat.mul_le_mul_left U.natDegree h1)
    by_contra hgt
    exact hcd (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)))
  have hU_top : U.coeff U.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hU_ne
  dsimp only [U] at hU_top
  rw [coeff_coeff_toPolyX, coeffXY_swapPoly] at hU_top
  have hm := hA (xyExp U.natDegree (d 1)) (MvPolynomial.mem_support_iff.mpr hU_top)
  simp only [inCase927PolygonQ, xyExp_zero, xyExp_one] at hm ⊢
  omega

private theorem finset_exists_max {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℤ) :
    ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  induction s using Finset.cons_induction with
  | empty => rcases hs with ⟨x, hx⟩; simp at hx
  | cons a s _ ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx, hmax⟩ := ih hne
      by_cases hax : f a ≤ f x
      · refine ⟨x, Finset.mem_cons_of_mem hx, fun y hy => ?_⟩
        rcases Finset.mem_cons.mp hy with rfl | hys
        · exact hax
        · exact hmax y hys
      · refine ⟨a, Finset.mem_cons_self a s, fun y hy => ?_⟩
        rcases Finset.mem_cons.mp hy with rfl | hys
        · exact le_refl _
        · exact le_trans (hmax y hys) (by omega)
    · have hs_emp : ∀ y ∈ s, False := fun y hy => hne ⟨y, hy⟩
      refine ⟨a, Finset.mem_cons_self a s, fun y hy => ?_⟩
      rcases Finset.mem_cons.mp hy with rfl | hys
      · exact le_refl _
      · exact False.elim (hs_emp y hys)

private theorem exists_extreme_max_x {K : Type*} [CommRing K] {B : MvPolynomial (Fin 2) K}
    (hB_ne : B ≠ 0) (hBx : ∀ i j, coeffXY B i j ≠ 0 → i ≤ 9) (ρ σ : ℤ) :
    ∃ (i₁ j₁ : ℕ),
      coeffXY B i₁ j₁ ≠ 0 ∧
      (∀ i j, coeffXY B i j ≠ 0 →
        ρ * (i : ℤ) + σ * (j : ℤ) ≤ ρ * (i₁ : ℤ) + σ * (j₁ : ℤ)) ∧
      (∀ i j, coeffXY B i j ≠ 0 →
        ρ * (i : ℤ) + σ * (j : ℤ) = ρ * (i₁ : ℤ) + σ * (j₁ : ℤ) → i ≤ i₁) := by
  have hne : B.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hB_ne (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨d, hd, hmax⟩ :=
    finset_exists_max B.support hne (fun e => 20 * (ρ * (e 0 : ℤ) + σ * (e 1 : ℤ)) + (e 0 : ℤ))
  have hcd : coeffXY B (d 0) (d 1) ≠ 0 := by
    unfold coeffXY
    have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
    rw [this]; exact MvPolynomial.mem_support_iff.mp hd
  have hd0_le : d 0 ≤ 9 := hBx (d 0) (d 1) hcd
  refine ⟨d 0, d 1, hcd, fun i j hij => ?_, fun i j hij hweq => ?_⟩
  · have hm := hmax (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
    simp only [xyExp_zero, xyExp_one] at hm
    have hi9 : i ≤ 9 := hBx i j hij
    omega
  · have hm := hmax (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
    simp only [xyExp_zero, xyExp_one] at hm
    omega

private theorem exists_extreme_min_x {K : Type*} [CommRing K] {B : MvPolynomial (Fin 2) K}
    (hB_ne : B ≠ 0) (hBx : ∀ i j, coeffXY B i j ≠ 0 → i ≤ 9) (ρ σ : ℤ) :
    ∃ (i₁ j₁ : ℕ),
      coeffXY B i₁ j₁ ≠ 0 ∧
      (∀ i j, coeffXY B i j ≠ 0 →
        ρ * (i : ℤ) + σ * (j : ℤ) ≤ ρ * (i₁ : ℤ) + σ * (j₁ : ℤ)) ∧
      (∀ i j, coeffXY B i j ≠ 0 →
        ρ * (i : ℤ) + σ * (j : ℤ) = ρ * (i₁ : ℤ) + σ * (j₁ : ℤ) → i₁ ≤ i) := by
  have hne : B.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hB_ne (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨d, hd, hmax⟩ :=
    finset_exists_max B.support hne (fun e => 20 * (ρ * (e 0 : ℤ) + σ * (e 1 : ℤ)) - (e 0 : ℤ))
  have hcd : coeffXY B (d 0) (d 1) ≠ 0 := by
    unfold coeffXY
    have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
    rw [this]; exact MvPolynomial.mem_support_iff.mp hd
  have hd0_le : d 0 ≤ 9 := hBx (d 0) (d 1) hcd
  refine ⟨d 0, d 1, hcd, fun i j hij => ?_, fun i j hij hweq => ?_⟩
  · have hm := hmax (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
    simp only [xyExp_zero, xyExp_one] at hm
    have hi9 : i ≤ 9 := hBx i j hij
    omega
  · have hm := hmax (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
    simp only [xyExp_zero, xyExp_one] at hm
    omega

private theorem sectionFiveF1_coeff_15_and_hi {K : Type*} [Field K] [CharZero K] :
    (sectionFiveF1 (K := K)).coeff 15 ≠ 0 ∧
      ∀ j > 15, (sectionFiveF1 (K := K)).coeff j = 0 := by
  have hg4_deg : (sectionFiveQuartic K).natDegree = 4 := sectionFiveQuartic_natDegree
  have hg4_ne : (sectionFiveQuartic K) ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hg4_deg; norm_num at hg4_deg
  have hX1_deg : (Polynomial.X + 1 : Polynomial K).natDegree = 1 := by compute_degree!
  have hX1_ne : (Polynomial.X + 1 : Polynomial K) ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hX1_deg; norm_num at hX1_deg
  have hf1_deg : (sectionFiveF1 (K := K)).natDegree = 15 := by
    unfold sectionFiveF1
    have h910 : (-1 / 910 : K) ≠ 0 := by norm_num
    rw [Polynomial.natDegree_C_mul h910,
      Polynomial.natDegree_mul
        (mul_ne_zero (pow_ne_zero 9 Polynomial.X_ne_zero) (pow_ne_zero 2 hX1_ne)) hg4_ne,
      Polynomial.natDegree_mul (pow_ne_zero 9 Polynomial.X_ne_zero) (pow_ne_zero 2 hX1_ne),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, hX1_deg, hg4_deg]
  have hf1_ne : (sectionFiveF1 (K := K)) ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hf1_deg; norm_num at hf1_deg
  refine ⟨?_, fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
  rw [← hf1_deg]
  exact Polynomial.leadingCoeff_ne_zero.mpr hf1_ne

private theorem case927_top_edge_sixth_power {K : Type*} [Field K] [CharZero K]
    {P₁ Q₂ Δ : MvPolynomial (Fin 2) K} {cn : K}
    (hP₁_supp : SupportedIn inCase927PolygonP P₁)
    (hQ₂_supp : SupportedIn inCase927PolygonQ Q₂)
    (hP₁_618 : coeffXY P₁ 6 18 = 1)
    (hΔ_515 : coeffXY Δ 5 15 ≠ 0)
    (hΔ_xle5 : ∀ i j, coeffXY Δ i j ≠ 0 → i ≤ 5)
    (hΔ_5_yle15 : ∀ j > 15, coeffXY Δ 5 j = 0)
    (hBr_1Δ : jacobianBracket P₁ Δ = 2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0)) :
    ∃ μ : K,
      (toPolyX (swapPoly P₁)).coeff 18 = (Polynomial.X - Polynomial.C μ) ^ 6 := by
  have hΔ_ne : Δ ≠ 0 := fun h0 => hΔ_515 (by
    rw [← coeff_coeff_toPolyX, h0, map_zero, Polynomial.coeff_zero, Polynomial.coeff_zero])
  have hQ₂_yle27 : ∀ i j, 27 < j → coeffXY Q₂ i j = 0 := by
    intro i j hj
    by_contra hne
    have hm := hQ₂_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hne)
    simp only [inCase927PolygonQ, xyExp_one] at hm
    omega
  have hRHS_yle27 : ∀ m n, 27 < n →
      coeffXY (2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0)) m n = 0 := by
    intro m n hn
    have hrew : 2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0) =
        MvPolynomial.C (2 * cn) * (Q₂ * MvPolynomial.X 0) := by
      conv_rhs => rw [MvPolynomial.C_mul, map_ofNat]
      ring
    rw [hrew, ← coeff_coeff_toPolyX, toPolyX.map_mul, toPolyX.map_mul,
      toPolyX_C, toPolyX_X_zero, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    cases m with
    | zero => rw [Polynomial.coeff_mul_X_zero, Polynomial.coeff_zero, mul_zero]
    | succ m' =>
      rw [Polynomial.coeff_mul_X, coeff_coeff_toPolyX, hQ₂_yle27 m' n hn, mul_zero]
  have hΔ_yle15 : ∀ i j, coeffXY Δ i j ≠ 0 → j ≤ 15 := by
    obtain ⟨i₁, j₁, hc1, hw_le, hi_max⟩ :=
      exists_extreme_max_x hΔ_ne (fun i j h => le_trans (hΔ_xle5 i j h) (by omega)) 0 1
    have hj₁_ge15 : 15 ≤ j₁ := by
      have := hw_le 5 15 hΔ_515; omega
    have hj₁_le15 : j₁ ≤ 15 := by
      by_contra hgt
      have hi₁_le4 : i₁ ≤ 4 := by
        have hi5 := hΔ_xle5 i₁ j₁ hc1
        by_cases heq5 : i₁ = 5
        · subst heq5; exact absurd (hΔ_5_yle15 j₁ (by omega)) hc1
        · omega
      have hLHS_ne : coeffXY (jacobianBracket P₁ Δ) (6 + i₁ - 1) (18 + j₁ - 1) ≠ 0 := by
        rw [coeffXY_jacobianBracket_extreme_max (ρ := 0) (σ := 1)
          (W_A := 18) (W_B := (j₁ : ℤ)) (by decide) (by omega) (by omega) (by omega) (by omega)
          (fun i j hij => by
            have hm := hP₁_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
            simp only [inCase927PolygonP, xyExp_one] at hm; omega)
          (fun i j hij => by have := hw_le i j hij; omega)
          (fun i j hij _ => by
            have hm := hP₁_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
            simp only [inCase927PolygonP, xyExp_zero] at hm; omega)
          (fun i j hij hw => hi_max i j hij (by omega))]
        rw [hP₁_618, mul_one]
        have hdet : ((6 : K) * (j₁ : K) - (18 : K) * (i₁ : K)) ≠ 0 := by
          have hdetZ : (6 : ℤ) * (j₁ : ℤ) - 18 * (i₁ : ℤ) ≠ 0 := by omega
          exact_mod_cast hdetZ
        exact mul_ne_zero hdet hc1
      have hRHS_zero := hRHS_yle27 (6 + i₁ - 1) (18 + j₁ - 1) (by omega)
      rw [hBr_1Δ] at hLHS_ne
      exact hLHS_ne hRHS_zero
    intro i j hij
    have := hw_le i j hij
    omega
  let A : Polynomial K := (toPolyX (swapPoly P₁)).coeff 18
  let D : Polynomial K := (toPolyX (swapPoly Δ)).coeff 15
  have hA6 : A.coeff 6 = 1 := by
    dsimp only [A]; rw [coeff_coeff_toPolyX, coeffXY_swapPoly]; exact hP₁_618
  have hA_deg : A.natDegree = 6 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
      (by rw [hA6]; exact one_ne_zero)
    dsimp only [A]; rw [coeff_coeff_toPolyX, coeffXY_swapPoly]
    by_contra hne
    have hm := hP₁_supp (xyExp i 18) (MvPolynomial.mem_support_iff.mpr hne)
    simp only [inCase927PolygonP, xyExp_zero] at hm; omega
  have hD5 : D.coeff 5 ≠ 0 := by
    dsimp only [D]; rw [coeff_coeff_toPolyX, coeffXY_swapPoly]; exact hΔ_515
  have hD_ne : D ≠ 0 := fun h0 => hD5 (by rw [h0, Polynomial.coeff_zero])
  have hD_deg_le : D.natDegree ≤ 5 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      dsimp only [D]; rw [coeff_coeff_toPolyX, coeffXY_swapPoly]
      by_contra hne; have := hΔ_xle5 i 15 hne; omega
  have hP₁_yhi : ∀ j > 18, (toPolyX (swapPoly P₁)).coeff j = 0 := by
    intro j hj; ext i; rw [coeff_coeff_toPolyX, coeffXY_swapPoly, Polynomial.coeff_zero]
    by_contra hne
    have hm := hP₁_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hne)
    simp only [inCase927PolygonP, xyExp_one] at hm; omega
  have hΔ_yhi : ∀ j > 15, (toPolyX (swapPoly Δ)).coeff j = 0 := by
    intro j hj; ext i; rw [coeff_coeff_toPolyX, coeffXY_swapPoly, Polynomial.coeff_zero]
    by_contra hne; have := hΔ_yle15 i j hne; omega
  have hAD_ode : 6 * A * D.derivative = 5 * A.derivative * D := by
    have hsw : jacobianBracket (swapPoly P₁) (swapPoly Δ) =
        -swapPoly (2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0)) := by
      rw [jacobianBracket_swapPoly, hBr_1Δ]
    have hc32 := congrArg (fun R => (toPolyX R).coeff (18 + 15 - 1)) hsw
    rw [coeff_top_toPolyX_jacobianBracket (by decide) hP₁_yhi hΔ_yhi] at hc32
    have hRHS32 : (toPolyX (-swapPoly (2 * Q₂ * (MvPolynomial.C cn * MvPolynomial.X 0)))).coeff
        (18 + 15 - 1) = 0 := by
      ext i
      rw [map_neg, Polynomial.coeff_neg, Polynomial.coeff_neg, Polynomial.coeff_zero,
        neg_eq_zero, coeff_coeff_toPolyX, coeffXY_swapPoly]
      exact hRHS_yle27 i (18 + 15 - 1) (by decide)
    rw [hRHS32] at hc32
    change Polynomial.C ((18 : ℕ) : K) * A * D.derivative -
      Polynomial.C ((15 : ℕ) : K) * A.derivative * D = 0 at hc32
    have hmul3 := congrArg (fun p => Polynomial.C (3⁻¹ : K) * p) hc32
    simp only [mul_zero] at hmul3
    have h6 : Polynomial.C (3⁻¹ : K) * Polynomial.C ((18 : ℕ) : K) = 6 := by
      rw [← Polynomial.C_mul]; push_cast; norm_num; rw [map_ofNat]
    have h5 : Polynomial.C (3⁻¹ : K) * Polynomial.C ((15 : ℕ) : K) = 5 := by
      rw [← Polynomial.C_mul]; push_cast; norm_num; rw [map_ofNat]
    have hexp3 : Polynomial.C (3⁻¹ : K) *
        (Polynomial.C ((18 : ℕ) : K) * A * D.derivative -
          Polynomial.C ((15 : ℕ) : K) * A.derivative * D) =
        (Polynomial.C (3⁻¹ : K) * Polynomial.C ((18 : ℕ) : K)) * A * D.derivative -
          (Polynomial.C (3⁻¹ : K) * Polynomial.C ((15 : ℕ) : K)) * A.derivative * D := by ring
    rw [hexp3, h6, h5] at hmul3
    exact sub_eq_zero.mp hmul3
  exact eq_X_sub_C_pow_six_of_wronskian hA_deg hA6 hD_ne hD_deg_le hAD_ode

private theorem case927_rhs_weight_zero {K : Type*} [Field K] [CharZero K]
    {Q' : MvPolynomial (Fin 2) K} (cn μ : K) {a b m n : ℕ}
    (ha : 1 ≤ a) (_hab : a < b)
    (hQ_w : ∀ i j, coeffXY Q' i j ≠ 0 →
      -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) ≤ 9 * (3 * (b : ℤ) - (a : ℤ)))
    (hmn_gt : 9 * (3 * (b : ℤ) - (a : ℤ)) < -(a : ℤ) * (m : ℤ) + (b : ℤ) * (n : ℤ)) :
    coeffXY (2 * Q' * (MvPolynomial.C cn * (MvPolynomial.X 0 + MvPolynomial.C μ))) m n = 0 := by
  have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have hrew : 2 * Q' * (MvPolynomial.C cn * (MvPolynomial.X 0 + MvPolynomial.C μ)) =
      MvPolynomial.C (2 * cn) * (Q' * MvPolynomial.X 0) +
      MvPolynomial.C (2 * cn * μ) * Q' := by
    conv_rhs => rw [MvPolynomial.C_mul, MvPolynomial.C_mul, MvPolynomial.C_mul, map_ofNat]
    ring
  rw [hrew, ← coeff_coeff_toPolyX, toPolyX.map_add,
    toPolyX.map_mul, toPolyX.map_mul, toPolyX.map_mul,
    toPolyX_C, toPolyX_C, toPolyX_X_zero,
    Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hQ'_mn : coeffXY Q' m n = 0 := by
    by_contra hne
    have := hQ_w m n hne
    linarith
  cases m with
  | zero =>
    rw [Polynomial.coeff_mul_X_zero, Polynomial.coeff_zero, mul_zero, zero_add,
      coeff_coeff_toPolyX, hQ'_mn, mul_zero]
  | succ m' =>
    have hQ'_m'n : coeffXY Q' m' n = 0 := by
      by_contra hne
      have hw := hQ_w m' n hne
      have hexpZ : -(a : ℤ) * ((m' + 1 : ℕ) : ℤ) = -(a : ℤ) * (m' : ℤ) - (a : ℤ) := by
        push_cast; ring
      rw [hexpZ] at hmn_gt
      linarith
    rw [Polynomial.coeff_mul_X, coeff_coeff_toPolyX, coeff_coeff_toPolyX,
      hQ'_m'n, hQ'_mn, mul_zero, mul_zero, add_zero]

private theorem case927_steepest_P_zero {K : Type*} [Field K] [CharZero K]
    {P' Q' Δ' : MvPolynomial (Fin 2) K} {cn μ : K}
    (hP'_supp : SupportedIn inCase927PolygonP P')
    (hP'_618 : coeffXY P' 6 18 = 1)
    (hΔ'_515 : coeffXY Δ' 5 15 ≠ 0)
    (hΔ'_5_yle15 : ∀ j > 15, coeffXY Δ' 5 j = 0)
    (hΔ'_xle5 : ∀ i j, coeffXY Δ' i j ≠ 0 → i ≤ 5)
    (hBr_PΔ' : jacobianBracket P' Δ' =
      2 * Q' * (MvPolynomial.C cn * (MvPolynomial.X 0 + MvPolynomial.C μ)))
    {a b : ℕ} (ha_pos : 1 ≤ a) (hab_lt : a < b) (hcop : Nat.Coprime a b)
    (hP_w : ∀ i j, coeffXY P' i j ≠ 0 →
      -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) ≤ 6 * (3 * (b : ℤ) - (a : ℤ)))
    (hQ_w : ∀ i j, coeffXY Q' i j ≠ 0 →
      -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) ≤ 9 * (3 * (b : ℤ) - (a : ℤ)))
    {i_t j_t : ℕ} (hi_t : i_t < 6)
    (hwt_eq : -(a : ℤ) * (i_t : ℤ) + (b : ℤ) * (j_t : ℤ) = 6 * (3 * (b : ℤ) - (a : ℤ))) :
    coeffXY P' i_t j_t = 0 := by
  have hb2 : 2 ≤ b := by omega
  have ha_posZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
  have hab_ltZ : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab_lt
  have hb2Z : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb2
  have hΔ'_ne : Δ' ≠ 0 := fun h0 => hΔ'_515 (by
    rw [← coeff_coeff_toPolyX, h0, map_zero, Polynomial.coeff_zero, Polynomial.coeff_zero])
  -- First bound `(-a, b)`-weight of `Δ'` by `5 * (3 * b - a)`:
  have hΔ_w : ∀ i j, coeffXY Δ' i j ≠ 0 →
      -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) ≤ 5 * (3 * (b : ℤ) - (a : ℤ)) := by
    obtain ⟨i₁, j₁, hc1, hw_le, hi_max⟩ :=
      exists_extreme_max_x hΔ'_ne (fun i j h => le_trans (hΔ'_xle5 i j h) (by omega))
        (-(a : ℤ)) (b : ℤ)
    have hw_top_le :
        -(a : ℤ) * (i₁ : ℤ) + (b : ℤ) * (j₁ : ℤ) ≤ 5 * (3 * (b : ℤ) - (a : ℤ)) := by
      by_contra hgt
      push Not at hgt
      have hi₁_le4 : i₁ ≤ 4 := by
        have hi5 := hΔ'_xle5 i₁ j₁ hc1
        by_cases heq5 : i₁ = 5
        · subst heq5
          by_cases hj15 : 15 < j₁
          · exact absurd (hΔ'_5_yle15 j₁ hj15) hc1
          · have hjZ : (j₁ : ℤ) ≤ 15 := by omega
            have hring : (-(a : ℤ) * ((5 : ℕ) : ℤ) + (b : ℤ) * (j₁ : ℤ)) -
                5 * (3 * (b : ℤ) - (a : ℤ)) = (b : ℤ) * ((j₁ : ℤ) - 15) := by
              push_cast; ring
            nlinarith [hb2Z, hjZ]
        · omega
      have hj₁_gt3i : 3 * i₁ < j₁ := by
        by_contra hle
        have hjZ : (j₁ : ℤ) ≤ 3 * (i₁ : ℤ) := by omega
        have hiZ : (i₁ : ℤ) ≤ 4 := by omega
        nlinarith [hab_ltZ, ha_posZ, hb2Z]
      have hLHS_ne : coeffXY (jacobianBracket P' Δ') (6 + i₁ - 1) (18 + j₁ - 1) ≠ 0 := by
        rw [coeffXY_jacobianBracket_extreme_max (ρ := -(a : ℤ)) (σ := (b : ℤ))
          (W_A := 6 * (3 * (b : ℤ) - (a : ℤ)))
          (W_B := -(a : ℤ) * (i₁ : ℤ) + (b : ℤ) * (j₁ : ℤ))
          (by omega) (by omega) (by omega) (by push_cast; ring) rfl hP_w hw_le
          (fun i j hij _ => by
            have hm := hP'_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
            simp only [inCase927PolygonP, xyExp_zero] at hm; omega)
          hi_max]
        rw [hP'_618, mul_one]
        have hdet : ((6 : K) * (j₁ : K) - (18 : K) * (i₁ : K)) ≠ 0 := by
          have hdetZ : (6 : ℤ) * (j₁ : ℤ) - 18 * (i₁ : ℤ) ≠ 0 := by omega
          exact_mod_cast hdetZ
        exact mul_ne_zero hdet hc1
      have hRHS0 := case927_rhs_weight_zero cn μ (m := 6 + i₁ - 1) (n := 18 + j₁ - 1)
        ha_pos hab_lt hQ_w (by
          have hmZ : ((6 + i₁ - 1 : ℕ) : ℤ) = 5 + (i₁ : ℤ) := by omega
          have hnZ : ((18 + j₁ - 1 : ℕ) : ℤ) = 17 + (j₁ : ℤ) := by omega
          rw [hmZ, hnZ]
          have hexp : -(a : ℤ) * (5 + (i₁ : ℤ)) + (b : ℤ) * (17 + (j₁ : ℤ)) =
              (-(a : ℤ) * (i₁ : ℤ) + (b : ℤ) * (j₁ : ℤ)) +
                (17 * (b : ℤ) - 5 * (a : ℤ)) := by ring
          rw [hexp]; linarith [hab_ltZ, hb2Z])
      rw [hBr_PΔ'] at hLHS_ne
      exact hLHS_ne hRHS0
    intro i j hij
    exact le_trans (hw_le i j hij) hw_top_le
  by_contra hne_t
  have hP'_ne : P' ≠ 0 := fun h0 => hne_t (by
    rw [← coeff_coeff_toPolyX, h0, map_zero, Polynomial.coeff_zero, Polynomial.coeff_zero])
  obtain ⟨i₀, j₀, hc0, hw0_le, hi0_min⟩ :=
    exists_extreme_min_x hP'_ne
      (fun i j h => by
        have hm := hP'_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr h)
        simp only [inCase927PolygonP, xyExp_zero] at hm; omega)
      (-(a : ℤ)) (b : ℤ)
  obtain ⟨i₁, j₁, hc1, hw1_le, hi1_min⟩ :=
    exists_extreme_min_x hΔ'_ne (fun i j h => le_trans (hΔ'_xle5 i j h) (by omega))
      (-(a : ℤ)) (b : ℤ)
  have hw0_eq : -(a : ℤ) * (i₀ : ℤ) + (b : ℤ) * (j₀ : ℤ) =
      6 * (3 * (b : ℤ) - (a : ℤ)) :=
    le_antisymm (hP_w i₀ j₀ hc0) (by
      have hw618 := hw0_le 6 18 (by rw [hP'_618]; exact one_ne_zero)
      have hring : -(a : ℤ) * ((6 : ℕ) : ℤ) + (b : ℤ) * ((18 : ℕ) : ℤ) =
          6 * (3 * (b : ℤ) - (a : ℤ)) := by push_cast; ring
      linarith)
  have hw1_eq : -(a : ℤ) * (i₁ : ℤ) + (b : ℤ) * (j₁ : ℤ) =
      5 * (3 * (b : ℤ) - (a : ℤ)) :=
    le_antisymm (hΔ_w i₁ j₁ hc1) (by
      have hw515 := hw1_le 5 15 hΔ'_515
      have hring : -(a : ℤ) * ((5 : ℕ) : ℤ) + (b : ℤ) * ((15 : ℕ) : ℤ) =
          5 * (3 * (b : ℤ) - (a : ℤ)) := by push_cast; ring
      linarith)
  have hi₀_lt6 : i₀ < 6 :=
    lt_of_le_of_lt (hi0_min i_t j_t hne_t (by rw [hwt_eq, hw0_eq])) hi_t
  have hm₀_supp := hP'_supp (xyExp i₀ j₀) (MvPolynomial.mem_support_iff.mpr hc0)
  simp only [inCase927PolygonP, xyExp_zero, xyExp_one] at hm₀_supp
  have hrel0_nat : b * (18 - j₀) = a * (6 - i₀) := by
    have hZ : (b : ℤ) * (18 - (j₀ : ℤ)) = (a : ℤ) * (6 - (i₀ : ℤ)) := by
      linear_combination -hw0_eq
    have h6i : ((6 - i₀ : ℕ) : ℤ) = 6 - (i₀ : ℤ) := by omega
    have h18j : ((18 - j₀ : ℕ) : ℤ) = 18 - (j₀ : ℤ) := by omega
    rw [← h6i, ← h18j] at hZ
    exact_mod_cast hZ
  have hb_dvd0 : b ∣ 6 - i₀ :=
    hcop.symm.dvd_of_dvd_mul_left ⟨18 - j₀, hrel0_nat.symm⟩
  rcases hb_dvd0 with ⟨k₀, hk₀⟩
  have hk₀_pos : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
    · rw [mul_zero] at hk₀; omega
    · exact hpos
  have hk₀_le3 : k₀ ≤ 3 := by
    have : 2 * k₀ ≤ b * k₀ := Nat.mul_le_mul_right k₀ hb2
    omega
  have hj₀_rel : 18 - j₀ = a * k₀ := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
    rw [hrel0_nat, hk₀]; ring
  have hi₁_le5 : i₁ ≤ 5 := hΔ'_xle5 i₁ j₁ hc1
  have hj₁_le15 : j₁ ≤ 15 := by
    by_contra hgt15
    have hjZ : (16 : ℤ) ≤ (j₁ : ℤ) := by omega
    have hiZ : (i₁ : ℤ) ≤ 5 := by omega
    have hrel : (b : ℤ) * ((j₁ : ℤ) - 15) = (a : ℤ) * ((i₁ : ℤ) - 5) := by
      linear_combination hw1_eq
    nlinarith [ha_posZ, hb2Z, hjZ, hiZ]
  have hrel1_nat : b * (15 - j₁) = a * (5 - i₁) := by
    have hZ : (b : ℤ) * (15 - (j₁ : ℤ)) = (a : ℤ) * (5 - (i₁ : ℤ)) := by
      linear_combination -hw1_eq
    have h5i : ((5 - i₁ : ℕ) : ℤ) = 5 - (i₁ : ℤ) := by omega
    have h15j : ((15 - j₁ : ℕ) : ℤ) = 15 - (j₁ : ℤ) := by omega
    rw [← h5i, ← h15j] at hZ
    exact_mod_cast hZ
  have hb_dvd1 : b ∣ 5 - i₁ :=
    hcop.symm.dvd_of_dvd_mul_left ⟨15 - j₁, hrel1_nat.symm⟩
  rcases hb_dvd1 with ⟨k₁, hk₁⟩
  have hk₁_le2 : k₁ ≤ 2 := by
    have : 2 * k₁ ≤ b * k₁ := Nat.mul_le_mul_right k₁ hb2
    omega
  have hj₁_rel : 15 - j₁ = a * k₁ := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
    rw [hrel1_nat, hk₁]; ring
  have hi_sum_pos : 1 ≤ i₀ + i₁ := by
    by_contra h0
    have hi00 : i₀ = 0 := by omega
    have hi10 : i₁ = 0 := by omega
    rw [hi00, Nat.sub_zero] at hk₀
    rw [hi10, Nat.sub_zero] at hk₁
    have hd1 : b ∣ 1 := by
      have h65 : 6 - 5 = 1 := rfl
      rw [← h65, hk₀, hk₁]
      exact ⟨k₀ - k₁, (Nat.mul_sub_left_distrib b k₀ k₁).symm⟩
    have : b ≤ 1 := Nat.le_of_dvd (by decide) hd1
    omega
  have hj_sum_pos : 1 ≤ j₀ + j₁ := by
    have : a * k₀ ≤ b * k₀ := Nat.mul_le_mul_right k₀ (by omega)
    omega
  have hLHS_ne : coeffXY (jacobianBracket P' Δ') (i₀ + i₁ - 1) (j₀ + j₁ - 1) ≠ 0 := by
    rw [coeffXY_jacobianBracket_extreme_min (ρ := -(a : ℤ)) (σ := (b : ℤ))
      (W_A := 6 * (3 * (b : ℤ) - (a : ℤ))) (W_B := 5 * (3 * (b : ℤ) - (a : ℤ)))
      (by omega) hi_sum_pos hj_sum_pos hw0_eq hw1_eq hP_w hΔ_w
      (fun i j hij hw => hi0_min i j hij (by rw [hw, hw0_eq]))
      (fun i j hij hw => hi1_min i j hij (by rw [hw, hw1_eq]))]
    have hdetZ : (i₀ : ℤ) * (j₁ : ℤ) - (j₀ : ℤ) * (i₁ : ℤ) ≠ 0 := by
      have hi₀Z : (i₀ : ℤ) = 6 - (b : ℤ) * (k₀ : ℤ) := by
        have h1 : (6 : ℤ) - (i₀ : ℤ) = ((6 - i₀ : ℕ) : ℤ) := by omega
        have h2 : ((6 - i₀ : ℕ) : ℤ) = (b : ℤ) * (k₀ : ℤ) := by exact_mod_cast hk₀
        linarith
      have hj₀Z : (j₀ : ℤ) = 18 - (a : ℤ) * (k₀ : ℤ) := by
        have h1 : (18 : ℤ) - (j₀ : ℤ) = ((18 - j₀ : ℕ) : ℤ) := by omega
        have h2 : ((18 - j₀ : ℕ) : ℤ) = (a : ℤ) * (k₀ : ℤ) := by exact_mod_cast hj₀_rel
        linarith
      have hi₁Z : (i₁ : ℤ) = 5 - (b : ℤ) * (k₁ : ℤ) := by
        have h1 : (5 : ℤ) - (i₁ : ℤ) = ((5 - i₁ : ℕ) : ℤ) := by omega
        have h2 : ((5 - i₁ : ℕ) : ℤ) = (b : ℤ) * (k₁ : ℤ) := by exact_mod_cast hk₁
        linarith
      have hj₁Z : (j₁ : ℤ) = 15 - (a : ℤ) * (k₁ : ℤ) := by
        have h1 : (15 : ℤ) - (j₁ : ℤ) = ((15 - j₁ : ℕ) : ℤ) := by omega
        have h2 : ((15 - j₁ : ℕ) : ℤ) = (a : ℤ) * (k₁ : ℤ) := by exact_mod_cast hj₁_rel
        linarith
      rw [hi₀Z, hj₀Z, hi₁Z, hj₁Z]
      have hfac : (6 - (b : ℤ) * (k₀ : ℤ)) * (15 - (a : ℤ) * (k₁ : ℤ)) -
          (18 - (a : ℤ) * (k₀ : ℤ)) * (5 - (b : ℤ) * (k₁ : ℤ)) =
          (3 * (b : ℤ) - (a : ℤ)) * (6 * (k₁ : ℤ) - 5 * (k₀ : ℤ)) := by ring
      rw [hfac]
      exact mul_ne_zero (by omega) (by omega)
    have hdetK : ((i₀ : K) * (j₁ : K) - (j₀ : K) * (i₁ : K)) ≠ 0 := by
      exact_mod_cast hdetZ
    exact mul_ne_zero (mul_ne_zero hdetK hc0) hc1
  have hRHS0 := case927_rhs_weight_zero cn μ (m := i₀ + i₁ - 1) (n := j₀ + j₁ - 1)
    ha_pos hab_lt hQ_w (by
      have hmZ : ((i₀ + i₁ - 1 : ℕ) : ℤ) = (i₀ : ℤ) + (i₁ : ℤ) - 1 := by omega
      have hnZ : ((j₀ + j₁ - 1 : ℕ) : ℤ) = (j₀ : ℤ) + (j₁ : ℤ) - 1 := by omega
      rw [hmZ, hnZ]
      have hexp : -(a : ℤ) * ((i₀ : ℤ) + (i₁ : ℤ) - 1) +
          (b : ℤ) * ((j₀ : ℤ) + (j₁ : ℤ) - 1) =
          (-(a : ℤ) * (i₀ : ℤ) + (b : ℤ) * (j₀ : ℤ)) +
          (-(a : ℤ) * (i₁ : ℤ) + (b : ℤ) * (j₁ : ℤ)) + ((a : ℤ) - (b : ℤ)) := by ring
      rw [hexp, hw0_eq, hw1_eq]
      linarith [hab_ltZ, hb2Z])
  rw [hBr_PΔ'] at hLHS_ne
  exact hLHS_ne hRHS0

private theorem case927_steepest_Q_zero {K : Type*} [Field K] [CharZero K]
    {P' Q' : MvPolynomial (Fin 2) K} {cn μ : K}
    (hQ'_supp : SupportedIn inCase927PolygonQ Q')
    (hP'_618 : coeffXY P' 6 18 = 1)
    (hQ'_927 : coeffXY Q' 9 27 = 1)
    (hBr_PQ' : jacobianBracket P' Q' =
      MvPolynomial.C cn * MvPolynomial.X 0 + liftY (Polynomial.C (cn * μ)))
    {a b : ℕ} (_ha_pos : 1 ≤ a) (hab_lt : a < b)
    (hP_w : ∀ i j, coeffXY P' i j ≠ 0 →
      -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) ≤ 6 * (3 * (b : ℤ) - (a : ℤ)))
    (hQ_w : ∀ i j, coeffXY Q' i j ≠ 0 →
      -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) ≤ 9 * (3 * (b : ℤ) - (a : ℤ)))
    (hP_uniq6 : ∀ i j, coeffXY P' i j ≠ 0 →
      -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) = 6 * (3 * (b : ℤ) - (a : ℤ)) → 6 ≤ i)
    {i_t j_t : ℕ} (hi_t : i_t < 9)
    (hwt_eq : -(a : ℤ) * (i_t : ℤ) + (b : ℤ) * (j_t : ℤ) = 9 * (3 * (b : ℤ) - (a : ℤ))) :
    coeffXY Q' i_t j_t = 0 := by
  have hb2Z : (2 : ℤ) ≤ (b : ℤ) := by omega
  have hab_ltZ : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab_lt
  by_contra hne_t
  have hQ'_ne : Q' ≠ 0 := fun h0 => hne_t (by
    rw [← coeff_coeff_toPolyX, h0, map_zero, Polynomial.coeff_zero, Polynomial.coeff_zero])
  obtain ⟨i₁, j₁, hc1, hw1_le, hi1_min⟩ :=
    exists_extreme_min_x hQ'_ne
      (fun i j h => by
        have hm := hQ'_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr h)
        simp only [inCase927PolygonQ, xyExp_zero] at hm; omega)
      (-(a : ℤ)) (b : ℤ)
  have hw1_eq : -(a : ℤ) * (i₁ : ℤ) + (b : ℤ) * (j₁ : ℤ) =
      9 * (3 * (b : ℤ) - (a : ℤ)) :=
    le_antisymm (hQ_w i₁ j₁ hc1) (by
      have hw927 := hw1_le 9 27 (by rw [hQ'_927]; exact one_ne_zero)
      have hring : -(a : ℤ) * ((9 : ℕ) : ℤ) + (b : ℤ) * ((27 : ℕ) : ℤ) =
          9 * (3 * (b : ℤ) - (a : ℤ)) := by push_cast; ring
      linarith)
  have hi₁_lt9 : i₁ < 9 :=
    lt_of_le_of_lt (hi1_min i_t j_t hne_t (by rw [hwt_eq, hw1_eq])) hi_t
  have hLHS_ne : coeffXY (jacobianBracket P' Q') (6 + i₁ - 1) (18 + j₁ - 1) ≠ 0 := by
    rw [coeffXY_jacobianBracket_extreme_min (ρ := -(a : ℤ)) (σ := (b : ℤ))
      (W_A := 6 * (3 * (b : ℤ) - (a : ℤ))) (W_B := 9 * (3 * (b : ℤ) - (a : ℤ)))
      (by omega) (by omega) (by omega) (by push_cast; ring) hw1_eq hP_w hQ_w
      hP_uniq6 (fun i j hij hw => hi1_min i j hij (by rw [hw, hw1_eq]))]
    rw [hP'_618, mul_one]
    have hj₁_gt3i : 3 * (i₁ : ℤ) < (j₁ : ℤ) := by
      have hiZ : (i₁ : ℤ) ≤ 8 := by omega
      have hrel : (b : ℤ) * ((j₁ : ℤ) - 3 * (i₁ : ℤ)) =
          (9 - (i₁ : ℤ)) * (3 * (b : ℤ) - (a : ℤ)) := by
        linear_combination hw1_eq
      nlinarith [hiZ, hab_ltZ, hb2Z]
    have hdetZ : (6 : ℤ) * (j₁ : ℤ) - 18 * (i₁ : ℤ) ≠ 0 := by omega
    have hdetK : ((6 : K) * (j₁ : K) - (18 : K) * (i₁ : K)) ≠ 0 := by exact_mod_cast hdetZ
    exact mul_ne_zero hdetK hc1
  have hRHS_PQ0 :
      coeffXY (MvPolynomial.C cn * MvPolynomial.X 0 + liftY (Polynomial.C (cn * μ)))
        (6 + i₁ - 1) (18 + j₁ - 1) = 0 := by
    rw [← coeff_coeff_toPolyX, coeff_toPolyX_linear_eq_zero _ _ (by omega),
      Polynomial.coeff_zero]
  rw [hBr_PQ'] at hLHS_ne
  exact hLHS_ne hRHS_PQ0

private theorem case927_steepest_face_reduction {K : Type*} [Field K] [CharZero K]
    {P' Q' Δ' : MvPolynomial (Fin 2) K} {cn μ : K} (hcn : cn ≠ 0)
    (hP'_supp : SupportedIn inCase927PolygonP P')
    (hQ'_supp : SupportedIn inCase927PolygonQ Q')
    (hP'_616 : coeffXY P' 6 16 = 1)
    (hP'_618 : coeffXY P' 6 18 = 1)
    (hQ'_927 : coeffXY Q' 9 27 = 1)
    (hΔ'_515 : coeffXY Δ' 5 15 ≠ 0)
    (hΔ'_5_yle15 : ∀ j > 15, coeffXY Δ' 5 j = 0)
    (hΔ'_xle5 : ∀ i j, coeffXY Δ' i j ≠ 0 → i ≤ 5)
    (hP'_top18 : (toPolyX (swapPoly P')).coeff 18 = Polynomial.X ^ 6)
    (hQ'_top27 : (toPolyX (swapPoly Q')).coeff 27 = Polynomial.X ^ 9)
    (hBr_PQ' : jacobianBracket P' Q' =
      MvPolynomial.C cn * MvPolynomial.X 0 + liftY (Polynomial.C (cn * μ)))
    (hBr_PΔ' : jacobianBracket P' Δ' =
      2 * Q' * (MvPolynomial.C cn * (MvPolynomial.X 0 + MvPolynomial.C μ))) :
    False := by
  have hdiv6 : ∀ i < 6, (2520 / (6 - i)) * (6 - i) = 2520 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hdiv9 : ∀ i < 9, (2520 / (9 - i)) * (9 - i) = 2520 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsteepest : ∀ s : ℕ, s < 2520 →
      (∀ i < 6, ∀ j ≤ 18, (2520 / (6 - i)) * (18 - j) = s → coeffXY P' i j = 0) ∧
      (∀ i < 9, ∀ j ≤ 27, (2520 / (9 - i)) * (27 - j) = s → coeffXY Q' i j = 0) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs_lt
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨fun i hi j hj hmul => ?_, fun i hi j hj hmul => ?_⟩
        · have hpos : 0 < 2520 / (6 - i) := by
            have hd := hdiv6 i hi
            by_contra h0
            rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hd; omega
          have hj18 : j = 18 := by
            rcases Nat.mul_eq_zero.mp hmul with h1 | h2 <;> omega
          subst hj18
          rw [← coeffXY_swapPoly, ← coeff_coeff_toPolyX, hP'_top18, Polynomial.coeff_X_pow]
          have : ¬ (i = 6) := by omega
          simp [this]
        · have hpos : 0 < 2520 / (9 - i) := by
            have hd := hdiv9 i hi
            by_contra h0
            rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hd; omega
          have hj27 : j = 27 := by
            rcases Nat.mul_eq_zero.mp hmul with h1 | h2 <;> omega
          subst hj27
          rw [← coeffXY_swapPoly, ← coeff_coeff_toPolyX, hQ'_top27, Polynomial.coeff_X_pow]
          have : ¬ (i = 9) := by omega
          simp [this]
      · have hs_pos : 1 ≤ s := by omega
        let g0 : ℕ := Nat.gcd s 2520
        have hg_pos : 0 < g0 := Nat.gcd_pos_of_pos_left 2520 (by omega)
        have hcop : Nat.Coprime (s / g0) (2520 / g0) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hag : (s / g0) * g0 = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s 2520)
        have hbg : (2520 / g0) * g0 = 2520 := Nat.div_mul_cancel (Nat.gcd_dvd_right s 2520)
        generalize ha_def : s / g0 = a at hag hcop
        generalize hb_def : 2520 / g0 = b at hbg hcop
        generalize hg_def : g0 = g at hg_pos hag hbg
        clear ha_def hb_def hg_def g0
        have ha_pos : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with rfl | hpos
          · rw [zero_mul] at hag; omega
          · exact hpos
        have hab_lt : a < b := by
          by_contra hge
          have : b * g ≤ a * g := Nat.mul_le_mul_right g (by omega)
          omega
        have hb2Z : (2 : ℤ) ≤ (b : ℤ) := by omega
        have hP_w : ∀ i j, coeffXY P' i j ≠ 0 →
            -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) ≤ 6 * (3 * (b : ℤ) - (a : ℤ)) := by
          intro i j hij
          have hm := hP'_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
          simp only [inCase927PolygonP, xyExp_zero, xyExp_one] at hm
          by_cases hi6 : i = 6
          · subst hi6
            have hj18 : (j : ℤ) ≤ 18 := by exact_mod_cast hm.2.1
            have hring : 6 * (3 * (b : ℤ) - (a : ℤ)) - (-(a : ℤ) * ((6 : ℕ) : ℤ) + (b : ℤ) * (j : ℤ)) =
                (b : ℤ) * (18 - (j : ℤ)) := by push_cast; ring
            nlinarith [hb2Z, hj18]
          · have hi_lt : i < 6 := by omega
            have hge_s : s ≤ (2520 / (6 - i)) * (18 - j) := by
              by_contra hlt_s
              exact hij ((ih _ (by omega) (by omega)).1 i hi_lt j hm.2.1 rfl)
            have hmul1 : s * (6 - i) ≤ 2520 * (18 - j) := by
              calc s * (6 - i) ≤ ((2520 / (6 - i)) * (18 - j)) * (6 - i) :=
                    Nat.mul_le_mul_right (6 - i) hge_s
                _ = ((2520 / (6 - i)) * (6 - i)) * (18 - j) := by ring
                _ = 2520 * (18 - j) := by rw [hdiv6 i hi_lt]
            rw [← hag, ← hbg] at hmul1
            have hmul2 : a * (6 - i) ≤ b * (18 - j) := by
              apply Nat.le_of_mul_le_mul_right _ hg_pos
              calc (a * (6 - i)) * g = (a * g) * (6 - i) := by ring
                _ ≤ (b * g) * (18 - j) := hmul1
                _ = (b * (18 - j)) * g := by ring
            have hZ : (a : ℤ) * (6 - (i : ℤ)) ≤ (b : ℤ) * (18 - (j : ℤ)) := by
              have h6i : ((6 - i : ℕ) : ℤ) = 6 - (i : ℤ) := by omega
              have h18j : ((18 - j : ℕ) : ℤ) = 18 - (j : ℤ) := by omega
              rw [← h6i, ← h18j]; exact_mod_cast hmul2
            have hring : 6 * (3 * (b : ℤ) - (a : ℤ)) - (-(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ)) =
                (b : ℤ) * (18 - (j : ℤ)) - (a : ℤ) * (6 - (i : ℤ)) := by ring
            linarith
        have hQ_w : ∀ i j, coeffXY Q' i j ≠ 0 →
            -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) ≤ 9 * (3 * (b : ℤ) - (a : ℤ)) := by
          intro i j hij
          have hm := hQ'_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
          simp only [inCase927PolygonQ, xyExp_zero, xyExp_one] at hm
          by_cases hi9 : i = 9
          · subst hi9
            have hj27 : (j : ℤ) ≤ 27 := by exact_mod_cast hm.2.1
            have hring : 9 * (3 * (b : ℤ) - (a : ℤ)) - (-(a : ℤ) * ((9 : ℕ) : ℤ) + (b : ℤ) * (j : ℤ)) =
                (b : ℤ) * (27 - (j : ℤ)) := by push_cast; ring
            nlinarith [hb2Z, hj27]
          · have hi_lt : i < 9 := by omega
            have hge_s : s ≤ (2520 / (9 - i)) * (27 - j) := by
              by_contra hlt_s
              exact hij ((ih _ (by omega) (by omega)).2 i hi_lt j hm.2.1 rfl)
            have hmul1 : s * (9 - i) ≤ 2520 * (27 - j) := by
              calc s * (9 - i) ≤ ((2520 / (9 - i)) * (27 - j)) * (9 - i) :=
                    Nat.mul_le_mul_right (9 - i) hge_s
                _ = ((2520 / (9 - i)) * (9 - i)) * (27 - j) := by ring
                _ = 2520 * (27 - j) := by rw [hdiv9 i hi_lt]
            rw [← hag, ← hbg] at hmul1
            have hmul2 : a * (9 - i) ≤ b * (27 - j) := by
              apply Nat.le_of_mul_le_mul_right _ hg_pos
              calc (a * (9 - i)) * g = (a * g) * (9 - i) := by ring
                _ ≤ (b * g) * (27 - j) := hmul1
                _ = (b * (27 - j)) * g := by ring
            have hZ : (a : ℤ) * (9 - (i : ℤ)) ≤ (b : ℤ) * (27 - (j : ℤ)) := by
              have h9i : ((9 - i : ℕ) : ℤ) = 9 - (i : ℤ) := by omega
              have h27j : ((27 - j : ℕ) : ℤ) = 27 - (j : ℤ) := by omega
              rw [← h9i, ← h27j]; exact_mod_cast hmul2
            have hring : 9 * (3 * (b : ℤ) - (a : ℤ)) - (-(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ)) =
                (b : ℤ) * (27 - (j : ℤ)) - (a : ℤ) * (9 - (i : ℤ)) := by ring
            linarith
        have hP_slope : ∀ i < 6, ∀ j ≤ 18, (2520 / (6 - i)) * (18 - j) = s →
            coeffXY P' i j = 0 := by
          intro i_t hi_t j_t hj_t hs_eq
          have hwt_eq : -(a : ℤ) * (i_t : ℤ) + (b : ℤ) * (j_t : ℤ) =
              6 * (3 * (b : ℤ) - (a : ℤ)) := by
            have hm1 : s * (6 - i_t) = 2520 * (18 - j_t) := by
              rw [← hs_eq]
              calc ((2520 / (6 - i_t)) * (18 - j_t)) * (6 - i_t)
                  = ((2520 / (6 - i_t)) * (6 - i_t)) * (18 - j_t) := by ring
                _ = 2520 * (18 - j_t) := by rw [hdiv6 i_t hi_t]
            rw [← hag, ← hbg] at hm1
            have hm2 : a * (6 - i_t) = b * (18 - j_t) := by
              apply Nat.eq_of_mul_eq_mul_right hg_pos
              calc (a * (6 - i_t)) * g = (a * g) * (6 - i_t) := by ring
                _ = (b * g) * (18 - j_t) := hm1
                _ = (b * (18 - j_t)) * g := by ring
            have hZ : (a : ℤ) * (6 - (i_t : ℤ)) = (b : ℤ) * (18 - (j_t : ℤ)) := by
              have h6i : ((6 - i_t : ℕ) : ℤ) = 6 - (i_t : ℤ) := by omega
              have h18j : ((18 - j_t : ℕ) : ℤ) = 18 - (j_t : ℤ) := by omega
              rw [← h6i, ← h18j]; exact_mod_cast hm2
            linear_combination hZ
          exact case927_steepest_P_zero hP'_supp hP'_618 hΔ'_515 hΔ'_5_yle15 hΔ'_xle5
            hBr_PΔ' ha_pos hab_lt hcop hP_w hQ_w hi_t hwt_eq
        refine ⟨hP_slope, fun i_t hi_t j_t hj_t hs_eq => ?_⟩
        have hwt_eq : -(a : ℤ) * (i_t : ℤ) + (b : ℤ) * (j_t : ℤ) =
            9 * (3 * (b : ℤ) - (a : ℤ)) := by
          have hm1 : s * (9 - i_t) = 2520 * (27 - j_t) := by
            rw [← hs_eq]
            calc ((2520 / (9 - i_t)) * (27 - j_t)) * (9 - i_t)
                = ((2520 / (9 - i_t)) * (9 - i_t)) * (27 - j_t) := by ring
              _ = 2520 * (27 - j_t) := by rw [hdiv9 i_t hi_t]
          rw [← hag, ← hbg] at hm1
          have hm2 : a * (9 - i_t) = b * (27 - j_t) := by
            apply Nat.eq_of_mul_eq_mul_right hg_pos
            calc (a * (9 - i_t)) * g = (a * g) * (9 - i_t) := by ring
              _ = (b * g) * (27 - j_t) := hm1
              _ = (b * (27 - j_t)) * g := by ring
          have hZ : (a : ℤ) * (9 - (i_t : ℤ)) = (b : ℤ) * (27 - (j_t : ℤ)) := by
            have h9i : ((9 - i_t : ℕ) : ℤ) = 9 - (i_t : ℤ) := by omega
            have h27j : ((27 - j_t : ℕ) : ℤ) = 27 - (j_t : ℤ) := by omega
            rw [← h9i, ← h27j]; exact_mod_cast hm2
          linear_combination hZ
        have hP_uniq6 : ∀ i j, coeffXY P' i j ≠ 0 →
            -(a : ℤ) * (i : ℤ) + (b : ℤ) * (j : ℤ) = 6 * (3 * (b : ℤ) - (a : ℤ)) →
            6 ≤ i := by
          intro i j hij hw
          have hm := hP'_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hij)
          simp only [inCase927PolygonP, xyExp_zero, xyExp_one] at hm
          by_contra hlt6
          have hi_lt : i < 6 := by omega
          have hZ : (b : ℤ) * (18 - (j : ℤ)) = (a : ℤ) * (6 - (i : ℤ)) := by
            linear_combination -hw
          have hnat : b * (18 - j) = a * (6 - i) := by
            have h6i : ((6 - i : ℕ) : ℤ) = 6 - (i : ℤ) := by omega
            have h18j : ((18 - j : ℕ) : ℤ) = 18 - (j : ℤ) := by omega
            rw [← h6i, ← h18j] at hZ; exact_mod_cast hZ
          have hslope : (2520 / (6 - i)) * (18 - j) = s := by
            apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < 6 - i)
            calc ((2520 / (6 - i)) * (18 - j)) * (6 - i)
                = ((2520 / (6 - i)) * (6 - i)) * (18 - j) := by ring
              _ = 2520 * (18 - j) := by rw [hdiv6 i hi_lt]
              _ = (b * (18 - j)) * g := by rw [← hbg]; ring
              _ = (a * g) * (6 - i) := by rw [hnat]; ring
              _ = s * (6 - i) := by rw [hag]
          exact hij (hP_slope i hi_lt j hm.2.1 hslope)
        exact case927_steepest_Q_zero hQ'_supp hP'_618 hQ'_927 hBr_PQ'
          ha_pos hab_lt hP_w hQ_w hP_uniq6 hi_t hwt_eq
  have hP'_s5 : SupportedIn inSectionFivePolygonP P' := by
    intro d hd
    obtain ⟨hi6, hj18, hlow⟩ := hP'_supp d hd
    refine ⟨hi6, hlow, ?_⟩
    by_cases heq6 : d 0 = 6
    · omega
    · have hi_lt : d 0 < 6 := by omega
      have hcd : coeffXY P' (d 0) (d 1) ≠ 0 := by
        unfold coeffXY
        have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
        rw [this]; exact MvPolynomial.mem_support_iff.mp hd
      have hge2520 : 2520 ≤ (2520 / (6 - d 0)) * (18 - d 1) := by
        by_contra hlt
        exact hcd ((hsteepest _ (by omega)).1 (d 0) hi_lt (d 1) hj18 rfl)
      have hmul : 2520 * (6 - d 0) ≤ 2520 * (18 - d 1) := by
        calc 2520 * (6 - d 0) ≤ ((2520 / (6 - d 0)) * (18 - d 1)) * (6 - d 0) :=
              Nat.mul_le_mul_right (6 - d 0) hge2520
          _ = ((2520 / (6 - d 0)) * (6 - d 0)) * (18 - d 1) := by ring
          _ = 2520 * (18 - d 1) := by rw [hdiv6 (d 0) hi_lt]
      omega
  have hQ'_s5 : SupportedIn inSectionFivePolygonQ Q' := by
    intro d hd
    obtain ⟨hi9, hj27, hlow⟩ := hQ'_supp d hd
    refine ⟨hi9, hlow, ?_⟩
    by_cases heq9 : d 0 = 9
    · omega
    · have hi_lt : d 0 < 9 := by omega
      have hcd : coeffXY Q' (d 0) (d 1) ≠ 0 := by
        unfold coeffXY
        have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
        rw [this]; exact MvPolynomial.mem_support_iff.mp hd
      have hge2520 : 2520 ≤ (2520 / (9 - d 0)) * (27 - d 1) := by
        by_contra hlt
        exact hcd ((hsteepest _ (by omega)).2 (d 0) hi_lt (d 1) hj27 rfl)
      have hmul : 2520 * (9 - d 0) ≤ 2520 * (27 - d 1) := by
        calc 2520 * (9 - d 0) ≤ ((2520 / (9 - d 0)) * (27 - d 1)) * (9 - d 0) :=
              Nat.mul_le_mul_right (9 - d 0) hge2520
          _ = ((2520 / (9 - d 0)) * (9 - d 0)) * (27 - d 1) := by ring
          _ = 2520 * (27 - d 1) := by rw [hdiv9 (d 0) hi_lt]
      omega
  exact not_exists_sectionFive_shifted_pair
    ⟨P', Q', cn, Polynomial.C (cn * μ), hcn, hP'_s5, hQ'_s5,
      by rw [hP'_616]; exact one_ne_zero,
      by rw [hP'_618]; exact one_ne_zero,
      ⟨27, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by rw [hQ'_927]; exact one_ne_zero⟩,
      hBr_PQ'⟩

/-- **Unconditional two-corner GGHV Corollary 5.7 (`arXiv:2204.14178`, Section 5, Corollary 5.7)**:
over every characteristic-zero field `K`, there exist no bivariate polynomials `P, Q ∈ K[x, y]` and
nonzero scalar `κ ∈ K` satisfying `SupportedIn inCase927PolygonP P`,
`SupportedIn inCase927PolygonQ Q`, `coeffXY P 6 16 ≠ 0`, `coeffXY P 6 18 ≠ 0`, and
`jacobianBracket P Q = C κ * X 0`. -/
theorem not_exists_case927_twoCorner_counterexample {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧
        SupportedIn inCase927PolygonP P ∧
        SupportedIn inCase927PolygonQ Q ∧
        coeffXY P 6 16 ≠ 0 ∧
        coeffXY P 6 18 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 := by
  rintro ⟨P, Q, κ, hκ, hPsupp, hQsupp, h616, h618, hBr⟩
  have hPx : ∀ d ∈ P.support, d 0 ≤ 6 := fun d hd => (hPsupp d hd).1
  have hP6 : ∀ j, coeffXY P 6 j ≠ 0 → 16 ≤ j ∧ j ≤ 18 := by
    intro j hj
    have hm := hPsupp (xyExp 6 j) (MvPolynomial.mem_support_iff.mpr hj)
    simp only [inCase927PolygonP, xyExp_zero, xyExp_one] at hm
    omega
  have hQx : ∀ d ∈ Q.support, d 0 ≤ 9 := fun d hd => (hQsupp d hd).1
  have hQ9 : ∀ j, coeffXY Q 9 j ≠ 0 → 24 ≤ j ∧ j ≤ 27 := by
    intro j hj
    have hm := hQsupp (xyExp 9 j) (MvPolynomial.mem_support_iff.mpr hj)
    simp only [inCase927PolygonQ, xyExp_zero, xyExp_one] at hm
    omega
  have hBr0 : jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 + liftY 0 := by
    rw [map_zero, add_zero]; exact hBr
  have hQ9_ne := exists_Q9_ne_zero_of_P6_corners hκ hPx hP6 h616 h618 hQx hQ9 hBr0
  obtain ⟨α, M_P, M_Q, cn, gn, _, _, _, hcn, hPn_iff, hQn_iff, hPn6, hQn9, hBr_n⟩ :=
    sectionFive_rightEdge_normalization hκ hPx hP6 h616 h618 hQx hQ9 hQ9_ne hBr0
  let Pn := MvPolynomial.C M_P * scaleY α P
  let Qn := MvPolynomial.C M_Q * scaleY α Q
  have hgn0 : gn = 0 := by
    have hc0 := congrArg (fun R => (toPolyX R).coeff 0) hBr_n
    have hLHS0 : (toPolyX (jacobianBracket Pn Qn)).coeff 0 = 0 := by
      dsimp only [Pn, Qn]
      rw [jacobianBracket_C_mul_scaleY, hBr, (scaleY α).map_mul, scaleY_C, scaleY_X_zero]
      simp only [map_mul, toPolyX_C, toPolyX_X_zero, Polynomial.mul_coeff_zero,
        Polynomial.coeff_X_zero, mul_zero]
    have hRHS0 : (toPolyX (MvPolynomial.C cn * MvPolynomial.X 0 + liftY gn)).coeff 0 = gn := by
      rw [map_add, map_mul, toPolyX_C, toPolyX_X_zero, toPolyX_liftY,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        zero_add, Polynomial.coeff_C_zero]
    rw [hLHS0, hRHS0] at hc0
    exact hc0.symm
  rw [hgn0] at hBr_n
  have hPn_supp : SupportedIn inCase927PolygonP Pn := by
    intro d hd
    have hcd : coeffXY Pn (d 0) (d 1) ≠ 0 := by
      unfold coeffXY
      have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
      rw [this]; exact MvPolynomial.mem_support_iff.mp hd
    have hPcd := (hPn_iff (d 0) (d 1)).mp hcd
    have hm := hPsupp (xyExp (d 0) (d 1)) (MvPolynomial.mem_support_iff.mpr hPcd)
    simpa only [xyExp_zero, xyExp_one] using hm
  have hQn_supp : SupportedIn inCase927PolygonQ Qn := by
    intro d hd
    have hcd : coeffXY Qn (d 0) (d 1) ≠ 0 := by
      unfold coeffXY
      have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
      rw [this]; exact MvPolynomial.mem_support_iff.mp hd
    have hQcd := (hQn_iff (d 0) (d 1)).mp hcd
    have hm := hQsupp (xyExp (d 0) (d 1)) (MvPolynomial.mem_support_iff.mpr hQcd)
    simpa only [xyExp_zero, xyExp_one] using hm
  have hPn_hi : ∀ i, 6 < i → (toPolyX Pn).coeff i = 0 :=
    fun _ hi => coeff_toPolyX_eq_zero_of_gt (fun d hd => (hPn_supp d hd).1) hi
  have hQn_hi : ∀ i, 9 < i → (toPolyX Qn).coeff i = 0 :=
    fun _ hi => coeff_toPolyX_eq_zero_of_gt (fun d hd => (hQn_supp d hd).1) hi
  dsimp only [Pn] at hPn_supp hPn_hi
  dsimp only [Qn] at hQn_supp hQn_hi
  generalize hPn_def : MvPolynomial.C M_P * scaleY α P = Pn_op at hPn6 hBr_n hPn_supp hPn_hi
  generalize hQn_def : MvPolynomial.C M_Q * scaleY α Q = Qn_op at hQn9 hBr_n hQn_supp hQn_hi
  clear hPn_def hQn_def Pn Qn hPn_iff hQn_iff
  obtain ⟨β_P, α_2, α_0, lam, hP₁_hi, hP₁_6, _, hQ₂_hi, hQ₂_9, _, hΔ_hi, hΔ_5, hBr_12, hBr_1Δ⟩ :=
    sectionFive_delta_cascade hPn_hi hPn6 hQn_hi hQn9 hBr_n
  have hP₁_supp : SupportedIn inCase927PolygonP (Pn_op + MvPolynomial.C β_P) := by
    intro d hd
    by_cases hd0 : d 0 = 0 ∧ d 1 = 0
    · unfold inCase927PolygonP; omega
    · have hcd : coeffXY (Pn_op + MvPolynomial.C β_P) (d 0) (d 1) ≠ 0 := by
        unfold coeffXY
        have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
        rw [this]; exact MvPolynomial.mem_support_iff.mp hd
      have hPn_cd : coeffXY Pn_op (d 0) (d 1) ≠ 0 := by
        rw [← coeff_coeff_toPolyX] at hcd
        simp only [map_add, toPolyX_C, Polynomial.coeff_add, coeff_coeff_toPolyX] at hcd
        by_cases hi0 : d 0 = 0
        · have hj0 : ¬ (d 1 = 0) := fun h => hd0 ⟨hi0, h⟩
          simp only [Polynomial.coeff_C, hi0, ↓reduceIte, hj0, add_zero] at hcd
          rwa [hi0]
        · simp only [Polynomial.coeff_C, hi0, ↓reduceIte, Polynomial.coeff_zero, add_zero] at hcd
          exact hcd
      have hm := hPn_supp (xyExp (d 0) (d 1)) (MvPolynomial.mem_support_iff.mpr hPn_cd)
      simpa only [xyExp_zero, xyExp_one] using hm
  have hQ₂_supp : SupportedIn inCase927PolygonQ
      (Qn_op - MvPolynomial.C α_2 * Pn_op - MvPolynomial.C α_0) := by
    intro d hd
    by_cases hd0 : d 0 = 0 ∧ d 1 = 0
    · unfold inCase927PolygonQ; omega
    · have hcd : coeffXY (Qn_op - MvPolynomial.C α_2 * Pn_op - MvPolynomial.C α_0)
          (d 0) (d 1) ≠ 0 := by
        unfold coeffXY
        have : xyExp (d 0) (d 1) = d := by apply Finsupp.ext; intro k; fin_cases k <;> simp
        rw [this]; exact MvPolynomial.mem_support_iff.mp hd
      have hdiff : coeffXY Qn_op (d 0) (d 1) - α_2 * coeffXY Pn_op (d 0) (d 1) ≠ 0 := by
        rw [← coeff_coeff_toPolyX] at hcd
        simp only [map_sub, toPolyX.map_mul, toPolyX_C, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, coeff_coeff_toPolyX] at hcd
        by_cases hi0 : d 0 = 0
        · have hj0 : ¬ (d 1 = 0) := fun h => hd0 ⟨hi0, h⟩
          simp only [Polynomial.coeff_C, hi0, ↓reduceIte, hj0, sub_zero] at hcd
          rwa [hi0]
        · simp only [Polynomial.coeff_C, hi0, ↓reduceIte, Polynomial.coeff_zero, sub_zero] at hcd
          exact hcd
      by_cases hQn_c : coeffXY Qn_op (d 0) (d 1) ≠ 0
      · have hm := hQn_supp (xyExp (d 0) (d 1)) (MvPolynomial.mem_support_iff.mpr hQn_c)
        simpa only [xyExp_zero, xyExp_one] using hm
      · push Not at hQn_c
        rw [hQn_c, zero_sub, neg_ne_zero] at hdiff
        have hPn_c := right_ne_zero_of_mul hdiff
        have hm := hPn_supp (xyExp (d 0) (d 1)) (MvPolynomial.mem_support_iff.mpr hPn_c)
        simp only [xyExp_zero, xyExp_one] at hm
        exact inCase927PolygonP_subset_Q hm
  generalize hΔ_def : (Qn_op - MvPolynomial.C α_2 * Pn_op - MvPolynomial.C α_0) ^ 2 - (Pn_op + MvPolynomial.C β_P) ^ 3 - MvPolynomial.C (2 * lam) * (Pn_op + MvPolynomial.C β_P) = Δ at hΔ_hi hΔ_5 hBr_1Δ
  generalize hQ₂_def : Qn_op - MvPolynomial.C α_2 * Pn_op - MvPolynomial.C α_0 = Q₂ at hQ₂_hi hQ₂_9 hBr_12 hBr_1Δ hQ₂_supp
  generalize hP₁_def : Pn_op + MvPolynomial.C β_P = P₁ at hP₁_hi hP₁_6 hBr_12 hBr_1Δ hP₁_supp
  clear hΔ_def hQ₂_def hP₁_def
  rw [map_zero, add_zero] at hBr_12 hBr_1Δ
  have hP₁_618 : coeffXY P₁ 6 18 = 1 := by
    rw [← coeff_coeff_toPolyX, hP₁_6]
    unfold polyC3
    have : (Polynomial.X ^ 8 * (Polynomial.X + 1) : Polynomial K) ^ 2 =
        Polynomial.X ^ 18 + Polynomial.C 2 * Polynomial.X ^ 17 + Polynomial.X ^ 16 := by
      simp only [Polynomial.C_ofNat]; ring
    rw [this]; simp [Polynomial.coeff_X_pow]
  have hP₁_616 : coeffXY P₁ 6 16 = 1 := by
    rw [← coeff_coeff_toPolyX, hP₁_6]
    unfold polyC3
    have : (Polynomial.X ^ 8 * (Polynomial.X + 1) : Polynomial K) ^ 2 =
        Polynomial.X ^ 18 + Polynomial.C 2 * Polynomial.X ^ 17 + Polynomial.X ^ 16 := by
      simp only [Polynomial.C_ofNat]; ring
    rw [this]; simp [Polynomial.coeff_X_pow]
  have hQ₂_927 : coeffXY Q₂ 9 27 = 1 := by
    rw [← coeff_coeff_toPolyX, hQ₂_9]
    unfold polyC3
    have : (Polynomial.X ^ 8 * (Polynomial.X + 1) : Polynomial K) ^ 3 =
        Polynomial.X ^ 27 + Polynomial.C 3 * Polynomial.X ^ 26 +
          Polynomial.C 3 * Polynomial.X ^ 25 + Polynomial.X ^ 24 := by
      simp only [Polynomial.C_ofNat]; ring
    rw [this]; simp [Polynomial.coeff_X_pow]
  obtain ⟨hf1_15, hf1_hi⟩ := sectionFiveF1_coeff_15_and_hi (K := K)
  have hΔ_515 : coeffXY Δ 5 15 ≠ 0 := by
    rw [← coeff_coeff_toPolyX, hΔ_5, Polynomial.coeff_C_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hcn) hf1_15
  have hΔ_xle5 : ∀ i j, coeffXY Δ i j ≠ 0 → i ≤ 5 := by
    intro i j hij
    by_contra hgt
    rw [← coeff_coeff_toPolyX, hΔ_hi i (by omega), Polynomial.coeff_zero] at hij
    exact hij rfl
  have hΔ_5_yle15 : ∀ j > 15, coeffXY Δ 5 j = 0 := by
    intro j hj
    rw [← coeff_coeff_toPolyX, hΔ_5, Polynomial.coeff_C_mul, hf1_hi j hj, mul_zero]
  obtain ⟨μ, hA_pow⟩ :=
    case927_top_edge_sixth_power hP₁_supp hQ₂_supp hP₁_618 hΔ_515 hΔ_xle5 hΔ_5_yle15 hBr_1Δ
  have hP'_supp : SupportedIn inCase927PolygonP (shiftX μ P₁) :=
    supportedIn_case927P_shiftX μ hP₁_supp
  have hQ'_supp : SupportedIn inCase927PolygonQ (shiftX μ Q₂) :=
    supportedIn_case927Q_shiftX μ hQ₂_supp
  obtain ⟨hP'_hi, hP'_6⟩ := coeff_comp_X_add_C_top hP₁_hi (Polynomial.C μ)
  rw [← toPolyX_shiftX μ P₁, hP₁_6] at hP'_6
  rw [← toPolyX_shiftX μ P₁] at hP'_hi
  obtain ⟨hQ'_hi, hQ'_9⟩ := coeff_comp_X_add_C_top hQ₂_hi (Polynomial.C μ)
  rw [← toPolyX_shiftX μ Q₂, hQ₂_9] at hQ'_9
  rw [← toPolyX_shiftX μ Q₂] at hQ'_hi
  obtain ⟨hΔ'_hi, hΔ'_5⟩ := coeff_comp_X_add_C_top hΔ_hi (Polynomial.C μ)
  rw [← toPolyX_shiftX μ Δ, hΔ_5] at hΔ'_5
  rw [← toPolyX_shiftX μ Δ] at hΔ'_hi
  have hBr_PQ' : jacobianBracket (shiftX μ P₁) (shiftX μ Q₂) =
      MvPolynomial.C cn * MvPolynomial.X 0 + liftY (Polynomial.C (cn * μ)) := by
    rw [jacobianBracket_shiftX, hBr_12, map_mul, shiftX_C, shiftX_X_zero, liftY_C,
      MvPolynomial.C_mul]
    ring
  have hBr_PΔ' : jacobianBracket (shiftX μ P₁) (shiftX μ Δ) =
      2 * (shiftX μ Q₂) * (MvPolynomial.C cn * (MvPolynomial.X 0 + MvPolynomial.C μ)) := by
    rw [jacobianBracket_shiftX, hBr_1Δ, map_mul, map_mul, map_ofNat, map_mul, shiftX_C,
      shiftX_X_zero]
  have hP'_top18 : (toPolyX (swapPoly (shiftX μ P₁))).coeff 18 = Polynomial.X ^ 6 := by
    rw [coeff_toPolyX_swapPoly_shiftX, hA_pow, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    ring
  generalize hP'_def : shiftX μ P₁ = P' at hP'_supp hP'_hi hP'_6 hBr_PQ' hBr_PΔ' hP'_top18
  generalize hQ'_def : shiftX μ Q₂ = Q' at hQ'_supp hQ'_hi hQ'_9 hBr_PQ' hBr_PΔ'
  generalize hΔ'_def : shiftX μ Δ = Δ' at hΔ'_hi hΔ'_5 hBr_PΔ'
  clear hP'_def hQ'_def hΔ'_def
  have hP'_618 : coeffXY P' 6 18 = 1 := by
    rw [← coeff_coeff_toPolyX, hP'_6, ← hP₁_6, coeff_coeff_toPolyX]; exact hP₁_618
  have hP'_616 : coeffXY P' 6 16 = 1 := by
    rw [← coeff_coeff_toPolyX, hP'_6, ← hP₁_6, coeff_coeff_toPolyX]; exact hP₁_616
  have hQ'_927 : coeffXY Q' 9 27 = 1 := by
    rw [← coeff_coeff_toPolyX, hQ'_9, ← hQ₂_9, coeff_coeff_toPolyX]; exact hQ₂_927
  have hΔ'_515 : coeffXY Δ' 5 15 ≠ 0 := by
    rw [← coeff_coeff_toPolyX, hΔ'_5, Polynomial.coeff_C_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hcn) hf1_15
  have hΔ'_5_yle15 : ∀ j > 15, coeffXY Δ' 5 j = 0 := by
    intro j hj
    rw [← coeff_coeff_toPolyX, hΔ'_5, Polynomial.coeff_C_mul, hf1_hi j hj, mul_zero]
  have hΔ'_xle5 : ∀ i j, coeffXY Δ' i j ≠ 0 → i ≤ 5 := by
    intro i j hij; by_contra hgt
    rw [← coeff_coeff_toPolyX, hΔ'_hi i (by omega), Polynomial.coeff_zero] at hij
    exact hij rfl
  have hP'_yhi : ∀ j > 18, (toPolyX (swapPoly P')).coeff j = 0 := by
    intro j hj; ext i; rw [coeff_coeff_toPolyX, coeffXY_swapPoly, Polynomial.coeff_zero]
    by_contra hne
    have hm := hP'_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hne)
    simp only [inCase927PolygonP, xyExp_one] at hm; omega
  have hQ'_yhi : ∀ j > 27, (toPolyX (swapPoly Q')).coeff j = 0 := by
    intro j hj; ext i; rw [coeff_coeff_toPolyX, coeffXY_swapPoly, Polynomial.coeff_zero]
    by_contra hne
    have hm := hQ'_supp (xyExp i j) (MvPolynomial.mem_support_iff.mpr hne)
    simp only [inCase927PolygonQ, xyExp_one] at hm; omega
  have hQ'_top27 : (toPolyX (swapPoly Q')).coeff 27 = Polynomial.X ^ 9 := by
    let B' := (toPolyX (swapPoly Q')).coeff 27
    have hB'9 : B'.coeff 9 = 1 := by
      dsimp only [B']; rw [coeff_coeff_toPolyX, coeffXY_swapPoly]; exact hQ'_927
    have hB'_hi : ∀ k > 9, B'.coeff k = 0 := by
      intro k hk; dsimp only [B']; rw [coeff_coeff_toPolyX, coeffXY_swapPoly]
      by_contra hne
      have hm := hQ'_supp (xyExp k 27) (MvPolynomial.mem_support_iff.mpr hne)
      simp only [inCase927PolygonQ, xyExp_zero] at hm; omega
    have hsw : jacobianBracket (swapPoly P') (swapPoly Q') =
        -swapPoly (MvPolynomial.C cn * MvPolynomial.X 0 + liftY (Polynomial.C (cn * μ))) := by
      rw [jacobianBracket_swapPoly, hBr_PQ']
    have hc44 := congrArg (fun R => (toPolyX R).coeff (18 + 27 - 1)) hsw
    rw [coeff_top_toPolyX_jacobianBracket (by decide) hP'_yhi hQ'_yhi, hP'_top18] at hc44
    have hRHS44 :
        (toPolyX (-swapPoly (MvPolynomial.C cn * MvPolynomial.X 0 +
          liftY (Polynomial.C (cn * μ))))).coeff (18 + 27 - 1) = 0 := by
      rw [liftY_C]
      simp only [map_neg, map_add, map_mul, swapPoly_C, swapPoly_X_zero,
        toPolyX_C, toPolyX_X_one, Polynomial.coeff_neg, Polynomial.coeff_add]
      simp
    rw [hRHS44] at hc44
    exact eq_X_pow_nine_of_wronskian_X_pow_six hB'9 hB'_hi
      (by simpa only [Nat.cast_ofNat] using sub_eq_zero.mp hc44)
  exact case927_steepest_face_reduction hcn hP'_supp hQ'_supp hP'_616 hP'_618 hQ'_927
    hΔ'_515 hΔ'_5_yle15 hΔ'_xle5 hP'_top18 hQ'_top27 hBr_PQ' hBr_PΔ'

/-- **Unconditional exclusion of all three subcases of GGHV Proposition 4.2 (`Case (9, 24)` at
degree `(66, 99)`, `arXiv:2204.14178`, Proposition 4.2)**:
every normal-form subcase `(1)`, `(2)`, and `(3)` of `Case (9, 24)` is contained in
`inCase927PolygonP × inCase927PolygonQ` and hence has no characteristic-zero solution with
`p_{6, 16} ≠ 0`, `p_{6, 18} ≠ 0`, and `[P, Q] = κ x` (`κ ≠ 0`). -/
theorem not_exists_case924_subcases_counterexample {K : Type*} [Field K] [CharZero K] :
    (¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
      κ ≠ 0 ∧ SupportedIn inProp42Subcase1P P ∧ SupportedIn inProp42Subcase1Q Q ∧
      coeffXY P 6 16 ≠ 0 ∧ coeffXY P 6 18 ≠ 0 ∧
      jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0) ∧
    (¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
      κ ≠ 0 ∧ SupportedIn inProp42Subcase2P P ∧ SupportedIn inProp42Subcase2Q Q ∧
      coeffXY P 6 16 ≠ 0 ∧ coeffXY P 6 18 ≠ 0 ∧
      jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0) ∧
    (¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
      κ ≠ 0 ∧ SupportedIn inProp42Subcase3P P ∧ SupportedIn inProp42Subcase3Q Q ∧
      coeffXY P 6 16 ≠ 0 ∧ coeffXY P 6 18 ≠ 0 ∧
      jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨P, Q, κ, hκ, hP, hQ, h16, h18, hBr⟩
    exact not_exists_case927_twoCorner_counterexample
      ⟨P, Q, κ, hκ, fun d hd => (hP d hd).1, fun d hd => (hQ d hd).1, h16, h18, hBr⟩
  · rintro ⟨P, Q, κ, hκ, hP, hQ, h16, h18, hBr⟩
    exact not_exists_case927_twoCorner_counterexample
      ⟨P, Q, κ, hκ, fun d hd => (hP d hd).1, fun d hd => (hQ d hd).1, h16, h18, hBr⟩
  · rintro ⟨P, Q, κ, hκ, hP, hQ, h16, h18, hBr⟩
    exact not_exists_case927_twoCorner_counterexample
      ⟨P, Q, κ, hκ, fun d hd => (hP d hd).1, fun d hd => (hQ d hd).1, h16, h18, hBr⟩

end HorizontalShiftAndCorollary52

/-! ### 5. Polynomial-Laurent GGHV Propositions 4.1 & 4.2 Reductions and Pre-Inversion Exclusion -/

section Proposition41And42LaurentReduction

theorem shearAut_three_x3y_sub_C {K : Type*} [Field K] (α : K) :
    shearAut 3 α (monom 3 1 1 - C α) = monom 3 1 1 := by
  rw [map_sub, shearAut_monom, shearAut_C, pow_one, mul_add]
  have hm1 : monom 3 0 (1 : K) * Y = monom 3 1 1 := by
    unfold Y; rw [monom_mul_monom]; simp
  have hm2 : monom 3 0 (1 : K) * monom (-3) 0 α = C α := by
    rw [monom_mul_monom, C_eq_monom]; norm_num
  rw [hm1, hm2, add_sub_cancel_right]

private theorem monom_three_one_pow {K : Type*} [Field K] (n : ℕ) :
    (monom 3 1 (1 : K)) ^ n = monom (3 * (n : ℤ)) n 1 := by
  induction n with
  | zero => rw [pow_zero, one_eq_monom]; simp
  | succ n ih =>
    rw [pow_succ, ih, monom_mul_monom, mul_one]
    have hi : 3 * (n : ℤ) + 3 = 3 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hi]

/-- **Polynomial-Laurent GGHV Propositions 4.1 & 4.2 `φ₃ = shearAut 3 α` top-edge cut**:
for any `P₂ : LaurentPolyY K` of `(-1, 3)`-weight `6` whose top `(-1, 3)`-leading form is
`λ_P y^2 (x^3 y - α)^{16}` (`λ_P ≠ 0`, `α ≠ 0`), `P₁ := shearAut 3 α P₂` has:
- `vWeight (-1) 3 P₁ = 6`,
- `leadForm (-1) 3 P₁ = monom 48 18 lamP + monom 45 17 (2 * lamP * α) + monom 42 16 (lamP * α ^ 2)`,
- nonzero corner coefficients `P₁.coeff (48, 18) = lamP ≠ 0` and
  `P₁.coeff (42, 16) = lamP * α ^ 2 ≠ 0` (with middle coefficient `P₁.coeff (45, 17) = 2 * lamP * α`),
- and all `(-1, 3)`-weight-`6` support points restricted to `{(48, 18), (45, 17), (42, 16)}`. -/
theorem prop41_phi3_top_edge_cut {K : Type*} [Field K] {P₂ : LaurentPolyY K} {lamP α : K}
    (hlamP : lamP ≠ 0) (hα : α ≠ 0)
    (hvP₂ : vWeight (-1) 3 P₂ = 6)
    (hleadP₂ : leadForm (-1) 3 P₂ = C lamP * Y ^ 2 * (monom 3 1 1 - C α) ^ 16) :
    let P₁ := shearAut 3 α P₂
    vWeight (-1) 3 P₁ = 6 ∧
      leadForm (-1) 3 P₁ =
        monom 48 18 lamP + monom 45 17 (2 * lamP * α) + monom 42 16 (lamP * α ^ 2) ∧
      P₁.coeff (48, 18) = lamP ∧
      P₁.coeff (45, 17) = 2 * lamP * α ∧
      P₁.coeff (42, 16) = lamP * α ^ 2 ∧
      P₁.coeff (48, 18) ≠ 0 ∧
      P₁.coeff (42, 16) ≠ 0 ∧
      ∀ p ∈ P₁.coeff.support, weight (-1) 3 p = 6 →
        p = (48, 18) ∨ p = (45, 17) ∨ p = (42, 16) := by
  dsimp only
  have hv1 : vWeight (-1) 3 (shearAut 3 α P₂) = 6 := by
    rw [vWeight_shearAut, hvP₂]
  have hlead1 : leadForm (-1) 3 (shearAut 3 α P₂) =
      monom 48 18 lamP + monom 45 17 (2 * lamP * α) + monom 42 16 (lamP * α ^ 2) := by
    rw [leadForm_shearAut, hleadP₂, map_mul, map_mul, shearAut_C, map_pow, map_pow,
      shearAut_Y, shearAut_three_x3y_sub_C, monom_three_one_pow 16]
    have h48 : (3 : ℤ) * (16 : ℕ) = 48 := by norm_num
    rw [h48]
    have hexp : C lamP * (Y + monom (-3) 0 α) ^ 2 * monom 48 16 1 =
        (C lamP * (Y * (Y * monom 48 16 1))) +
        (C lamP * (monom (-3) 0 α * (Y * monom 48 16 1)) +
          C lamP * (Y * (monom (-3) 0 α * monom 48 16 1))) +
        C lamP * (monom (-3) 0 α * (monom (-3) 0 α * monom 48 16 1)) := by
      ring
    rw [hexp, C_eq_monom]
    unfold Y
    simp only [monom_mul_monom]
    norm_num
    have hmid : monom 45 17 (lamP * α) + monom 45 17 (lamP * α) =
        monom 45 17 (2 * lamP * α) := by
      rw [← monom_add]; congr 1; ring
    have hbot : monom 42 16 (lamP * (α * α)) = monom 42 16 (lamP * α ^ 2) := by
      congr 1; ring
    rw [hmid, hbot]
  have hcoeff_from_lead : ∀ (i : ℤ) (j : ℕ), weight (-1) 3 (i, j) = 6 →
      (shearAut 3 α P₂).coeff (i, j) = (leadForm (-1) 3 (shearAut 3 α P₂)).coeff (i, j) := by
    intro i j hw
    rw [coeff_leadForm, hv1]
    simp only [hw, ↓reduceIte]
  have hc48 : (shearAut 3 α P₂).coeff (48, 18) = lamP := by
    rw [hcoeff_from_lead 48 18 (by unfold weight; norm_num), hlead1]
    simp [coeff_monom]
  have hc45 : (shearAut 3 α P₂).coeff (45, 17) = 2 * lamP * α := by
    rw [hcoeff_from_lead 45 17 (by unfold weight; norm_num), hlead1]
    simp [coeff_monom]
  have hc42 : (shearAut 3 α P₂).coeff (42, 16) = lamP * α ^ 2 := by
    rw [hcoeff_from_lead 42 16 (by unfold weight; norm_num), hlead1]
    simp [coeff_monom]
  refine ⟨hv1, hlead1, hc48, hc45, hc42, hc48 ▸ hlamP, hc42 ▸ mul_ne_zero hlamP (pow_ne_zero 2 hα), ?_⟩
  intro p hp hwp
  have hpc : (leadForm (-1) 3 (shearAut 3 α P₂)).coeff p ≠ 0 := by
    rw [coeff_leadForm, hv1]
    simp only [hwp, ↓reduceIte]
    exact Finsupp.mem_support_iff.mp hp
  rw [hlead1, coeff_add, coeff_add, coeff_monom, coeff_monom, coeff_monom] at hpc
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h1, h2, h3⟩
  have h1' : ((48 : ℤ), (18 : ℕ)) ≠ p := Ne.symm h1
  have h2' : ((45 : ℤ), (17 : ℕ)) ≠ p := Ne.symm h2
  have h3' : ((42 : ℤ), (16 : ℕ)) ≠ p := Ne.symm h3
  simp only [h1', h2', h3', ↓reduceIte, add_zero] at hpc
  exact hpc rfl

/-- **Arithmetic candidate-table classification of GGHV Proposition 4.1**
(`arXiv:2204.14178`, Section 4, Proposition 4.1, page 11):
among the nine candidate endpoints
`{(-2, 0), (-1, 0), (1, 1), (2, 1), (4, 2), (5, 2), (7, 3), (10, 4), (13, 5)}`, the non-diagonal
and `[GGV1]` Theorem 7.5 divisibility conditions `a' ≠ b'` and
`(21 * b' - 8 * a') ∣ 13 * gcd(21 - a', 8 - b')` hold **if and only if**
`(a', b') ∈ {(5, 2), (13, 5)}`. -/
theorem prop41_aligned_candidate_iff {a' b' : ℤ}
    (hcand : (a', b') = (-2, 0) ∨ (a', b') = (-1, 0) ∨ (a', b') = (1, 1) ∨
      (a', b') = (2, 1) ∨ (a', b') = (4, 2) ∨ (a', b') = (5, 2) ∨
      (a', b') = (7, 3) ∨ (a', b') = (10, 4) ∨ (a', b') = (13, 5)) :
    (a' ≠ b' ∧ (21 * b' - 8 * a') ∣ 13 * (Int.gcd (21 - a') (8 - b') : ℤ)) ↔
      ((a', b') = (5, 2) ∨ (a', b') = (13, 5)) := by
  rcases hcand with h | h | h | h | h | h | h | h | h <;>
    { obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; decide }

/-- **Arithmetic parallel-edge & `k = 1` determination for GGHV Proposition 4.1**:
for any `(a, b) ∈ ℤ × ℤ` satisfying `3 * a = 8 * b - 1` and `2 ≤ b` (covering all three
Proposition 4.1 candidate corners `(21, 8), (13, 5), (5, 2)`), any integer `k ≥ 1`, and any
`{enP, enQ} = {(-k, 0), (k + 1, 1)}`, the edge vectors `(2a, 2b) - enP` and `(3a, 3b) - enQ` are
parallel (`CollinearOrigin`) **if and only if** `k = 1`, `enP = (2, 1)`, and `enQ = (-1, 0)`. -/
theorem prop41_esquina_parallel_iff {a b k : ℤ} (hab : 3 * a = 8 * b - 1) (_hb : 2 ≤ b)
    (_hk : 1 ≤ k) {enP enQ : ℤ × ℤ}
    (hpair : (enP = (-k, 0) ∧ enQ = (k + 1, 1)) ∨ (enP = (k + 1, 1) ∧ enQ = (-k, 0))) :
    CollinearOrigin (2 * a - enP.1, 2 * b - enP.2) (3 * a - enQ.1, 3 * b - enQ.2) ↔
      k = 1 ∧ enP = (2, 1) ∧ enQ = (-1, 0) := by
  constructor
  · intro hcol
    unfold CollinearOrigin at hcol
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      dsimp only at hcol
      have hfactor : (5 * b - 1) * (3 * k - 2) = 0 := by
        have h3 : 3 * ((2 * a - -k) * (3 * b - 1) - (2 * b - 0) * (3 * a - (k + 1))) =
            (5 * b - 1) * (3 * k - 2) := by
          linear_combination -2 * hab
        linarith
      have hb5 : 5 * b - 1 ≠ 0 := by omega
      have h3k : 3 * k - 2 = 0 := (mul_eq_zero.mp hfactor).resolve_left hb5
      omega
    · dsimp only at hcol
      have hfactor : (5 * b - 1) * (1 - k) = 0 := by
        have h3 : 3 * ((2 * a - (k + 1)) * (3 * b - 0) - (2 * b - 1) * (3 * a - -k)) =
            3 * ((5 * b - 1) * (1 - k)) := by
          linear_combination 3 * hab
        have h0 : 3 * ((5 * b - 1) * (1 - k)) = 0 := by linarith
        omega
      have hb5 : 5 * b - 1 ≠ 0 := by omega
      have hk1 : k = 1 := by
        have := (mul_eq_zero.mp hfactor).resolve_left hb5
        omega
      subst hk1
      exact ⟨rfl, by norm_num, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    unfold CollinearOrigin
    dsimp only
    linear_combination hab

/-- **Unconditional GGHV Proposition 4.1 Laurent face-endpoint & direction determination**:
for any `P₁, Q₁ ∈ L^{(1)}`, any primitive direction `(ρ, σ)` with `gcd(ρ, σ) = 1` and
`0 < ρ + σ`, any `(a, b) ∈ {(21, 8), (13, 5), (5, 2)}`, and any `k ≥ 1` with
`{enP, enQ} = {(-k, 0), (k + 1, 1)}`, if `IsFaceEndpoints ρ σ P₁ (2 * a, 2 * b) enP` and
`IsFaceEndpoints ρ σ Q₁ (3 * a, 3 * b) enQ`, then:
`k = 1`, `enP = (2, 1)`, `enQ = (-1, 0)`, `(ρ, σ) = (-3, 8)`, `vWeight (-3) 8 P₁ = 2`, and
`vWeight (-3) 8 Q₁ = 3`. -/
theorem prop41_laurent_face_endpoint_determination {K : Type*} [Field K]
    {P₁ Q₁ : LaurentPolyY K} {ρ σ a b k : ℤ}
    (hgcd : Int.gcd ρ σ = 1) (hsum : 0 < ρ + σ)
    (hab_cand : (a, b) = (21, 8) ∨ (a, b) = (13, 5) ∨ (a, b) = (5, 2))
    (hk : 1 ≤ k) {enP enQ : ℤ × ℤ}
    (hpair : (enP = (-k, 0) ∧ enQ = (k + 1, 1)) ∨ (enP = (k + 1, 1) ∧ enQ = (-k, 0)))
    (hendP : IsFaceEndpoints ρ σ P₁ (2 * a, 2 * b) enP)
    (hendQ : IsFaceEndpoints ρ σ Q₁ (3 * a, 3 * b) enQ) :
    k = 1 ∧
      enP = (2, 1) ∧
      enQ = (-1, 0) ∧
      (ρ, σ) = (-3, 8) ∧
      vWeight (-3) 8 P₁ = 2 ∧
      vWeight (-3) 8 Q₁ = 3 := by
  have hab : 3 * a = 8 * b - 1 ∧ 2 ≤ b := by
    rcases hab_cand with h | h | h <;>
      { obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega }
  rcases hendP with ⟨pSt, hpSt, hpSt_eq, pEn, hpEn, hpEn_eq, -⟩
  rcases hendQ with ⟨qSt, hqSt, hqSt_eq, qEn, hqEn, hqEn_eq, -⟩
  have hwP_st := leadForm_isWeightedHomog ρ σ P₁ pSt hpSt
  have hwP_en := leadForm_isWeightedHomog ρ σ P₁ pEn hpEn
  have hwQ_st := leadForm_isWeightedHomog ρ σ Q₁ qSt hqSt
  have hwQ_en := leadForm_isWeightedHomog ρ σ Q₁ qEn hqEn
  unfold weight at hwP_st hwP_en hwQ_st hwQ_en
  have hp1 : pSt.1 = 2 * a := (Prod.mk.inj hpSt_eq).1
  have hp2 : (pSt.2 : ℤ) = 2 * b := (Prod.mk.inj hpSt_eq).2
  have hpe1 : pEn.1 = enP.1 := (Prod.mk.inj hpEn_eq).1
  have hpe2 : (pEn.2 : ℤ) = enP.2 := (Prod.mk.inj hpEn_eq).2
  have hq1 : qSt.1 = 3 * a := (Prod.mk.inj hqSt_eq).1
  have hq2 : (qSt.2 : ℤ) = 3 * b := (Prod.mk.inj hqSt_eq).2
  have hqe1 : qEn.1 = enQ.1 := (Prod.mk.inj hqEn_eq).1
  have hqe2 : (qEn.2 : ℤ) = enQ.2 := (Prod.mk.inj hqEn_eq).2
  rw [hp1, hp2] at hwP_st
  rw [hpe1, hpe2] at hwP_en
  rw [hq1, hq2] at hwQ_st
  rw [hqe1, hqe2] at hwQ_en
  have horthP : ρ * (2 * a - enP.1) + σ * (2 * b - enP.2) = 0 := by linarith
  have horthQ : ρ * (3 * a - enQ.1) + σ * (3 * b - enQ.2) = 0 := by linarith
  have hcol : CollinearOrigin (2 * a - enP.1, 2 * b - enP.2) (3 * a - enQ.1, 3 * b - enQ.2) := by
    unfold CollinearOrigin
    dsimp only
    by_cases hρ0 : ρ = 0
    · have hσ0 : σ ≠ 0 := by omega
      have hP2 : 2 * b - enP.2 = 0 :=
        (mul_eq_zero.mp (by rw [hρ0, zero_mul, zero_add] at horthP; exact horthP)).resolve_left hσ0
      have hQ2 : 3 * b - enQ.2 = 0 :=
        (mul_eq_zero.mp (by rw [hρ0, zero_mul, zero_add] at horthQ; exact horthQ)).resolve_left hσ0
      rw [hP2, hQ2, mul_zero, zero_mul]
    · apply mul_left_cancel₀ hρ0
      linear_combination (3 * b - enQ.2) * horthP - (2 * b - enP.2) * horthQ
  obtain ⟨hk1, henP_eq, henQ_eq⟩ :=
    (prop41_esquina_parallel_iff hab.1 hab.2 hk hpair).mp hcol
  rw [henP_eq] at horthP hpe1 hpe2
  rw [henQ_eq] at horthQ hqe1 hqe2
  dsimp only at horthP horthQ hpe1 hpe2 hqe1 hqe2
  have hrel_ρσ : 8 * ρ + 3 * σ = 0 := by
    have hb_mul : b * (8 * ρ + 3 * σ) = 0 := by
      linear_combination horthQ - ρ * hab.1
    exact (mul_eq_zero.mp hb_mul).resolve_left (by omega)
  have hdvd3 : (3 : ℤ) ∣ ρ := by
    have h8 : (3 : ℤ) ∣ 8 * ρ := ⟨-σ, by linarith⟩
    have hcop : IsCoprime (3 : ℤ) 8 := ⟨3, -1, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left h8
  rcases hdvd3 with ⟨t, rfl⟩
  have hσ_eq : σ = -8 * t := by omega
  subst hσ_eq
  have ht_neg : t < 0 := by omega
  have ht_abs : t.natAbs = 1 := by
    have h1 : Int.gcd (3 * t) (-8 * t) = Int.gcd 3 (-8) * t.natAbs := by
      rw [mul_comm 3 t, mul_comm (-8) t, Int.gcd_mul_left, mul_comm]
    have h38 : Int.gcd (3 : ℤ) (-8) = 1 := by decide
    rw [h1, h38, one_mul] at hgcd
    exact hgcd
  have ht_eq : t = -1 := by
    rcases Int.natAbs_eq_iff.mp ht_abs with rfl | rfl <;> omega
  subst ht_eq
  have hρ_val : (3 : ℤ) * -1 = -3 := by norm_num
  have hσ_val : (-8 : ℤ) * -1 = 8 := by norm_num
  refine ⟨hk1, henP_eq, henQ_eq, Prod.ext hρ_val hσ_val, ?_, ?_⟩
  · rw [hρ_val, hσ_val, henP_eq] at hwP_en
    dsimp only at hwP_en
    linarith
  · rw [hρ_val, hσ_val, henQ_eq] at hwQ_en
    dsimp only at hwQ_en
    linarith

/-- Exact lattice convex hull `conv{(0, 0), (2, 1), (42, 16), (48, 18), (54, 18)}` of `N(P₁)` in
`ℤ × ℕ` for GGHV Proposition 4.1 (`Case (9, 27)` at degree `(72, 108)`) prior to
`Φ_3(x, y) = (x^{-1}, x^3 y)`. -/
def inPreInversion927P (i : ℤ) (j : ℕ) : Prop :=
  0 ≤ 3 * (j : ℤ) - i ∧ 3 * (j : ℤ) - i ≤ 6 ∧ j ≤ 18 ∧ 8 * (j : ℤ) - 3 * i ≤ 2

/-- Exact lattice convex hull `conv{(-1, 0), (0, 0), (63, 24), (72, 27), (81, 27)}` of `N(Q₁)` in
`ℤ × ℕ` for GGHV Proposition 4.1 (`Case (9, 27)` at degree `(72, 108)`) prior to
`Φ_3(x, y) = (x^{-1}, x^3 y)`. -/
def inPreInversion927Q (i : ℤ) (j : ℕ) : Prop :=
  0 ≤ 3 * (j : ℤ) - i ∧ 3 * (j : ℤ) - i ≤ 9 ∧ j ≤ 27 ∧ 8 * (j : ℤ) - 3 * i ≤ 3

theorem inPreInversion927P_iff_case927 {i : ℤ} {j : ℕ} :
    inPreInversion927P i j ↔
      0 ≤ 3 * (j : ℤ) - i ∧ inCase927PolygonP (3 * (j : ℤ) - i).toNat j := by
  unfold inPreInversion927P inCase927PolygonP
  omega

theorem inPreInversion927Q_iff_case927 {i : ℤ} {j : ℕ} :
    inPreInversion927Q i j ↔
      0 ≤ 3 * (j : ℤ) - i ∧ inCase927PolygonQ (3 * (j : ℤ) - i).toNat j := by
  unfold inPreInversion927Q inCase927PolygonQ
  omega

private theorem invPowAut_three_toPoly_bridge {K : Type*} [Field K]
    {S_L : ℤ → ℕ → Prop} {S_P : ℕ → ℕ → Prop}
    (hiff : ∀ (i : ℤ) (j : ℕ), S_L i j ↔ 0 ≤ 3 * (j : ℤ) - i ∧ S_P (3 * (j : ℤ) - i).toNat j)
    {P₁ : LaurentPolyY K} (hsupp : LaurentSupportedIn S_L P₁) :
    IsPolynomialSupport (invPowAut 3 P₁) ∧
      SupportedIn S_P (toPoly (invPowAut 3 P₁)) ∧
      ∀ a b : ℕ, coeffXY (toPoly (invPowAut 3 P₁)) a b = P₁.coeff (3 * (b : ℤ) - (a : ℤ), b) := by
  have hpoly : IsPolynomialSupport (invPowAut 3 P₁) := by
    intro p hp
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_invPowAut] at hpc
    have hSL := hsupp (3 * (p.2 : ℤ) - p.1, p.2) (Finsupp.mem_support_iff.mpr hpc)
    have ⟨hnn, _⟩ := (hiff (3 * (p.2 : ℤ) - p.1) p.2).mp hSL
    omega
  have hSP : SupportedIn S_P (toPoly (invPowAut 3 P₁)) := by
    intro d hd
    have hcd : coeffXY (toPoly (invPowAut 3 P₁)) (d 0) (d 1) ≠ 0 := by
      unfold coeffXY
      have hd_eq : xyExp (d 0) (d 1) = d := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp
      rw [hd_eq]
      exact MvPolynomial.mem_support_iff.mp hd
    rw [coeffXY_toPoly, coeff_invPowAut] at hcd
    have hSL := hsupp (3 * (d 1 : ℤ) - (d 0 : ℤ), d 1) (Finsupp.mem_support_iff.mpr hcd)
    have ⟨_, hP_mem⟩ := (hiff (3 * (d 1 : ℤ) - (d 0 : ℤ)) (d 1)).mp hSL
    have htoNat : (3 * (d 1 : ℤ) - (3 * (d 1 : ℤ) - (d 0 : ℤ))).toNat = d 0 := by omega
    rwa [htoNat] at hP_mem
  refine ⟨hpoly, hSP, fun a b => ?_⟩
  rw [coeffXY_toPoly, coeff_invPowAut]

private theorem ofPoly_invPowAut_three_reverse {K : Type*} [Field K]
    {S_L : ℤ → ℕ → Prop} {S_P : ℕ → ℕ → Prop}
    (hiff : ∀ (i : ℤ) (j : ℕ), S_L i j ↔ 0 ≤ 3 * (j : ℤ) - i ∧ S_P (3 * (j : ℤ) - i).toNat j)
    {P : MvPolynomial (Fin 2) K} (hsupp : SupportedIn S_P P) :
    LaurentSupportedIn S_L (invPowAut 3 (ofPoly P)) ∧
      ∀ a b : ℕ, (invPowAut 3 (ofPoly P)).coeff (3 * (b : ℤ) - (a : ℤ), b) = coeffXY P a b := by
  refine ⟨?_, fun a b => ?_⟩
  · intro p hp
    have hpc := Finsupp.mem_support_iff.mp hp
    rw [coeff_invPowAut] at hpc
    by_cases hnn : 0 ≤ 3 * (p.2 : ℤ) - p.1
    · let a : ℕ := (3 * (p.2 : ℤ) - p.1).toNat
      have haZ : (a : ℤ) = 3 * (p.2 : ℤ) - p.1 := Int.toNat_of_nonneg hnn
      rw [← haZ, coeff_ofPoly_nat] at hpc
      have hm : xyExp a p.2 ∈ P.support := MvPolynomial.mem_support_iff.mpr hpc
      have hSP := hsupp _ hm
      simp only [xyExp_zero, xyExp_one] at hSP
      exact (hiff p.1 p.2).mpr ⟨hnn, hSP⟩
    · push Not at hnn
      exact absurd (coeff_ofPoly_neg P hnn p.2) hpc
  · rw [coeff_invPowAut]
    have hi : 3 * (b : ℤ) - (3 * (b : ℤ) - (a : ℤ)) = (a : ℤ) := by ring
    rw [hi, coeff_ofPoly_nat]

/-- **Exact equivalence across `Φ_3(x, y) = (x^{-1}, x^3 y)` for `Case (9, 27)`**:
existence of a pre-inversion `(9, 27)` Laurent Keller pair `[P₁, Q₁] = C κ` (`κ ≠ 0`) in
`L^{(1)} = K[x^{±1}, y]` supported in `inPreInversion927P × inPreInversion927Q` with
`P₁.coeff (42, 16) ≠ 0` and `P₁.coeff (48, 18) ≠ 0` is **logically equivalent** to existence of a
polynomial `Case (9, 27)` pair `[P, Q] = C c * X 0` (`c ≠ 0`) in `K[x, y]` supported in
`inCase927PolygonP × inCase927PolygonQ` with `coeffXY P 6 16 ≠ 0` and `coeffXY P 6 18 ≠ 0`. -/
theorem exists_preInversion927_laurentKeller_iff_case927 {K : Type*} [Field K] :
    (∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
      κ ≠ 0 ∧
      LaurentSupportedIn inPreInversion927P P₁ ∧
      LaurentSupportedIn inPreInversion927Q Q₁ ∧
      P₁.coeff (42, 16) ≠ 0 ∧
      P₁.coeff (48, 18) ≠ 0 ∧
      laurentBracket P₁ Q₁ = C κ) ↔
    (∃ (P Q : MvPolynomial (Fin 2) K) (c : K),
      c ≠ 0 ∧
      SupportedIn inCase927PolygonP P ∧
      SupportedIn inCase927PolygonQ Q ∧
      coeffXY P 6 16 ≠ 0 ∧
      coeffXY P 6 18 ≠ 0 ∧
      jacobianBracket P Q = MvPolynomial.C c * MvPolynomial.X 0) := by
  constructor
  · rintro ⟨P₁, Q₁, κ, hκ, hP₁, hQ₁, h42, h48, hBr₁⟩
    obtain ⟨hPpoly, hPsupp, hPcoeff⟩ :=
      invPowAut_three_toPoly_bridge (fun _ _ => inPreInversion927P_iff_case927) hP₁
    obtain ⟨hQpoly, hQsupp, _⟩ :=
      invPowAut_three_toPoly_bridge (fun _ _ => inPreInversion927Q_iff_case927) hQ₁
    let P := toPoly (invPowAut 3 P₁)
    let Q := toPoly (invPowAut 3 Q₁)
    refine ⟨P, Q, -κ, neg_ne_zero.mpr hκ, hPsupp, hQsupp, ?_, ?_, ?_⟩
    · dsimp [P]; rw [hPcoeff 6 16]; norm_num; exact h42
    · dsimp [P]; rw [hPcoeff 6 18]; norm_num; exact h48
    · apply ofPoly_injective
      rw [ofPoly_jacobianBracket, ofPoly_toPoly_of_isPolynomialSupport hPpoly,
        ofPoly_toPoly_of_isPolynomialSupport hQpoly, laurentBracket_invPowAut_three_eq_X hBr₁,
        map_mul, ofPoly_C, ofPoly_X_zero]
  · rintro ⟨P, Q, c, hc, hP, hQ, h616, h618, hBr⟩
    obtain ⟨hP₁supp, hP₁coeff⟩ :=
      ofPoly_invPowAut_three_reverse (fun _ _ => inPreInversion927P_iff_case927) hP
    obtain ⟨hQ₁supp, _⟩ :=
      ofPoly_invPowAut_three_reverse (fun _ _ => inPreInversion927Q_iff_case927) hQ
    let P₁ := invPowAut 3 (ofPoly P)
    let Q₁ := invPowAut 3 (ofPoly Q)
    refine ⟨P₁, Q₁, -c, neg_ne_zero.mpr hc, hP₁supp, hQ₁supp, ?_, ?_, ?_⟩
    · dsimp [P₁]
      have h := hP₁coeff 6 16
      norm_num at h
      rw [h]; exact h616
    · dsimp [P₁]
      have h := hP₁coeff 6 18
      norm_num at h
      rw [h]; exact h618
    · dsimp [P₁, Q₁]
      rw [laurentBracket_invPowAut, ← ofPoly_jacobianBracket, hBr, map_mul, ofPoly_C,
        ofPoly_X_zero, map_mul, invPowAut_C, invPowAut_X]
      have h1 : (3 : ℤ) - 2 = 1 := by norm_num
      rw [h1]
      apply ext_coeff; intro i j
      unfold XInv
      rw [C_eq_monom, C_eq_monom, neg_mul, coeff_neg,
        monom_mul_monom, monom_mul_monom, coeff_monom, coeff_monom]
      have h00 : ((1 : ℤ) + (0 + -1), 0 + (0 + 0)) = ((0 : ℤ), (0 : ℕ)) := by norm_num
      rw [h00]
      split_ifs <;> ring

/-- **Unconditional exclusion of pre-inversion `(9, 27)` Laurent Keller pairs in `L^{(1)}`**:
over every characteristic-zero field `K`, no Laurent Keller pair `[P₁, Q₁] = C κ` (`κ ≠ 0`) exists
in `inPreInversion927P × inPreInversion927Q` with `P₁.coeff (42, 16) ≠ 0` and
`P₁.coeff (48, 18) ≠ 0` (and every such putative pair would also be forced to have genuine negative
Laurent pole `Q₁.coeff (-1, 0) ≠ 0` and lower corner `P₁.coeff (2, 1) ≠ 0`). -/
theorem not_exists_preInversion927_laurentKeller_pair {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
        κ ≠ 0 ∧
        LaurentSupportedIn inPreInversion927P P₁ ∧
        LaurentSupportedIn inPreInversion927Q Q₁ ∧
        P₁.coeff (42, 16) ≠ 0 ∧
        P₁.coeff (48, 18) ≠ 0 ∧
        laurentBracket P₁ Q₁ = C κ := by
  rw [exists_preInversion927_laurentKeller_iff_case927]
  exact not_exists_case927_twoCorner_counterexample

/-- **Unconditional exclusion of pre-`φ₃` `(9, 27)` (and `(9, 24)`) Laurent Keller pairs in
`L^{(1)} = K[x^{±1}, y]`**:
over every characteristic-zero field `K`, no pre-`φ₃` Laurent Keller pair `[P₂, Q₂] = C κ`
(`κ ≠ 0`) with `v_{-1,3}(P₂) = 6` and `ℓ_{-1,3}(P₂) = λ_P y^2 (x^3 y - α)^{16}` (`λ_P ≠ 0`,
`α ≠ 0`) shears under `φ₃ = shearAut 3 α` into `inPreInversion927P × inPreInversion927Q`. -/
theorem not_exists_preShear927_laurentKeller_pair {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ (P₂ Q₂ : LaurentPolyY K) (κ lamP α : K),
        κ ≠ 0 ∧
        lamP ≠ 0 ∧
        α ≠ 0 ∧
        laurentBracket P₂ Q₂ = C κ ∧
        vWeight (-1) 3 P₂ = 6 ∧
        leadForm (-1) 3 P₂ = C lamP * Y ^ 2 * (monom 3 1 1 - C α) ^ 16 ∧
        LaurentSupportedIn inPreInversion927P (shearAut 3 α P₂) ∧
        LaurentSupportedIn inPreInversion927Q (shearAut 3 α Q₂) := by
  rintro ⟨P₂, Q₂, κ, lamP, α, hκ, hlamP, hα, hBr, hv, hlead, hP₁, hQ₁⟩
  obtain ⟨_, _, _, _, _, h48, h42, _⟩ := prop41_phi3_top_edge_cut hlamP hα hv hlead
  exact not_exists_preInversion927_laurentKeller_pair
    ⟨shearAut 3 α P₂, shearAut 3 α Q₂, κ, hκ, hP₁, hQ₁, h42, h48,
      laurentBracket_shearAut_eq_C 3 α κ hBr⟩

end Proposition41And42LaurentReduction

end TruthMines.JacobianConjecture
