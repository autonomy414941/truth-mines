module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Statement: Lower Bounds for the 2-Higher and Even-Higher Mahler Measures
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HigherMahlerMeasure

open Polynomial Real

/-- The `k`-higher Mahler measure `m_k(p) = (2π)⁻¹ ∫_0^{2π} (log ‖p(e^{iθ})‖)^k dθ` of a complex
polynomial `p : ℂ[X]`, matching Lalín and Sinha (2011), Definition 1. -/
noncomputable def higherMahlerMeasure (k : ℕ) (p : ℂ[X]) : ℝ :=
  circleAverage (fun x ↦ (Real.log ‖p.eval x‖) ^ k) 0 1

/-- The `k`-higher Mahler measure of an integer polynomial `P : ℤ[X]`. -/
noncomputable def intHigherMahlerMeasure (k : ℕ) (P : ℤ[X]) : ℝ :=
  higherMahlerMeasure k (P.map (Int.castRingHom ℂ))

/-- A polynomial `P` is a monomial if `P = C c * X ^ r` for some scalar `c` and exponent `r`. -/
def IsMonomialPoly {R : Type*} [Semiring R] (P : R[X]) : Prop :=
  ∃ (c : R) (r : ℕ), P = Polynomial.C c * Polynomial.X ^ r

/-- A polynomial `P` is reciprocal in the sense of Lalín and Sinha (2011, p. 259) if
`P(X) = ± X^{deg P} P(X⁻¹)`, i.e., `P = P.reverse ∨ P = -P.reverse`. -/
def IsReciprocalPoly {R : Type*} [Ring R] (P : R[X]) : Prop :=
  P = P.reverse ∨ P = -P.reverse

/-- The real dilogarithm series `Li_2(x) = ∑_{n=0}^∞ x^{n+1} / (n + 1)^2`. -/
noncomputable def realDilog (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)

lemma exists_sStar : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ^ 4 + s - 1 = 0 := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ 4 + s - 1) (Set.Icc 0 1) := by fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo ((0 : ℝ) ^ 4 + 0 - 1) ((1 : ℝ) ^ 4 + 1 - 1) := by
    simp only [Set.mem_Ioo]; norm_num
  obtain ⟨s, hs, heq⟩ := intermediate_value_Ioo zero_le_one hcont h0
  exact ⟨s, hs.1, hs.2, heq⟩

/-- The unique real root `s_* ∈ (0, 1)` of `s^4 + s - 1 = 0` (`s_* ≈ 0.724491959`). -/
noncomputable def sStar : ℝ :=
  Classical.choose exists_sStar

/-- The 2-higher Mahler lower-bound constant
`c_* = (log s_*)^2 + (1 / 2) * Li_2(s_*^4) ≈ 0.252490706472`. -/
noncomputable def cStar : ℝ :=
  (Real.log sStar) ^ 2 + (1 / 2) * realDilog (sStar ^ 4)

/-- Strict improvement of `c_*` over Lalín and Sinha's `π^2 / 48`. -/
def Claim.pi_sq_div_48_lt_cStar : Prop :=
  Real.pi ^ 2 / 48 < cStar

/-- Quantitative lower bound on `m_2(p)` for complex polynomials with endpoint norms at least `1`. -/
def Claim.cStar_add_sq_le_higherMahlerMeasure_two : Prop :=
  ∀ {p : ℂ[X]}, 1 ≤ p.natDegree → 1 ≤ ‖p.leadingCoeff‖ → 1 ≤ ‖p.coeff 0‖ →
    cStar + (p.logMahlerMeasure + Real.log sStar) ^ 2 ≤ higherMahlerMeasure 2 p

/-- Lower bound `c_* ≤ m_2(p)` for complex polynomials with endpoint norms at least `1`. -/
def Claim.cStar_le_higherMahlerMeasure_two : Prop :=
  ∀ {p : ℂ[X]}, 1 ≤ p.natDegree → 1 ≤ ‖p.leadingCoeff‖ → 1 ≤ ‖p.coeff 0‖ →
    cStar ≤ higherMahlerMeasure 2 p

/-- Lower bound `c_* ≤ m_2(P)` for every non-monomial integer polynomial `P : ℤ[X]`. -/
def Claim.cStar_le_intHigherMahlerMeasure_two : Prop :=
  ∀ {P : ℤ[X]}, ¬ IsMonomialPoly P → cStar ≤ intHigherMahlerMeasure 2 P

/-- Strict improvement `π^2 / 48 < m_2(P)` for every non-monomial integer polynomial `P : ℤ[X]`. -/
def Claim.pi_sq_div_48_lt_intHigherMahlerMeasure_two : Prop :=
  ∀ {P : ℤ[X]}, ¬ IsMonomialPoly P → Real.pi ^ 2 / 48 < intHigherMahlerMeasure 2 P

/-- Even-moment lower bound `c_* ^ h ≤ m_{2h}(P)` for every non-monomial integer polynomial. -/
def Claim.cStar_pow_le_intHigherMahlerMeasure_even : Prop :=
  ∀ {P : ℤ[X]}, ¬ IsMonomialPoly P → ∀ {h : ℕ}, 1 ≤ h →
    cStar ^ h ≤ intHigherMahlerMeasure (2 * h) P

/-- `X^2 - X - 1` is not a monomial polynomial over `ℤ`. -/
def Claim.not_isMonomialPoly_X_sq_sub_X_sub_one : Prop :=
  ¬ IsMonomialPoly (X ^ 2 - X - 1 : ℤ[X])

/-- `X^2 - X - 1` is not reciprocal over `ℤ`. -/
def Claim.not_isReciprocalPoly_X_sq_sub_X_sub_one : Prop :=
  ¬ IsReciprocalPoly (X ^ 2 - X - 1 : ℤ[X])

/-- Exact formula for `m_2(X^2 - X - 1)`. -/
def Claim.intHigherMahlerMeasure_two_X_sq_sub_X_sub_one : Prop :=
  intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) =
    (Real.log Real.goldenRatio) ^ 2 + (1 / 2) * realDilog (Real.goldenRatio⁻¹ ^ 4)

/-- Explicit rational upper bound `m_2(X^2 - X - 1) < 309 / 1000`. -/
def Claim.intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational : Prop :=
  intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < (309 : ℝ) / 1000

/-- Explicit rational lower bound `314 / 1000 < m_2(X^3 + X + 1)`. -/
def Claim.intHigherMahlerMeasure_two_X_cube_add_X_add_one_gt_rational : Prop :=
  (314 : ℝ) / 1000 < intHigherMahlerMeasure 2 (X ^ 3 + X + 1 : ℤ[X])

/-- Strict separation `m_2(X^2 - X - 1) < m_2(X^3 + X + 1)`. -/
def Claim.intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one : Prop :=
  intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) <
    intHigherMahlerMeasure 2 (X ^ 3 + X + 1 : ℤ[X])

end TruthMines.Results.HigherMahlerMeasure
