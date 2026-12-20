import TruthMines.HigherMahlerMeasure.Defs
import TruthMines.HigherMahlerMeasure.OuterPolynomialRigidity
import TruthMines.HigherMahlerMeasure.OuterBoundaryExclusion
import TruthMines.HigherMahlerMeasure.OuterDilogBound
import TruthMines.HigherMahlerMeasure.CircleFourierVariance
import TruthMines.HigherMahlerMeasure.NonReciprocalLowerBound
import TruthMines.HigherMahlerMeasure.UnitMahlerAndPowerSub
import TruthMines.HigherMahlerMeasure.NewtonGirardEdgeIdentity
import TruthMines.HigherMahlerMeasure.EdgeGapSchwarzPick
import TruthMines.HigherMahlerMeasure.SchurDilogIdentity
import TruthMines.HigherMahlerMeasure.SchurOuterAndParityWindow
import TruthMines.HigherMahlerMeasure.FejerRieszAndSchurDeflation
import TruthMines.HigherMahlerMeasure.TrinomialMomentBound
import TruthMines.HigherMahlerMeasure.SubgoldenFourTermBound
import TruthMines.HigherMahlerMeasure.SubgoldenFourTermVerifier

/-!
# Exact Minimum of the Second Higher Mahler Measure over Non-Monomial Integer Polynomials

This root module resolves the open problem posed in **Remark 17 (p. 267)** of M. N. Lalín and
K. Sinha, "Higher Mahler measure for cyclotomic polynomials and Lehmer's question",
*Ramanujan Journal* **26** (2011), 257–294 (DOI `10.1007/s11139-010-9278-6`), and establishes the
sharp universal even-moment lower bound strengthening the non-reciprocal branch of **Theorem 4**
(p. 259) of Lalín and Sinha (2011), modulo the finite exact-integer SOS and 5D K-d tree cover
premise `hCert : SubgoldenFourTermCoverHolds` (discharged in exact 128-bit / 256-bit integer
arithmetic by `certificates/higher-mahler-measure/`).

## Main Results

1. **Exact Global Minimum of `m₂` (`intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_le`)**:
   Every non-monomial integer polynomial `P ∈ ℤ[X]` satisfies
   `m₂(X² - X - 1) ≤ m₂(P)`, where
   `m₂(X² - X - 1) = (log φ)² + (1 / 2) Li₂(φ⁻⁴) ≈ 0.307362783`
   (`φ = (1 + √5) / 2`), strictly below `m₂(X³ + X + 1) ≈ 0.3106765` and the universal reciprocal
   minimum `m₂(X - 1) = π² / 12 ≈ 0.822467`.
2. **Complete Classification of Equality (`intHigherMahlerMeasure_two_eq_golden_iff`)**:
   For a non-monomial integer polynomial `P ∈ ℤ[X]`, `m₂(P) = m₂(X² - X - 1)` holds if and only if
   `P(X) = ± (X^{2k} ± X^k - 1) X^m` for some `m ≥ 0` and `k ≥ 1`.
3. **Sharp Universal Even-Moment Bound (`intHigherMahlerMeasure_even_ge_golden_pow`)**:
   For every non-monomial integer polynomial `P ∈ ℤ[X]` and every `h ≥ 1`,
   `m₂(X² - X - 1)^h ≤ m_{2h}(P)`, with equality only on the golden trinomial family.
4. **Unit-Circle `circleAverage` Formulation (`circleAverage_log_norm_eval_sq_ge_X_sq_sub_X_sub_one`)**:
   States the exact unit-circle `L²` logarithmic Mahler integral minimum, golden-trinomial
   minimizer classification, and dilogarithm closed form directly in terms of Mathlib's
   `ℤ[X]`, `circleAverage`, `Real.log`, `Real.goldenRatio`, and `tsum`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real

/-- Finite exact-integer trigonometric SOS and 5D K-d tree cover proposition for the two normalized
subgolden four-term edge branches `A2` (`(a_i, b_i) = (1, 1)`, `1.1875 ≤ M < φ`) and
`B` (`(a_i, b_i) = (1, 0)`, `1.280776 ≤ M < φ`). Every analytic step reducing this finite integer
check (`compileFullCert`, `checkGroupedCertMeta`, and `SpineProofSigma`) to the strict lower bound
`m₂(X² - X - 1) < m₂(P₀)` is formalized in `SubgoldenFourTermVerifier.lean`, and the finite check
itself is discharged by `certificates/higher-mahler-measure/`. -/
def SubgoldenFourTermCoverHolds : Prop :=
  ∃ (certsA2 certsB : Array GroupedCertSigma),
    certsA2.toList.all (fun gc ↦ checkGroupedCertMeta gc 1 1) = true ∧
    SpineProofSigma certsA2 (certsA2.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2)) 1 1
      { m_lo := 1187500, m_hi := 1618035, e_lo := 0, e_hi := 614740,
        h_lo := -2100000, h_hi := 100000, p_lo := -1000000, p_hi := 1000000,
        s_lo := -1618100, s_hi := 1618100 } ∧
    (∀ (c_idx : Nat) (gc : GroupedCertSigma),
      certsA2[c_idx]? = some gc →
      ∃ fc : FullCertData, compileFullCert fc = some gc ∧ fc.a_i = 1 ∧ fc.b_i = 1) ∧
    certsB.toList.all (fun gc ↦ checkGroupedCertMeta gc 1 0) = true ∧
    SpineProofSigma certsB (certsB.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2)) 1 0
      { m_lo := 1280776, m_hi := 1618035, e_lo := 0, e_hi := 614740,
        h_lo := -2100000, h_hi := 100000, p_lo := -1000000, p_hi := 1000000,
        s_lo := -1618100, s_hi := 1618100 } ∧
    (∀ (c_idx : Nat) (gc : GroupedCertSigma),
      certsB[c_idx]? = some gc →
      ∃ fc : FullCertData, compileFullCert fc = some gc ∧ fc.a_i = 1 ∧ fc.b_i = 0)

/-- **Subgolden Four-Term Higher Mahler Measure Strict Lower Bound**:
for every primitive-edge integer polynomial `P₀ : ℤ[X]` (`|P₀(0)| = |lead(P₀)| = 1`) with Mahler
measure `1 < M(P₀) < φ`, symmetric interior gap width `k ≥ 1` (`2k < deg P₀`), balanced edge-pair
difference `|c₀ c_k - c_d c_{d-k}| ≤ 1`, nonzero edge-pair sum `1 ≤ |c₀ c_k + c_d c_{d-k}|`, and
`4 ≤ ∑ c_j²`, the second higher Mahler measure satisfies `m₂(X² - X - 1) < m₂(P₀)`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_subgolden_four_le_sum_sq
    (hCert : SubgoldenFourTermCoverHolds)
    {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hMφ : (P₀.map (Int.castRingHom ℂ)).mahlerMeasure < Real.goldenRatio)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hdiff : |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| ≤ 1)
    (hsum : 1 ≤ |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)|)
    (_hsum4 : 4 ≤ ∑ j ∈ Finset.range (P₀.natDegree + 1), (P₀.coeff j) ^ 2) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ := by
  obtain ⟨certsA2, certsB, hmetaA2, hspineA2, hcompA2, hmetaB, hspineB, hcompB⟩ := hCert
  exact subgolden_four_term_of_certified_branches
    hmetaA2 hspineA2 hcompA2 hmetaB hspineB hcompB
    hc0 hcd hM1 hMφ hk1 h2k hgap hdiff hsum

/-- **Resolution of Lalín–Sinha (2011), Remark 17 (Global Minimum and Minimizer Rigidity)**:
every non-monomial integer polynomial `P : ℤ[X]` satisfies
`intHigherMahlerMeasure 2 (X^2 - X - 1) ≤ intHigherMahlerMeasure 2 P`, with equality if and only if
`P = C ε₁ * (X^(2*k) + C ε₂ * X^k - 1) * X^m` for some `m : ℕ`, `1 ≤ k`, and `ε₁, ε₂ ∈ {1, -1}`. -/
theorem intHigherMahlerMeasure_two_ge_golden_and_eq_iff
    (hCert : SubgoldenFourTermCoverHolds) {P : ℤ[X]}
    (hP : ¬ IsMonomialPoly P) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ≤ intHigherMahlerMeasure 2 P ∧
      (intHigherMahlerMeasure 2 P = intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ↔
        ∃ (m k : ℕ) (ε₁ ε₂ : ℤ), 1 ≤ k ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
          P = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m) :=
  intHigherMahlerMeasure_two_of_subgolden_four_le_sum_sq
    (@intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_subgolden_four_le_sum_sq hCert) hP

/-- **Exact Global Minimum of `m₂` over Non-Monomial Integer Polynomials (Lalín–Sinha Remark 17)**:
`m₂(X² - X - 1) ≤ m₂(P)` for every non-monomial `P : ℤ[X]`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_le
    (hCert : SubgoldenFourTermCoverHolds) {P : ℤ[X]}
    (hP : ¬ IsMonomialPoly P) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ≤ intHigherMahlerMeasure 2 P :=
  (intHigherMahlerMeasure_two_ge_golden_and_eq_iff hCert hP).1

/-- **Exact Golden-Trinomial Equality Classification for `m₂` (Lalín–Sinha Remark 17)**:
for any non-monomial `P : ℤ[X]`, `m₂(P) = m₂(X² - X - 1)` holds if and only if
`P(X) = ± (X^{2k} ± X^k - 1) X^m` with `1 ≤ k`. -/
theorem intHigherMahlerMeasure_two_eq_golden_iff
    (hCert : SubgoldenFourTermCoverHolds) {P : ℤ[X]}
    (hP : ¬ IsMonomialPoly P) :
    intHigherMahlerMeasure 2 P = intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) ↔
      ∃ (m k : ℕ) (ε₁ ε₂ : ℤ), 1 ≤ k ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
        P = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m :=
  (intHigherMahlerMeasure_two_ge_golden_and_eq_iff hCert hP).2

/-- **Sharp Even-Moment Lower Bound Strengthening Lalín–Sinha (2011), Theorem 4**:
for every non-monomial `P : ℤ[X]` and every `1 ≤ h`,
`m₂(X² - X - 1)^h ≤ m_{2h}(P)`, with equality `m_{2h}(P) = m₂(X² - X - 1)^h` only when
`m₂(P) = m₂(X² - X - 1)` (i.e., `P(X) = ± (X^{2k} ± X^k - 1) X^m` with `1 ≤ k`). -/
theorem intHigherMahlerMeasure_even_ge_golden_pow
    (hCert : SubgoldenFourTermCoverHolds) {P : ℤ[X]}
    (hP : ¬ IsMonomialPoly P) {h : ℕ} (hh : 1 ≤ h) :
    (intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X])) ^ h ≤
      intHigherMahlerMeasure (2 * h) P ∧
      (intHigherMahlerMeasure (2 * h) P =
          (intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X])) ^ h →
        ∃ (m k : ℕ) (ε₁ ε₂ : ℤ), 1 ≤ k ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
          P = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m) := by
  obtain ⟨hle, hiff⟩ := intHigherMahlerMeasure_two_ge_golden_and_eq_iff hCert hP
  refine ⟨intHigherMahlerMeasure_even_ge_golden_pow_of_two_ge hle hh, fun heq ↦ hiff.mp ?_⟩
  rcases lt_or_eq_of_le hle with hlt | h2eq
  · exact absurd heq (intHigherMahlerMeasure_even_gt_golden_pow_of_two_gt hlt hh).ne'
  · exact h2eq.symm

/-- **Unit-Circle `circleAverage` Headline Theorem (Lalín–Sinha 2011, Remark 17)**:
for every integer polynomial `P : ℤ[X]` that is not a monomial `c · X^r`, the unit-circle second
logarithmic Mahler moment `(2π)⁻¹ ∫_0^{2π} (log ‖P(e^{iθ})‖)² dθ` is bounded below by its value at
`X² - X - 1`, attains equality if and only if `P(X) = ± (X^{2k} ± X^k - 1) X^m` (`1 ≤ k`), and has
the exact closed-form value `(log φ)² + (1 / 2) ∑_{n=0}^∞ (φ⁻¹)⁴⁽ⁿ⁺¹⁾ / (n + 1)²`. -/
theorem circleAverage_log_norm_eval_sq_ge_X_sq_sub_X_sub_one
    (hCert : SubgoldenFourTermCoverHolds)
    {P : ℤ[X]} (hP : ¬ ∃ (c : ℤ) (r : ℕ), P = C c * X ^ r) :
    circleAverage
        (fun z : ℂ ↦ (Real.log ‖((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).eval z‖) ^ 2)
        0 1 ≤
      circleAverage
        (fun z : ℂ ↦ (Real.log ‖(P.map (Int.castRingHom ℂ)).eval z‖) ^ 2) 0 1 ∧
    (circleAverage
        (fun z : ℂ ↦ (Real.log ‖(P.map (Int.castRingHom ℂ)).eval z‖) ^ 2) 0 1 =
      circleAverage
        (fun z : ℂ ↦ (Real.log ‖((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).eval z‖) ^ 2)
        0 1 ↔
      ∃ (m k : ℕ) (ε₁ ε₂ : ℤ), 1 ≤ k ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
        P = C ε₁ * (X ^ (2 * k) + C ε₂ * X ^ k - 1) * X ^ m) ∧
    circleAverage
        (fun z : ℂ ↦ (Real.log ‖((X ^ 2 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).eval z‖) ^ 2)
        0 1 =
      (Real.log Real.goldenRatio) ^ 2 +
        (1 / 2) * ∑' n : ℕ, (Real.goldenRatio⁻¹ ^ 4) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
  have hmono : ¬ IsMonomialPoly P := hP
  obtain ⟨hle, hiff⟩ := intHigherMahlerMeasure_two_ge_golden_and_eq_iff hCert hmono
  have hval := intHigherMahlerMeasure_two_X_sq_sub_X_sub_one
  dsimp only [intHigherMahlerMeasure, higherMahlerMeasure, realDilog] at hle hiff hval
  exact ⟨hle, hiff, hval⟩

end TruthMines.HigherMahlerMeasure
