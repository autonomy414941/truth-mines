import TruthMines.Frontier
import TruthMines.HigherDerivativeSendovCodimensionTwo.ChiralEvenDisproof

/-!
# Named Questions and Frontier for Higher-Derivative Sendov Codimension-Two Conjectures

In §3.2.4 (*"Deviation of `A(p)` from `A(p^{(n-2)})`"*, p. 299) of his 2002 survey
(Blagovest Sendov, *"Generalization of a Conjecture in the Geometry of Polynomials"*,
*Serdica Math. J.* **28** (2002), 283–304; restated in Rumen Uluchev, *Constructive Theory of
Functions, Varna 2002* (2003), p. 441, eqs. (1)–(2)), Sendov conjectured exact formulas for the
codimension-two higher-derivative Sendov extremal radius `ρ_{n, n-2}` (`sendovNormalizedRadius n (n - 2)`)
for all `n ≥ 5`, separating odd degrees `n = 2 m + 1` from even degrees `n = 2 m + 2`, alongside
Conjecture 4 (p. 287, collapsed-derivative extremals).

This module registers the resolved and disproved external conjectures together with the remaining
sharp even-degree open question:

* **Settled (Affirmative)**:
  - `SendovOddCodimensionTwoConjecture`: `ρ_{2m+1, 2m-1} = 2 m / (m + 1)` for all `m ≥ 1`
    (resolving Sendov's `n ≥ 5` odd-degree conjecture for `m ≥ 2` and including the classical cubic
    value `ρ_{3, 1} = 1` at `m = 1`), with extremal polynomial classification
    (`odd_codimTwo_extremal_iff`) and collapsed-derivative specialization
    (`odd_codimTwo_conjecture_four`, confirming Sendov's Conjecture 4 for all odd codimension-two pairs).
* **Disproved**:
  - `SendovEvenCodimensionTwoConjecture` (`sendovEvenCodimensionTwoConjecture_disproved`, together
    with the all-degree chiral refutation `sendovEvenCodimensionTwoConjecture_false_for_all_ge_six`):
    Sendov's 2002 even-degree conjecture `ρ_{n, n-2} = 1 + √(((n - 2)(n - 4))/(n(n + 2)))` (`n ≥ 6`
    even) fails for every even degree `n = 2 m + 2 ≥ 6` via `chiralEvenPoly m ∈ P_{2m + 2}`.
* **Open**:
  - `ChiralEvenCodimensionTwoExactnessConjecture`: whether `ρ_{2m+2, 2m} = 2 √(m / (m + 2))` holds
    with equality for all `m ≥ 2` (extending Ismoilov–Li–Rakhimov–Tan Theorem B at `m = 1, n = 4`).
-/

set_option autoImplicit false

namespace TruthMines.HigherDerivativeSendovCodimensionTwo

open scoped Polynomial
open Polynomial
open TruthMines.HigherDerivativeSendovAsymptotics

/-! ## Settled questions -/

/-- **Sendov's Odd-Degree Codimension-2 Conjecture and Extremal Classification**
(*Serdica Math. J.* **28** (2002), p. 299 & Conjecture 4, p. 287):
for every `m ≥ 1` (`n = 2 m + 1 ≥ 3`), `sendovNormalizedRadius (2 * m + 1) (2 * m - 1) = 2 * m / (m + 1)`,
a degree-`(2 m + 1)` unit-disk polynomial `p` with root `a` attains `2 * m / (m + 1)` if and
only if `‖a‖ = 1` and `p = C p.leadingCoeff * sendovOddExtremalPoly m a`, and every extremal pair
`(p, a)` has collapsed `(2 m - 1)`-st derivative `C c * (X - C ζ₀) ^ ((2 * m + 1) - (2 * m - 1))`
(`c ≠ 0`). -/
@[open_question, search_keys "Sendov 2002" "Serdica 299" "codimension two Sendov" "odd degree" "Sendov Conjecture 4"]
def SendovOddCodimensionTwoConjecture : Prop :=
  (∀ m : ℕ, 1 ≤ m →
    sendovNormalizedRadius (2 * m + 1) (2 * m - 1) = (2 * (m : ℝ)) / ((m : ℝ) + 1)) ∧
  (∀ (m : ℕ) (p : ℂ[X]) (a : ℂ), 1 ≤ m → IsUnitDiskPoly (2 * m + 1) p → p.IsRoot a →
    (minHigherDerivDist (2 * m - 1) p a = (2 * (m : ℝ)) / ((m : ℝ) + 1) ↔
      ‖a‖ = 1 ∧ p = C p.leadingCoeff * sendovOddExtremalPoly m a)) ∧
  (∀ (m : ℕ) (p : ℂ[X]) (a : ℂ), 1 ≤ m → IsUnitDiskPoly (2 * m + 1) p → p.IsRoot a →
    minHigherDerivDist (2 * m - 1) p a = sendovNormalizedRadius (2 * m + 1) (2 * m - 1) →
    ∃ c ζ₀ : ℂ, c ≠ 0 ∧
      higherDeriv (2 * m - 1) p = C c * (X - C ζ₀) ^ ((2 * m + 1) - (2 * m - 1)))

/-- Proof of `SendovOddCodimensionTwoConjecture`. -/
theorem sendovOddCodimensionTwoConjecture_proved : SendovOddCodimensionTwoConjecture :=
  ⟨fun _ hm1 => sendovNormalizedRadius_odd_codimTwo_eq hm1,
   fun _ _ _ hm1 hp ha => odd_codimTwo_extremal_iff hm1 hp ha,
   fun _ _ _ hm1 hp ha hext => odd_codimTwo_conjecture_four hm1 hp ha hext⟩

/-- **Sendov's 2002 Even-Degree Codimension-2 Conjecture** (*Serdica Math. J.* **28** (2002), p. 299):
for every even degree `n = 2 m + 2 ≥ 6` (`m ≥ 2`), Sendov conjectured that
`sendovNormalizedRadius n (n - 2) = 1 + √(((n - 2)(n - 4)) / (n(n + 2)))`. -/
@[open_question, search_keys "Sendov 2002" "Serdica 299" "even degree codimension two" "Uluchev 2003" "chiral counterexample"]
def SendovEvenCodimensionTwoConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let n : ℕ := 2 * m + 2
    sendovNormalizedRadius n (n - 2) =
      1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2)))

/-- All-degree chiral refutation of Sendov's 2002 even-degree codimension-two formula: for every
`m ≥ 2` (`n = 2 m + 2 ≥ 6`), `chiralEvenPoly m` belongs to `IsSendovMinimalDiskPoly (2 * m + 2)`,
attains `minHigherDerivDist (2 * m) (chiralEvenPoly m) 1 = 2 * √(m / (m + 2))` at its simple root
`1`, and strictly exceeds Sendov's conjectured value
`1 + √(((n - 2)(n - 4)) / (n(n + 2))) < 2 * √(m / (m + 2)) ≤ sendovNormalizedRadius n (n - 2)`. -/
theorem sendovEvenCodimensionTwoConjecture_false_for_all_ge_six (m : ℕ) (hm2 : 2 ≤ m) :
    let n : ℕ := 2 * m + 2
    IsSendovMinimalDiskPoly n (chiralEvenPoly m) ∧
    (chiralEvenPoly m).IsRoot 1 ∧
    minHigherDerivDist (n - 2) (chiralEvenPoly m) 1 =
      2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ∧
    1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2))) <
      2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ∧
    2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ≤ sendovNormalizedRadius n (n - 2) := by
  intro n
  have hsub : n - 2 = 2 * m := by dsimp [n]; omega
  refine ⟨isSendovMinimalDiskPoly_chiralEvenPoly (by omega),
    by simp [chiralEvenPoly, IsRoot.def], ?_,
    (sendov_even_codimTwo_conjecture_false_for_all_ge_six hm2).1, ?_⟩
  · rw [hsub]
    exact (chiralEvenPoly_collapsed_deriv_and_dist (by omega)).2
  · rw [hsub]
    exact chiral_le_sendovNormalizedRadius_even (by omega)

/-- Disproof of `SendovEvenCodimensionTwoConjecture`. -/
theorem sendovEvenCodimensionTwoConjecture_disproved : ¬ SendovEvenCodimensionTwoConjecture := by
  intro hconj
  have h2 := hconj 2 (by omega)
  have ⟨_, _, _, hlt, hle⟩ :=
    sendovEvenCodimensionTwoConjecture_false_for_all_ge_six 2 (by omega)
  dsimp only at h2 hlt hle
  linarith

/-! ## Open questions -/

/-- **Exact Chiral Even-Degree Codimension-2 Conjecture**:
for every `m ≥ 2` (`n = 2 m + 2 ≥ 6`), does the chiral three-point unit-circle bound
`2 * √(m / (m + 2)) = √(4 * (n - 2) / (n + 2))` equal `sendovNormalizedRadius (2 * m + 2) (2 * m)`
(generalizing Ismoilov–Li–Rakhimov–Tan Theorem B at `m = 1, n = 4` to all even degrees)? -/
@[open_question, search_keys "chiral even Sendov" "codimension two exactness" "2611.23039" "higher derivative Sendov"]
def ChiralEvenCodimensionTwoExactnessConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    sendovNormalizedRadius (2 * m + 2) (2 * m) = 2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2))

end TruthMines.HigherDerivativeSendovCodimensionTwo
