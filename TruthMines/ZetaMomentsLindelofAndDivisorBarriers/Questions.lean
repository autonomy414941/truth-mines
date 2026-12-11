import TruthMines.Frontier
import TruthMines.ZetaMomentsLindelofAndDivisorBarriers.DivisorHyperbolaCubicMomentAndBarriers

/-!
# Settled Reductions, Moment-Divisor Barriers, and Open Frontier Questions on Zeta Moments, the Lindelöf Hypothesis, Gonek–Hejhal Negative Moments, and Divisor Correlations

Kernel-checked main theorems and open frontier questions for
`TruthMines.ZetaMomentsLindelofAndDivisorBarriers` (`aimpl-zetamoments`, `aimpl-lprime`,
`riemann-hypothesis-grh`):

* `DirichletEtaStripAndCauchyDerivativeBounds` (settled): global right-half-plane functional
  identity `(1 - 2 ^ (1 - s)) * riemannZeta s = dirichletEta s` (`0 < s.re`, `s ≠ 1`), explicit
  critical-strip bound `‖riemannZeta s‖ ≤ ‖s‖ / (s.re * (2 ^ (1 - s.re) - 1))`, explicit `hardyZ`
  bound `|hardyZ t| ≤ 2 * (√2 + 1) * √(1 / 4 + t²)`, and global critical-line Cauchy bounds on
  `deriv riemannZeta` (`96 * (√(1 / 4 + t²) + 1 / 4)`) and `deriv (deriv riemannZeta)`
  (`1536 * (√(1 / 4 + t²) + 1 / 4)`).
* `HardyLittlewoodLindelofAndGonekHejhalBarriers` (settled): full unconditional two-way
  Hardy–Littlewood (1923) equivalence `LindelofHypothesis ↔ ∀ k ≥ 1, ZetaEvenMomentBound k` and
  sparse dyadic equivalence `LindelofHypothesis ↔ ∀ m : ℕ, ZetaEvenMomentBound (2 ^ m)`,
  unconditional explicit close-pair `ζ'(1 / 2 + γ₁ * I)` upper bound, Gonek–Hejhal power-mean
  lower bound `|Z| ^ (2k + 1) ≤ (∑ ‖ζ'‖) ^ (2k) * J_{-k}(Z)`, and single-close-pair blowup barrier.
* `DirichletHyperbolaSqrtBarrierAndRamanujanCubicMoment` (settled): exact asymmetric & symmetric
  Dirichlet hyperbola identities, `|∑_{n ≤ N} d(n) - (2 N H_{⌊√N⌋} - N)| ≤ 2 √N + 1`, phase-blind
  asymmetric hyperbola `√N ≤ (A + B) / 2` splitting barrier, Ramanujan's unconditional
  `(1 / 108) * N * (log N)³ ≤ ∑_{n ≤ N} d(n)²` theorem (`N ≥ 1`), and `(log N) / 432` separation
  above the Cauchy–Schwarz floor (`N ≥ 4`).
* `LindelofHypothesisConjecture` (open): `‖riemannZeta (1 / 2 + t * I)‖ = O_ε(|t| ^ ε)`.
* `DirichletDivisorQuarterErrorConjecture` (open): Dirichlet's divisor error problem
  `|∑_{n ≤ N} d(n) - (N log N + (2 γ_EM - 1) N)| = O_ε(N ^ (1 / 4 + ε))` (Hardy 1916; Voronoi 1903).
* `GonekHejhalFirstNegativeMomentConjecture` (open): Gonek (1989) and Hejhal (1989) negative-moment
  linear growth bound `J_{-1}(Z ∩ [1, T]) ≤ C * T` across critical-line zeros up to height `T`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ZetaMomentsLindelofAndDivisorBarriers

open Complex Finset

/-- **Theorem A (Alternating Dirichlet Eta Functional Identity & Unconditional Explicit Critical-Strip / Cauchy Derivative Bounds)**:
`(1 - 2 ^ (1 - s)) * riemannZeta s = dirichletEta s` on `{0 < s.re, s ≠ 1}`, yielding explicit
global bounds on `riemannZeta` across `0 < s.re < 1`, on `hardyZ t` across `ℝ`, and on the first
two complex derivatives of `riemannZeta` along `1 / 2 + t * I`. -/
@[open_question, search_keys "Dirichlet eta function" "riemannZeta critical strip bound"
  "hardyZ" "Cauchy derivative estimate" "convexity bound"]
def DirichletEtaStripAndCauchyDerivativeBounds : Prop :=
  (∀ (s : ℂ), 0 < s.re → s ≠ 1 →
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = dirichletEta s) ∧
  (∀ (s : ℂ), 0 < s.re → s.re < 1 →
    ‖riemannZeta s‖ ≤ ‖s‖ / (s.re * ((2 : ℝ) ^ (1 - s.re) - 1))) ∧
  (∀ (t : ℝ),
    |hardyZ t| ≤ 2 * (Real.sqrt 2 + 1) * Real.sqrt (1 / 4 + t ^ 2) ∧
    ‖deriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      96 * (Real.sqrt (1 / 4 + t ^ 2) + 1 / 4) ∧
    ‖deriv (deriv riemannZeta) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      1536 * (Real.sqrt (1 / 4 + t ^ 2) + 1 / 4))

theorem dirichletEtaStripAndCauchyDerivativeBounds_proved :
    DirichletEtaStripAndCauchyDerivativeBounds :=
  ⟨fun _ hs hne1 => one_sub_two_cpow_mul_riemannZeta_eq_dirichletEta hs hne1,
   fun _ hs0 hs1 => riemannZeta_critical_strip_explicit_bound hs0 hs1,
   fun t =>
    ⟨hardyZ_explicit_linear_bound t,
     deriv_riemannZeta_critical_line_explicit_bound t,
     iterated_deriv_two_riemannZeta_critical_line_bound t⟩⟩

/-- **Theorem B (Unconditional Two-Way Hardy–Littlewood Moment Equivalences & Gonek–Hejhal Negative-Moment Barriers)**:
`LindelofHypothesis` is unconditionally equivalent both to `∀ k ≥ 1, ZetaEvenMomentBound k` and to
the dyadic subsequence `∀ m : ℕ, ZetaEvenMomentBound (2 ^ m)`; any pair of distinct `hardyZ` zeros
`γ₁ < γ₂` satisfies the unconditional explicit bound
`‖ζ'(1 / 2 + γ₁ * I)‖ ≤ 768 * (√(1 / 4 + max |γ₁| |γ₂| ^ 2) + 1 / 4) * (γ₂ - γ₁)`; and
`gonekHejhalNegMoment` satisfies both the power-mean lower bound and the single-close-pair blowup
inequality. -/
@[open_question, search_keys "Lindelof hypothesis" "Hardy Littlewood 1923"
  "moments of Riemann zeta" "Gonek Hejhal negative moments" "aimpl-lprime"]
def HardyLittlewoodLindelofAndGonekHejhalBarriers : Prop :=
  (LindelofHypothesis ↔ ∀ k : ℕ, 1 ≤ k → ZetaEvenMomentBound k) ∧
  (LindelofHypothesis ↔ ∀ m : ℕ, ZetaEvenMomentBound (2 ^ m)) ∧
  (∀ (γ₁ γ₂ : ℝ), γ₁ < γ₂ → hardyZ γ₁ = 0 → hardyZ γ₂ = 0 →
    ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ ≤
      768 * (Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) + 1 / 4) * (γ₂ - γ₁)) ∧
  (∀ (k : ℕ) (Z : Finset ℝ),
    (∀ γ ∈ Z, deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) →
    (Z.card : ℝ) ^ (2 * k + 1) ≤
      (∑ γ ∈ Z, ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖) ^ (2 * k) *
        gonekHejhalNegMoment k Z) ∧
  (∀ (k : ℕ) (Z : Finset ℝ) (γ₁ γ₂ : ℝ),
    γ₁ ∈ Z → γ₁ < γ₂ → hardyZ γ₁ = 0 → hardyZ γ₂ = 0 →
    deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) ≠ 0 →
    1 / (768 * (Real.sqrt (1 / 4 + (max |γ₁| |γ₂|) ^ 2) + 1 / 4) * (γ₂ - γ₁)) ^ (2 * k) ≤
      gonekHejhalNegMoment k Z)

theorem hardyLittlewoodLindelofAndGonekHejhalBarriers_proved :
    HardyLittlewoodLindelofAndGonekHejhalBarriers :=
  ⟨lindelofHypothesis_iff_all_even_moments,
   lindelofHypothesis_iff_dyadic_moments,
   fun _ _ hlt hZ₁ hZ₂ => hardyZ_close_zeros_unconditional_explicit_deriv_bound hlt hZ₁ hZ₂,
   gonek_hejhal_negative_moment_lower_bound,
   fun k _ _ _ hmem hlt hZ₁ hZ₂ hs =>
    gonek_hejhal_negative_moment_close_pair_blowup k hmem hlt hZ₁ hZ₂ hs⟩

/-- **Theorem C (Dirichlet Asymmetric/Symmetric Hyperbola Identities, Phase-Blind `√N` Barrier, and Ramanujan's Cubic-Log Second Divisor Moment)**:
Exact asymmetric and symmetric Dirichlet hyperbola identities with explicit `2 √N + 1` divisor
summatory error, the phase-blind asymmetric hyperbola `√N ≤ (A + B) / 2` splitting barrier,
Ramanujan's unconditional `(1 / 108) * N * (log N)³ ≤ ∑_{1 ≤ n ≤ N} d(n)²` bound for all `N ≥ 1`,
and `(log N) / 432` separation above the Cauchy–Schwarz floor for all `N ≥ 4`. -/
@[open_question, search_keys "Dirichlet hyperbola method" "divisor summatory function"
  "Ramanujan sum of d(n)^2" "moments of zeta and correlations of divisor sums" "aimpl-zetamoments"]
def DirichletHyperbolaSqrtBarrierAndRamanujanCubicMoment : Prop :=
  (∀ (N A B : ℕ), A * B ≤ N → N < (A + 1) * (B + 1) →
    (∑ n ∈ Finset.Icc 1 N, divisorCount n) + A * B =
      (∑ a ∈ Finset.Icc 1 A, N / a) + (∑ b ∈ Finset.Icc 1 B, N / b)) ∧
  (∀ (N : ℕ), 1 ≤ N →
    |(∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) -
      (2 * (N : ℝ) * harmonicSum (Nat.sqrt N) - (N : ℝ))| ≤ 2 * Real.sqrt (N : ℝ) + 1) ∧
  (∀ (N : ℕ) (A B : ℝ), 0 < A → 0 < B → (N : ℝ) ≤ A * B →
    Real.sqrt (N : ℝ) ≤ (A + B) / 2 ∧
    ((A + B) / 2 = Real.sqrt (N : ℝ) ↔ A = Real.sqrt (N : ℝ) ∧ B = Real.sqrt (N : ℝ))) ∧
  (∀ (N : ℕ), 1 ≤ N →
    ((1 : ℝ) / 108) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      ∑ n ∈ Finset.Icc 1 N, ((divisorCount n : ℝ)) ^ 2) ∧
  (∀ (N : ℕ), 4 ≤ N →
    (Real.log (N : ℝ) / 432) *
      ((∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) ^ 2 / (N : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N, ((divisorCount n : ℝ)) ^ 2)

theorem dirichletHyperbolaSqrtBarrierAndRamanujanCubicMoment_proved :
    DirichletHyperbolaSqrtBarrierAndRamanujanCubicMoment :=
  ⟨fun _ _ _ hle hlt => asymmetric_hyperbola_exact_identity hle hlt,
   fun _ hN => divisor_summatory_explicit_asymptotic hN,
   fun N _ _ hA hB hAB => hyperbola_nonoscillatory_sqrt_barrier N hA hB hAB,
   fun _ hN => divisor_second_moment_cubic_log_lower_bound hN,
   fun _ hN => (divisor_second_moment_dominates_cauchy_schwarz_by_log hN).2⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier — The Lindelöf Hypothesis (Lindelöf 1908)**:
For every `ε > 0`, `‖riemannZeta (1 / 2 + t * I)‖ = O_ε(|t| ^ ε)` for `|t| ≥ 1` (by Theorem B,
unconditionally equivalent to `ZetaEvenMomentBound (2 ^ m)` for all `m : ℕ`). -/
@[open_question, search_keys "Lindelof hypothesis" "riemannZeta growth on critical line"
  "Hardy Littlewood moments" "subconvexity"]
def LindelofHypothesisConjecture : Prop :=
  LindelofHypothesis

/-- **Open Frontier — Dirichlet's Divisor Error `O_ε(N ^ (1 / 4 + ε))` Conjecture**:
There exists a real constant `c₁ : ℝ` (classically `2 γ_EM - 1`) such that for every `ε > 0`,
`|∑_{1 ≤ n ≤ N} (d(n) : ℝ) - (N * log N + c₁ * N)| ≤ C_ε * N ^ (1 / 4 + ε)` for all `N ≥ 1`
(breaking past the phase-blind `O(N ^ (1 / 2))` hyperbola barrier proved in Theorem C and Voronoi's
1903 `O(N ^ (1 / 3 + ε))` bound toward Hardy's 1916 `Ω(N ^ (1 / 4))` lower limit). -/
@[open_question, search_keys "Dirichlet divisor problem" "Voronoi 1903" "Hardy 1916"
  "quarter exponent divisor error" "aimpl-zetamoments"]
def DirichletDivisorQuarterErrorConjecture : Prop :=
  ∃ c₁ : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) -
        ((N : ℝ) * Real.log (N : ℝ) + c₁ * (N : ℝ))| ≤ C * (N : ℝ) ^ (1 / 4 + ε)

/-- **Open Frontier — Gonek–Hejhal First Negative Derivative-Moment Conjecture (`J_{-1}(T) = O(T)`)**:
Every critical-line zero `hardyZ γ = 0` (`γ ≥ 1`) is simple (`deriv riemannZeta (1 / 2 + γ * I) ≠ 0`),
and there exists `C ≥ 0` such that for every height `T ≥ 1` and every finite set `Z : Finset ℝ` of
zeros of `hardyZ` contained in `[1, T]`, `gonekHejhalNegMoment 1 Z ≤ C * T` (Gonek 1989; Hejhal 1989). -/
@[open_question, search_keys "Gonek 1989" "Hejhal 1989" "negative moments of zeta derivative"
  "J_{-1}(T)" "aimpl-lprime"]
def GonekHejhalFirstNegativeMomentConjecture : Prop :=
  (∀ γ : ℝ, 1 ≤ γ → hardyZ γ = 0 →
    deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ Z : Finset ℝ,
    (∀ γ ∈ Z, 1 ≤ γ ∧ γ ≤ T ∧ hardyZ γ = 0) →
    gonekHejhalNegMoment 1 Z ≤ C * T

end TruthMines.ZetaMomentsLindelofAndDivisorBarriers
