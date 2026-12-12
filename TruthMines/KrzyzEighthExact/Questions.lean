import TruthMines.Frontier
import TruthMines.KrzyzEighthExact.CayleyLaguerre
import TruthMines.KrzyzEighthExact.LaguerreTransfer
import TruthMines.KrzyzEighthExact.SimpleRootEntropy
import TruthMines.KrzyzEighthExact.ExtremizerExistence
import TruthMines.KrzyzEighthExact.OneDimTables
import TruthMines.KrzyzEighthExact.ExtremizerAndMassBounds
import TruthMines.KrzyzEighthExact.LaurentSosAndInterpolation
import TruthMines.KrzyzEighthExact.ThreeAtomCertificateChecker
import TruthMines.KrzyzEighthExact.ThreeAtomSosZeroFirst
import TruthMines.KrzyzEighthExact.ThreeAtomSosMidFirst
import TruthMines.KrzyzEighthExact.ThreeAtomSosOuterAndTree
import TruthMines.KrzyzEighthExact.ThreeAtomExclusion

/-!
# Named Questions and Frontier for Krzyż's Eighth Coefficient (`n = 8`)

Jan Krzyż conjectured in 1968 (*Annales Universitatis Mariae Curie-Skłodowska, Sectio A*,
22/23/24, 1968/1970, Problem 1, p. 215) that for every holomorphic nonvanishing function
`f : 𝔻 → 𝔻` (`0 < |f(z)| ≤ 1` on `|z| < 1`) with Taylor expansion `f(z) = ∑_{n ≥ 0} a_n z^n`,
every positive index `n ≥ 1` satisfies `|a_n| ≤ 2 / e`. Prior to this package, individual
indices had been proved up to `n = 5` classically (Tan 1983, Brown 1987, Samaris 2003), and up
to `n = 6` (Wikström 2026, `arXiv:2610.15206`) and `n = 7` (Xie 2026, `arXiv:2611.00397`;
Wikström `arXiv:2610.15206v2`), leaving `n = 8` as the smallest open index.

This module registers the pure-kernel theorems proved across `TruthMines.KrzyzEighthExact`:

* `KrzyzEighthFourToSevenSupportDichotomy`: unconditional Lean 4 reduction across all
  nonvanishing holomorphic `f : 𝔻 → 𝔻` eliminating non-atomic Herglotz measures, support sizes
  `N ≥ 9`, `N = 8` (via the `n = 8` Agler–McCarthy simple-root polynomial entropy inequality),
  `N ∈ {1, 2}` (via KKT individual and total mass lower bounds `m_j ≥ 1/8` and `t ≥ 8/N`),
  total mass `t ≥ 7/2` (via verified 1D rank-1 Laguerre polynomial completion), and `N = 3`
  (via pure-kernel 3-variable Laurent SOS and concave `T`-operator dyadic subdivision), isolating
  only deficient-support atomic configurations with `4 ≤ N ≤ 7`, `m_j ≥ 1/8`, and
  `8/N ≤ ∑ m_j < 7/2`.
* `KrzyzEighthFromFourToSevenSubdivTrees`: pure-kernel soundness theorem showing that valid
  dyadic `SubdivTree N` certificates (`SubdivTreeValid` at threshold `7357 / 10000 < 2 / e`)
  for `4 ≤ N ≤ 7` imply `KrzyzEighthBoundProp` (`|a_8(f)| ≤ 2 / e` for every nonvanishing
  holomorphic `f : 𝔻 → 𝔻`). The companion bundled exact-integer certificate verifier
  `experiments/krzyz-uniform-bound/verify_krzyz_eighth_exact.py` replays complete root-to-leaf
  dyadic subdivision trees and Laurent SOS certificates for `N = 3, 4, 5` from
  `krzyz-eighth-certificates.json` in exact arbitrary-precision integer arithmetic, leaving
  `N ∈ {6, 7}` as the remaining open multi-atom cases.
* `KrzyzEighthSimpleRootEntropyBound`: pure-kernel proof of the `n = 8` Agler–McCarthy
  simple-root polynomial entropy inequality ruling out `N = 8` KKT critical configurations
  exceeding `2 / e`.
* `KrzyzEighthThreeAtomDeficientSupportBound`: pure-kernel certificate-verified exclusion of all
  three-atom (`N = 3`) stationary Herglotz configurations (`|a_8| < 2 / e`).

along with two open frontier targets:

* `FourToSevenSubdivTreesKernelInlining`: constructing and elaborating inside Lean 4's kernel
  valid `SubdivTreeValid` certificates for `4 ≤ N ≤ 7` (where complete root-to-leaf trees for
  `N = 4, 5` are externally verified in exact integer arithmetic from
  `krzyz-eighth-certificates.json`, while `N ∈ {6, 7}` remain open) so that
  `krzyz_eighth_of_four_to_seven_trees` discharges `KrzyzEighthBoundProp` with zero external
  certificates.
* `KrzyzNinthCoefficientConjecture`: Krzyż's conjecture for the ninth Taylor coefficient `n = 9`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KrzyzEighthExact

open TruthMines.KrzyzUniformBound

/-! ## Pure-kernel unconditional `4 ≤ N ≤ 7` dichotomy helper -/

/-- Unconditional pure-kernel dichotomy reducing Krzyż's conjecture for `n = 8` across all
nonvanishing holomorphic `f : 𝔻 → 𝔻` to deficient-support atomic configurations with
`4 ≤ cfg.N ≤ 7`, `∀ j, 1/8 ≤ cfg.mass j`, and `8 / cfg.N ≤ ∑ j, cfg.mass j < 7 / 2`. -/
theorem krzyz_eighth_four_to_seven_dichotomy :
    KrzyzEighthBoundProp ∨
      ∃ cfg : AtomicConfig,
        4 ≤ cfg.N ∧
        cfg.N ≤ 7 ∧
        (∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j) ∧
        (8 : ℝ) / cfg.N ≤ (∑ j : Fin cfg.N, cfg.mass j) ∧
        (∑ j : Fin cfg.N, cfg.mass j) < 7 / 2 ∧
        2 / Real.exp 1 < ‖taylorCoeff (atomicInner cfg) 8‖ := by
  by_contra hnot
  push Not at hnot
  apply hnot.1
  apply krzyz_eighth_of_deficient_support_bound
  intro cfg hN3 hN7 hmass htot_ge htot_lt
  by_cases h3 : cfg.N = 3
  · exact (three_atom_deficient_support_lt cfg h3 hmass htot_ge).le
  · exact hnot.2 cfg (by omega) hN7 hmass htot_ge htot_lt

/-! ## Settled questions -/

/-- **Pure-Kernel Reduction of Krzyż's Eighth Coefficient (`n = 8`) to `4 ≤ N ≤ 7` Deficient
Atoms**: either `‖iteratedDeriv 8 f 0 / 8!‖ ≤ 2 / e` holds for every nonvanishing holomorphic
`f : 𝔻 → 𝔻`, or there exists a finite atomic Herglotz configuration with `4 ≤ N ≤ 7` distinct
unit-circle atoms, individual masses `m_j ≥ 1/8`, and total mass `8 / N ≤ ∑ m_j < 7 / 2` whose
eighth Taylor coefficient strictly exceeds `2 / e`. -/
@[open_question, search_keys "Krzyz conjecture eighth coefficient" "deficient support Herglotz" "KKT mass lower bound" "Xie 2026"]
def KrzyzEighthFourToSevenSupportDichotomy : Prop :=
  KrzyzEighthBoundProp ∨
    ∃ cfg : AtomicConfig,
      4 ≤ cfg.N ∧
      cfg.N ≤ 7 ∧
      (∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j) ∧
      (8 : ℝ) / cfg.N ≤ (∑ j : Fin cfg.N, cfg.mass j) ∧
      (∑ j : Fin cfg.N, cfg.mass j) < 7 / 2 ∧
      2 / Real.exp 1 < ‖taylorCoeff (atomicInner cfg) 8‖

/-- Proof of `KrzyzEighthFourToSevenSupportDichotomy`. -/
theorem krzyzEighthFourToSevenSupportDichotomy_proved :
    KrzyzEighthFourToSevenSupportDichotomy :=
  krzyz_eighth_four_to_seven_dichotomy

/-- **Pure-Kernel Soundness of `4 ≤ N ≤ 7` Dyadic Laurent-SOS Subdivision Trees for Krzyż's
Eighth Coefficient**: existence of valid dyadic subdivision trees `SubdivTreeValid` at rational
threshold `7357 / 10000 < 2 / e` on `[0, 7/2 - N/8]^N` for `4 ≤ N ≤ 7` establishes
`‖iteratedDeriv 8 f 0 / 8!‖ ≤ 2 / e` for all nonvanishing holomorphic `f : 𝔻 → 𝔻`. -/
@[open_question, search_keys "Krzyz conjecture n=8" "Laurent sum of squares certificate" "concave T-operator interpolation" "Wikstrom 2026"]
def KrzyzEighthFromFourToSevenSubdivTrees : Prop :=
  (∀ (N : ℕ), 4 ≤ N → N ≤ 7 →
    ∃ tree : SubdivTree N,
      SubdivTreeValid (fun _ : Fin N => 0)
        (fun _ : Fin N => (7 / 2 : ℝ) - (N : ℝ) / 8) (7357 / 10000) tree) →
    KrzyzEighthBoundProp

/-- Proof of `KrzyzEighthFromFourToSevenSubdivTrees`. -/
theorem krzyzEighthFromFourToSevenSubdivTrees_proved :
    KrzyzEighthFromFourToSevenSubdivTrees :=
  krzyz_eighth_of_four_to_seven_trees

/-- **Agler–McCarthy Simple-Root Polynomial Entropy Bound at Degree Eight (`N = 8`)**:
every degree-8 polynomial `bFun α` with eight distinct unit-circle roots (`‖α j‖ = 1`,
`bCoeff α 8 = 1`) whose square `e^{-t} (bFun α)^2` matches the Taylor coefficients up to degree 8
of an 8-atom singular inner function satisfies `|a_8| ≤ 2 / e`. -/
@[open_question, search_keys "Agler McCarthy entropy conjecture" "Lei Zhang 2026" "Krzyz full support N=8" "Mahler measure Jensen"]
def KrzyzEighthSimpleRootEntropyBound : Prop :=
  ∀ (α : Fin 8 → ℂ),
    Function.Injective α →
    (∀ j : Fin 8, ‖α j‖ = 1) →
    bCoeff α 8 = 1 →
    ∀ (lam : Fin 8 → ℝ),
      (∀ j : Fin 8, 0 ≤ lam j) →
      (∀ k ≤ 8,
        taylorCoeff
            (fun z => Complex.exp (-(∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) k =
          taylorCoeff
            (fun z => ((Real.exp (-(∑ j : Fin 8, lam j)) : ℝ) : ℂ) * (bFun α z) ^ 2) k) →
      ‖taylorCoeff
          (fun z => Complex.exp (-(∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) 8‖ ≤
        2 / Real.exp 1

/-- Proof of `KrzyzEighthSimpleRootEntropyBound`. -/
theorem krzyzEighthSimpleRootEntropyBound_proved :
    KrzyzEighthSimpleRootEntropyBound :=
  simple_root_entropy_eight_le_two_div_e

/-- **Pure-Kernel Exclusion of Three-Atom Stationary Configurations (`N = 3`) for `n = 8`**:
every three-atom Herglotz configuration (`cfg.N = 3`) satisfying the stationary mass bounds
`∀ j, 1/8 ≤ cfg.mass j` and `8/3 ≤ ∑ j, cfg.mass j` satisfies
`‖taylorCoeff (atomicInner cfg) 8‖ < 2 / e`. -/
@[open_question, search_keys "Krzyz conjecture three atoms" "trigonometric Laurent SOS" "Herglotz atomic inner function" "eighth Taylor coefficient"]
def KrzyzEighthThreeAtomDeficientSupportBound : Prop :=
  ∀ (cfg : AtomicConfig),
    cfg.N = 3 →
    (∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j) →
    (8 : ℝ) / cfg.N ≤ (∑ j : Fin cfg.N, cfg.mass j) →
      ‖taylorCoeff (atomicInner cfg) 8‖ < 2 / Real.exp 1

/-- Proof of `KrzyzEighthThreeAtomDeficientSupportBound`. -/
theorem krzyzEighthThreeAtomDeficientSupportBound_proved :
    KrzyzEighthThreeAtomDeficientSupportBound :=
  three_atom_deficient_support_lt

/-! ## Open next questions in the vein -/

/-- **Pure-Kernel Inlining of `4 ≤ N ≤ 7` Subdivision Certificates for `n = 8`**:
construct and elaborate inside Lean 4's kernel valid dyadic subdivision trees `SubdivTree N`
on `[0, 7/2 - N/8]^N` at threshold `7357 / 10000 < 2 / e` for all `4 ≤ N ≤ 7`, discharging the
hypothesis of `krzyz_eighth_of_four_to_seven_trees` without external certificate replay. -/
@[open_question, search_keys "Krzyz conjecture n=8 Lean 4" "SubdivTreeValid" "Laurent SOS certificate kernel" "four to seven atoms"]
def FourToSevenSubdivTreesKernelInlining : Prop :=
  ∀ (N : ℕ), 4 ≤ N → N ≤ 7 →
    ∃ tree : SubdivTree N,
      SubdivTreeValid (fun _ : Fin N => 0)
        (fun _ : Fin N => (7 / 2 : ℝ) - (N : ℝ) / 8) (7357 / 10000) tree

/-- **Krzyż's Conjecture for the Ninth Taylor Coefficient (`n = 9`)**:
does every holomorphic nonvanishing function `f : 𝔻 → 𝔻` (`0 < ‖f z‖ ≤ 1` for all `‖z‖ < 1`)
satisfy `‖iteratedDeriv 9 f 0 / 9!‖ ≤ 2 / e`? -/
@[open_question, search_keys "Krzyz conjecture ninth coefficient" "n=9 nonvanishing bounded holomorphic" "2/e Taylor coefficient" "singular inner function"]
def KrzyzNinthCoefficientConjecture : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
      ‖iteratedDeriv 9 f 0 / (Nat.factorial 9 : ℂ)‖ ≤ 2 / Real.exp 1

end TruthMines.KrzyzEighthExact
