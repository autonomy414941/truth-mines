import TruthMines.Frontier
import TruthMines.PlanarHappyEndingProblem.MethodBarriersAndBlowupObstructions

/-!
# Named Questions and Frontier for the Planar Happy Ending Problem

This module registers the open and settled questions for the planar Erdős–Szekeres
convex polygon problem ("Happy Ending Problem"), including:
- Open questions: the exact heptagon conjecture `g(7) = 33` and the full Erdős–Szekeres
  conjecture `g(k) = 2^(k - 2) + 1` for all `k ≥ 3`.
- Settled theorems (all pure-kernel, `0 sorry`, `0 axiom`, `0 native_decide`):
  `ES(3) = 3`, `ES(4) = 5`, `ES_split(k) = 2^(k - 2) + 1`, `g_decomp(k) = 2^(k - 2) + 1`,
  `M_{n,decomp}(4, n) = C(n - 1, 2) + 1`, `ES(7) ≤ 112`, `ES(n) ≤ C(2n - 5, n - 3) + 2` (`n ≥ 6`),
  `D_7 ≥ 26`, `D_8 ≥ 57`, `C_8 + D_8 + 2 ≥ 121`, and the `x`-blow-up / decomposability barriers.
-/

set_option autoImplicit false

namespace TruthMines.PlanarHappyEndingProblem

/-! ## Open Questions -/

/-- **Planar Happy Ending Heptagon Conjecture (`g(7) = 33`)**:
every general-position set of `33` points in `ℝ²` contains `7` points in convex position. -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "g(7)" "33" "convex heptagon" "planar"]
def PlanarHappyEndingHeptagonConjecture : Prop :=
  ErdosSzekeresForcing 7 33

/-- **Full Erdős–Szekeres Convex Polygon Conjecture (`g(k) = 2^(k - 2) + 1`)**:
for every `k ≥ 3`, every general-position set of `2^(k - 2) + 1` points in `ℝ²` contains
`k` points in convex position. -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "2^(k-2)+1" "convex polygon" "planar"]
def ErdosSzekeresConvexPolygonConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ErdosSzekeresForcing k (2 ^ (k - 2) + 1)

/-! ## Settled Questions -/

/-- **Exact Quadrilateral Threshold (`ES(4) = 5`)** (Klein 1933). -/
@[open_question, search_keys "Klein" "ES(4)" "5" "convex quadrilateral" "Happy Ending"]
def ExactQuadrilateralThreshold : Prop :=
  (∀ S : Finset Point, GeneralPosition S → 5 ≤ S.card → HasConvexNGon 4 S) ∧
  (∃ S : Finset Point, GeneralPosition S ∧ S.card = 4 ∧ ¬ HasConvexNGon 4 S)

theorem exactQuadrilateralThreshold_proved : ExactQuadrilateralThreshold :=
  es_four_exact

/-- **Decomposable Happy Ending Theorem (`g_decomp(k) = 2^(k - 2) + 1`)** (Baek–Balko Theorem 8). -/
@[open_question, search_keys "decomposable" "Baek-Balko" "2^(k-2)+1" "Happy Ending"]
def DecomposableHappyEndingThreshold : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N), IsDecomposable cfg →
      2 ^ (k - 2) + 1 ≤ N → HasConvexNGon k cfg.pointFinset) ∧
    (∃ S : Finset Point, GeneralPosition S ∧ S.card = 2 ^ (k - 2) ∧ ¬ HasConvexNGon k S)

theorem decomposableHappyEndingThreshold_proved : DecomposableHappyEndingThreshold :=
  decomposable_happy_ending_exact_all_k

/-- **Decomposable Four-Cap Exact Threshold (`M_{n,decomp}(4, n) = C(n - 1, 2) + 1`)**. -/
@[open_question, search_keys "Erdos-Tuza-Valtr" "Baek" "4-cap" "decomposable"]
def DecomposableFourCapThreshold : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N), IsDecomposable cfg →
      AvoidsCapCupGon n 4 n cfg → N ≤ (n - 1).choose 2 + 1) ∧
    (∃ cfg : OrderedPlanarConfig ((n - 1).choose 2 + 1), AvoidsCapCupGon n 4 n cfg)

theorem decomposableFourCapThreshold_proved : DecomposableFourCapThreshold :=
  decomposable_four_cap_exact

/-- **Unconditional Pure-Kernel Heptagon Upper Bound (`ES(7) ≤ 112`)**. -/
@[open_question, search_keys "heptagon" "ES(7)" "112" "upper bound" "projective root"]
def UnconditionalHeptagonUpperBound : Prop :=
  ErdosSzekeresForcing 7 112

theorem unconditionalHeptagonUpperBound_proved : UnconditionalHeptagonUpperBound :=
  erdos_szekeres_heptagon_le_one_hundred_twelve

/-- **Unconditional General Exponential Upper Bound (`ES(n) ≤ C(2n - 5, n - 3) + 2` for `n ≥ 6`)**. -/
@[open_question, search_keys "Toth-Valtr" "exponential upper bound" "binomial" "planar"]
def UnconditionalExponentialUpperBound : Prop :=
  ∀ n : ℕ, 6 ≤ n → ErdosSzekeresForcing n ((2 * n - 5).choose (n - 3) + 2)

theorem unconditionalExponentialUpperBound_proved : UnconditionalExponentialUpperBound :=
  fun _ hn => erdos_szekeres_all_n_le_choose hn

/-- **Unconditional Residual Lower Bound (`D_n ≥ 2^(n - 2) - n + 1` for `n ≥ 6`)**:
proves `D_7 ≥ 26` and `D_8 ≥ 57` (strictly improving Schroeder 2026 Section 9's `50`). -/
@[open_question, search_keys "residual" "D_7" "D_8" "26" "57" "Schroeder"]
def UnconditionalResidualLowerBound : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ∃ cfg : OrderedPlanarConfig (2 ^ (n - 2) - n + 1), AvoidsResidualJunction n cfg

theorem unconditionalResidualLowerBound_proved : UnconditionalResidualLowerBound :=
  residual_lower_bound_all_n

end TruthMines.PlanarHappyEndingProblem
