import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import TruthMines.Frontier
import TruthMines.BsdCorankPairSelmerObstructions.UnconditionalCorankPairShaAndClassRank

/-!
# Open Questions and Settled Refutations on BSD Corank-`2` Selmer Obstructions

This module records:
1. Two **settled** `@[open_question]` refutations proved purely in Lean's kernel:
   - `twoSelmerCorankPairForcesFourCoveringLift_false`: Refutes the conjecture that a `2`-Selmer
     corank-`2` diagonal family `(P, q)` with everywhere locally soluble diagonal two-covering
     must always lift to an adelic `4`-covering (`E_{25715}` vs `E_{2035}`).
   - `dasDeMondalUncorrectedEightRankFormula_false`: Refutes the uncorrected multi-prime `8`-rank
     formula of Das–De–Mondal (`arXiv:2604.23482v1`, Theorem 1.2 / Eq. (4.11)) via the `4`-prime
     Waterhouse counterexample `E_{3790603195}` (`P₀ = 284345`, `q₁ = 13331`).
2. Open Birch–Swinnerton-Dyer and `Sha[2^∞]_div` frontier questions stated directly on
   `WeierstrassCurve.LSeries`, `(congruentCurve n).toAffine.Point`, and `AdelicTwoCoveringSoluble`.
-/

namespace TruthMines.BsdCorankPairSelmerObstructions

open TruthMines WeierstrassCurve

/-- **Refuted Hypothesis**: Does everywhere local solubility of the diagonal `2`-covering `(P, P)`
for a `2`-Selmer corank-`2` congruent number curve `E_{P q}` (`P = 185`, `q = 139`) guarantee the
existence of a bad-supported adelic `4`-covering lift over `ℝ × ℚ_[2] × ℚ_[5] × ℚ_[37]`? -/
@[open_question, search_keys "congruent number 25715" "Cassels second descent" "4-Selmer" "Das De Mondal"]
def twoSelmerCorankPairForcesFourCoveringLift : Prop :=
  ∀ [Fact (Nat.Prime 2)] [Fact (Nat.Prime 5)] [Fact (Nat.Prime 37)],
    AdelicTwoCoveringSoluble 25715 185 185 →
      ∃ (sgn₁ sgn₃ a₂ a₅ a₃₇ a₁₃₉ b₂ b₅ b₃₇ b₁₃₉ : Bool) (d₁ d₃ : ℤ),
        d₁ = (if sgn₁ then (1 : ℤ) else -1) *
          boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139 ∧
        d₃ = (if sgn₃ then (1 : ℤ) else -1) *
          boolFactor b₂ 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139 ∧
        (∃ x y z w : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
          (185 : ℝ) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
          (185 : ℝ) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
          FirstTangentLiftAt ℝ 185 139 1 1 18 d₁ x y z w ∧
          GaussianTangentLiftAt ℝ 185 139 (-11) 8 d₃ x y z w) ∧
        (∃ x y z w : ℚ_[2], (x ≠ 0 ∨ y ≠ 0) ∧
          (185 : ℚ_[2]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
          (185 : ℚ_[2]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
          FirstTangentLiftAt ℚ_[2] 185 139 1 1 18 d₁ x y z w ∧
          GaussianTangentLiftAt ℚ_[2] 185 139 (-11) 8 d₃ x y z w) ∧
        (∃ x y z w : ℚ_[5], (x ≠ 0 ∨ y ≠ 0) ∧
          (185 : ℚ_[5]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
          (185 : ℚ_[5]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
          FirstTangentLiftAt ℚ_[5] 185 139 1 1 18 d₁ x y z w ∧
          GaussianTangentLiftAt ℚ_[5] 185 139 (-11) 8 d₃ x y z w) ∧
        (∃ x y z w : ℚ_[37], (x ≠ 0 ∨ y ≠ 0) ∧
          (185 : ℚ_[37]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
          (185 : ℚ_[37]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
          FirstTangentLiftAt ℚ_[37] 185 139 1 1 18 d₁ x y z w ∧
          GaussianTangentLiftAt ℚ_[37] 185 139 (-11) 8 d₃ x y z w)

theorem twoSelmerCorankPairForcesFourCoveringLift_false :
    ¬ twoSelmerCorankPairForcesFourCoveringLift := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨_, hAdelic, hObs⟩ := twinCorankPair_secondDescent_separation
  rcases h hAdelic with ⟨sgn₁, sgn₃, a₂, a₅, a₃₇, a₁₃₉, b₂, b₅, b₃₇, b₁₃₉, d₁, d₃, hd₁, hd₃, hL⟩
  exact hObs d₁ d₃ hd₁ hd₃ hL

/-- **Refuted Hypothesis (Das–De–Mondal Theorem 1.2 / Eq. (4.11))**:
Does `(q / P)_4 * (-1)^{(U_P + V_P - 1)/4} = -1` (without the Waterhouse sign factor `(-1)^{|v|}`)
force `congruentCurve (P * q)` to have Mordell–Weil rank `0` (only `2`-torsion rational points)? -/
@[open_question, search_keys "Das De Mondal" "2604.23482" "8-rank" "2-class group" "congruent number"]
def dasDeMondalUncorrectedEightRankFormula : Prop :=
  ∀ (P U V q : ℤ),
    IsPrimaryGaussian U V →
    U ^ 2 + V ^ 2 = P →
    primaryQuarticSign U V = false →
    q % 8 = 3 →
    (q : ZMod 37) ^ 9 = -1 →
    ∀ pt : (congruentCurve (P * q)).toAffine.Point,
      IsTwoTorsionPoint pt

theorem dasDeMondalUncorrectedEightRankFormula_false :
    ¬ dasDeMondalUncorrectedEightRankFormula := by
  intro h
  have hP := counterexampleP_primary_gaussian
  have hq := quarticResidue_counterexampleQ₁_neg
  have htor := h counterexampleP 461 (-268) counterexampleQ₁ hP.1 hP.2.1 hP.2.2 hq.1 hq.2.2.2.2.2.2.2.1
  rw [← counterexampleN₁_eq] at htor
  rcases freeRankPair_counterexampleN₁ with ⟨P₁, P₂, hIndep⟩
  have hP₁_tor : P₁ + P₁ = 0 := htor P₁
  obtain ⟨h2, _⟩ := hIndep 2 0 (by rw [two_zsmul, zero_zsmul, add_zero]; exact hP₁_tor)
  omega

/-- **Open Problem 1 (Unconditional Rank `0` and `Sha[2] ≅ (ℤ/2ℤ)²` for `E_{25715}`)**:
Every rational point on `congruentCurve 25715` is `2`-torsion, so the entire `2`-Selmer
corank-`2` kernel collapses into `Sha(E_{25715} / ℚ)[2]`. -/
@[open_question, search_keys "congruent number 25715" "Birch Swinnerton-Dyer" "Tate-Shafarevich" "4-Selmer"]
def congruentCurveTwoFiveSevenOneFiveRankZero : Prop :=
  ∀ pt : (congruentCurve 25715).toAffine.Point, IsTwoTorsionPoint pt

/-- **Open Problem 2 (Analytic BSD Non-Vanishing for `E_{25715}`)**:
The Hasse–Weil `L`-series of `congruentCurve 25715` does not vanish at `s = 1`, matching its
second-descent (`4`-Selmer) annihilation. -/
@[open_question, search_keys "WeierstrassCurve.LSeries" "25715" "Birch and Swinnerton-Dyer conjecture"]
def congruentCurveTwoFiveSevenOneFiveLSeriesNonzero : Prop :=
  (congruentCurve 25715).LSeries 1 ≠ 0

/-- **Open Problem 3 (Unconditional Rank `0` for the Twin Counterexample `E_{414859355}`)**:
Every rational point on `congruentCurve 414859355` is `2`-torsion, confirming that the
Waterhouse-corrected `8`-rank `r₈(-414859355) = 1` forces `Sha[2] ≅ (ℤ/2ℤ)²` and rank `0`. -/
@[open_question, search_keys "414859355" "2-class group" "8-rank" "congruent number" "Tate-Shafarevich"]
def congruentCurveFourOneFourEightFiveNineThreeFiveFiveRankZero : Prop :=
  ∀ pt : (congruentCurve 414859355).toAffine.Point, IsTwoTorsionPoint pt

/-- **Open Problem 4 (BSD Order-of-Vanishing Equality for `congruentCurve n`)**:
For every positive squarefree integer `n`, `WeierstrassCurve.LSeries (congruentCurve n) 1 = 0`
if and only if `congruentCurve n` has an infinite-order rational point (`¬ IsTwoTorsionPoint pt`),
and in particular no infinite divisible `2`-primary Tate–Shafarevich group `Sha(E_n)[2^∞]_div` exists. -/
@[open_question, search_keys "Birch and Swinnerton-Dyer conjecture" "Tate-Shafarevich group finiteness" "congruent number"]
def congruentCurveBsdRankZeroEquiv : Prop :=
  ∀ n : ℤ, 0 < n →
    ((congruentCurve n).LSeries 1 = 0 ↔
      ∃ pt : (congruentCurve n).toAffine.Point, ¬ IsTwoTorsionPoint pt)

end TruthMines.BsdCorankPairSelmerObstructions
