import TruthMines.Frontier
import TruthMines.OpenlyDisjointCycles.Main
import TruthMines.OpenlyDisjointCycles.QuarticAsymptoticBound
import TruthMines.OpenlyDisjointCycles.UncappedTwoSidedDigraph

/-!
# Named Questions and Frontier for Openly Disjoint Cycles in Regular Digraphs

This module registers our formal upper bounds and open next questions for Seymour's 2005 problem on
openly disjoint directed cycles through a vertex of an `r`-regular simple digraph
(`seymourNumber r`, denoted `c_r`), addressing Problem 2 of Steiner (`arXiv:2604.13700v2`) and
Problem 1.5 of Chen, Wu, and Chen (`arXiv:2610.41372v1`):

* `OpenlyDisjointCyclesSevenNinthsBound` (**settled**): finite kernel-certificate bounds
  `c_10 ≤ 8`, `c_27 ≤ 21`, `c_r ≤ 8 ⌈r / 10⌉`, `c_r ≤ 21 ⌈r / 27⌉` (`9 c_r ≤ 7 r + 182`), and
  non-vacuity `c_r ≥ 1` for `r ≥ 1`.
* `OpenlyDisjointCyclesQuarticAsymptoticBound` (**settled**): symbolic all-parameter verification of
  the uncapped transitive-chain regular digraph family `D*(b, l)` (`2 b r = l(l + 1)`), proving:
  1. `c_{r(b, l)} ≤ t*(b, l)` for every admissible pair `(b, l)`, together with concrete finite
     improvements `c_34 ≤ 27`, `c_58 ≤ 45`, `c_99 ≤ 76`, `c_342 ≤ 261` (`261 / 342 = 29 / 38 <
     3 - √5`), and `c_1600180 ≤ 1219049`;
  2. Unconditional all-degree linear bounds strictly below `3 - √5 ≈ 0.7639320225`:
     `38 c_r ≤ 29 r + 9889` and `50000 c_r ≤ 38091 r + 60952450000` (`38091 / 50000 = 0.76182 <
     3 - √5`);
  3. Exact asymptotic upper bound `∀ ε > 0, ∃ R, ∀ r ≥ R, (c_r : ℝ) / r < C* + ε` where
     `C* = quarticConstant = inf_{w ∈ (0, 1)} (w⁴ + 4 w³ - 2 w² + 4 w + 1) / (8 w)` is attained at
     the unique positive root `w* ≈ 0.5499264735` of `3 w⁴ + 8 w³ - 2 w² - 1 = 0`, enclosed to nine
     decimal digits as `0.761819594 < C* < 0.761819595 < 38091 / 50000 < 3 - √5`;
  4. Exact family optimality `C* < (t*(b, l) : ℝ) / r(b, l)` for every admissible `(b, l)`, showing
     that `C*` is the infimum of the certified separator ratios for `D*(b, l)` and strictly breaks the `3 - √5` lower barrier
     of the capped family `D(b, l)`.
* Open next questions in the same line:
  - `SeymourOpenlyDisjointCyclesDegreeFour`: `c_4 = 4`;
  - `SeymourOpenlyDisjointCyclesDegreeFive`: `c_5 = 5`;
  - `OpenlyDisjointCyclesSubThreeQuartersAsymptotic`: breaking the `3 / 4 = 0.75` transitive-chain
    slope barrier toward the known lower bound `1 / 6`.
-/

set_option autoImplicit false

namespace TruthMines.OpenlyDisjointCycles

/-- Bundled Lean-verified statement for `OpenlyDisjointCycles`: non-vacuity `c_r ≥ 1` (`r ≥ 1`),
`c_10 ≤ 8`, `c_27 ≤ 21`, and the all-degree bounds `c_r ≤ 8 ⌈r / 10⌉` and `c_r ≤ 21 ⌈r / 27⌉`
(giving `9 c_r ≤ 7 r + 182`). -/
def OpenlyDisjointCyclesSevenNinthsStatement : Prop :=
  (∀ r : ℕ, 0 < r → 0 < seymourNumber r) ∧
  seymourNumber 10 ≤ 8 ∧
  seymourNumber 27 ≤ 21 ∧
  (∀ r : ℕ, seymourNumber r ≤ 8 * ((r + 9) / 10)) ∧
  (∀ r : ℕ, seymourNumber r ≤ 21 * ((r + 26) / 27)) ∧
  (∀ r : ℕ, 9 * seymourNumber r ≤ 7 * r + 182)

/-- Bundled proof of `OpenlyDisjointCyclesSevenNinthsStatement`. -/
theorem openly_disjoint_cycles_seven_ninths : OpenlyDisjointCyclesSevenNinthsStatement :=
  ⟨fun _ hr => seymourNumber_pos hr,
   seymourNumber_ten_le,
   seymourNumber_twentyseven_le,
   seymourNumber_le,
   seymourNumber_le',
   nine_mul_seymourNumber_le⟩

/-- Bundled statement of the uncapped transitive-chain family `D*(b, l)` and its sharp quartic
asymptotic constant `C* ≈ 0.7618195944 < 38091 / 50000 < 3 - √5`. -/
def OpenlyDisjointCyclesQuarticStatement : Prop :=
  (∀ b l : ℕ, AdmissibleUncapped b l →
    seymourNumber (uncappedDegree b l) ≤ uncappedBound b l) ∧
  (∀ b l : ℕ, AdmissibleUncapped b l →
    quarticConstant < (uncappedBound b l : ℝ) / (uncappedDegree b l : ℝ)) ∧
  ((761819594 / 1000000000 : ℝ) < quarticConstant ∧
    quarticConstant < (761819595 / 1000000000 : ℝ) ∧
    (38091 / 50000 : ℝ) < 3 - Real.sqrt 5) ∧
  (seymourNumber 34 ≤ 27 ∧ seymourNumber 58 ≤ 45 ∧ seymourNumber 99 ≤ 76 ∧
    seymourNumber 342 ≤ 261 ∧ seymourNumber 1600180 ≤ 1219049) ∧
  (∀ r : ℕ, 38 * seymourNumber r ≤ 29 * r + 9889) ∧
  (∀ r : ℕ, 50000 * seymourNumber r ≤ 38091 * r + 60952450000) ∧
  (∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    (seymourNumber r : ℝ) / (r : ℝ) < quarticConstant + ε)

/-- Bundled proof of `OpenlyDisjointCyclesQuarticStatement`. -/
theorem openly_disjoint_cycles_quartic : OpenlyDisjointCyclesQuarticStatement := by
  have hencl := quarticConstant_enclosure
  exact ⟨fun _ _ hadm => seymourNumber_uncapped_le hadm,
    fun _ _ hadm => quarticConstant_lt_uncappedRatio hadm,
    ⟨hencl.1, hencl.2.1, hencl.2.2.2.2⟩,
    ⟨seymourNumber_34_le, seymourNumber_58_le, seymourNumber_99_le,
      seymourNumber_342_le, seymourNumber_1600180_le⟩,
    thirtyeight_mul_seymourNumber_le,
    fiftythousand_mul_seymourNumber_le,
    eventually_seymourNumber_div_lt_quarticConstant⟩

/-! ## Settled questions -/

/-- **Upper Bounds Below `5/6` for Seymour's Openly Disjoint Cycles Number `c_r`** (finite
kernel-certificate witnesses `D(1, 4)` and `D(3, 12)` giving `9 c_r ≤ 7 r + 182`):
proves `c_r ≥ 1` for `r ≥ 1`, `c_10 ≤ 8`, `c_27 ≤ 21`, `c_r ≤ 8 ⌈r / 10⌉`, `c_r ≤ 21 ⌈r / 27⌉`,
and `9 c_r ≤ 7 r + 182`. -/
@[open_question, search_keys "openly disjoint cycles" "Seymour" "regular digraph" "Steiner" "Chen-Wu-Chen" "c_r"]
def OpenlyDisjointCyclesSevenNinthsBound : Prop :=
  OpenlyDisjointCyclesSevenNinthsStatement

/-- Proof of `OpenlyDisjointCyclesSevenNinthsBound` from `openly_disjoint_cycles_seven_ninths`. -/
theorem openlyDisjointCyclesSevenNinthsBound_proved : OpenlyDisjointCyclesSevenNinthsBound :=
  openly_disjoint_cycles_seven_ninths

/-- **Sub-`(3 - √5)` Quartic Asymptotic Upper Bound `C* ≈ 0.7618195944` for Openly Disjoint Cycles
in Regular Digraphs**: symbolic verification of the infinite uncapped transitive-chain regular
digraph family `D*(b, l)` (`2 b r = l(l + 1)`), proving `50000 c_r ≤ 38091 r + 60952450000` for all
`r`, `limsup_{r → ∞} c_r / r ≤ C*` with `0.761819594 < C* < 0.761819595 < 3 - √5`, and strict
family optimality `C* < t*(b, l) / r(b, l)` across all admissible `(b, l)`. -/
@[open_question, search_keys "openly disjoint cycles" "Seymour" "regular digraph" "2604.13700" "2610.41372" "3 - sqrt(5)" "quartic"]
def OpenlyDisjointCyclesQuarticAsymptoticBound : Prop :=
  OpenlyDisjointCyclesQuarticStatement

/-- Proof of `OpenlyDisjointCyclesQuarticAsymptoticBound`. -/
theorem openlyDisjointCyclesQuarticAsymptoticBound_proved :
    OpenlyDisjointCyclesQuarticAsymptoticBound :=
  openly_disjoint_cycles_quartic

/-! ## Open next questions in the vein -/

/-- **Seymour's Openly Disjoint Cycles Question at Degree `4`**: Does every finite nonempty
`4`-regular simple digraph have a vertex with `4` openly disjoint directed cycles (`c_4 = 4`)? -/
@[open_question, search_keys "openly disjoint cycles" "4-regular digraph" "Seymour" "c_4 = 4" "2610.41372"]
def SeymourOpenlyDisjointCyclesDegreeFour : Prop :=
  seymourNumber 4 = 4

/-- **Seymour's Openly Disjoint Cycles Question at Degree `5`**: Does every finite nonempty
`5`-regular simple digraph have a vertex with `5` openly disjoint directed cycles (`c_5 = 5`)? -/
@[open_question, search_keys "openly disjoint cycles" "5-regular digraph" "Seymour" "c_5 = 5" "2610.41372"]
def SeymourOpenlyDisjointCyclesDegreeFive : Prop :=
  seymourNumber 5 = 5

/-- **Sub-`3/4` Asymptotic Slope Problem for Openly Disjoint Cycles in Regular Digraphs**:
Does `lim_{r → ∞} c_r / r` lie strictly below the `3 / 4 = 0.75` transitive-chain barrier? -/
@[open_question, search_keys "openly disjoint cycles" "regular digraph" "lim c_r / r" "2604.13700" "2610.41372"]
def OpenlyDisjointCyclesSubThreeQuartersAsymptotic : Prop :=
  ∃ c : ℝ, c < (3 / 4 : ℝ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → (seymourNumber r : ℝ) / (r : ℝ) < c + ε

end TruthMines.OpenlyDisjointCycles
