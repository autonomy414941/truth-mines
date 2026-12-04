import TruthMines.Frontier
import TruthMines.OpenlyDisjointCycles.Main

/-!
# Named Questions and Frontier for Openly Disjoint Cycles in Regular Digraphs

This module registers our formal upper bounds for Seymour's problem on openly disjoint cycles
through a vertex of a regular digraph (`seymourNumber r`, denoted `c_r`), matching
`experiments/openly-disjoint-cycles/README.md`:

* `OpenlyDisjointCyclesSevenNinthsBound`: proves `c_10 ≤ 8`, `c_27 ≤ 21`,
  `c_r ≤ 8 ⌈r / 10⌉`, `c_r ≤ 21 ⌈r / 27⌉` (hence `9 c_r ≤ 7 r + 182`, improving the `5/6`
  asymptotic upper bound of Chen–Wu–Chen `arXiv:2610.41372` to `7/9` in Lean 4), and non-vacuity
  `c_r ≥ 1` for all `r ≥ 1`.

Scope note: the Lean development verifies the two explicit regular digraphs `D(1, 4)` (`88`
vertices, `r = 10`, `c ≤ 8`) and `D(3, 12)` (`240` vertices, `r = 27`, `c ≤ 21`) via
`decide +kernel` together with blow-up scaling and Hall matching-deletion monotonicity. The
general two-sided family `D(b, l)`, `c_61 ≤ 47`, and the asymptotic bound
`lim c_r / r ≤ 3 - √5 ≈ 0.7639` are proved on paper in
`experiments/openly-disjoint-cycles/README.md` (and verified by Python scripts up to degree `70`),
and Seymour's question for `r ∈ {4, 5}` remains open.
-/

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

/-! ## Settled questions -/

/-- **Upper Bounds Below `5/6` for Seymour's Openly Disjoint Cycles Number `c_r`** (improving
Chen–Wu–Chen `arXiv:2610.41372`'s `5 ⌈r / 6⌉` bound to `21 ⌈r / 27⌉` in Lean 4, with
`lim c_r / r ≤ 3 - √5` proved on paper in `experiments/openly-disjoint-cycles/README.md`):
proves `c_r ≥ 1` for `r ≥ 1`, `c_10 ≤ 8`, `c_27 ≤ 21`, `c_r ≤ 8 ⌈r / 10⌉`, `c_r ≤ 21 ⌈r / 27⌉`,
and `9 c_r ≤ 7 r + 182`. Settled by `openly_disjoint_cycles_seven_ninths` (the exact limit
`lim c_r / r` and Seymour's question at `r = 4, 5` remain open). -/
@[open_question, search_keys "openly disjoint cycles" "Seymour" "regular digraph" "Steiner" "Chen-Wu-Chen" "c_r"]
def OpenlyDisjointCyclesSevenNinthsBound : Prop :=
  OpenlyDisjointCyclesSevenNinthsStatement

/-- Proof of `OpenlyDisjointCyclesSevenNinthsBound` from `openly_disjoint_cycles_seven_ninths`. -/
theorem openlyDisjointCyclesSevenNinthsBound_proved : OpenlyDisjointCyclesSevenNinthsBound :=
  openly_disjoint_cycles_seven_ninths

end TruthMines.OpenlyDisjointCycles
