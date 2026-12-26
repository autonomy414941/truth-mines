module

public import TruthMines.Results.KrzyzEighthExact.Statement

/-!
# Open Questions for Krzyż's Eighth Coefficient (`n = 8`)

The settled pure-kernel reductions, simple-root entropy bound, and three-atom exclusion live in
`Statement.lean` and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.KrzyzEighthExact

/-- **Pure-Kernel Inlining of `4 ≤ N ≤ 7` Subdivision Certificates for `n = 8`**:
construct and elaborate inside Lean 4's kernel valid dyadic subdivision trees `SubdivTree N`
on `[0, 7/2 - N/8]^N` at threshold `7357 / 10000 < 2 / e` for all `4 ≤ N ≤ 7`, discharging the
hypothesis of `krzyz_eighth_of_four_to_seven_trees` without external certificate replay. -/
def FourToSevenSubdivTreesKernelInlining : Prop :=
  ∀ (N : ℕ), 4 ≤ N → N ≤ 7 →
    ∃ tree : SubdivTree N,
      SubdivTreeValid (fun _ : Fin N => 0)
        (fun _ : Fin N => (7 / 2 : ℝ) - (N : ℝ) / 8) (7357 / 10000) tree

/-- **Krzyż's Conjecture for the Ninth Taylor Coefficient (`n = 9`)**:
does every holomorphic nonvanishing function `f : 𝔻 → 𝔻` (`0 < ‖f z‖ ≤ 1` for all `‖z‖ < 1`)
satisfy `‖iteratedDeriv 9 f 0 / 9!‖ ≤ 2 / e`? -/
def KrzyzNinthCoefficientConjecture : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
      ‖iteratedDeriv 9 f 0 / (Nat.factorial 9 : ℂ)‖ ≤ 2 / Real.exp 1

end TruthMines.Results.KrzyzEighthExact
