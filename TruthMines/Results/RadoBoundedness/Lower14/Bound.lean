module

public import TruthMines.Results.RadoBoundedness.Lower14.Replay
public import TruthMines.Results.RadoBoundedness.MainBound

/-!
# Four colours force a positive solution to x + 14y = 2z

The LRAT refutation gives a finite augmented witness. Colour focusing then
gives a monochromatic solution with every coordinate positive.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

-- The empty clause is record 26,433. Each command checks at most
-- 1,000 records under the default budget. Finish requires the empty clause.
replay_14_init "four-colour-refutation.lrat"
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000
replay_14_step 1000

private theorem noModel14 : Lower14.Model → False :=
  replay_14_finish

theorem not_rado_1_14_neg_2 : ¬ RadoCondition (![1, 14, -2] : Fin 3 → ℤ) := by
  unfold RadoCondition
  decide +kernel

/-- Every four-colouring of the positive integers has a monochromatic positive
solution to this non-Rado equation. -/
theorem minColours_1_14_neg_2_ge_5 : 5 ≤ minColours ![1, 14, -2] := by
  exact PositiveTransfer.lt_minColours_of_augmented (a := 1) (b := 14) (c := 2)
    (by decide) (by decide) (by decide) (Lower14.augmented_of_no_model noModel14)
    (avoidsColoring_12 _ not_rado_1_14_neg_2)

end TruthMines.RadoBoundedness
