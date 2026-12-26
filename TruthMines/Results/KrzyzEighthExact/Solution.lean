module

public import TruthMines.Results.KrzyzEighthExact.Statement
import TruthMines.Results.KrzyzEighthExact.SimpleRootEntropy
import TruthMines.Results.KrzyzEighthExact.LaurentSosAndInterpolation
import TruthMines.Results.KrzyzEighthExact.ThreeAtomExclusion

/-!
# Proofs for Krzyż's Eighth Coefficient (`n = 8`)
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.KrzyzEighthExact

open TruthMines.Results.KrzyzUniformBound (AtomicConfig atomicInner)

/-- Unconditional pure-kernel dichotomy reducing Krzyż's conjecture for `n = 8` across all
nonvanishing holomorphic `f : 𝔻 → 𝔻` to deficient-support atomic configurations with
`4 ≤ cfg.N ≤ 7`, `∀ j, 1/8 ≤ cfg.mass j`, and `8 / cfg.N ≤ ∑ j, cfg.mass j < 7 / 2`. -/
private theorem krzyz_eighth_four_to_seven_dichotomy :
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

/-- Proof of `KrzyzEighthFourToSevenSupportDichotomy`. -/
public theorem krzyzEighthFourToSevenSupportDichotomy_proved :
    Claim.krzyzEighthFourToSevenSupportDichotomy_proved :=
  krzyz_eighth_four_to_seven_dichotomy

/-- Proof of `KrzyzEighthFromFourToSevenSubdivTrees`. -/
public theorem krzyzEighthFromFourToSevenSubdivTrees_proved :
    Claim.krzyzEighthFromFourToSevenSubdivTrees_proved :=
  krzyz_eighth_of_four_to_seven_trees

/-- Proof of `KrzyzEighthSimpleRootEntropyBound`. -/
public theorem krzyzEighthSimpleRootEntropyBound_proved :
    Claim.krzyzEighthSimpleRootEntropyBound_proved :=
  simple_root_entropy_eight_le_two_div_e

/-- Proof of `KrzyzEighthThreeAtomDeficientSupportBound`. -/
public theorem krzyzEighthThreeAtomDeficientSupportBound_proved :
    Claim.krzyzEighthThreeAtomDeficientSupportBound_proved :=
  three_atom_deficient_support_lt

end TruthMines.Results.KrzyzEighthExact
