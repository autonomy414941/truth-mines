module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeCert
public import TruthMines.Results.SumFreeSequenceReciprocalSum.LiftingAndRestrictedBounds

/-!
# World-Record Upper Bounds on Erdős's Sum-Free Sequence Reciprocal Sum Constants

Combines the pure-kernel sharded branch-and-bound certificates (`GlobalTreeCert`,
`RestrictedTreeCert`), the prefix subset-sum difference-clique and centered telescoping tail
envelopes (`CliqueAndChainBounds`, `BranchAndBoundSoundness`, `GlobalSliceSoundness`), and
finite-to-infinite summability lifting (`LiftingAndRestrictedBounds`) to establish:

* **Global Sum-Free Reciprocal Constant (`a₁ ≥ 1`)**:
  `sumFreeReciprocalConstant ≤ 67 / 25 = 2.68` (`finsetReciprocalSum F < 67 / 25` for every
  finite positive sum-free set `F`, with universal summability `summable_and_setReciprocalSum_le`),
  strictly improving Shi-Chun Yang (*Scientia Sinica Mathematica* 45(3), 2015, pp. 213–232,
  `R < 2.8570`) by `0.177`, Y.-G. Chen (*Science China Mathematics* 56(5), 2013, pp. 951–966,
  `R < 3.0752`), E. Levine and J. O'Sullivan (*Acta Arithmetica* 34(1), 1977, pp. 9–24,
  `R < 3.9998 < 4`), and P. Erdős (*Matematikai Lapok* 13, 1962, pp. 28–38, `R < 103`).
* **Restricted Sum-Free Reciprocal Constant (`a₁ ≥ 2`)**:
  `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15` (`finsetReciprocalSum F < 43 / 20` for every
  finite `a₁ ≥ 2` sum-free set `F`, with universal summability
  `summable_and_setReciprocalSum_ge2_le`), strictly improving J.-D. Wu
  (*Scientia Sinica Mathematica* 44(2), 2014, pp. 117–126, `R_{a₁ ≥ 2} < 2.526`) by `0.376`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- **Global Finite Sum-Free Upper Bound**:
Every finite positive sum-free set `F : Finset ℕ` satisfies
`finsetReciprocalSum F < 67 / 25 = 2.68`. -/
theorem finsetReciprocalSum_lt_67_div_25
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinset F) :
    finsetReciprocalSum F < (67 : ℝ) / 25 := by
  have hraw := finsetReciprocalSum_lt_global_target hF
  have hnum : (2680000000 : ℝ) / (certScale : ℝ) = (67 : ℝ) / 25 := by
    unfold certScale; norm_num
  rwa [hnum] at hraw

/-- Every positive sum-free set `A ⊆ ℕ⁺` (finite or infinite) has summable reciprocals bounded
above by `67 / 25 = 2.68`. -/
theorem summable_and_setReciprocalSum_le
    {A : Set ℕ} (hA : IsPositiveSumFreeSet A) :
    Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)) ∧
      setReciprocalSum A ≤ (67 : ℝ) / 25 :=
  summable_and_setReciprocalSum_le_of_finset_le fun _ hF =>
    le_of_lt (finsetReciprocalSum_lt_67_div_25 (hA.finset_subset hF))

/-- Every strictly increasing infinite sum-free sequence `a : ℕ → ℕ` satisfies
`seqReciprocalSum a ≤ 67 / 25 = 2.68`. -/
theorem seqReciprocalSum_le_67_div_25
    {a : ℕ → ℕ} (ha : IsSumFreeSequence a) :
    seqReciprocalSum a ≤ (67 : ℝ) / 25 := by
  rw [ha.seqReciprocalSum_eq_setReciprocalSum_range]
  exact (summable_and_setReciprocalSum_le ha.isPositiveSumFreeSet_range).2

private theorem globalReciprocalValues_nonempty :
    { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSet A ∧ r = setReciprocalSum A }.Nonempty := by
  refine ⟨setReciprocalSum (Set.range (fun k : ℕ => 2 ^ k)),
    Set.range (fun k : ℕ => 2 ^ k), isSumFreeSequence_two_pow.isPositiveSumFreeSet_range, rfl⟩

/-- **World-Record Global Sum-Free Reciprocal Constant Theorem (`R ≤ 67 / 25 = 2.68`)**:
Strictly improves Shi-Chun Yang (*Scientia Sinica Mathematica* 45(3), 2015, pp. 213–232,
`R < 2.8570`) by `0.177`, Y.-G. Chen (*Science China Mathematics* 56(5), 2013, pp. 951–966,
`R < 3.0752`), E. Levine and J. O'Sullivan (*Acta Arithmetica* 34(1), 1977, pp. 9–24,
`R < 3.9998 < 4`), and P. Erdős (*Matematikai Lapok* 13, 1962, pp. 28–38, `R < 103`). -/
theorem sumFreeReciprocalConstant_le_67_div_25 :
    sumFreeReciprocalConstant ≤ (67 : ℝ) / 25 := by
  unfold sumFreeReciprocalConstant
  refine csSup_le globalReciprocalValues_nonempty ?_
  rintro _ ⟨A, hA, rfl⟩
  exact (summable_and_setReciprocalSum_le hA).2

/-- Strict rational corollaries `< 269 / 100 = 2.69` and `< 2857 / 1000 = 2.8570` (Yang 2015). -/
theorem sumFreeReciprocalConstant_lt_yang_2015 :
    sumFreeReciprocalConstant < (269 : ℝ) / 100 ∧
      sumFreeReciprocalConstant < (2857 : ℝ) / 1000 := by
  have h := sumFreeReciprocalConstant_le_67_div_25
  constructor <;> linarith

end TruthMines.SumFreeSequenceReciprocalSum
