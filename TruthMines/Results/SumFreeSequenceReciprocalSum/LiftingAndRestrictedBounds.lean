module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TruthMines.Results.SumFreeSequenceReciprocalSum.BranchAndBoundSoundness
public import TruthMines.Results.SumFreeSequenceReciprocalSum.RestrictedTreeCert

/-!
# Finite-to-Infinite Lifting and Restricted (`a₁ ≥ 2`) World-Record Bounds

Establishes:
1. Generic finite-to-infinite `Summable` and `tsum` lifting from `Finset` reciprocal bounds to
   arbitrary `Set ℕ` and strictly increasing sequences `a : ℕ → ℕ`.
2. The upper bound `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15` on restricted sum-free sets
   (`a₁ ≥ 2`), strictly improving J.-D. Wu (*Scientia Sinica Mathematica* 44(2), 2014,
   pp. 117–126, `R_{a₁ ≥ 2} < 2.526`) by `0.376`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-! ## Part 1: Generic Finite-to-Infinite Summability and Supremum Lifting -/

/-- If every finite subset `F ⊆ A` has `finsetReciprocalSum F ≤ B`, then `A` has summable
reciprocals and `setReciprocalSum A ≤ B`. -/
theorem summable_and_setReciprocalSum_le_of_finset_le
    {A : Set ℕ} {B : ℝ}
    (hfin : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → finsetReciprocalSum F ≤ B) :
    Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)) ∧ setReciprocalSum A ≤ B := by
  classical
  have hsub_le : ∀ u : Finset A, ∑ x ∈ u, (1 : ℝ) / (x.1 : ℝ) ≤ B := by
    intro u
    let F : Finset ℕ := u.image Subtype.val
    have hinj : Set.InjOn (Subtype.val : A → ℕ) (u : Set A) :=
      fun _ _ _ _ h => Subtype.ext h
    have hF_sub : (F : Set ℕ) ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hsum_eq : ∑ x ∈ u, (1 : ℝ) / (x.1 : ℝ) = finsetReciprocalSum F := by
      unfold finsetReciprocalSum
      symm
      exact Finset.sum_image fun a ha b hb h => hinj ha hb h
    rw [hsum_eq]
    exact hfin F hF_sub
  have hnonneg : ∀ x : A, 0 ≤ (1 : ℝ) / (x.1 : ℝ) := fun _ => by positivity
  have hsum : Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)) :=
    summable_of_sum_le hnonneg hsub_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hsub_le⟩

/-! ## Part 2: Restricted (`a₁ ≥ 2`) Upper Bound (`R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15`) -/

/-- **Restricted Finite Sum-Free Upper Bound**:
Every finite positive sum-free set `F` with `∀ x ∈ F, 2 ≤ x` satisfies
`finsetReciprocalSum F < 43 / 20 = 2.15`. -/
theorem finsetReciprocalSum_ge2_lt_43_div_20
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinsetGe2 F) :
    finsetReciprocalSum F < (43 : ℝ) / 20 := by
  obtain ⟨packedTree, htree⟩ := restrictedCertTree_verified
  have hraw := finsetReciprocalSum_lt_of_verifyPackedSumFreeTree
    restrictedAllTmplSpecs_verified htree hF.1 hF.2
  have hnum : ((2150000000 : ℕ) : ℝ) / (certScale : ℝ) = (43 : ℝ) / 20 := by
    unfold certScale; norm_num
  rwa [hnum] at hraw

/-- Every positive sum-free set `A` with `∀ x ∈ A, 2 ≤ x` (finite or infinite) has summable
reciprocals bounded above by `43 / 20 = 2.15`. -/
theorem summable_and_setReciprocalSum_ge2_le
    {A : Set ℕ} (hA : IsPositiveSumFreeSetGe2 A) :
    Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)) ∧
      setReciprocalSum A ≤ (43 : ℝ) / 20 :=
  summable_and_setReciprocalSum_le_of_finset_le fun _ hF =>
    le_of_lt (finsetReciprocalSum_ge2_lt_43_div_20 (hA.finset_subset hF))

/-- Every strictly increasing infinite sum-free sequence `a : ℕ → ℕ` with `2 ≤ a 0` satisfies
`seqReciprocalSum a ≤ 43 / 20 = 2.15`. -/
theorem seqReciprocalSum_ge2_le_43_div_20
    {a : ℕ → ℕ} (ha : IsSumFreeSequence a) (ha0 : 2 ≤ a 0) :
    seqReciprocalSum a ≤ (43 : ℝ) / 20 := by
  rw [ha.seqReciprocalSum_eq_setReciprocalSum_range]
  exact (summable_and_setReciprocalSum_ge2_le (ha.isPositiveSumFreeSetGe2_range ha0)).2

private theorem ge2ReciprocalValues_nonempty :
    { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSetGe2 A ∧ r = setReciprocalSum A }.Nonempty := by
  refine ⟨setReciprocalSum (Set.range (fun k : ℕ => 2 ^ (k + 1))),
    Set.range (fun k : ℕ => 2 ^ (k + 1)), ?_, rfl⟩
  exact isSumFreeSequence_two_pow_succ.isPositiveSumFreeSetGe2_range (by decide)

/-- **World-Record Restricted Sum-Free Reciprocal Constant Theorem (`R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15`)**:
Strictly improves J.-D. Wu (*Scientia Sinica Mathematica* 44(2), 2014, pp. 117–126,
`R_{a₁ ≥ 2} < 2.526`) by `0.376`. -/
theorem sumFreeReciprocalConstantGe2_le_43_div_20 :
    sumFreeReciprocalConstantGe2 ≤ (43 : ℝ) / 20 := by
  unfold sumFreeReciprocalConstantGe2
  refine csSup_le ge2ReciprocalValues_nonempty ?_
  rintro _ ⟨A, hA, rfl⟩
  exact (summable_and_setReciprocalSum_ge2_le hA).2

/-- Strict rational corollaries `< 54 / 25 = 2.16` and `< 1263 / 500 = 2.526` (Wu 2014). -/
theorem sumFreeReciprocalConstantGe2_lt_wu_2014 :
    sumFreeReciprocalConstantGe2 < (54 : ℝ) / 25 ∧
      sumFreeReciprocalConstantGe2 < (1263 : ℝ) / 500 := by
  have h := sumFreeReciprocalConstantGe2_le_43_div_20
  constructor <;> linarith

end TruthMines.SumFreeSequenceReciprocalSum
