module

public import TruthMines.Results.PermutationArrays.Insert2Symbols
public import TruthMines.Results.PermutationArrays.SmallArrays

/-!
# Lower bounds at 36 distinct lengths up to 600

Each entry gives the length, the lower bound in Bereg, Miah and Islam,
*Efficient Decoding of Permutation Arrays in the Hamming Metric*, Table 1,
and the new lower bound at distance length minus one.
-/

@[expose] public section

namespace TruthMines.Results.PermutationArrays

theorem distinct_lengths_aux :
    improvements.length = 36 ∧ (improvements.map Prod.fst).Nodup ∧
      ∀ e ∈ improvements, 3 ≤ e.1 ∧ e.1 ≤ 600 := by
  decide +kernel

private theorem affine_bound (q r : ℕ) (hq : IsPrimePow q := by decide +kernel)
    (hr : IsPrimePow r := by decide +kernel) (hsize : 2 * r ≤ q + 1 := by decide) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + r * (r - 1)) :=
  quadratic_affine_aux hq hr hsize

private theorem pair_bound (q : ℕ) (hq : IsPrimePow q := by decide +kernel)
    (hsize : 4 ≤ q := by decide) :
    HasArray (q ^ 2 + 2) (q * (q ^ 2 - 1) + 6) :=
  quadratic_pair_aux hq hsize

private theorem residual_bound (q : ℕ) {r m : ℕ} (h : HasArray r m)
    (hq : IsPrimePow q := by decide +kernel) (hr : 2 ≤ r := by decide)
    (hsize : 2 * r ≤ q + 1 := by decide) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + m) :=
  quadratic_extension_aux hq hr hsize h

/-- The strict comparisons and the corresponding sets of permutations are verified together. -/
theorem table_improvements_aux :
    ∀ e ∈ improvements, e.2.1 < e.2.2 ∧ HasArray e.1 e.2.2 := by
  simp only [improvements, List.forall_mem_cons]
  exact ⟨⟨by decide, affine_bound 7 3⟩,
    ⟨by decide, pair_bound 8⟩,
    ⟨by decide, affine_bound 9 4⟩,
    ⟨by decide, affine_bound 9 5⟩,
    ⟨by decide, pair_bound 11⟩,
    ⟨by decide, affine_bound 11 3⟩,
    ⟨by decide, pair_bound 13⟩,
    ⟨by decide, affine_bound 13 3⟩,
    ⟨by decide, residual_bound 13 length6⟩,
    ⟨by decide, affine_bound 16 3⟩,
    ⟨by decide, affine_bound 16 4⟩,
    ⟨by decide, affine_bound 16 5⟩,
    ⟨by decide, residual_bound 16 length6⟩,
    ⟨by decide, pair_bound 17⟩,
    ⟨by decide, affine_bound 17 3⟩,
    ⟨by decide, residual_bound 17 length6⟩,
    ⟨by decide, affine_bound 17 7⟩,
    ⟨by decide, affine_bound 17 8⟩,
    ⟨by decide, affine_bound 17 9⟩,
    ⟨by decide, pair_bound 19⟩,
    ⟨by decide, affine_bound 19 3⟩,
    ⟨by decide, affine_bound 19 4⟩,
    ⟨by decide, affine_bound 19 5⟩,
    ⟨by decide, affine_bound 19 8⟩,
    ⟨by decide, affine_bound 19 9⟩,
    ⟨by decide, residual_bound 19 length10⟩,
    ⟨by decide, pair_bound 23⟩,
    ⟨by decide, affine_bound 23 3⟩,
    ⟨by decide, affine_bound 23 4⟩,
    ⟨by decide, affine_bound 23 5⟩,
    ⟨by decide, residual_bound 23 length6⟩,
    ⟨by decide, affine_bound 23 7⟩,
    ⟨by decide, affine_bound 23 8⟩,
    ⟨by decide, affine_bound 23 9⟩,
    ⟨by decide, residual_bound 23 length10⟩,
    ⟨by decide, affine_bound 23 11⟩,
    List.forall_mem_nil _⟩

end TruthMines.Results.PermutationArrays
