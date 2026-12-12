module

public import TruthMines.PermutationArrays.TwoSymbols
public import TruthMines.PermutationArrays.SmallArrays

/-!
# Lower bounds at 36 distinct lengths up to 600

Each entry gives the length, the lower bound in Bereg, Miah and Islam,
*Efficient Decoding of Permutation Arrays in the Hamming Metric*, Table 1,
and the new lower bound at distance length minus one.
-/

@[expose] public section

namespace TruthMines.PermutationArrays

def improvements : List (ℕ × ℕ × ℕ) :=
  [(52, 260, 342),
   (66, 455, 510),
   (85, 595, 732),
   (86, 595, 740),
   (123, 738, 1326),
   (124, 744, 1326),
   (171, 1368, 2190),
   (172, 1368, 2190),
   (175, 1225, 2202),
   (259, 3108, 4086),
   (260, 3108, 4092),
   (261, 2088, 4100),
   (262, 2096, 4098),
   (291, 1746, 4902),
   (292, 1752, 4902),
   (295, 1770, 4914),
   (296, 2072, 4938),
   (297, 2970, 4952),
   (298, 2980, 4968),
   (363, 2541, 6846),
   (364, 2548, 6846),
   (365, 3650, 6852),
   (366, 2555, 6860),
   (369, 5535, 6896),
   (370, 5535, 6912),
   (371, 5565, 6889),
   (531, 7965, 12150),
   (532, 7965, 12150),
   (533, 6396, 12156),
   (534, 6396, 12164),
   (535, 8025, 12162),
   (536, 8025, 12186),
   (537, 8055, 12200),
   (538, 8055, 12216),
   (539, 8085, 12193),
   (540, 8085, 12254)]

theorem distinct_lengths :
    improvements.length = 36 ∧ (improvements.map Prod.fst).Nodup ∧
      ∀ e ∈ improvements, 3 ≤ e.1 ∧ e.1 ≤ 600 := by
  decide +kernel

private theorem affine_bound (q r : ℕ) (hq : IsPrimePow q := by decide +kernel)
    (hr : IsPrimePow r := by decide +kernel) (hsize : 2 * r ≤ q + 1 := by decide) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + r * (r - 1)) :=
  quadratic_affine hq hr hsize

private theorem pair_bound (q : ℕ) (hq : IsPrimePow q := by decide +kernel)
    (hsize : 4 ≤ q := by decide) :
    HasArray (q ^ 2 + 2) (q * (q ^ 2 - 1) + 6) :=
  quadratic_pair hq hsize

private theorem residual_bound (q : ℕ) {r m : ℕ} (h : HasArray r m)
    (hq : IsPrimePow q := by decide +kernel) (hr : 2 ≤ r := by decide)
    (hsize : 2 * r ≤ q + 1 := by decide) :
    HasArray (q ^ 2 + r) (q * (q ^ 2 - 1) + m) :=
  quadratic_extension hq hr hsize h

/-- The strict comparisons and the corresponding sets of permutations are verified together. -/
theorem table_improvements :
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
    ⟨by decide, residual_bound 13 six_array⟩,
    ⟨by decide, affine_bound 16 3⟩,
    ⟨by decide, affine_bound 16 4⟩,
    ⟨by decide, affine_bound 16 5⟩,
    ⟨by decide, residual_bound 16 six_array⟩,
    ⟨by decide, pair_bound 17⟩,
    ⟨by decide, affine_bound 17 3⟩,
    ⟨by decide, residual_bound 17 six_array⟩,
    ⟨by decide, affine_bound 17 7⟩,
    ⟨by decide, affine_bound 17 8⟩,
    ⟨by decide, affine_bound 17 9⟩,
    ⟨by decide, pair_bound 19⟩,
    ⟨by decide, affine_bound 19 3⟩,
    ⟨by decide, affine_bound 19 4⟩,
    ⟨by decide, affine_bound 19 5⟩,
    ⟨by decide, affine_bound 19 8⟩,
    ⟨by decide, affine_bound 19 9⟩,
    ⟨by decide, residual_bound 19 ten_array⟩,
    ⟨by decide, pair_bound 23⟩,
    ⟨by decide, affine_bound 23 3⟩,
    ⟨by decide, affine_bound 23 4⟩,
    ⟨by decide, affine_bound 23 5⟩,
    ⟨by decide, residual_bound 23 six_array⟩,
    ⟨by decide, affine_bound 23 7⟩,
    ⟨by decide, affine_bound 23 8⟩,
    ⟨by decide, affine_bound 23 9⟩,
    ⟨by decide, residual_bound 23 ten_array⟩,
    ⟨by decide, affine_bound 23 11⟩,
    List.forall_mem_nil _⟩

end TruthMines.PermutationArrays
