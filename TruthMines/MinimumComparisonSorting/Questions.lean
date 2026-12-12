import TruthMines.Frontier
import TruthMines.MinimumComparisonSorting.SuboptimalConesAndNewRecords

/-!
# Named Questions and Frontier for Minimum-Comparison Sorting

This module registers the settled pure-kernel suboptimality and record-bound milestones for the
minimum worst-case comparison sorting function $S(n)$ (`minSortingComparisons`, OEIS A036604)
against the Ford–Johnson merge-insertion bound $F(n)$ (`fordJohnsonComparisons`, OEIS A001768),
together with the sharpest remaining open questions ($S(23) = 75$, $S(n) = F(n)$ for $n \le 25$,
and $S(26) = 90$).
-/

set_option autoImplicit false

namespace TruthMines.MinimumComparisonSorting

/-! ## Settled pure-kernel milestones -/

/-- Pure-kernel suboptimality of Ford–Johnson merge-insertion on $[26, 32]$ and $[46, 64]$:
$S(n) + 1 \le F(n)$ for every $26 \le n \le 32$ and every $46 \le n \le 64$. -/
@[open_question, search_keys "Ford-Johnson" "minimum-comparison sorting" "OEIS A036604" "S(26)" "S(46)"]
def FordJohnsonSuboptimalOn26To32And46To64 : Prop :=
  (∀ n : ℕ, 26 ≤ n → n ≤ 32 → minSortingComparisons n + 1 ≤ fordJohnsonComparisons n) ∧
  (∀ n : ℕ, 46 ≤ n → n ≤ 64 → minSortingComparisons n + 1 ≤ fordJohnsonComparisons n)

theorem fordJohnsonSuboptimalOn26To32And46To64_proved :
    FordJohnsonSuboptimalOn26To32And46To64 :=
  ⟨fun _ hLo hHi => minSortingComparisons_26_to_32_le hLo hHi,
   fun _ hLo hHi => minSortingComparisons_46_to_64_le hLo hHi⟩

/-- Strict new finite-$n$ comparison-sorting bounds across $n = 65$, $89 \le n \le 131$,
$174 \le n \le 178$, $179 \le n \le 256$ (where $S(n) + 2 \le F(n)$), and $260 \le n \le 263$. -/
@[open_question, search_keys "minimum-comparison sorting" "OEIS A036604" "S(65)" "S(179)" "Manacher 189"]
def MinimumComparisonSortingNewFiniteRecords : Prop :=
  minSortingComparisons 65 ≤ 308 ∧
  (∀ n : ℕ, 89 ≤ n → n ≤ 131 → minSortingComparisons n + 1 ≤ fordJohnsonComparisons n) ∧
  (∀ n : ℕ, 174 ≤ n → n ≤ 178 → minSortingComparisons n + 1 ≤ fordJohnsonComparisons n) ∧
  (∀ n : ℕ, 179 ≤ n → n ≤ 256 → minSortingComparisons n + 2 ≤ fordJohnsonComparisons n) ∧
  (∀ n : ℕ, 260 ≤ n → n ≤ 263 → minSortingComparisons n + 1 ≤ fordJohnsonComparisons n)

theorem minimumComparisonSortingNewFiniteRecords_proved :
    MinimumComparisonSortingNewFiniteRecords :=
  ⟨minSortingComparisons_65_le,
   fun _ hLo hHi => minSortingComparisons_89_to_131_le hLo hHi,
   fun _ hLo hHi => minSortingComparisons_174_to_178_le hLo hHi,
   fun _ hLo hHi => minSortingComparisons_179_to_256_le hLo hHi,
   fun _ hLo hHi => minSortingComparisons_260_to_263_le hLo hHi⟩

/-- Constructive $\Omega(n)$ linear divergence of Ford–Johnson merge-insertion from optimal
comparison sorting: $S(22 \cdot 2^r) + 2^{r - 3} \le F(22 \cdot 2^r)$ for every $r \ge 3$. -/
@[open_question, search_keys "Ford-Johnson" "merge-insertion" "linear divergence" "stride dilation"]
def FordJohnsonLinearDivergence22MulTwoPow : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    minSortingComparisons (22 * 2 ^ r) + 2 ^ (r - 3) ≤ fordJohnsonComparisons (22 * 2 ^ r)

theorem fordJohnsonLinearDivergence22MulTwoPow_proved :
    FordJohnsonLinearDivergence22MulTwoPow :=
  fun _ hr => minSortingComparisons_22_mul_two_pow_linear_gap hr

/-! ## Open frontier questions -/

/-- **Smallest Open Value $S(23)$**:
Does sorting $23$ distinct elements require only $\lceil \log_2(23!) \rceil = 75$ worst-case
comparisons, or is $S(23) = F(23) = 76$? -/
@[open_question, search_keys "minimum-comparison sorting" "OEIS A036604" "S(23) = 75" "S(23) = 76"]
def MinSortingComparisons23Eq75 : Prop :=
  minSortingComparisons 23 = 75

/-- **Optimality of Ford–Johnson Below $n = 26$**:
Does Ford–Johnson merge-insertion achieve the exact worst-case minimum comparison count
$S(n) = F(n)$ for every $n \le 25$ (i.e. $S(23) = 76$, $S(24) = 81$, $S(25) = 86$)? -/
@[open_question, search_keys "Ford-Johnson" "minimum-comparison sorting" "OEIS A036604" "S(24)" "S(25)"]
def FordJohnsonOptimalBelow26 : Prop :=
  ∀ n : ℕ, n ≤ 25 → minSortingComparisons n = fordJohnsonComparisons n

/-- **Exact Value of $S(26)$**:
Since $\lceil \log_2(26!) \rceil = 89$ and `minSortingComparisons_26_le` proves $S(26) \le 90 < F(26) = 91$,
is the exact optimal comparison count $S(26) = 90$ (matching $89 + 1$), or can $26$ elements be
sorted in $89$ comparisons? -/
@[open_question, search_keys "minimum-comparison sorting" "OEIS A036604" "S(26) = 90" "S(26) = 89"]
def MinSortingComparisons26Eq90 : Prop :=
  minSortingComparisons 26 = 90

end TruthMines.MinimumComparisonSorting
