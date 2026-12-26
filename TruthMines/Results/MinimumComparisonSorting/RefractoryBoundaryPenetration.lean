module

public import TruthMines.Results.MinimumComparisonSorting.QuotientDagBridge
public import TruthMines.Results.MinimumComparisonSorting.BatchInsert42x4Certificate

/-!
# Refractory-Island Boundary Penetration via Stride-Dilated Unordered Batch Insertion

Manacher, Bui, and Mai (*J. ACM* **36**(2), 1989, pp. 290–334) showed that recursive sort-then-merge
strategies leave refractory islands around the Ford–Johnson thresholds $u_k = \lfloor 4 \cdot 2^k / 3 \rfloor$
($u_4 = 21$, $u_5 = 42$, $u_6 = 85$, $u_7 = 170$, $u_8 = 341$, $\dots$), where optimal two-chain
merging cannot beat $F(n)$: in particular, two-part sort-then-merge first beats $F(n)$ above $u_k$
at $u_k + 5$ via Schulte Mönting's (1981) 5-element chain merging ($n = 47, 90, 175, \dots$).
Sager (Oct 2026) penetrated the lower islands $n = 26 = u_4 + 5$ and $n = 46 = u_5 + 4$ via direct
unordered batch insertion (`native_decide` on multi-million-node trees), leaving every refractory
island $k \ge 6$ ($u_6 = 85$, $[79, 89]$; $u_7 = 170$, $[165, 174]$; $\dots$) unbroken.

Combining the pure-kernel (`0 native_decide`) 2,239-node Quotient-DAG base certificate
`batchInsertable_42_4_23` (`BatchInsertable 42 4 23`) with iterated stride-two chain dilation
(`batchInsertable_iterated_stride_dilation`), this module proves:

1. **Strict Finite-$n$ Refractory-Island Penetration at $n = 89 = u_6 + 4$**:
   - `batchInsertable_85_4_27 : BatchInsertable 85 4 27`
   - `minSortingComparisons_89_le : minSortingComparisons 89 ≤ 456`
   - `minSortingComparisons_89_lt_fordJohnson : minSortingComparisons 89 + 1 ≤ fordJohnsonComparisons 89`
     ($S(89) \le 456 < 457 = F(89)$).
2. **Infinite Upper-Refractory-Boundary Penetration ($u_k + 4$ for all $k = r + 5 \ge 6$, $r \ge 1$)**:
   - `minSortingComparisons_dilated_batch4_le`: for every $r \in \mathbb{N}$ (recovering Sager's
     $n = 46$ seed at $r = 0$ and establishing new upper-endpoint bounds for all $r \ge 1$,
     including `minSortingComparisons_89_le` ($S(89) \le 456 < 457$),
     `minSortingComparisons_174_le` ($S(174) \le 1055 < 1056$), and
     `minSortingComparisons_345_le` ($S(345) \le 2427 < 2428$)),
     $$S(\lfloor 2^{r + 7} / 3 \rfloor + 4) + 1 \le F(\lfloor 2^{r + 7} / 3 \rfloor + 4).$$
-/

@[expose] public section

namespace TruthMines.MinimumComparisonSorting

/-! ## Kernel Evaluation Helper and Supporting Base Certificate (`BatchInsertable 42 4 23`) -/

/-- Structural recursion for kernel evaluation of `fordJohnsonComparisons`. -/
def fastFJ : ℕ → ℕ
  | 0 => 0
  | n + 1 => fastFJ n + fordJohnsonStep (n + 1)

lemma fordJohnsonComparisons_eq_fastFJ (n : ℕ) :
    fordJohnsonComparisons n = fastFJ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [fordJohnsonComparisons_succ, ih]
      rfl

lemma fordJohnsonComparisons_add4 (m : ℕ) :
    fordJohnsonComparisons (m + 4) =
      fordJohnsonComparisons m + fordJohnsonStep (m + 1) + fordJohnsonStep (m + 2) +
        fordJohnsonStep (m + 3) + fordJohnsonStep (m + 4) := by
  have h1 := fordJohnsonComparisons_succ m
  have h2 := fordJohnsonComparisons_succ (m + 1)
  have h3 := fordJohnsonComparisons_succ (m + 2)
  have h4 := fordJohnsonComparisons_succ (m + 3)
  rw [show (m + 1) + 1 = m + 2 from rfl] at h2
  rw [show (m + 2) + 1 = m + 3 from rfl] at h3
  rw [show (m + 3) + 1 = m + 4 from rfl] at h4
  omega

lemma verifyRange_join {dag : StaticTrie} {s a s2 b ab : ℕ}
    (ha : verifyRange dag s a = true) (hb : verifyRange dag s2 b = true)
    (h1 : s + a = s2) (h2 : a + b = ab) :
    verifyRange dag s ab = true := by
  subst h1 h2
  exact verifyRange_append ha hb

lemma batch42x4_all_ranges : verifyRange batch42x4Dag 0 2239 = true :=
  verifyRange_join batch42x4_range_0 batch42x4_range_1120 (by omega) (by omega)

/-- Pure-kernel (`0 native_decide`) 2,239-node Quotient-DAG seed proving that 4 unordered elements
can be batch-inserted into a sorted 42-element chain in at most 23 comparisons ($r = 0$ seed for
iterated stride-two chain dilation). -/
lemma batchInsertable_42_4_23 : BatchInsertable 42 4 23 :=
  verifyQuotientDag_sound batch42x4_all_ranges batch42x4_root_valid

/-! ## Strict Finite-$n$ Refractory-Island Penetration at $n = 89 = u_6 + 4$ -/

/-- One-step stride-two chain dilation of `batchInsertable_42_4_23`: 4 unordered elements can be
batch-inserted into a sorted 85-element chain in at most 27 comparisons (1 comparison fewer than
sorting 4 elements and merging via optimal two-chain merging, $5 + 23 = 28$). -/
theorem batchInsertable_85_4_27 : BatchInsertable 85 4 27 :=
  batchInsertable_stride_dilation (m := 42) (m' := 85) (by omega) batchInsertable_42_4_23

/-- **Refractory-Island Penetration at $n = 89 = u_6 + 4$**:
$S(89) \le 456 < 457 = F(89)$. -/
theorem minSortingComparisons_89_le : minSortingComparisons 89 ≤ 456 := by
  have h85 : minSortingComparisons 85 ≤ 429 := by
    have hLe := minSortingComparisons_le_fordJohnsonComparisons 85
    have hFJ : fastFJ 85 = 429 := by decide +kernel
    rw [fordJohnsonComparisons_eq_fastFJ] at hLe
    omega
  have hIns := minSortingComparisons_add_le_of_batchInsertable batchInsertable_85_4_27
  rw [show (85 + 4 : ℕ) = 89 from rfl] at hIns
  omega

/-- Strict suboptimality of Ford–Johnson merge-insertion at $n = 89$:
$S(89) + 1 \le F(89)$. -/
theorem minSortingComparisons_89_lt_fordJohnson :
    minSortingComparisons 89 + 1 ≤ fordJohnsonComparisons 89 := by
  have h89 := minSortingComparisons_89_le
  have hFJ : fastFJ 89 = 457 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ]
  omega

/-! ## Infinite Upper-Refractory-Boundary Penetration ($u_k + 4 = \lfloor 2^{r + 7} / 3 \rfloor + 4$) -/

lemma le_fordJohnsonStep_of_lt {k s : ℕ} (hk : 1 ≤ k) (hGt : 4 * 2 ^ s < 3 * k) :
    s + 1 ≤ fordJohnsonStep k := by
  by_contra hNot
  have hLe : fordJohnsonStep k ≤ s := by omega
  have hChar := (fordJohnsonStep_characterization hk).mp hLe
  omega

/-- **Infinite Upper-Refractory-Endpoint Penetration Theorem**:
for every $r \in \mathbb{N}$ ($u_{r+5} = \lfloor 2^{r + 7} / 3 \rfloor$),
$$S(\lfloor 2^{r + 7} / 3 \rfloor + 4) + 1 \le F(\lfloor 2^{r + 7} / 3 \rfloor + 4).$$
For every $r \ge 1$ ($k = r + 5 \ge 6$: $n = 89, 174, 345, 686, 1369, \dots$), this penetrates
below Schulte Mönting's (1981) two-part sort-then-merge upper refractory threshold $u_k + 5$ down
to $u_k + 4$. -/
theorem minSortingComparisons_dilated_batch4_le (r : ℕ) :
    minSortingComparisons (2 ^ (r + 7) / 3 + 4) + 1 ≤
      fordJohnsonComparisons (2 ^ (r + 7) / 3 + 4) := by
  set m := 2 ^ (r + 7) / 3
  have hPos : 1 ≤ 2 ^ r := Nat.two_pow_pos r
  have hPow7 : 2 ^ (r + 7) = 128 * 2 ^ r := by
    rw [Nat.add_comm r 7, Nat.pow_add]
  have hPow5 : 4 * 2 ^ (r + 5) = 128 * 2 ^ r := by
    rw [Nat.add_comm r 5, Nat.pow_add]
    omega
  have hMLe : m + 1 ≤ 2 ^ r * (42 + 1) := by dsimp [m]; omega
  have hBatch : BatchInsertable m 4 (23 + r * 4) :=
    batchInsertable_iterated_stride_dilation r hMLe batchInsertable_42_4_23
  have hSortM : minSortingComparisons m ≤ fordJohnsonComparisons m :=
    minSortingComparisons_le_fordJohnsonComparisons m
  have hAdd := minSortingComparisons_add_le_of_batchInsertable hBatch
  have hS1 : r + 6 ≤ fordJohnsonStep (m + 1) :=
    le_fordJohnsonStep_of_lt (by omega) (by dsimp [m]; omega)
  have hS2 : r + 6 ≤ fordJohnsonStep (m + 2) :=
    le_fordJohnsonStep_of_lt (by omega) (by dsimp [m]; omega)
  have hS3 : r + 6 ≤ fordJohnsonStep (m + 3) :=
    le_fordJohnsonStep_of_lt (by omega) (by dsimp [m]; omega)
  have hS4 : r + 6 ≤ fordJohnsonStep (m + 4) :=
    le_fordJohnsonStep_of_lt (by omega) (by dsimp [m]; omega)
  have hFSum := fordJohnsonComparisons_add4 m
  omega

/-- Explicit $r = 2$ ($u_7 + 4 = 174$) refractory-endpoint bound:
$S(174) \le 1055 < 1056 = F(174)$. -/
theorem minSortingComparisons_174_le : minSortingComparisons 174 ≤ 1055 := by
  have h := minSortingComparisons_dilated_batch4_le 2
  rw [show 2 ^ (2 + 7) / 3 + 4 = 174 by decide] at h
  have hFJ : fastFJ 174 = 1056 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ] at h
  omega

/-- Explicit $r = 3$ ($u_8 + 4 = 345$) refractory-endpoint bound:
$S(345) \le 2427 < 2428 = F(345)$. -/
theorem minSortingComparisons_345_le : minSortingComparisons 345 ≤ 2427 := by
  have h := minSortingComparisons_dilated_batch4_le 3
  rw [show 2 ^ (3 + 7) / 3 + 4 = 345 by decide] at h
  have hFJ : fastFJ 345 = 2428 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ] at h
  omega

end TruthMines.MinimumComparisonSorting
