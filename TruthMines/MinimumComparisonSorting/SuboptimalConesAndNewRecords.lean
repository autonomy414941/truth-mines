import TruthMines.MinimumComparisonSorting.QuotientDagBridge
import TruthMines.MinimumComparisonSorting.BatchInsert42x4Certificate
import TruthMines.MinimumComparisonSorting.BatchInsert21x5Certificate

/-!
# Pure-Kernel Batch-Insertion Certificates, Finite-$n$ Upper Bounds, and Infinite Suboptimal Cones

This module combines the pure-kernel Quotient-DAG certificates (`BatchInsert42x4Certificate` and
`BatchInsert21x5Certificate`), the soundness theorem `verifyQuotientDag_sound`, recursive
merge-insertion pairing (`minSortingComparisons_add_fordJohnson_half_le`), and iterated stride-two
chain dilation (`batchInsertable_iterated_stride_dilation`) to establish:

1. Pure-kernel (`0 native_decide`) proofs of `BatchInsertable 42 4 23` and `BatchInsertable 21 5 24`,
   yielding $S(n) + 1 \le F(n)$ for all $26 \le n \le 32$ and $46 \le n \le 64$.
2. Strict improvements $S(n) < F(n)$ and new explicit upper bounds across $n \le 263$, including
   $S(65) \le 308 < 309 = F(65)$, $S(n) + 1 \le F(n)$ for all $89 \le n \le 131$ (with new
   endpoints $S(89) \le 456 < 457$, $S(130) \le 743 < 744$, $S(131) \le 750 < 751$),
   $S(n) + 1 \le F(n)$ for all $174 \le n \le 178$ ($S(174) \le 1055 < 1056$),
   $S(n) + 2 \le F(n)$ for all $179 \le n \le 256$ ($S(179) \le 1094 < 1096$,
   $S(189) \le 1174 < 1176$, $S(256) \le 1710 < 1712$), and $S(n) + 1 \le F(n)$ for
   $260 \le n \le 263$.
3. Three infinite families where Ford–Johnson merge-insertion is strictly suboptimal, culminating
   in constructive linear divergence $S(22 \cdot 2^r) + 2^{r - 3} \le F(22 \cdot 2^r)$ for all
   $r \ge 3$.
-/

namespace TruthMines.MinimumComparisonSorting

/-! ## Fast Kernel Evaluator for `fordJohnsonComparisons` and Range Joining -/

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

lemma fordJohnsonComparisons_add5 (m : ℕ) :
    fordJohnsonComparisons (m + 5) =
      fordJohnsonComparisons m + fordJohnsonStep (m + 1) + fordJohnsonStep (m + 2) +
        fordJohnsonStep (m + 3) + fordJohnsonStep (m + 4) + fordJohnsonStep (m + 5) := by
  have h4 := fordJohnsonComparisons_add4 m
  have h5 := fordJohnsonComparisons_succ (m + 4)
  rw [show (m + 4) + 1 = m + 5 from rfl] at h5
  omega

/-! ## Pure-Kernel Quotient-DAG Batch-Insertion Theorems -/

lemma verifyRange_join {dag : StaticTrie} {s a s2 b ab : ℕ}
    (ha : verifyRange dag s a = true) (hb : verifyRange dag s2 b = true)
    (h1 : s + a = s2) (h2 : a + b = ab) :
    verifyRange dag s ab = true := by
  subst h1 h2
  exact verifyRange_append ha hb

lemma batch42x4_all_ranges : verifyRange batch42x4Dag 0 2239 = true :=
  verifyRange_join batch42x4_range_0 batch42x4_range_1120 (by omega) (by omega)

/-- Pure-kernel proof that 4 unordered elements can be inserted into a sorted 42-element chain
in at most 23 comparisons (2,239 Quotient-DAG nodes). -/
theorem batchInsertable_42_4_23 : BatchInsertable 42 4 23 :=
  verifyQuotientDag_sound batch42x4_all_ranges batch42x4_root_valid

lemma batch21x5_all_ranges : verifyRange batch21x5Dag 0 8457 = true := by
  have h1 : verifyRange batch21x5Dag 0 2200 = true :=
    verifyRange_join batch21x5_range_0 batch21x5_range_1100 (by omega) (by omega)
  have h2 : verifyRange batch21x5Dag 0 3300 = true :=
    verifyRange_join h1 batch21x5_range_2200 (by omega) (by omega)
  have h3 : verifyRange batch21x5Dag 0 4400 = true :=
    verifyRange_join h2 batch21x5_range_3300 (by omega) (by omega)
  have h4 : verifyRange batch21x5Dag 0 5500 = true :=
    verifyRange_join h3 batch21x5_range_4400 (by omega) (by omega)
  have h5 : verifyRange batch21x5Dag 0 6600 = true :=
    verifyRange_join h4 batch21x5_range_5500 (by omega) (by omega)
  have h6 : verifyRange batch21x5Dag 0 7700 = true :=
    verifyRange_join h5 batch21x5_range_6600 (by omega) (by omega)
  exact verifyRange_join h6 batch21x5_range_7700 (by omega) (by omega)

/-- Pure-kernel proof that 5 unordered elements can be inserted into a sorted 21-element chain
in at most 24 comparisons (8,457 Quotient-DAG nodes). -/
theorem batchInsertable_21_5_24 : BatchInsertable 21 5 24 :=
  verifyQuotientDag_sound batch21x5_all_ranges batch21x5_root_valid

/-! ## General Propagation Lemmas: Binary-Insertion Windows and Dyadic Pairing Cones -/

/-- If $S(n_0) + g \le F(n_0)$ and every step $k \in (n_0, n_0 + w]$ satisfies
$\lceil \log_2 k \rceil \le \lceil \log_2(3k/4) \rceil$, then $S(n) + g \le F(n)$ across the
entire interval $n_0 \le n \le n_0 + w$. -/
lemma minSortingComparisons_window_of_forallLt {n₀ w g : ℕ}
    (hBase : minSortingComparisons n₀ + g ≤ fordJohnsonComparisons n₀)
    (hSteps :
      forallLt w (fun d =>
        decide (Nat.clog 2 (n₀ + d + 1) ≤ fordJohnsonStep (n₀ + d + 1))) = true) :
    ∀ {n : ℕ}, n₀ ≤ n → n ≤ n₀ + w →
      minSortingComparisons n + g ≤ fordJohnsonComparisons n := by
  have hStep : ∀ d < w, Nat.clog 2 (n₀ + d + 1) ≤ fordJohnsonStep (n₀ + d + 1) := by
    intro d hd
    exact of_decide_eq_true ((forallLt_iff w _).mp hSteps d hd)
  intro n hLo hHi
  obtain ⟨t, rfl⟩ : ∃ t, n = n₀ + t := ⟨n - n₀, by omega⟩
  have ht : t ≤ w := by omega
  clear hLo hHi
  induction t with
  | zero => simpa using hBase
  | succ d ih =>
      have hPrev := ih (by omega)
      have hBin := minSortingComparisons_succ_le (n₀ + d)
      have hFJ := fordJohnsonComparisons_succ (n₀ + d)
      have hClog := hStep d (by omega)
      have hEq : n₀ + (d + 1) = (n₀ + d) + 1 := by omega
      rw [hEq, hFJ]
      omega

/-- Recursive merge-insertion pairing propagates any Ford–Johnson deficit $g$ from
$\lfloor n/2 \rfloor$ to $n$: if $S(\lfloor n/2 \rfloor) + g \le F(\lfloor n/2 \rfloor)$,
then $S(n) + g \le F(n)$. -/
theorem minSortingComparisons_gap_of_half {n g : ℕ}
    (hHalf : minSortingComparisons (n / 2) + g ≤ fordJohnsonComparisons (n / 2)) :
    minSortingComparisons n + g ≤ fordJohnsonComparisons n := by
  have hRec := minSortingComparisons_add_fordJohnson_half_le n
  omega

/-- **Dyadic Pairing Cone Theorem**:
any Ford–Johnson deficit $S(n_0) + g \le F(n_0)$ propagates to the entire infinite dyadic cone
$\{n_0 \cdot 2^r + c \mid r \in \mathbb{N},\; 0 \le c < 2^r\}$. -/
theorem minSortingComparisons_dyadic_cone {n₀ g : ℕ}
    (hBase : minSortingComparisons n₀ + g ≤ fordJohnsonComparisons n₀) (r : ℕ) :
    ∀ {c : ℕ}, c < 2 ^ r →
      minSortingComparisons (n₀ * 2 ^ r + c) + g ≤ fordJohnsonComparisons (n₀ * 2 ^ r + c) := by
  induction r with
  | zero =>
      intro c hc
      have hc0 : c = 0 := by simp at hc; omega
      subst hc0
      simpa using hBase
  | succ r' ih =>
      intro c hc
      have hPow : 2 ^ (r' + 1) = 2 ^ r' * 2 := by rw [Nat.pow_succ]
      have hHalfEq : (n₀ * 2 ^ (r' + 1) + c) / 2 = n₀ * 2 ^ r' + c / 2 := by
        have hRearr : n₀ * 2 ^ (r' + 1) + c = c + 2 * (n₀ * 2 ^ r') := by
          rw [hPow, ← Nat.mul_assoc, Nat.mul_comm (n₀ * 2 ^ r') 2, Nat.add_comm]
        rw [hRearr, Nat.add_mul_div_left c (n₀ * 2 ^ r') (by omega : 0 < 2)]
        omega
      refine minSortingComparisons_gap_of_half ?_
      rw [hHalfEq]
      exact ih (by rw [hPow] at hc; omega)

/-! ## Pure-Kernel Suboptimality on $[26, 32]$ and $[46, 64]$ -/

/-- $S(26) \le 90 < 91 = F(26)$. -/
theorem minSortingComparisons_26_le : minSortingComparisons 26 ≤ 90 := by
  have h21 : minSortingComparisons 21 ≤ 66 := by
    have hLe := minSortingComparisons_le_fordJohnsonComparisons 21
    have hFJ : fastFJ 21 = 66 := by decide +kernel
    rw [fordJohnsonComparisons_eq_fastFJ] at hLe
    omega
  have hIns := minSortingComparisons_add_le_of_batchInsertable batchInsertable_21_5_24
  rw [show (21 + 5 : ℕ) = 26 from rfl] at hIns
  omega

/-- $S(n) + 1 \le F(n)$ for all $26 \le n \le 32$. -/
theorem minSortingComparisons_26_to_32_le {n : ℕ} (hLo : 26 ≤ n) (hHi : n ≤ 32) :
    minSortingComparisons n + 1 ≤ fordJohnsonComparisons n := by
  refine minSortingComparisons_window_of_forallLt (n₀ := 26) (w := 6) (g := 1) ?_
    (by decide +kernel) hLo (by omega)
  have h26 := minSortingComparisons_26_le
  have hFJ : fastFJ 26 = 91 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ]
  omega

/-- $S(32) \le 120 < 121 = F(32)$. -/
theorem minSortingComparisons_32_le : minSortingComparisons 32 ≤ 120 := by
  have h := minSortingComparisons_26_to_32_le (n := 32) (by omega) (by omega)
  have hFJ : fastFJ 32 = 121 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ] at h
  omega

/-- $S(46) \le 194 < 195 = F(46)$. -/
theorem minSortingComparisons_46_le : minSortingComparisons 46 ≤ 194 := by
  have h42 : minSortingComparisons 42 ≤ 171 := by
    have hLe := minSortingComparisons_le_fordJohnsonComparisons 42
    have hFJ : fastFJ 42 = 171 := by decide +kernel
    rw [fordJohnsonComparisons_eq_fastFJ] at hLe
    omega
  have hIns := minSortingComparisons_add_le_of_batchInsertable batchInsertable_42_4_23
  rw [show (42 + 4 : ℕ) = 46 from rfl] at hIns
  omega

/-- $S(n) + 1 \le F(n)$ for all $46 \le n \le 64$. -/
theorem minSortingComparisons_46_to_64_le {n : ℕ} (hLo : 46 ≤ n) (hHi : n ≤ 64) :
    minSortingComparisons n + 1 ≤ fordJohnsonComparisons n := by
  refine minSortingComparisons_window_of_forallLt (n₀ := 46) (w := 18) (g := 1) ?_
    (by decide +kernel) hLo (by omega)
  have h46 := minSortingComparisons_46_le
  have hFJ : fastFJ 46 = 195 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ]
  omega

/-! ## New Finite-$n$ Upper Bounds ($n = 65$, $[89, 131]$, $[174, 178]$, $[179, 256]$, $[260, 263]$) -/

/-- New record at $n = 65$ via recursive pairing from $S(32) \le 120$:
$S(65) \le 308 < 309 = F(65)$. -/
theorem minSortingComparisons_65_le : minSortingComparisons 65 ≤ 308 := by
  have h32 := minSortingComparisons_26_to_32_le (n := 32) (by omega) (by omega)
  have hGap : minSortingComparisons 65 + 1 ≤ fordJohnsonComparisons 65 :=
    minSortingComparisons_gap_of_half (n := 65) (g := 1) h32
  have hFJ : fastFJ 65 = 309 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ] at hGap
  omega

/-- Stride-dilated 4-element batch insertion into an 85-chain in 27 comparisons. -/
theorem batchInsertable_85_4_27 : BatchInsertable 85 4 27 :=
  batchInsertable_stride_dilation (m := 42) (m' := 85) (by omega) batchInsertable_42_4_23

/-- New record at $n = 89$: $S(89) \le 456 < 457 = F(89)$. -/
theorem minSortingComparisons_89_le : minSortingComparisons 89 ≤ 456 := by
  have h85 : minSortingComparisons 85 ≤ 429 := by
    have hLe := minSortingComparisons_le_fordJohnsonComparisons 85
    have hFJ : fastFJ 85 = 429 := by decide +kernel
    rw [fordJohnsonComparisons_eq_fastFJ] at hLe
    omega
  have hIns := minSortingComparisons_add_le_of_batchInsertable batchInsertable_85_4_27
  rw [show (85 + 4 : ℕ) = 89 from rfl] at hIns
  omega

/-- New record at $n = 130$: $S(130) \le 743 < 744 = F(130)$. -/
theorem minSortingComparisons_130_le : minSortingComparisons 130 ≤ 743 := by
  have h65 : minSortingComparisons 65 + 1 ≤ fordJohnsonComparisons 65 := by
    have h1 := minSortingComparisons_65_le
    have hFJ : fastFJ 65 = 309 := by decide +kernel
    rw [fordJohnsonComparisons_eq_fastFJ]
    omega
  have hGap := minSortingComparisons_gap_of_half (n := 130) (g := 1) h65
  have hFJ : fastFJ 130 = 744 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ] at hGap
  omega

/-- New record at $n = 131$: $S(131) \le 750 < 751 = F(131)$. -/
theorem minSortingComparisons_131_le : minSortingComparisons 131 ≤ 750 := by
  have h65 : minSortingComparisons 65 + 1 ≤ fordJohnsonComparisons 65 := by
    have h1 := minSortingComparisons_65_le
    have hFJ : fastFJ 65 = 309 := by decide +kernel
    rw [fordJohnsonComparisons_eq_fastFJ]
    omega
  have hGap := minSortingComparisons_gap_of_half (n := 131) (g := 1) h65
  have hFJ : fastFJ 131 = 751 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ] at hGap
  omega

/-- $S(n) + 1 \le F(n)$ across the entire interval $89 \le n \le 131$. -/
theorem minSortingComparisons_89_to_131_le {n : ℕ} (hLo : 89 ≤ n) (hHi : n ≤ 131) :
    minSortingComparisons n + 1 ≤ fordJohnsonComparisons n := by
  by_cases h128 : n ≤ 128
  · refine minSortingComparisons_window_of_forallLt (n₀ := 89) (w := 39) (g := 1) ?_
      (by decide +kernel) hLo (by omega)
    have h89 := minSortingComparisons_89_le
    have hFJ : fastFJ 89 = 457 := by decide +kernel
    rw [fordJohnsonComparisons_eq_fastFJ]
    omega
  · refine minSortingComparisons_gap_of_half (n := n) (g := 1) ?_
    by_cases hEq64 : n / 2 = 64
    · rw [hEq64]
      exact minSortingComparisons_46_to_64_le (n := 64) (by omega) (by omega)
    · have hEq65 : n / 2 = 65 := by omega
      rw [hEq65]
      have h65 := minSortingComparisons_65_le
      have hFJ : fastFJ 65 = 309 := by decide +kernel
      rw [fordJohnsonComparisons_eq_fastFJ]
      omega

/-- Two-step stride-dilated 4-element batch insertion into a 170-chain in 31 comparisons. -/
theorem batchInsertable_170_4_31 : BatchInsertable 170 4 31 := by
  have h := batchInsertable_iterated_stride_dilation 2 (m := 42) (m' := 170) (by omega)
    batchInsertable_42_4_23
  simpa using h

/-- New record at $n = 174$: $S(174) \le 1055 < 1056 = F(174)$. -/
theorem minSortingComparisons_174_le : minSortingComparisons 174 ≤ 1055 := by
  have h170 : minSortingComparisons 170 ≤ 1024 := by
    have hLe := minSortingComparisons_le_fordJohnsonComparisons 170
    have hFJ : fastFJ 170 = 1024 := by decide +kernel
    rw [fordJohnsonComparisons_eq_fastFJ] at hLe
    omega
  have hIns := minSortingComparisons_add_le_of_batchInsertable batchInsertable_170_4_31
  rw [show (170 + 4 : ℕ) = 174 from rfl] at hIns
  omega

/-- $S(n) + 1 \le F(n)$ for all $174 \le n \le 178$. -/
theorem minSortingComparisons_174_to_178_le {n : ℕ} (hLo : 174 ≤ n) (hHi : n ≤ 178) :
    minSortingComparisons n + 1 ≤ fordJohnsonComparisons n := by
  refine minSortingComparisons_window_of_forallLt (n₀ := 174) (w := 4) (g := 1) ?_
    (by decide +kernel) hLo (by omega)
  have h174 := minSortingComparisons_174_le
  have hFJ : fastFJ 174 = 1056 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ]
  omega

/-- Three-step stride-dilated 5-element batch insertion into a 174-chain in 39 comparisons. -/
theorem batchInsertable_174_5_39 : BatchInsertable 174 5 39 := by
  have h := batchInsertable_iterated_stride_dilation 3 (m := 21) (m' := 174) (by omega)
    batchInsertable_21_5_24
  simpa using h

/-- Two-comparison improvement at $n = 179$: $S(179) \le 1094 = F(179) - 2$. -/
theorem minSortingComparisons_179_le : minSortingComparisons 179 ≤ 1094 := by
  have h174 := minSortingComparisons_174_le
  have hIns := minSortingComparisons_add_le_of_batchInsertable batchInsertable_174_5_39
  rw [show (174 + 5 : ℕ) = 179 from rfl] at hIns
  omega

/-- Two-comparison Ford–Johnson suboptimality $S(n) + 2 \le F(n)$ across all $179 \le n \le 256$
(78 consecutive integers, improving Manacher's $S(189) \le 1175$ to $S(189) \le 1174$). -/
theorem minSortingComparisons_179_to_256_le {n : ℕ} (hLo : 179 ≤ n) (hHi : n ≤ 256) :
    minSortingComparisons n + 2 ≤ fordJohnsonComparisons n := by
  refine minSortingComparisons_window_of_forallLt (n₀ := 179) (w := 77) (g := 2) ?_
    (by decide +kernel) hLo (by omega)
  have h179 := minSortingComparisons_179_le
  have hFJ : fastFJ 179 = 1096 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ]
  omega

/-- Explicit improvement at Manacher's threshold $n = 189$:
$S(189) \le 1174 < 1175 = F(189) - 1$. -/
theorem minSortingComparisons_189_le : minSortingComparisons 189 ≤ 1174 := by
  have h := minSortingComparisons_179_to_256_le (n := 189) (by omega) (by omega)
  have hFJ : fastFJ 189 = 1176 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ] at h
  omega

/-- New records on $260 \le n \le 263$: $S(n) + 1 \le F(n)$ via recursive pairing from $\{130, 131\}$. -/
theorem minSortingComparisons_260_to_263_le {n : ℕ} (hLo : 260 ≤ n) (hHi : n ≤ 263) :
    minSortingComparisons n + 1 ≤ fordJohnsonComparisons n :=
  minSortingComparisons_gap_of_half
    (minSortingComparisons_89_to_131_le (n := n / 2) (by omega) (by omega))

/-! ## Infinite Suboptimal Families and Constructive $\Omega(n)$ Linear Divergence -/

/-- **First Infinite Family** (Dyadic Pairing Cone above $n = 65$):
$S(65 \cdot 2^r + c) + 1 \le F(65 \cdot 2^r + c)$ for every $r \in \mathbb{N}$ and $c < 2^r$. -/
theorem minSortingComparisons_65_mul_two_pow_add_le (r : ℕ) {c : ℕ} (hc : c < 2 ^ r) :
    minSortingComparisons (65 * 2 ^ r + c) + 1 ≤ fordJohnsonComparisons (65 * 2 ^ r + c) := by
  refine minSortingComparisons_dyadic_cone ?_ r hc
  have h65 := minSortingComparisons_65_le
  have hFJ : fastFJ 65 = 309 := by decide +kernel
  rw [fordJohnsonComparisons_eq_fastFJ]
  omega

lemma le_fordJohnsonStep_of_lt {k s : ℕ} (hk : 1 ≤ k) (hGt : 4 * 2 ^ s < 3 * k) :
    s + 1 ≤ fordJohnsonStep k := by
  by_contra hNot
  have hLe : fordJohnsonStep k ≤ s := by omega
  have hChar := (fordJohnsonStep_characterization hk).mp hLe
  omega

/-- **Second Infinite Family** (Iterated Stride-Dilated 4-Element Batch Insertion):
$S(\lfloor 2^{r + 7} / 3 \rfloor + 4) + 1 \le F(\lfloor 2^{r + 7} / 3 \rfloor + 4)$
for every $r \in \mathbb{N}$. -/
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

/-- **Third Infinite Family & Constructive Linear Divergence**:
chaining $2^{r - 3}$ consecutive $r$-fold stride-dilated 5-element batch insertions across
$[171 \cdot 2^{r - 3}, 22 \cdot 2^r]$ yields
$S(22 \cdot 2^r) + 2^{r - 3} \le F(22 \cdot 2^r)$ for every $r \ge 3$
(i.e. $F(n) - S(n) \ge n / 176$ along $n = 22 \cdot 2^r$). -/
theorem minSortingComparisons_22_mul_two_pow_linear_gap {r : ℕ} (hr : 3 ≤ r) :
    minSortingComparisons (22 * 2 ^ r) + 2 ^ (r - 3) ≤ fordJohnsonComparisons (22 * 2 ^ r) := by
  set q := 2 ^ (r - 3)
  have hQPos : 1 ≤ q := Nat.two_pow_pos (r - 3)
  have hPowR : 2 ^ r = 8 * q := by
    have hEq : r = 3 + (r - 3) := by omega
    conv_lhs => rw [hEq, Nat.pow_add]
  have hPow4 : 4 * 2 ^ (r + 4) = 512 * q := by
    have hEq : r + 4 = 7 + (r - 3) := by omega
    rw [hEq, Nat.pow_add]
    omega
  set m₀ := 171 * q
  have hChain : ∀ j ≤ q,
      minSortingComparisons (m₀ + 5 * j) + j ≤ fordJohnsonComparisons (m₀ + 5 * j) := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa using minSortingComparisons_le_fordJohnsonComparisons m₀
    | succ j' ih =>
        intro hjLe
        have hPrev := ih (by omega)
        set cur := m₀ + 5 * j'
        have hCurLe : cur + 1 ≤ 2 ^ r * (21 + 1) := by dsimp [cur, m₀]; omega
        have hBatch : BatchInsertable cur 5 (24 + r * 5) :=
          batchInsertable_iterated_stride_dilation r hCurLe batchInsertable_21_5_24
        have hAdd := minSortingComparisons_add_le_of_batchInsertable hBatch
        have hS1 : r + 5 ≤ fordJohnsonStep (cur + 1) :=
          le_fordJohnsonStep_of_lt (by omega) (by dsimp [cur, m₀]; omega)
        have hS2 : r + 5 ≤ fordJohnsonStep (cur + 2) :=
          le_fordJohnsonStep_of_lt (by omega) (by dsimp [cur, m₀]; omega)
        have hS3 : r + 5 ≤ fordJohnsonStep (cur + 3) :=
          le_fordJohnsonStep_of_lt (by omega) (by dsimp [cur, m₀]; omega)
        have hS4 : r + 5 ≤ fordJohnsonStep (cur + 4) :=
          le_fordJohnsonStep_of_lt (by omega) (by dsimp [cur, m₀]; omega)
        have hS5 : r + 5 ≤ fordJohnsonStep (cur + 5) :=
          le_fordJohnsonStep_of_lt (by omega) (by dsimp [cur, m₀]; omega)
        have hFSum := fordJohnsonComparisons_add5 cur
        have hNextEq : m₀ + 5 * (j' + 1) = cur + 5 := by dsimp [cur]; omega
        rw [hNextEq]
        omega
  have hEnd := hChain q (le_refl q)
  have hTarget : m₀ + 5 * q = 22 * 2 ^ r := by dsimp [m₀]; omega
  rwa [hTarget] at hEnd

end TruthMines.MinimumComparisonSorting
