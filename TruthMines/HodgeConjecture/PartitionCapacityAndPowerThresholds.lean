import TruthMines.HodgeConjecture.OrthogonalParityAndTannakianDichotomy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Partition Capacity Bounds, Exact Self-Power Thresholds, Staircase Uniqueness, and Middle-Degree Window

Pure-kernel proofs of the de Cataldo–Migliorini partition-capacity obstruction to `SO(T)`-determinant
Hodge classes on powers `X^m` of projective hyper-Kähler varieties of `K3^[n]`-type:

1. **Triangular Partition Capacity and Staircase Uniqueness**:
   Every partition `mult` of `n` carrying `k` distinct active symmetric-power blocks satisfies
   `triangularNum k ≤ n` and contributes half-degree at least `triangularNum k`. At the exact
   single-factor onset `n = triangularNum r` (e.g. `n = 253` for `r = 22`), the staircase partition
   `(1^1, 2^1, ..., r^1)` is the **unique** partition of `n` supporting `r` distinct part sizes.
2. **Closed-Form Balanced-Allocation Cost and Sharp Self-Power Threshold**:
   Via the integer supporting-hyperplane identity `(x - q)(x - q - 1) ≥ 0`, the minimum half-degree
   `∑_{f=1}^m triangularNum (alloc f)` over `∑ alloc f ≥ r` equals
   `balancedPartitionCost m r = m * triangularNum (r / m) + (r % m) * (r / m + 1)`. A feasible
   partition allocation with `triangularNum (alloc f) ≤ n` exists if and only if
   `triangularNum (ceilDiv r m) ≤ n`, in which case `balancedPartitionCost m r ≤ n * m` holds
   automatically. Defining `partitionOnsetHalfDegree n m r : WithTop ℕ` as
   `↑(balancedPartitionCost m r)` when `triangularNum (ceilDiv r m) ≤ n` and `⊤` otherwise
   separates the feasible and infeasible regimes cleanly (for example, at `(n, m, r) = (31, 3, 22)`,
   `balancedPartitionCost 3 22 = 92 ≤ 93 = n * m`, yet `31 < 36 = triangularNum (ceilDiv 22 3)`, so
   `partitionOnsetHalfDegree 31 3 22 = ⊤`). The full representation-theoretic bridge from
   block-symmetric multilinear `O(V, B)`-modules to feasible allocations, onset survival, unique
   staircase determinant line, and feasible/infeasible Hard Lefschetz windows is proved in
   `MultilinearBlockDeterminantBridge.lean`.
3. **Unbounded Strict Dominance over the Free-Polynomial Level Bound**:
   For `r = q * m + 1` (`m ≥ 2, q ≥ 2`), the partition-capacity threshold
   `n_max^part = triangularNum (q + 1) - 1` strictly exceeds the free-polynomial level threshold by
   `q - q / m ≥ (q + 1) / 2`, growing arbitrarily large as `q → ∞` and yielding strict threshold
   improvements over `FreePolynomialDeterminantFree` at `r = 22` (`m = 3` up to `n = 35` vs `30`,
   `m = 4` up to `n = 20` vs `17`, `m = 5` up to `n = 14` vs `11`, `m = 7` up to `n = 9` vs `6`,
   `m = 10` up to `n = 5` vs `3`), `r = 21` (Picard-one K3 Hilbert schemes), and `r = 5`.
4. **Hard Lefschetz All-Intermediate-Degree Window**:
   In any `O(V, B)`-equivariant Hard Lefschetz graded cohomology algebra `H = ⨁_{p=0}^D Hdeg p`
   whose `det` eigenspace vanishes outside `[onset, D - onset]` and is nontrivial at
   `onset ≤ D / 2`, the `det` eigenspace in `Hdeg p` is nontrivial **if and only if**
   `onset ≤ p ∧ p ≤ D - onset`.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators

section TriangularAndPartitions

/-- Triangular number `k * (k + 1) / 2`. -/
def triangularNum (k : ℕ) : ℕ :=
  k * (k + 1) / 2

theorem two_mul_triangularNum (k : ℕ) :
    2 * triangularNum k = k * (k + 1) := by
  dsimp [triangularNum]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hEq : (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) := by ring
    rw [hEq, Nat.mul_div_cancel_left _ (by norm_num)]
  · have hEq : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
    rw [hEq, Nat.mul_div_cancel_left _ (by norm_num)]

@[simp]
theorem triangularNum_zero : triangularNum 0 = 0 := rfl

theorem triangularNum_succ (k : ℕ) :
    triangularNum (k + 1) = triangularNum k + (k + 1) := by
  have hL := two_mul_triangularNum (k + 1)
  have hR := two_mul_triangularNum k
  nlinarith

theorem triangularNum_mono : Monotone triangularNum := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [triangularNum_succ]
    exact le_trans ih (Nat.le_add_right _ _)

theorem triangularNum_strictMono {a b : ℕ} (hab : a < b) :
    triangularNum a < triangularNum b := by
  induction hab with
  | refl =>
    rw [triangularNum_succ]
    omega
  | @step m _ ih =>
    rw [triangularNum_succ]
    exact lt_of_lt_of_le ih (by omega)

theorem sum_Icc_one_eq_triangularNum :
    ∀ k : ℕ, (∑ x ∈ Finset.Icc 1 k, x) = triangularNum k
  | 0 => by simp
  | k + 1 => by
    have hSplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hNotMem : (k + 1) ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hSplit, Finset.sum_insert hNotMem, sum_Icc_one_eq_triangularNum k, triangularNum_succ]
    omega

/-- Any finite set `S` of positive integers has sum at least `triangularNum S.card`, with equality
if and only if `S = Finset.Icc 1 S.card`. -/
theorem triangularNum_le_sum_pos_and_eq_iff :
    ∀ (k : ℕ) (S : Finset ℕ),
      S.card = k →
      (∀ x ∈ S, 1 ≤ x) →
      triangularNum k ≤ ∑ x ∈ S, x ∧
        ((∑ x ∈ S, x) = triangularNum k ↔ S = Finset.Icc 1 k)
  | 0, S, hCard, _ => by
    have hEmpty : S = ∅ := Finset.card_eq_zero.mp hCard
    subst hEmpty
    simp
  | k + 1, S, hCard, hPos => by
    have hNe : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := S.max' hNe
    have hmMem : m ∈ S := Finset.max'_mem S hNe
    let Sprev : Finset ℕ := S.erase m
    have hCardPrev : Sprev.card = k := by
      dsimp [Sprev]
      rw [Finset.card_erase_of_mem hmMem, hCard]
      omega
    have hPosPrev : ∀ x ∈ Sprev, 1 ≤ x :=
      fun x hx => hPos x (Finset.mem_of_mem_erase hx)
    have hSubIcc : S ⊆ Finset.Icc 1 m := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨hPos x hx, Finset.le_max' S x hx⟩
    have hmGe : k + 1 ≤ m := by
      have hCardIcc : S.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hSubIcc
      rw [hCard, Nat.card_Icc] at hCardIcc
      omega
    have hSplitSum : (∑ x ∈ S, x) = (∑ x ∈ Sprev, x) + m := by
      dsimp [Sprev]
      have hErase := Finset.add_sum_erase S (fun x => x) hmMem
      omega
    obtain ⟨hPrevLe, hPrevEqIff⟩ :=
      triangularNum_le_sum_pos_and_eq_iff k Sprev hCardPrev hPosPrev
    have hLe : triangularNum (k + 1) ≤ ∑ x ∈ S, x := by
      rw [triangularNum_succ, hSplitSum]
      omega
    refine ⟨hLe, ?_⟩
    constructor
    · intro hSumEq
      rw [triangularNum_succ, hSplitSum] at hSumEq
      have hmEq : m = k + 1 := by omega
      have hPrevSumEq : (∑ x ∈ Sprev, x) = triangularNum k := by omega
      have hSprevEq : Sprev = Finset.Icc 1 k := hPrevEqIff.mp hPrevSumEq
      have hInsert : S = insert m Sprev := (Finset.insert_erase hmMem).symm
      rw [hInsert, hmEq, hSprevEq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    · intro hSEq
      rw [hSEq]
      exact sum_Icc_one_eq_triangularNum (k + 1)

/-- **Partition Capacity and Half-Degree Bound**:
Let `mult : ℕ → ℕ` be the multiplicity profile of a partition of `n`
(`∑ i ∈ Finset.Icc 1 n, i * mult i = n`), let `A ⊆ Finset.Icc 1 n` be a set of active part sizes
with `1 ≤ mult i` for all `i ∈ A`, and let `q : ℕ → ℕ` satisfy `1 ≤ q i` for all `i ∈ A`. Then:
1. `triangularNum A.card ≤ n` (capacity bound per `K3^[n]` factor), and
2. `triangularNum A.card ≤ (∑ i ∈ Finset.Icc 1 n, (i - 1) * mult i) + (∑ i ∈ A, q i)`
   (de Cataldo–Migliorini half-degree lower bound). -/
theorem partition_capacity_and_halfDegree_ge_triangular
    (n : ℕ) (mult q : ℕ → ℕ)
    (hWeight : (∑ i ∈ Finset.Icc 1 n, i * mult i) = n)
    (A : Finset ℕ) (hASub : A ⊆ Finset.Icc 1 n)
    (hActiveMult : ∀ i ∈ A, 1 ≤ mult i)
    (hActiveSlot : ∀ i ∈ A, 1 ≤ q i) :
    triangularNum A.card ≤ n ∧
      triangularNum A.card ≤
        (∑ i ∈ Finset.Icc 1 n, (i - 1) * mult i) + (∑ i ∈ A, q i) := by
  have hAPos : ∀ i ∈ A, 1 ≤ i := fun i hi => (Finset.mem_Icc.mp (hASub hi)).1
  have hTriLeSumA : triangularNum A.card ≤ ∑ i ∈ A, i :=
    (triangularNum_le_sum_pos_and_eq_iff A.card A rfl hAPos).1
  have hSumALeSub : (∑ i ∈ A, i) ≤ ∑ i ∈ A, i * mult i := by
    refine Finset.sum_le_sum fun i hi => ?_
    simpa using Nat.mul_le_mul_left i (hActiveMult i hi)
  have hSubLeAll : (∑ i ∈ A, i * mult i) ≤ ∑ i ∈ Finset.Icc 1 n, i * mult i :=
    Finset.sum_le_sum_of_subset hASub
  have hCap : triangularNum A.card ≤ n := by
    calc
      triangularNum A.card ≤ ∑ i ∈ A, i := hTriLeSumA
      _ ≤ ∑ i ∈ A, i * mult i := hSumALeSub
      _ ≤ ∑ i ∈ Finset.Icc 1 n, i * mult i := hSubLeAll
      _ = n := hWeight
  have hShiftSub :
      (∑ i ∈ A, (i - 1) * mult i) ≤ ∑ i ∈ Finset.Icc 1 n, (i - 1) * mult i :=
    Finset.sum_le_sum_of_subset hASub
  have hDegOnA :
      (∑ i ∈ A, i) ≤ (∑ i ∈ A, (i - 1) * mult i) + (∑ i ∈ A, q i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiPos : 1 ≤ i := hAPos i hi
    have hmi : 1 ≤ mult i := hActiveMult i hi
    have hqi : 1 ≤ q i := hActiveSlot i hi
    have hProd : i - 1 ≤ (i - 1) * mult i := by
      simpa using Nat.mul_le_mul_left (i - 1) hmi
    omega
  refine ⟨hCap, ?_⟩
  calc
    triangularNum A.card ≤ ∑ i ∈ A, i := hTriLeSumA
    _ ≤ (∑ i ∈ A, (i - 1) * mult i) + (∑ i ∈ A, q i) := hDegOnA
    _ ≤ (∑ i ∈ Finset.Icc 1 n, (i - 1) * mult i) + (∑ i ∈ A, q i) :=
      Nat.add_le_add_right hShiftSub _

/-- **Staircase Partition Uniqueness at the Single-Factor Onset `n = triangularNum r`**:
If `n = triangularNum r` (e.g. `n = 253` for `r = 22`), any partition `mult` of `n` admitting an
active subset `A ⊆ Finset.Icc 1 n` of cardinality `r` with `1 ≤ mult i` on `A` must satisfy
`A = Finset.Icc 1 r`, `mult i = 1` for every `1 ≤ i ≤ r`, and `mult i = 0` for every
`r < i ≤ n`. -/
theorem staircase_partition_unique_at_triangular_onset
    (r : ℕ) (mult : ℕ → ℕ)
    (hWeight : (∑ i ∈ Finset.Icc 1 (triangularNum r), i * mult i) = triangularNum r)
    (A : Finset ℕ) (hASub : A ⊆ Finset.Icc 1 (triangularNum r))
    (hCard : A.card = r)
    (hActiveMult : ∀ i ∈ A, 1 ≤ mult i) :
    A = Finset.Icc 1 r ∧
      (∀ i ∈ Finset.Icc 1 r, mult i = 1) ∧
      (∀ i ∈ Finset.Icc 1 (triangularNum r), r < i → mult i = 0) := by
  have hAPos : ∀ i ∈ A, 1 ≤ i := fun i hi => (Finset.mem_Icc.mp (hASub hi)).1
  obtain ⟨hTriLeSumA, hEqIff⟩ := triangularNum_le_sum_pos_and_eq_iff r A hCard hAPos
  have hTermLe : ∀ i ∈ A, i ≤ i * mult i :=
    fun i hi => by simpa using Nat.mul_le_mul_left i (hActiveMult i hi)
  have hSumALeMult : (∑ i ∈ A, i) ≤ ∑ i ∈ A, i * mult i :=
    Finset.sum_le_sum hTermLe
  have hSplitAll :
      (∑ i ∈ Finset.Icc 1 (triangularNum r) \ A, i * mult i) + (∑ i ∈ A, i * mult i) =
        ∑ i ∈ Finset.Icc 1 (triangularNum r), i * mult i :=
    Finset.sum_sdiff (f := fun i => i * mult i) hASub
  have hSumAEqTri : (∑ i ∈ A, i) = triangularNum r := by omega
  have hAEq : A = Finset.Icc 1 r := hEqIff.mp hSumAEqTri
  have hMultSumEq : (∑ i ∈ A, i * mult i) = ∑ i ∈ A, i := by omega
  have hDiffSumZero :
      (∑ i ∈ (Finset.Icc 1 (triangularNum r) \ A), i * mult i) = 0 := by omega
  refine ⟨hAEq, ?_, ?_⟩
  · intro i hi
    rw [← hAEq] at hi
    have hAddEq : (∑ j ∈ A, ((j * mult j - j) + j)) = ∑ j ∈ A, j * mult j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hLe := hTermLe j hj
      omega
    rw [Finset.sum_add_distrib, hMultSumEq] at hAddEq
    have hDiffZero : (∑ j ∈ A, (j * mult j - j)) = 0 := by omega
    have hItemZero : i * mult i - i = 0 :=
      (Finset.sum_eq_zero_iff.mp hDiffZero) i hi
    have hiPos : 1 ≤ i := hAPos i hi
    have hmiGe : 1 ≤ mult i := hActiveMult i hi
    have hmiLe : mult i ≤ 1 := by
      by_contra hGt
      have hTwo : 2 ≤ mult i := by omega
      have hProd : i * 2 ≤ i * mult i := Nat.mul_le_mul_left i hTwo
      omega
    omega
  · intro i hi hGt
    have hiNotA : i ∉ A := by
      rw [hAEq, Finset.mem_Icc]
      omega
    have hiSdiff : i ∈ Finset.Icc 1 (triangularNum r) \ A :=
      Finset.mem_sdiff.mpr ⟨hi, hiNotA⟩
    have hProdZero : i * mult i = 0 :=
      (Finset.sum_eq_zero_iff.mp hDiffSumZero) i hiSdiff
    have hiPos : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rcases mul_eq_zero.mp hProdZero with hIZero | hMZero
    · omega
    · exact hMZero

end TriangularAndPartitions

section BalancedPowerThresholds

/-- Ceiling quotient `⌈r / m⌉ = (r + m - 1) / m` for `m ≥ 1`. -/
def ceilDiv (r m : ℕ) : ℕ :=
  (r + m - 1) / m

/-- Exact closed-form minimum half-degree `c^{part}_{n,m}(r)` achieved by balanced allocation
`r = q * m + s`: `m * triangularNum (r / m) + (r % m) * (r / m + 1)`. -/
def balancedPartitionCost (m r : ℕ) : ℕ :=
  m * triangularNum (r / m) + (r % m) * (r / m + 1)

/-- The canonical balanced allocation `Fin m → ℕ` distributing `r` across `m` factors with values in
`{r / m, r / m + 1}`. -/
def balancedAlloc (m r : ℕ) (f : Fin m) : ℕ :=
  if f.val < r % m then r / m + 1 else r / m

/-- Integer supporting-hyperplane inequality for discrete convexity of `x ↦ x * (x + 1)`:
for all integers `x, q : ℤ`, `(x - q) * (x - q - 1) ≥ 0`. -/
theorem int_sub_mul_sub_pred_nonneg (x q : ℤ) :
    0 ≤ (x - q) * (x - q - 1) := by
  by_cases h : x - q ≤ 0
  · have hPred : x - q - 1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h hPred
  · have hPred : 0 ≤ x - q - 1 := by omega
    exact mul_nonneg (by omega) hPred

/-- **Global Discrete-Convexity Lower Bound**:
For any `m ≥ 1` and any factor allocation `alloc : Fin m → ℕ` with `r ≤ ∑ f, alloc f`,
`balancedPartitionCost m r ≤ ∑ f, triangularNum (alloc f)`. -/
theorem balancedPartitionCost_le_sum_of_sum_ge
    {m r : ℕ} (hm : 1 ≤ m) (alloc : Fin m → ℕ)
    (hSum : r ≤ ∑ f : Fin m, alloc f) :
    balancedPartitionCost m r ≤ ∑ f : Fin m, triangularNum (alloc f) := by
  let q : ℕ := r / m
  let s : ℕ := r % m
  have hDivMod : m * q + s = r := Nat.div_add_mod r m
  suffices hInt :
      (2 * (balancedPartitionCost m r : ℤ)) ≤
        2 * (∑ f : Fin m, (triangularNum (alloc f) : ℤ)) by
    have hNat : 2 * balancedPartitionCost m r ≤ 2 * ∑ f : Fin m, triangularNum (alloc f) := by
      exact_mod_cast hInt
    omega
  have hPointwise :
      ∀ f : Fin m,
        (2 * (triangularNum q : ℤ)) + 2 * ((q : ℤ) + 1) * ((alloc f : ℤ) - (q : ℤ)) ≤
          2 * (triangularNum (alloc f) : ℤ) := by
    intro f
    have hTwoX : (2 * (triangularNum (alloc f) : ℤ)) = (alloc f : ℤ) * ((alloc f : ℤ) + 1) := by
      exact_mod_cast two_mul_triangularNum (alloc f)
    have hTwoQ : (2 * (triangularNum q : ℤ)) = (q : ℤ) * ((q : ℤ) + 1) := by
      exact_mod_cast two_mul_triangularNum q
    have hNonneg := int_sub_mul_sub_pred_nonneg (alloc f : ℤ) (q : ℤ)
    linarith
  have hSummed := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hPointwise f)
  have hExpandLHS :
      (∑ f : Fin m,
        ((2 * (triangularNum q : ℤ)) + 2 * ((q : ℤ) + 1) * ((alloc f : ℤ) - (q : ℤ)))) =
        (m : ℤ) * (2 * (triangularNum q : ℤ)) +
          2 * ((q : ℤ) + 1) * ((∑ f : Fin m, (alloc f : ℤ)) - (m : ℤ) * (q : ℤ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hExpandLHS] at hSummed
  rw [Finset.mul_sum]
  have hSumInt : (r : ℤ) ≤ ∑ f : Fin m, (alloc f : ℤ) := by exact_mod_cast hSum
  have hDivModInt : (m : ℤ) * (q : ℤ) + (s : ℤ) = (r : ℤ) := by exact_mod_cast hDivMod
  have hBalEq :
      (2 * (balancedPartitionCost m r : ℤ)) =
        (m : ℤ) * (2 * (triangularNum q : ℤ)) + 2 * ((q : ℤ) + 1) * (s : ℤ) := by
    dsimp [balancedPartitionCost, q, s]
    ring
  have hQPos : (0 : ℤ) ≤ 2 * ((q : ℤ) + 1) := by positivity
  have hRemLe : (s : ℤ) ≤ (∑ f : Fin m, (alloc f : ℤ)) - (m : ℤ) * (q : ℤ) := by linarith
  have hStep :
      2 * ((q : ℤ) + 1) * (s : ℤ) ≤
        2 * ((q : ℤ) + 1) * ((∑ f : Fin m, (alloc f : ℤ)) - (m : ℤ) * (q : ℤ)) :=
    mul_le_mul_of_nonneg_left hRemLe hQPos
  have _ := hm
  linarith

theorem balancedAlloc_sum_eq {m r : ℕ} (hm : 1 ≤ m) :
    (∑ f : Fin m, balancedAlloc m r f) = r := by
  dsimp [balancedAlloc]
  have hRemLt : r % m < m := Nat.mod_lt r (by omega)
  have hSplit :
      (∑ f : Fin m, (if f.val < r % m then r / m + 1 else r / m)) =
        (∑ f : Fin m, (r / m + if f.val < r % m then 1 else 0)) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> omega
  rw [hSplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hCount : (∑ f : Fin m, (if f.val < r % m then 1 else 0)) = r % m := by
    rw [Finset.sum_boole]
    have hBij :
        (Finset.univ.filter (fun f : Fin m => f.val < r % m)).card =
          (Finset.range (r % m)).card := by
      refine Finset.card_bij (fun f _ => f.val) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf
        exact Finset.mem_range.mpr hf.2
      · intro fa _ fb _ hEq
        exact Fin.ext hEq
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, lt_trans hk hRemLt⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hk⟩
    rw [hBij, Finset.card_range, Nat.cast_id]
  rw [hCount]
  exact Nat.div_add_mod r m

theorem balancedAlloc_cost_eq {m r : ℕ} (hm : 1 ≤ m) :
    (∑ f : Fin m, triangularNum (balancedAlloc m r f)) = balancedPartitionCost m r := by
  dsimp [balancedAlloc, balancedPartitionCost]
  have hRemLt : r % m < m := Nat.mod_lt r (by omega)
  have hSplit :
      (∑ f : Fin m, triangularNum (if f.val < r % m then r / m + 1 else r / m)) =
        (∑ f : Fin m,
          (triangularNum (r / m) + if f.val < r % m then r / m + 1 else 0)) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs
    · exact triangularNum_succ (r / m)
    · simp
  rw [hSplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hRemTerm :
      (∑ f : Fin m, (if f.val < r % m then r / m + 1 else 0)) = (r % m) * (r / m + 1) := by
    have hFactor :
        (∑ f : Fin m, (if f.val < r % m then r / m + 1 else 0)) =
          (∑ f : Fin m, (if f.val < r % m then 1 else 0) * (r / m + 1)) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    rw [hFactor, ← Finset.sum_mul, Finset.sum_boole]
    have hBij :
        (Finset.univ.filter (fun f : Fin m => f.val < r % m)).card = r % m := by
      calc
        (Finset.univ.filter (fun f : Fin m => f.val < r % m)).card =
            (Finset.range (r % m)).card := by
          refine Finset.card_bij (fun f _ => f.val) ?_ ?_ ?_
          · intro f hf
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2
          · intro fa _ fb _ hEq
            exact Fin.ext hEq
          · intro k hk
            rw [Finset.mem_range] at hk
            exact ⟨⟨k, lt_trans hk hRemLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
        _ = r % m := Finset.card_range _
    rw [hBij, Nat.cast_id]
  rw [hRemTerm]

theorem ceilDiv_eq_div_or_succ {r m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (r % m = 0 ∧ ceilDiv r m = r / m) ∨ (0 < r % m ∧ ceilDiv r m = r / m + 1) := by
  dsimp [ceilDiv]
  have hDivMod := Nat.div_add_mod r m
  have hmPos : 0 < m := by omega
  rcases Nat.eq_zero_or_pos (r % m) with hZero | hPos
  · left
    refine ⟨hZero, ?_⟩
    have hqPos : 1 ≤ r / m := by
      by_contra hqZero
      have hqEq : r / m = 0 := Nat.eq_zero_of_not_pos (by omega)
      rw [hqEq, Nat.mul_zero, zero_add, hZero] at hDivMod
      omega
    have hRew : r + m - 1 = (m - 1) + m * (r / m) := by
      have hExpand : m * (r / m) = m * (r / m - 1) + m := by
        calc
          m * (r / m) = m * (r / m - 1 + 1) := by congr 1; omega
          _ = m * (r / m - 1) + m := by ring
      omega
    rw [hRew, Nat.add_mul_div_left _ _ hmPos, Nat.div_eq_of_lt (by omega), zero_add]
  · right
    refine ⟨hPos, ?_⟩
    have hRemLt : r % m < m := Nat.mod_lt r hmPos
    have hRew : r + m - 1 = (r % m - 1) + m * (r / m + 1) := by
      have hExpand : m * (r / m + 1) = m * (r / m) + m := by ring
      omega
    rw [hRew, Nat.add_mul_div_left _ _ hmPos, Nat.div_eq_of_lt (by omega), zero_add]

/-- **Sharp Partition-Feasibility Equivalence and Automatic Middle-Degree Bound**:
For `m ≥ 1` and `r ≥ 1`, an allocation `alloc : Fin m → ℕ` with `r ≤ ∑ f, alloc f` and
`∀ f, triangularNum (alloc f) ≤ n` exists **if and only if** `triangularNum (ceilDiv r m) ≤ n`.
Moreover, whenever `triangularNum (ceilDiv r m) ≤ n`, we automatically have
`balancedPartitionCost m r ≤ n * m` (so the onset determinant degree `2 * balancedPartitionCost m r`
always lies at or below middle degree `2 * n * m` of `X^m`). -/
theorem exists_feasible_allocation_iff_and_cost_le_middle
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ((∃ alloc : Fin m → ℕ, r ≤ ∑ f : Fin m, alloc f ∧ ∀ f : Fin m, triangularNum (alloc f) ≤ n) ↔
      triangularNum (ceilDiv r m) ≤ n) ∧
    (triangularNum (ceilDiv r m) ≤ n → balancedPartitionCost m r ≤ n * m) := by
  have hCeilCases := ceilDiv_eq_div_or_succ hm hr
  have hCostLe : triangularNum (ceilDiv r m) ≤ n → balancedPartitionCost m r ≤ n * m := by
    intro hTriLe
    rcases hCeilCases with ⟨hRemZero, hCeilEq⟩ | ⟨_, hCeilEq⟩
    · rw [hCeilEq] at hTriLe
      dsimp [balancedPartitionCost]
      rw [hRemZero, zero_mul, add_zero, Nat.mul_comm]
      exact Nat.mul_le_mul_right m hTriLe
    · rw [hCeilEq] at hTriLe
      have hRemLt : r % m < m := Nat.mod_lt r (by omega)
      calc
        balancedPartitionCost m r =
            m * triangularNum (r / m) + (r % m) * (r / m + 1) := rfl
        _ ≤ m * triangularNum (r / m) + m * (r / m + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_of_lt hRemLt)) _
        _ = m * (triangularNum (r / m) + (r / m + 1)) := by ring
        _ = m * triangularNum (r / m + 1) := by rw [triangularNum_succ]
        _ ≤ m * n := Nat.mul_le_mul_left m hTriLe
        _ = n * m := Nat.mul_comm m n
  refine ⟨?_, hCostLe⟩
  constructor
  · rintro ⟨alloc, hSum, hCap⟩
    by_contra hLt
    push Not at hLt
    have hEachLt : ∀ f : Fin m, alloc f ≤ ceilDiv r m - 1 := by
      intro f
      by_contra hGe
      push Not at hGe
      have hCeilLe : ceilDiv r m ≤ alloc f := by omega
      have hTriMono := triangularNum_mono hCeilLe
      have hBound := hCap f
      omega
    have hSumUpper : (∑ f : Fin m, alloc f) ≤ m * (ceilDiv r m - 1) := by
      calc
        (∑ f : Fin m, alloc f) ≤ ∑ _f : Fin m, (ceilDiv r m - 1) :=
          Finset.sum_le_sum (fun f _ => hEachLt f)
        _ = m * (ceilDiv r m - 1) := by simp
    have hDivMod := Nat.div_add_mod r m
    rcases hCeilCases with ⟨hRemZero, hCeilEq⟩ | ⟨hRemPos, hCeilEq⟩
    · rw [hCeilEq] at hSumUpper
      have hqPos : 1 ≤ r / m := by
        by_contra hqZero
        have hqEq : r / m = 0 := Nat.eq_zero_of_not_pos (by omega)
        rw [hqEq, Nat.mul_zero, zero_add, hRemZero] at hDivMod
        omega
      have hExpand : m * (r / m - 1) + m = m * (r / m) := by
        calc
          m * (r / m - 1) + m = m * (r / m - 1 + 1) := by ring
          _ = m * (r / m) := by congr 1; omega
      omega
    · rw [hCeilEq] at hSumUpper
      simp only [add_tsub_cancel_right] at hSumUpper
      omega
  · intro hTriLe
    refine ⟨balancedAlloc m r, le_of_eq (balancedAlloc_sum_eq hm).symm, ?_⟩
    intro f
    dsimp [balancedAlloc]
    rcases hCeilCases with ⟨hRemZero, hCeilEq⟩ | ⟨_, hCeilEq⟩
    · rw [hCeilEq] at hTriLe
      split_ifs with hCond
      · omega
      · exact hTriLe
    · rw [hCeilEq] at hTriLe
      split_ifs
      · exact hTriLe
      · exact le_trans (triangularNum_mono (Nat.le_succ _)) hTriLe

/-! ### Unbounded Strict Gain over the Prior Free-Polynomial Level Bound and Concrete Tables -/

/-- The prior free-polynomial level bound `c_{n,m}(r)` (where each factor offers `n - 1`
independent levels `1, 2, ..., n - 1` without the partition-weight constraint `∑ i_u ≤ n`):
eliminates determinant tensors in all degrees iff either `m * (n - 1) < r` or
`n * m < balancedPartitionCost m r`. -/
def FreePolynomialDeterminantFree (n m r : ℕ) : Prop :=
  m * (n - 1) < r ∨ n * m < balancedPartitionCost m r

/-- Our partition-capacity determinant-free criterion: `n < triangularNum (ceilDiv r m)`. -/
def PartitionCapacityDeterminantFree (n m r : ℕ) : Prop :=
  n < triangularNum (ceilDiv r m)

/-- Every parameter triple `(n, m, r)` with `n ≥ 2` covered by the free-polynomial bound is covered
by the partition-capacity bound. -/
theorem freePolynomial_implies_partitionCapacity
    {n m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hFree : FreePolynomialDeterminantFree n m r) :
    PartitionCapacityDeterminantFree n m r := by
  dsimp [PartitionCapacityDeterminantFree]
  by_contra hNotLt
  push Not at hNotLt
  rcases hFree with hSlots | hCostGt
  · have hDivMod := Nat.div_add_mod r m
    have hCeilPos : 1 ≤ ceilDiv r m := by
      rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRemZero, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq]
        by_contra hqZero
        have hqEq : r / m = 0 := Nat.eq_zero_of_not_pos (by omega)
        rw [hqEq, Nat.mul_zero, zero_add, hRemZero] at hDivMod
        omega
      · rw [hEq]
        exact Nat.le_add_left 1 (r / m)
    rcases Nat.eq_or_lt_of_le hCeilPos with hOne | hGeTwo
    · rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRemZero, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq] at hOne
        have hrEq : r = m := by
          rw [← hOne, Nat.mul_one, hRemZero, add_zero] at hDivMod
          exact hDivMod.symm
        have hMulGe : m ≤ m * (n - 1) := by
          simpa using Nat.mul_le_mul_left m (show 1 ≤ n - 1 by omega)
        linarith
      · rw [hEq] at hOne
        have hqZero : r / m = 0 := by omega
        have hRemLt : r % m < m := Nat.mod_lt r (by omega)
        rw [hqZero, Nat.mul_zero, zero_add] at hDivMod
        have hMulGe : m ≤ m * (n - 1) := by
          simpa using Nat.mul_le_mul_left m (show 1 ≤ n - 1 by omega)
        linarith
    · have hTwoMul := two_mul_triangularNum (ceilDiv r m)
      have hStrict : ceilDiv r m + 1 ≤ triangularNum (ceilDiv r m) := by nlinarith
      have hCeilLe : ceilDiv r m ≤ n - 1 := by omega
      rcases ceilDiv_eq_div_or_succ hm hr with ⟨hRemZero, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq] at hCeilLe
        have hMul := Nat.mul_le_mul_left m hCeilLe
        linarith
      · rw [hEq] at hCeilLe
        have hRemLt : r % m < m := Nat.mod_lt r (by omega)
        have hMul := Nat.mul_le_mul_left m hCeilLe
        nlinarith
  · have hCostLe := (exists_feasible_allocation_iff_and_cost_le_middle (n := n) hm hr).2 hNotLt
    omega

/-- **Unbounded Infinite-Family Strict Improvement Theorem**:
For every `m ≥ 2`, `q ≥ 2`, and `r = q * m + 1`, every integer `n` in the interval
`triangularNum q + q / m + 1 ≤ n ≤ triangularNum (q + 1) - 1` (an interval of length
`q - q / m ≥ (q + 1) / 2`, which diverges to `+∞` as `q → ∞`) satisfies
`PartitionCapacityDeterminantFree n m (q * m + 1)` while **failing**
`FreePolynomialDeterminantFree n m (q * m + 1)`. -/
theorem unbounded_strict_improvement_family
    {m q n : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hLower : triangularNum q + q / m + 1 ≤ n)
    (hUpper : n ≤ triangularNum (q + 1) - 1) :
    PartitionCapacityDeterminantFree n m (q * m + 1) ∧
      ¬ FreePolynomialDeterminantFree n m (q * m + 1) ∧
      q - q / m = (triangularNum (q + 1) - 1) - (triangularNum q + q / m) := by
  have hDiv : (q * m + 1) / m = q := by
    rw [Nat.mul_comm q m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hMod : (q * m + 1) % m = 1 := by
    have hDivMod := Nat.div_add_mod (q * m + 1) m
    rw [hDiv] at hDivMod
    have hComm : m * q = q * m := Nat.mul_comm m q
    omega
  have hCeil : ceilDiv (q * m + 1) m = q + 1 := by
    rcases ceilDiv_eq_div_or_succ (m := m) (r := q * m + 1) (by omega) (by omega) with
      ⟨hZero, _⟩ | ⟨_, hEq⟩
    · omega
    · rw [hEq, hDiv]
  have hTriPos : 1 ≤ triangularNum (q + 1) := by
    rw [triangularNum_succ]
    omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp [PartitionCapacityDeterminantFree]
    rw [hCeil]
    omega
  · dsimp [FreePolynomialDeterminantFree, balancedPartitionCost]
    rw [hDiv, hMod]
    push Not
    constructor
    · have hTwo := two_mul_triangularNum q
      have hTriGe : q + 1 ≤ triangularNum q := by nlinarith
      have hnGe : q + 2 ≤ n :=
        le_trans (by omega : q + 2 ≤ triangularNum q + 1)
          (le_trans (by exact Nat.add_le_add_right (Nat.le_add_right _ _) 1) hLower)
      have hnSub : q + 1 ≤ n - 1 := Nat.le_sub_one_of_lt hnGe
      have hMul : m * (q + 1) ≤ m * (n - 1) := Nat.mul_le_mul_left m hnSub
      nlinarith
    · have hDivModQ := Nat.div_add_mod q m
      have hRemLtQ : q % m < m := Nat.mod_lt q (by omega)
      have hMulLower : m * (triangularNum q + q / m + 1) ≤ m * n :=
        Nat.mul_le_mul_left m hLower
      nlinarith
  · rw [triangularNum_succ]
    omega

/-- Concrete newly unlocked unconditional self-power dimension thresholds for very general
polarized `K3^[n]`-type varieties (`ρ(X) = 1`, `r = 22`, `E(X) = ℚ`) and real-multiplication
`K3^[n]`-type varieties (`d ∈ {5, 7, 11}`). -/
theorem concrete_veryGeneral_and_realMultiplication_improvements :
    (∀ n ∈ Finset.Icc 31 35,
      PartitionCapacityDeterminantFree n 3 22 ∧ ¬ FreePolynomialDeterminantFree n 3 22) ∧
    (∀ n ∈ Finset.Icc 18 20,
      PartitionCapacityDeterminantFree n 4 22 ∧ ¬ FreePolynomialDeterminantFree n 4 22) ∧
    (∀ n ∈ Finset.Icc 12 14,
      PartitionCapacityDeterminantFree n 5 22 ∧ ¬ FreePolynomialDeterminantFree n 5 22) ∧
    (∀ n ∈ Finset.Icc 7 9,
      PartitionCapacityDeterminantFree n 7 22 ∧ ¬ FreePolynomialDeterminantFree n 7 22) ∧
    (∀ n ∈ Finset.Icc 4 5,
      PartitionCapacityDeterminantFree n 10 22 ∧ ¬ FreePolynomialDeterminantFree n 10 22) ∧
    (PartitionCapacityDeterminantFree 5 2 5 ∧ ¬ FreePolynomialDeterminantFree 5 2 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega
  · dsimp [PartitionCapacityDeterminantFree, FreePolynomialDeterminantFree,
      ceilDiv, balancedPartitionCost, triangularNum]
    omega

/-- Extended onset half-degree in `WithTop ℕ`: equals `↑(balancedPartitionCost m r)` when
`triangularNum (ceilDiv r m) ≤ n` (partition-feasible regime) and `⊤` when
`n < triangularNum (ceilDiv r m)` (partition-infeasible regime, where no `det`-eigenclasses exist
even if numerically `balancedPartitionCost m r ≤ n * m`). -/
def partitionOnsetHalfDegree (n m r : ℕ) : WithTop ℕ :=
  if triangularNum (ceilDiv r m) ≤ n then (balancedPartitionCost m r : WithTop ℕ) else ⊤

theorem partitionOnsetHalfDegree_eq_top_iff (n m r : ℕ) :
    partitionOnsetHalfDegree n m r = ⊤ ↔ PartitionCapacityDeterminantFree n m r := by
  dsimp [partitionOnsetHalfDegree, PartitionCapacityDeterminantFree]
  split_ifs with h
  · simp
    omega
  · simp
    omega

theorem partitionOnsetHalfDegree_eq_coe_of_feasible {n m r : ℕ}
    (hFeas : triangularNum (ceilDiv r m) ≤ n) :
    partitionOnsetHalfDegree n m r = (balancedPartitionCost m r : WithTop ℕ) := by
  simp [partitionOnsetHalfDegree, hFeas]

/-- Explicit witness of the infeasible-yet-below-middle regime `(n, m, r) = (31, 3, 22)`:
`balancedPartitionCost 3 22 = 92 ≤ 93 = 31 * 3`, yet `31 < 36 = triangularNum (ceilDiv 22 3)`, so
`partitionOnsetHalfDegree 31 3 22 = ⊤` and the middle-degree window `[onset, 2 * n * m - onset]`
is empty in `ℕ`. -/
theorem partitionOnsetHalfDegree_thirtyOne_three_twentyTwo :
    balancedPartitionCost 3 22 = 92 ∧
    31 * 3 = 93 ∧
    triangularNum (ceilDiv 22 3) = 36 ∧
    PartitionCapacityDeterminantFree 31 3 22 ∧
    partitionOnsetHalfDegree 31 3 22 = ⊤ ∧
    ∀ p : ℕ, ¬ (partitionOnsetHalfDegree 31 3 22 ≤ (p : WithTop ℕ)) := by
  have hTop : partitionOnsetHalfDegree 31 3 22 = ⊤ := by
    simp [partitionOnsetHalfDegree, ceilDiv, triangularNum]
  refine ⟨by decide, by decide, by decide, (partitionOnsetHalfDegree_eq_top_iff 31 3 22).mp hTop,
    hTop, ?_⟩
  intro p
  rw [hTop]
  simp

end BalancedPowerThresholds

section HardLefschetzMiddleWindow

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- `k`-fold iterate of a linear endomorphism `L : H →ₗ[K] H`. -/
def linearIter {H : Type*} [AddCommGroup H] [Module K H] (L : H →ₗ[K] H) : ℕ → (H →ₗ[K] H)
  | 0 => LinearMap.id
  | k + 1 => L.comp (linearIter L k)

theorem linearIter_add {H : Type*} [AddCommGroup H] [Module K H]
    (L : H →ₗ[K] H) (a : ℕ) :
    ∀ (b : ℕ) (x : H), linearIter L (a + b) x = linearIter L b (linearIter L a x)
  | 0, _ => rfl
  | b + 1, x => by
    dsimp [linearIter]
    rw [linearIter_add L a b x]

theorem linearIter_maps_grade {H : Type*} [AddCommGroup H] [Module K H]
    (Hdeg : ℕ → Submodule K H) (L : H →ₗ[K] H)
    (hGrade : ∀ (p : ℕ) {x : H}, x ∈ Hdeg p → L x ∈ Hdeg (p + 1)) :
    ∀ (p k : ℕ) {x : H}, x ∈ Hdeg p → linearIter L k x ∈ Hdeg (p + k)
  | _, 0, _, hx => hx
  | p, k + 1, _, hx => by
    dsimp [linearIter]
    have ih := linearIter_maps_grade Hdeg L hGrade p k hx
    simpa [Nat.add_assoc] using hGrade (p + k) ih

theorem linearIter_equivariant
    (B : LinearMap.BilinForm K V)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (L : H →ₗ[K] H)
    (hLEquiv : ∀ (g : OrthogonalSubgroup B) (x : H), L (ρ g x) = ρ g (L x)) :
    ∀ (k : ℕ) (g : OrthogonalSubgroup B) (x : H),
      linearIter L k (ρ g x) = ρ g (linearIter L k x)
  | 0, _, _ => rfl
  | k + 1, g, x => by
    dsimp [linearIter]
    rw [linearIter_equivariant B ρ L hLEquiv k g x, hLEquiv g]

/-- **Hard Lefschetz All-Intermediate-Degree Determinant Window Theorem**
(characterizing the intermediate-degree `det`-window under explicit vanishing, onset, and Lefschetz
injectivity hypotheses):
Let `H` carry an `O(V, B)`-representation `ρ`, graded submodules `Hdeg p` (`p ≤ D`), and an
`O(V, B)`-equivariant degree-raising Lefschetz endomorphism `L` (`Hdeg p → Hdeg (p + 1)`) whose
`(D - 2 * onset)`-th iterate is injective on `Hdeg onset` (`2 * onset ≤ D`). If
`Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥` for `p < onset` and for `p > D - onset`, while
`Hdeg onset ⊓ oDetEigenSubmodule B ρ ≠ ⊥`, then for **every** `p ≤ D`:
`(Hdeg p ⊓ oDetEigenSubmodule B ρ ≠ ⊥) ↔ (onset ≤ p ∧ p ≤ D - onset)`. -/
theorem hardLefschetz_detEigen_middle_window_iff
    (B : LinearMap.BilinForm K V)
    {H : Type*} [AddCommGroup H] [Module K H]
    (ρ : OrthogonalSubgroup B →* (H ≃ₗ[K] H))
    (Hdeg : ℕ → Submodule K H)
    (L : H →ₗ[K] H)
    (hGrade : ∀ (p : ℕ) {x : H}, x ∈ Hdeg p → L x ∈ Hdeg (p + 1))
    (hLEquiv : ∀ (g : OrthogonalSubgroup B) (x : H), L (ρ g x) = ρ g (L x))
    (D onset : ℕ) (hOnsetLe : 2 * onset ≤ D)
    (hBelowZero : ∀ p < onset, Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥)
    (hAboveZero : ∀ p : ℕ, D - onset < p → Hdeg p ⊓ oDetEigenSubmodule B ρ = ⊥)
    (hHLInjOn : ∀ x ∈ Hdeg onset, linearIter L (D - 2 * onset) x = 0 → x = 0)
    (hOnsetNonzero : ∃ y ∈ Hdeg onset ⊓ oDetEigenSubmodule B ρ, y ≠ 0) :
    ∀ p ≤ D, (Hdeg p ⊓ oDetEigenSubmodule B ρ ≠ ⊥) ↔ (onset ≤ p ∧ p ≤ D - onset) := by
  intro p _hpLeD
  constructor
  · intro hNeBot
    constructor
    · by_contra hLt
      push Not at hLt
      exact hNeBot (hBelowZero p hLt)
    · by_contra hGt
      push Not at hGt
      exact hNeBot (hAboveZero p hGt)
  · rintro ⟨hGe, hLe⟩
    obtain ⟨y, ⟨hyGrade, hyDet⟩, hyNe⟩ := hOnsetNonzero
    let a : ℕ := p - onset
    let b : ℕ := (D - onset) - p
    have hAB : a + b = D - 2 * onset := by omega
    have hPA : onset + a = p := by omega
    let yp : H := linearIter L a y
    have hypGrade : yp ∈ Hdeg p := by
      rw [← hPA]
      exact linearIter_maps_grade Hdeg L hGrade onset a hyGrade
    have hypDet : yp ∈ oDetEigenSubmodule B ρ := by
      intro g
      dsimp [yp]
      rw [← linearIter_equivariant B ρ L hLEquiv a g y, hyDet g, map_smul]
    have hypNe : yp ≠ 0 := by
      intro hZero
      apply hyNe
      apply hHLInjOn y hyGrade
      rw [← hAB, linearIter_add L a b y]
      change linearIter L b yp = 0
      rw [hZero, map_zero]
    intro hBot
    have hyMemBot : yp ∈ (⊥ : Submodule K H) := hBot ▸ ⟨hypGrade, hypDet⟩
    exact hypNe ((Submodule.mem_bot K).mp hyMemBot)

end HardLefschetzMiddleWindow

end TruthMines.HodgeConjecture
