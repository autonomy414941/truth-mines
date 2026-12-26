module

public import TruthMines.Results.MinimumComparisonSorting.FordJohnsonAndRecursivePairing

/-!
# Stride-Two Chain Dilation for Batch Insertion

This module proves the **Stride-Two Chain Dilation Theorem** for batch insertion:
if `k` unordered elements can be batch-inserted into a sorted chain of length `m` in at most
`d` comparisons (`BatchInsertable m k d`), then for every $m' \le 2m + 1$, `k` unordered
elements can be batch-inserted into a sorted chain of length $m'$ in at most $d + k$ comparisons
(`BatchInsertable m' k (d + k)`), and more generally for every $r \in \mathbb{N}$ and
$m' + 1 \le 2^r (m + 1)$,
$$\mathrm{BatchInsertable}\; m'\; k\; (d + r k).$$

The construction runs the `m`-chain batch-insertion tree against the odd-indexed sub-chain
$D_1 < D_3 < \dots < D_{2m - 1}$ in `d` comparisons, partitioning the `k` inserted elements
into $m + 1$ sorted runs separated by the odd chain markers. Each of the $m + 1$ remaining
even chain elements $D_{2s}$ lies strictly inside its unique matching slot $(D_{2s - 1}, D_{2s + 1})$
and is merged into the $s$-th sorted run of length $r_s$ in at most $r_s$ comparisons, totaling
$\sum_{s=0}^m r_s = k$ additional comparisons.
-/

@[expose] public section

namespace TruthMines.MinimumComparisonSorting

/-! ## Chain-Length Antitonicity via Virtual Right-Padding -/

/-- Map indices of an `(m + k)` batch-insertion problem to `Option (Fin (m' + k))` when `m' ≤ m`:
real chain indices `< m'` and inserted elements `≥ m` map to `some`, while virtual right-padded
chain indices `m' ≤ u < m` map to `none`. -/
def restrictBatchIdx {m' m k : ℕ} (_hle : m' ≤ m) (u : Fin (m + k)) : Option (Fin (m' + k)) :=
  if hLow : (u : ℕ) < m' then
    some (Fin.castAdd k ⟨(u : ℕ), hLow⟩)
  else if _hMid : (u : ℕ) < m then
    none
  else
    some (Fin.natAdd m' ⟨(u : ℕ) - m, by omega⟩)

/-- Specialize a comparison tree `CompTree (m + k)` to `CompTree (m' + k)` (`m' ≤ m`) by treating
virtual chain indices `m' ≤ u < m` as ordered sentinels strictly greater than all real inputs. -/
def restrictBatchTree {m' m k : ℕ} (hle : m' ≤ m) : CompTree (m + k) → CompTree (m' + k)
  | .leaf perm => .leaf (perm.filterMap (restrictBatchIdx hle))
  | .branch i j ltTree gtTree =>
      match restrictBatchIdx hle i, restrictBatchIdx hle j with
      | some i', some j' =>
          .branch i' j' (restrictBatchTree hle ltTree) (restrictBatchTree hle gtTree)
      | some _, none => restrictBatchTree hle ltTree
      | none, some _ => restrictBatchTree hle gtTree
      | none, none =>
          if (i : ℕ) < (j : ℕ) then restrictBatchTree hle ltTree else restrictBatchTree hle gtTree

lemma depth_restrictBatchTree_le {m' m k : ℕ} (hle : m' ≤ m) (t : CompTree (m + k)) :
    (restrictBatchTree hle t).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [restrictBatchTree, CompTree.depth]
  | branch i j ltTree gtTree ihL ihR =>
      dsimp only [restrictBatchTree]
      cases restrictBatchIdx hle i <;> cases restrictBatchIdx hle j
      · dsimp only
        split_ifs <;> simp only [CompTree.depth] <;> omega
      · dsimp only; simp only [CompTree.depth]; omega
      · dsimp only; simp only [CompTree.depth]; omega
      · dsimp only [CompTree.depth]; omega

/-- Sentinel floor strictly exceeding every value of `v : Fin n → ℤ`. -/
def topHeight {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  1 + (((List.finRange n).map (fun y => (v y).natAbs)).sum : ℕ)

/-- Extend a valuation `v : Fin (m' + k) → ℤ` to `Fin (m + k) → ℤ` by placing virtual chain
elements `m' ≤ u < m` at strictly increasing sentinel heights above all real values. -/
def extendBatchVal {m' m k : ℕ} (hle : m' ≤ m) (v : Fin (m' + k) → ℤ) : Fin (m + k) → ℤ :=
  fun u =>
    match restrictBatchIdx hle u with
    | some x => v x
    | none => topHeight v + ((u : ℕ) : ℤ)

lemma elem_le_list_sum : ∀ {a : ℕ} {xs : List ℕ}, a ∈ xs → a ≤ xs.sum
  | _, [], h => absurd h List.not_mem_nil
  | _, x :: xs, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hTail
      · omega
      · have ih := elem_le_list_sum hTail
        omega

lemma lt_topBound_of_val {n : ℕ} (v : Fin n → ℤ) (x : Fin n) :
    v x < topHeight v := by
  dsimp only [topHeight]
  have hMem : (v x).natAbs ∈ (List.finRange n).map (fun y => (v y).natAbs) :=
    List.mem_map_of_mem (List.mem_finRange x)
  have hNatLe : (v x).natAbs ≤ ((List.finRange n).map (fun y => (v y).natAbs)).sum :=
    elem_le_list_sum hMem
  omega

lemma eval_restrictBatchTree {m' m k : ℕ} (hle : m' ≤ m) (t : CompTree (m + k))
    (v : Fin (m' + k) → ℤ) :
    (restrictBatchTree hle t).eval v =
      (t.eval (extendBatchVal hle v)).filterMap (restrictBatchIdx hle) := by
  induction t with
  | leaf perm => rfl
  | branch i j ltTree gtTree ihL ihR =>
      dsimp only [restrictBatchTree]
      cases hI : restrictBatchIdx hle i with
      | none =>
          have hExtI : extendBatchVal hle v i = topHeight v + (i : ℤ) := by
            simp [extendBatchVal, hI]
          cases hJ : restrictBatchIdx hle j with
          | none =>
              have hExtJ : extendBatchVal hle v j = topHeight v + (j : ℤ) := by
                simp [extendBatchVal, hJ]
              dsimp only
              by_cases hij : (i : ℕ) < (j : ℕ)
              · have hCmp : extendBatchVal hle v i < extendBatchVal hle v j := by
                  rw [hExtI, hExtJ]; omega
                simp only [hij, ↓reduceIte, ihL, CompTree.eval, hCmp]
              · have hNotCmp : ¬ (extendBatchVal hle v i < extendBatchVal hle v j) := by
                  rw [hExtI, hExtJ]; omega
                simp only [hij, ↓reduceIte, ihR, CompTree.eval, hNotCmp]
          | some j' =>
              have hExtJ : extendBatchVal hle v j = v j' := by
                simp [extendBatchVal, hJ]
              dsimp only
              have hLt := lt_topBound_of_val v j'
              have hNotCmp : ¬ (extendBatchVal hle v i < extendBatchVal hle v j) := by
                rw [hExtI, hExtJ]; omega
              simp only [ihR, CompTree.eval, hNotCmp, ↓reduceIte]
      | some i' =>
          have hExtI : extendBatchVal hle v i = v i' := by
            simp [extendBatchVal, hI]
          cases hJ : restrictBatchIdx hle j with
          | none =>
              have hExtJ : extendBatchVal hle v j = topHeight v + (j : ℤ) := by
                simp [extendBatchVal, hJ]
              dsimp only
              have hLt := lt_topBound_of_val v i'
              have hCmp : extendBatchVal hle v i < extendBatchVal hle v j := by
                rw [hExtI, hExtJ]; omega
              simp only [ihL, CompTree.eval, hCmp, ↓reduceIte]
          | some j' =>
              have hExtJ : extendBatchVal hle v j = v j' := by
                simp [extendBatchVal, hJ]
              dsimp only [CompTree.eval]
              rw [hExtI, hExtJ]
              by_cases hCmp : v i' < v j'
              · simp [hCmp, ihL]
              · simp [hCmp, ihR]

lemma extendBatchVal_injective_and_ordered {m' m k : ℕ} (hle : m' ≤ m)
    {v : Fin (m' + k) → ℤ} (hInj : Function.Injective v) (hOrd : ChainOrdered m' k v) :
    Function.Injective (extendBatchVal hle v) ∧ ChainOrdered m k (extendBatchVal hle v) := by
  have hRestrictInjOn : ∀ u w : Fin (m + k), ∀ x : Fin (m' + k),
      restrictBatchIdx hle u = some x → restrictBatchIdx hle w = some x → u = w := by
    intro u w x hu hw
    dsimp only [restrictBatchIdx] at hu hw
    split_ifs at hu with huLow huMid <;> split_ifs at hw with hwLow hwMid
    · simp only [Option.some.injEq] at hu hw
      have hEq : (Fin.castAdd k ⟨(u : ℕ), huLow⟩ : Fin (m' + k)) =
          Fin.castAdd k ⟨(w : ℕ), hwLow⟩ := hu.trans hw.symm
      have hVal := congrArg Fin.val hEq
      simp only [Fin.val_castAdd] at hVal
      exact Fin.ext hVal
    · simp only [Option.some.injEq] at hu hw
      have hEq := hu.trans hw.symm
      have hVal := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
      omega
    · simp only [Option.some.injEq] at hu hw
      have hEq := hu.trans hw.symm
      have hVal := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
      omega
    · simp only [Option.some.injEq] at hu hw
      have hEq := hu.trans hw.symm
      have hVal := congrArg Fin.val hEq
      simp only [Fin.val_natAdd] at hVal
      exact Fin.ext (by omega)
  refine ⟨?_, ?_⟩
  · intro u w huw
    dsimp only [extendBatchVal] at huw
    cases hU : restrictBatchIdx hle u with
    | none =>
        cases hW : restrictBatchIdx hle w with
        | none =>
            simp only [hU, hW] at huw
            exact Fin.ext (by omega)
        | some y =>
            simp only [hU, hW] at huw
            have hLt := lt_topBound_of_val v y
            omega
    | some x =>
        cases hW : restrictBatchIdx hle w with
        | none =>
            simp only [hU, hW] at huw
            have hLt := lt_topBound_of_val v x
            omega
        | some y =>
            simp only [hU, hW] at huw
            have hxy : x = y := hInj huw
            subst hxy
            exact hRestrictInjOn u w x hU hW
  · intro i j hij
    have hiM : (i : ℕ) < m := i.isLt
    have hjM : (j : ℕ) < m := j.isLt
    by_cases hiLow : (i : ℕ) < m' <;> by_cases hjLow : (j : ℕ) < m'
    · have hEI : extendBatchVal hle v (Fin.castAdd k i) =
          v (Fin.castAdd k ⟨(i : ℕ), hiLow⟩) := by
        simp [extendBatchVal, restrictBatchIdx, hiLow]
      have hEJ : extendBatchVal hle v (Fin.castAdd k j) =
          v (Fin.castAdd k ⟨(j : ℕ), hjLow⟩) := by
        simp [extendBatchVal, restrictBatchIdx, hjLow]
      change extendBatchVal hle v (Fin.castAdd k i) < extendBatchVal hle v (Fin.castAdd k j)
      rw [hEI, hEJ]
      exact hOrd ⟨i, hiLow⟩ ⟨j, hjLow⟩ hij
    · have hEI : extendBatchVal hle v (Fin.castAdd k i) =
          v (Fin.castAdd k ⟨(i : ℕ), hiLow⟩) := by
        simp [extendBatchVal, restrictBatchIdx, hiLow]
      have hEJ : extendBatchVal hle v (Fin.castAdd k j) =
          topHeight v + (j : ℤ) := by
        simp [extendBatchVal, restrictBatchIdx, hjLow, hjM]
      change extendBatchVal hle v (Fin.castAdd k i) < extendBatchVal hle v (Fin.castAdd k j)
      rw [hEI, hEJ]
      have hLt := lt_topBound_of_val v (Fin.castAdd k ⟨(i : ℕ), hiLow⟩)
      omega
    · exfalso
      have hijNat : (i : ℕ) < (j : ℕ) := hij
      omega
    · have hEI : extendBatchVal hle v (Fin.castAdd k i) =
          topHeight v + (i : ℤ) := by
        simp [extendBatchVal, restrictBatchIdx, hiLow, hiM]
      have hEJ : extendBatchVal hle v (Fin.castAdd k j) =
          topHeight v + (j : ℤ) := by
        simp [extendBatchVal, restrictBatchIdx, hjLow, hjM]
      change extendBatchVal hle v (Fin.castAdd k i) < extendBatchVal hle v (Fin.castAdd k j)
      rw [hEI, hEJ]
      have hijNat : (i : ℕ) < (j : ℕ) := hij
      omega

lemma restrictBatchIdx_surjective {m' m k : ℕ} (hle : m' ≤ m) (x : Fin (m' + k)) :
    ∃ u : Fin (m + k), restrictBatchIdx hle u = some x := by
  by_cases hx : (x : ℕ) < m'
  · refine ⟨⟨(x : ℕ), by omega⟩, ?_⟩
    simp only [restrictBatchIdx, hx, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext rfl
  · refine ⟨⟨m + ((x : ℕ) - m'), by omega⟩, ?_⟩
    have hNotLow : ¬ (m + ((x : ℕ) - m') < m') := by omega
    have hNotMid : ¬ (m + ((x : ℕ) - m') < m) := by omega
    simp only [restrictBatchIdx, hNotLow, hNotMid, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext (by dsimp; omega)

/-- **Chain-Length Antitonicity**: if `k` unordered elements can be inserted into an `m`-chain
in `d` comparisons and `m' ≤ m`, they can be inserted into an `m'`-chain in `d` comparisons. -/
theorem batchInsertable_anti_chain {m' m k d : ℕ} (hle : m' ≤ m)
    (hBatch : BatchInsertable m k d) :
    BatchInsertable m' k d := by
  rcases hBatch with ⟨t, hSorts, hDepth⟩
  refine ⟨restrictBatchTree hle t, ?_, le_trans (depth_restrictBatchTree_le hle t) hDepth⟩
  intro v hInj hOrd
  rw [eval_restrictBatchTree]
  obtain ⟨hExtInj, hExtOrd⟩ := extendBatchVal_injective_and_ordered hle hInj hOrd
  obtain ⟨hPermExt, hPairExt⟩ := hSorts (extendBatchVal hle v) hExtInj hExtOrd
  set rawOut := t.eval (extendBatchVal hle v)
  have hPairSub : (rawOut.filterMap (restrictBatchIdx hle)).Pairwise (fun a b => v a < v b) := by
    rw [List.pairwise_filterMap]
    refine hPairExt.imp ?_
    intro u w hLt a ha b hb
    dsimp only [extendBatchVal] at hLt
    rw [ha, hb] at hLt
    exact hLt
  have hNodupSub : (rawOut.filterMap (restrictBatchIdx hle)).Nodup := by
    rw [List.Nodup]
    exact hPairSub.imp (fun hLt hEq => by subst hEq; exact lt_irrefl _ hLt)
  refine ⟨?_, hPairSub⟩
  refine (List.perm_ext_iff_of_nodup hNodupSub (List.nodup_finRange (m' + k))).mpr ?_
  intro x
  simp only [List.mem_finRange, iff_true, List.mem_filterMap]
  obtain ⟨u, hu⟩ := restrictBatchIdx_surjective hle x
  exact ⟨u, hPermExt.mem_iff.mpr (List.mem_finRange u), hu⟩

/-! ## Stride-Two Odd-Even Chain Dilation -/

/-- Insert a single element `e` into an already-sorted list `run` by linear scan in at most
`run.length` comparisons. -/
def insertLinear {N : ℕ} (e : Fin N) : List (Fin N) → CompTree N
  | [] => .leaf [e]
  | x :: xs =>
      .branch e x
        (.leaf (e :: x :: xs))
        ((insertLinear e xs).andThen (fun rest => .leaf (x :: rest)))

lemma depth_insertLinear_le {N : ℕ} (e : Fin N) :
    ∀ run : List (Fin N), (insertLinear e run).depth ≤ run.length
  | [] => by simp [insertLinear, CompTree.depth]
  | x :: xs => by
      dsimp only [insertLinear, CompTree.depth]
      have ih := depth_insertLinear_le e xs
      have hAnd := CompTree.depth_andThen_le (insertLinear e xs)
        (fun rest => .leaf (x :: rest)) 0 (fun _ _ => le_refl 0)
      have hMax : max 0 ((insertLinear e xs).andThen (fun rest => .leaf (x :: rest))).depth =
          ((insertLinear e xs).andThen (fun rest => .leaf (x :: rest))).depth :=
        Nat.zero_max _
      rw [hMax]
      simp only [List.length_cons]
      omega

lemma eval_insertLinear_spec {N : ℕ} (e : Fin N) :
    ∀ (run : List (Fin N)) (v : Fin N → ℤ),
      Function.Injective v →
      e ∉ run →
      run.Pairwise (fun a b => v a < v b) →
      ((insertLinear e run).eval v).Perm (e :: run) ∧
        ((insertLinear e run).eval v).Pairwise (fun a b => v a < v b)
  | [], v, _, _, _ => by simp [insertLinear, CompTree.eval]
  | x :: xs, v, hInj, hNotMem, hPair => by
      rw [List.mem_cons, not_or] at hNotMem
      rw [List.pairwise_cons] at hPair
      dsimp only [insertLinear, CompTree.eval]
      split_ifs with hCmp
      · refine ⟨List.Perm.refl _, ?_⟩
        rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr hPair⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hInXs
        · exact hCmp
        · exact lt_trans hCmp (hPair.1 z hInXs)
      · rw [CompTree.eval_andThen]
        dsimp only [CompTree.eval]
        have hGt : v x < v e := by
          rcases lt_trichotomy (v e) (v x) with h | h | h
          · exact absurd h hCmp
          · exact absurd (hInj h) hNotMem.1
          · exact h
        obtain ⟨hPermSub, hPairSub⟩ :=
          eval_insertLinear_spec e xs v hInj hNotMem.2 hPair.2
        refine ⟨?_, ?_⟩
        · exact (List.Perm.cons x hPermSub).trans (List.Perm.swap e x xs)
        · rw [List.pairwise_cons]
          refine ⟨?_, hPairSub⟩
          intro z hz
          rcases List.mem_cons.mp (hPermSub.mem_iff.mp hz) with rfl | hInXs
          · exact hGt
          · exact hPair.1 z hInXs

/-- Even chain position $D_{2s}$ in `Fin ((2 * m + 1) + k)` for $0 \le s \le m$. -/
def evenChainElem (m k : ℕ) (s : Fin (m + 1)) : Fin ((2 * m + 1) + k) :=
  Fin.castAdd k ⟨2 * (s : ℕ), by omega⟩

/-- Odd chain position $D_{2i + 1}$ in `Fin ((2 * m + 1) + k)` for $0 \le i < m$. -/
def oddChainElem (m k : ℕ) (i : Fin m) : Fin ((2 * m + 1) + k) :=
  Fin.castAdd k ⟨2 * (i : ℕ) + 1, by omega⟩

/-- Inserted element $X_j$ in `Fin ((2 * m + 1) + k)` for $0 \le j < k$. -/
def dilatedInsElem (m k : ℕ) (j : Fin k) : Fin ((2 * m + 1) + k) :=
  Fin.natAdd (2 * m + 1) j

/-- Embedding of the `(m + k)` sub-problem onto the odd chain positions $D_1, D_3, \dots, D_{2m-1}$
together with the `k` inserted elements. -/
def oddSubchainEmbed (m k : ℕ) (u : Fin (m + k)) : Fin ((2 * m + 1) + k) :=
  if hLt : (u : ℕ) < m then
    oddChainElem m k ⟨(u : ℕ), hLt⟩
  else
    dilatedInsElem m k ⟨(u : ℕ) - m, by omega⟩

lemma oddSubchainEmbed_injective (m k : ℕ) : Function.Injective (oddSubchainEmbed m k) := by
  intro u w huw
  dsimp only [oddSubchainEmbed] at huw
  split_ifs at huw with hu hw hw
  · have hVal := congrArg Fin.val huw
    simp only [oddChainElem, Fin.val_castAdd] at hVal
    exact Fin.ext (by omega)
  · have hVal := congrArg Fin.val huw
    simp only [oddChainElem, dilatedInsElem, Fin.val_castAdd, Fin.val_natAdd] at hVal
    omega
  · have hVal := congrArg Fin.val huw
    simp only [oddChainElem, dilatedInsElem, Fin.val_castAdd, Fin.val_natAdd] at hVal
    omega
  · have hVal := congrArg Fin.val huw
    simp only [dilatedInsElem, Fin.val_natAdd] at hVal
    exact Fin.ext (by omega)

/-- Partition an evaluated sub-problem output `L : List (Fin (m + k))` at its `< m` odd chain
markers into maximal contiguous runs of inserted elements `dilatedInsElem m k j`. -/
def splitOddBuckets (m k : ℕ) : List (Fin (m + k)) → List (List (Fin ((2 * m + 1) + k)))
  | [] => [[]]
  | u :: us =>
      if _hLt : (u : ℕ) < m then
        [] :: splitOddBuckets m k us
      else
        let x := dilatedInsElem m k ⟨(u : ℕ) - m, by omega⟩
        match splitOddBuckets m k us with
        | [] => [[x]]
        | b :: bs => (x :: b) :: bs

lemma splitOddBuckets_ne_nil (m k : ℕ) :
    ∀ L : List (Fin (m + k)), splitOddBuckets m k L ≠ []
  | [] => by simp [splitOddBuckets]
  | u :: us => by
      dsimp only [splitOddBuckets]
      by_cases hLt : (u : ℕ) < m
      · simp [hLt]
      · simp only [hLt, ↓reduceDIte]
        cases splitOddBuckets m k us <;> simp

/-- Merge `evenChainElem m k s` into each bucket `s` and interleave `oddChainElem m k s`
between adjacent buckets. -/
def mergeOddBuckets (m k : ℕ) :
    ℕ → List (List (Fin ((2 * m + 1) + k))) → CompTree ((2 * m + 1) + k)
  | _, [] => .leaf []
  | startS, [lastRun] =>
      if hS : startS < m + 1 then
        insertLinear (evenChainElem m k ⟨startS, hS⟩) lastRun
      else
        .leaf lastRun
  | startS, run :: nextRun :: moreRuns =>
      if hSm : startS < m then
        (insertLinear (evenChainElem m k ⟨startS, by omega⟩) run).andThen (fun mergedHead =>
          (mergeOddBuckets m k (startS + 1) (nextRun :: moreRuns)).andThen (fun mergedTail =>
            .leaf (mergedHead ++ oddChainElem m k ⟨startS, hSm⟩ :: mergedTail)))
      else
        .leaf []

lemma depth_mergeOddBuckets_le (m k : ℕ) :
    ∀ (startS : ℕ) (buckets : List (List (Fin ((2 * m + 1) + k)))),
      (mergeOddBuckets m k startS buckets).depth ≤ (buckets.map List.length).sum
  | _, [] => by simp [mergeOddBuckets, CompTree.depth]
  | startS, [lastRun] => by
      dsimp only [mergeOddBuckets]
      split_ifs with hS
      · simpa using depth_insertLinear_le (evenChainElem m k ⟨startS, hS⟩) lastRun
      · simp [CompTree.depth]
  | startS, run :: nextRun :: moreRuns => by
      dsimp only [mergeOddBuckets]
      split_ifs with hSm
      · have hHead := depth_insertLinear_le (evenChainElem m k ⟨startS, by omega⟩) run
        have hTail := depth_mergeOddBuckets_le m k (startS + 1) (nextRun :: moreRuns)
        let tailSum := ((nextRun :: moreRuns).map List.length).sum
        have hInner : ∀ mergedHead,
            ((mergeOddBuckets m k (startS + 1) (nextRun :: moreRuns)).andThen (fun mergedTail =>
              .leaf (mergedHead ++ oddChainElem m k ⟨startS, hSm⟩ :: mergedTail))).depth ≤
              tailSum := by
          intro mergedHead
          have hSub := CompTree.depth_andThen_le
            (mergeOddBuckets m k (startS + 1) (nextRun :: moreRuns))
            (fun mergedTail =>
              .leaf (mergedHead ++ oddChainElem m k ⟨startS, hSm⟩ :: mergedTail))
            0 (fun _ _ => le_refl 0)
          omega
        have hOuter := CompTree.depth_andThen_le
          (insertLinear (evenChainElem m k ⟨startS, by omega⟩) run) _ tailSum
          (fun mergedHead _ => hInner mergedHead)
        have hEqSum : ((run :: nextRun :: moreRuns).map List.length).sum =
            run.length + tailSum := rfl
        rw [hEqSum]
        omega
      · simp [CompTree.depth]

/-- Canonical ascending list `[s, s + 1, ..., s + cnt - 1]` of `< m` chain markers in `Fin (m + k)`. -/
def chainMarkersFrom (m k : ℕ) : (s cnt : ℕ) → (h : s + cnt ≤ m) → List (Fin (m + k))
  | _, 0, _ => []
  | s, cnt + 1, h =>
      Fin.castAdd k ⟨s, by omega⟩ :: chainMarkersFrom m k (s + 1) cnt (by omega)

lemma length_chainMarkersFrom (m k : ℕ) :
    ∀ (s cnt : ℕ) (h : s + cnt ≤ m), (chainMarkersFrom m k s cnt h).length = cnt
  | _, 0, _ => rfl
  | s, cnt + 1, h => by
      simp [chainMarkersFrom, length_chainMarkersFrom m k (s + 1) cnt (by omega)]

lemma eq_chainMarkersFrom_of_sorted_cover (m k : ℕ) :
    ∀ (cnt s : ℕ) (hsc : s + cnt = m) (markers : List (Fin (m + k))),
      (∀ u ∈ markers, s ≤ u.val ∧ u.val < m) →
      markers.Pairwise (fun a b : Fin (m + k) => a.val < b.val) →
      (∀ i : Fin m, s ≤ i.val → Fin.castAdd k i ∈ markers) →
      markers = chainMarkersFrom m k s cnt (by omega)
  | 0, s, hsc, markers, hRange, _, _ => by
      cases markers with
      | nil => rfl
      | cons u _ =>
          have hu := hRange u List.mem_cons_self
          omega
  | cnt + 1, s, hsc, markers, hRange, hPair, hCover => by
      have hs : s < m := by omega
      cases markers with
      | nil =>
          exfalso
          exact List.not_mem_nil (hCover ⟨s, hs⟩ (le_refl s))
      | cons head tail =>
          rw [List.pairwise_cons] at hPair
          have hHeadRange := hRange head List.mem_cons_self
          have hMemS := hCover ⟨s, hs⟩ (le_refl s)
          have hHeadVal : head.val = s := by
            rcases List.mem_cons.mp hMemS with hEq | hInTail
            · have hVal := congrArg Fin.val hEq
              simpa using hVal.symm
            · have hLt := hPair.1 _ hInTail
              simp only [Fin.val_castAdd] at hLt
              omega
          have hHeadEq : head = Fin.castAdd k ⟨s, hs⟩ := Fin.ext hHeadVal
          simp only [chainMarkersFrom, hHeadEq, List.cons.injEq, true_and]
          refine eq_chainMarkersFrom_of_sorted_cover m k cnt (s + 1) (by omega) tail ?_ hPair.2 ?_
          · intro u hu
            have huR := hRange u (List.mem_cons_of_mem _ hu)
            have huGt := hPair.1 u hu
            omega
          · intro i hi
            rcases List.mem_cons.mp (hCover i (by omega)) with hEqHead | hInTail
            · exfalso
              have hVal := congrArg Fin.val hEqHead
              simp only [Fin.val_castAdd] at hVal
              omega
            · exact hInTail

lemma filter_lt_length_add_countP_ge (m k : ℕ) :
    ∀ L : List (Fin (m + k)),
      (L.filter (fun u : Fin (m + k) => decide (u.val < m))).length +
        L.countP (fun u : Fin (m + k) => decide (m ≤ u.val)) = L.length
  | [] => rfl
  | u :: us => by
      have ih := filter_lt_length_add_countP_ge m k us
      by_cases hLt : u.val < m
      · have hNotGe : ¬ (m ≤ u.val) := by omega
        simp [hLt, hNotGe]
        omega
      · have hGe : m ≤ u.val := by omega
        simp [hLt, hGe]
        omega

/-- Uniform slot invariants for a bucket list `buckets` starting at slot `s ≤ m`. -/
def ValidBucketSlots (m k : ℕ) (v : Fin ((2 * m + 1) + k) → ℤ) (s : ℕ)
    (buckets : List (List (Fin ((2 * m + 1) + k)))) : Prop :=
  buckets.length = (m - s) + 1 ∧
  ∀ (idx : ℕ) (hIdx : idx < buckets.length),
    let b := buckets[idx]'hIdx
    b.Pairwise (fun x y => v x < v y) ∧
    (∀ x ∈ b, ∃ j : Fin k, x = dilatedInsElem m k j) ∧
    (∀ (_hPos : 0 < s + idx) (hSubLt : s + idx - 1 < m),
      ∀ x ∈ b, v (oddChainElem m k ⟨s + idx - 1, hSubLt⟩) < v x) ∧
    (∀ hLtM : s + idx < m,
      ∀ x ∈ b, v x < v (oddChainElem m k ⟨s + idx, hLtM⟩))

lemma splitOddBuckets_sum_lengths (m k : ℕ) :
    ∀ suff : List (Fin (m + k)),
      ((splitOddBuckets m k suff).map List.length).sum =
        suff.countP (fun u : Fin (m + k) => decide (m ≤ u.val))
  | [] => rfl
  | u :: us => by
      have ih := splitOddBuckets_sum_lengths m k us
      dsimp only [splitOddBuckets]
      by_cases hLt : u.val < m
      · have hNotGe : ¬ (m ≤ u.val) := by omega
        simp [hLt, hNotGe, ih]
      · have hGe : m ≤ u.val := by omega
        simp only [hLt, ↓reduceDIte]
        have hCnt : (u :: us).countP (fun w : Fin (m + k) => decide (m ≤ w.val)) =
            us.countP (fun w : Fin (m + k) => decide (m ≤ w.val)) + 1 := by
          simp [hGe]
        rw [hCnt]
        cases hSub : splitOddBuckets m k us with
        | nil =>
            exfalso
            exact splitOddBuckets_ne_nil m k us hSub
        | cons headB restBs =>
            rw [hSub] at ih
            simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
            omega

lemma mem_head_splitOddBuckets {m k : ℕ} {suff : List (Fin (m + k))}
    {headB : List (Fin ((2 * m + 1) + k))} {restBs : List (List (Fin ((2 * m + 1) + k)))}
    (hEq : splitOddBuckets m k suff = headB :: restBs) :
    ∀ x ∈ headB, ∃ w ∈ suff, oddSubchainEmbed m k w = x := by
  induction suff generalizing headB restBs with
  | nil =>
      simp only [splitOddBuckets, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, _⟩
      intro _ hx
      cases hx
  | cons u us ih =>
      dsimp only [splitOddBuckets] at hEq
      by_cases hLt : (u : ℕ) < m
      · simp only [hLt, ↓reduceDIte, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, _⟩
        intro _ hx
        cases hx
      · simp only [hLt, ↓reduceDIte] at hEq
        cases hSub : splitOddBuckets m k us with
        | nil =>
            exfalso
            exact splitOddBuckets_ne_nil m k us hSub
        | cons innerB innerBs =>
            rw [hSub] at hEq
            simp only [List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, _⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hInInner
            · refine ⟨u, List.mem_cons_self, ?_⟩
              simp [oddSubchainEmbed, hLt]
            · rcases ih hSub x hInInner with ⟨w, hwMem, hwEq⟩
              exact ⟨w, List.mem_cons_of_mem _ hwMem, hwEq⟩

lemma splitOddBuckets_valid (m k : ℕ) (v : Fin ((2 * m + 1) + k) → ℤ) :
    ∀ (suff : List (Fin (m + k))) (s : ℕ) (hs : s ≤ m),
      suff.Pairwise (fun a b => v (oddSubchainEmbed m k a) < v (oddSubchainEmbed m k b)) →
      suff.filter (fun u : Fin (m + k) => decide (u.val < m)) =
        chainMarkersFrom m k s (m - s) (by omega) →
      (∀ hPosS : 0 < s, ∀ u ∈ suff,
        v (oddChainElem m k ⟨s - 1, by omega⟩) < v (oddSubchainEmbed m k u)) →
      ValidBucketSlots m k v s (splitOddBuckets m k suff)
  | [], s, hs, _, hFilt, _ => by
      have hZero : m - s = 0 := by
        have hLen := congrArg List.length hFilt
        rw [length_chainMarkersFrom] at hLen
        simpa using hLen.symm
      have hsEq : s = m := by omega
      subst hsEq
      refine ⟨by simp [splitOddBuckets], ?_⟩
      intro idx hIdx
      simp only [splitOddBuckets, List.length_singleton] at hIdx
      have hIdxZero : idx = 0 := by omega
      subst hIdxZero
      simp [splitOddBuckets]
  | u :: us, s, hs, hPair, hFilt, hLower => by
      rw [List.pairwise_cons] at hPair
      dsimp only [splitOddBuckets]
      by_cases hLt : (u : ℕ) < m
      · simp only [hLt, ↓reduceDIte]
        have hFiltCons : (u :: us).filter (fun w : Fin (m + k) => decide (w.val < m)) =
            u :: us.filter (fun w : Fin (m + k) => decide (w.val < m)) :=
          List.filter_cons_of_pos (decide_eq_true hLt)
        rw [hFiltCons] at hFilt
        have hSubPos : 0 < m - s := by
          by_contra hZero
          have hEmpty : chainMarkersFrom m k s (m - s) (by omega) = [] := by
            have hEqZ : m - s = 0 := by omega
            simp [hEqZ, chainMarkersFrom]
          rw [hEmpty] at hFilt
          cases hFilt
        have hsLt : s < m := by omega
        have hMarkersStep : ∀ (cnt : ℕ) (hPrf : s + cnt ≤ m),
            cnt = (m - (s + 1)) + 1 →
            chainMarkersFrom m k s cnt hPrf =
              Fin.castAdd k ⟨s, hsLt⟩ ::
                chainMarkersFrom m k (s + 1) (m - (s + 1)) (by omega) := by
          intro cnt hPrf hCntEq
          subst hCntEq
          rfl
        rw [hMarkersStep (m - s) _ (by omega)] at hFilt
        simp only [List.cons.injEq] at hFilt
        rcases hFilt with ⟨huEq, hUsFilt⟩
        have hSubValid := splitOddBuckets_valid m k v us (s + 1) (by omega) hPair.2 hUsFilt
          (by
            intro _ w hw
            have hCmp := hPair.1 w hw
            have hEmbedU : oddSubchainEmbed m k u = oddChainElem m k ⟨s, hsLt⟩ := by
              rw [huEq]
              simp [oddSubchainEmbed, hsLt]
            have hIdxEq : (⟨(s + 1) - 1, by omega⟩ : Fin m) = ⟨s, hsLt⟩ :=
              Fin.ext rfl
            rw [hIdxEq, ← hEmbedU]
            exact hCmp)
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons, hSubValid.1]
          omega
        · intro idx hIdx
          rcases idx with _ | idx'
          · simp
          · simp only [List.length_cons] at hIdx
            have hIdx' : idx' < (splitOddBuckets m k us).length := by omega
            obtain ⟨hP, hIns, hLo, hHi⟩ := hSubValid.2 idx' hIdx'
            dsimp only [List.getElem_cons_succ]
            refine ⟨hP, hIns, ?_, ?_⟩
            · intro hPos hSubLt x hx
              have hEqIdx : (⟨s + (idx' + 1) - 1, hSubLt⟩ : Fin m) =
                  ⟨(s + 1) + idx' - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hEqIdx]
              exact hLo (by omega) (by omega) x hx
            · intro hLtM x hx
              have hEqIdx : (⟨s + (idx' + 1), hLtM⟩ : Fin m) =
                  ⟨(s + 1) + idx', by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hEqIdx]
              exact hHi (by omega) x hx
      · simp only [hLt, ↓reduceDIte]
        have hFiltCons : (u :: us).filter (fun w : Fin (m + k) => decide (w.val < m)) =
            us.filter (fun w : Fin (m + k) => decide (w.val < m)) :=
          List.filter_cons_of_neg (by simp [hLt])
        rw [hFiltCons] at hFilt
        have hSubValid := splitOddBuckets_valid m k v us s hs hPair.2 hFilt
          (fun hPosS w hw => hLower hPosS w (List.mem_cons_of_mem _ hw))
        cases hSub : splitOddBuckets m k us with
        | nil =>
            exfalso
            exact splitOddBuckets_ne_nil m k us hSub
        | cons headB restBs =>
            rw [hSub] at hSubValid
            set xNew := dilatedInsElem m k ⟨(u : ℕ) - m, by omega⟩
            have hxEmbed : oddSubchainEmbed m k u = xNew := by
              simp [oddSubchainEmbed, hLt, xNew]
            refine ⟨by simpa using hSubValid.1, ?_⟩
            intro idx hIdx
            rcases idx with _ | idx'
            · obtain ⟨hPHead, hInsHead, hLoHead, hHiHead⟩ := hSubValid.2 0 (by simp)
              dsimp only [List.getElem_cons_zero] at hPHead hInsHead hLoHead hHiHead ⊢
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [List.pairwise_cons]
                refine ⟨?_, hPHead⟩
                intro y hy
                rcases mem_head_splitOddBuckets hSub y hy with ⟨w, hwMem, rfl⟩
                rw [← hxEmbed]
                exact hPair.1 w hwMem
              · intro y hy
                rcases List.mem_cons.mp hy with rfl | hInHead
                · exact ⟨⟨(u : ℕ) - m, by omega⟩, rfl⟩
                · exact hInsHead y hInHead
              · intro hPos hSubLt y hy
                rcases List.mem_cons.mp hy with rfl | hInHead
                · have hLoU := hLower (by omega) u List.mem_cons_self
                  rw [hxEmbed] at hLoU
                  have hEqIdx : (⟨s + 0 - 1, hSubLt⟩ : Fin m) = ⟨s - 1, by omega⟩ :=
                    Fin.ext rfl
                  simpa [hEqIdx] using hLoU
                · exact hLoHead hPos hSubLt y hInHead
              · intro hLtM y hy
                rcases List.mem_cons.mp hy with rfl | hInHead
                · have hsLt : s < m := by omega
                  have hMarkersStep : ∀ (cnt : ℕ) (hPrf : s + cnt ≤ m),
                      cnt = (m - (s + 1)) + 1 →
                      chainMarkersFrom m k s cnt hPrf =
                        Fin.castAdd k ⟨s, hsLt⟩ ::
                          chainMarkersFrom m k (s + 1) (m - (s + 1)) (by omega) := by
                    intro cnt hPrf hCntEq
                    subst hCntEq
                    rfl
                  have hMarkerInFilt : Fin.castAdd k ⟨s, hsLt⟩ ∈
                      us.filter (fun w : Fin (m + k) => decide (w.val < m)) := by
                    rw [hFilt, hMarkersStep (m - s) _ (by omega)]
                    exact List.mem_cons_self
                  have hMarkerInUs : Fin.castAdd k ⟨s, hsLt⟩ ∈ us :=
                    (List.mem_filter.mp hMarkerInFilt).1
                  have hCmpU := hPair.1 (Fin.castAdd k ⟨s, hsLt⟩) hMarkerInUs
                  rw [hxEmbed] at hCmpU
                  have hEmbedS : oddSubchainEmbed m k (Fin.castAdd k ⟨s, hsLt⟩) =
                      oddChainElem m k ⟨s + 0, hLtM⟩ := by
                    simp only [oddSubchainEmbed, Fin.val_castAdd, hsLt, ↓reduceDIte, oddChainElem]
                    rfl
                  rwa [hEmbedS] at hCmpU
                · exact hHiHead hLtM y hInHead
            · simp only [List.length_cons] at hIdx
              exact hSubValid.2 (idx' + 1) (by simp; omega)

lemma mergeOddBuckets_spec (m k : ℕ) (v : Fin ((2 * m + 1) + k) → ℤ)
    (hInj : Function.Injective v) (hOrd : ChainOrdered (2 * m + 1) k v) :
    ∀ (buckets : List (List (Fin ((2 * m + 1) + k)))) (s : ℕ) (_hs : s ≤ m),
      ValidBucketSlots m k v s buckets →
      let out := (mergeOddBuckets m k s buckets).eval v
      out.length = (buckets.map List.length).sum + 2 * (m - s) + 1 ∧
      out.Pairwise (fun x y => v x < v y) ∧
      (∀ hPosS : 0 < s, ∀ z ∈ out, v (oddChainElem m k ⟨s - 1, by omega⟩) < v z)
  | [], s, _, hValid => by
      have hLen := hValid.1
      simp at hLen
  | [lastRun], s, hs, hValid => by
      have hLenEq : 1 = (m - s) + 1 := hValid.1
      have hsEq : s = m := by omega
      subst hsEq
      dsimp only [mergeOddBuckets]
      have hSm : s < s + 1 := by omega
      simp only [hSm, ↓reduceDIte]
      obtain ⟨hPairRun, hInsRun, hLoRun, _⟩ := hValid.2 0 (by simp)
      dsimp only [List.getElem_cons_zero] at hPairRun hInsRun hLoRun
      have hNotMem : evenChainElem s k ⟨s, hSm⟩ ∉ lastRun := by
        intro hIn
        rcases hInsRun _ hIn with ⟨j, hjEq⟩
        have hVal := congrArg Fin.val hjEq
        simp only [evenChainElem, dilatedInsElem, Fin.val_castAdd, Fin.val_natAdd] at hVal
        omega
      obtain ⟨hPermLin, hPairLin⟩ :=
        eval_insertLinear_spec (evenChainElem s k ⟨s, hSm⟩) lastRun v hInj hNotMem hPairRun
      refine ⟨?_, hPairLin, ?_⟩
      · have hL := hPermLin.length_eq
        simp only [List.length_cons, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at hL ⊢
        omega
      · intro hPosS z hz
        rcases List.mem_cons.mp (hPermLin.mem_iff.mp hz) with rfl | hInRun
        · exact hOrd ⟨2 * (s - 1) + 1, by omega⟩ ⟨2 * s, by omega⟩
            (show 2 * (s - 1) + 1 < 2 * s by omega)
        · have hIdxEq : (⟨s - 1, by omega⟩ : Fin s) = ⟨s + 0 - 1, by omega⟩ :=
            Fin.ext rfl
          rw [hIdxEq]
          exact hLoRun (by omega) (by omega) z hInRun
  | run :: nextRun :: moreRuns, s, hs, hValid => by
      have hLenEq := hValid.1
      simp only [List.length_cons] at hLenEq
      have hSm : s < m := by omega
      dsimp only [mergeOddBuckets]
      simp only [hSm, ↓reduceDIte]
      rw [CompTree.eval_andThen, CompTree.eval_andThen]
      dsimp only [CompTree.eval]
      obtain ⟨hPairRun, hInsRun, hLoRun, hHiRun⟩ := hValid.2 0 (by simp)
      dsimp only [List.getElem_cons_zero] at hPairRun hInsRun hLoRun hHiRun
      have hNotMem : evenChainElem m k ⟨s, by omega⟩ ∉ run := by
        intro hIn
        rcases hInsRun _ hIn with ⟨j, hjEq⟩
        have hVal := congrArg Fin.val hjEq
        simp only [evenChainElem, dilatedInsElem, Fin.val_castAdd, Fin.val_natAdd] at hVal
        omega
      obtain ⟨hPermHead, hPairHead⟩ :=
        eval_insertLinear_spec (evenChainElem m k ⟨s, by omega⟩) run v hInj hNotMem hPairRun
      set mergedHead := (insertLinear (evenChainElem m k ⟨s, by omega⟩) run).eval v
      have hTailValid : ValidBucketSlots m k v (s + 1) (nextRun :: moreRuns) := by
        refine ⟨by simp; omega, ?_⟩
        intro idx hIdx
        obtain ⟨hP, hIns, hLo, hHi⟩ := hValid.2 (idx + 1) (by simp; omega)
        dsimp only [List.getElem_cons_succ] at hP hIns hLo hHi
        refine ⟨hP, hIns, ?_, ?_⟩
        · intro hPos hSubLt x hx
          have hEqIdx : (⟨(s + 1) + idx - 1, hSubLt⟩ : Fin m) =
              ⟨s + (idx + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hEqIdx]
          exact hLo (by omega) (by omega) x hx
        · intro hLtM x hx
          have hEqIdx : (⟨(s + 1) + idx, hLtM⟩ : Fin m) =
              ⟨s + (idx + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hEqIdx]
          exact hHi (by omega) x hx
      obtain ⟨hLenTail, hPairTail, hLoTail⟩ :=
        mergeOddBuckets_spec m k v hInj hOrd (nextRun :: moreRuns) (s + 1) (by omega) hTailValid
      set mergedTail := (mergeOddBuckets m k (s + 1) (nextRun :: moreRuns)).eval v
      have hHeadLtOdd : ∀ x ∈ mergedHead, v x < v (oddChainElem m k ⟨s, hSm⟩) := by
        intro x hx
        rcases List.mem_cons.mp (hPermHead.mem_iff.mp hx) with rfl | hInRun
        · exact hOrd ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩ (show 2 * s < 2 * s + 1 by omega)
        · have hIdxEq : (⟨s, hSm⟩ : Fin m) = ⟨s + 0, by omega⟩ := Fin.ext rfl
          rw [hIdxEq]
          exact hHiRun (by omega) x hInRun
      have hOddLtTail : ∀ y ∈ mergedTail, v (oddChainElem m k ⟨s, hSm⟩) < v y := by
        intro y hy
        have hSub := hLoTail (by omega) y hy
        have hIdxEq : (⟨(s + 1) - 1, by omega⟩ : Fin m) = ⟨s, hSm⟩ := Fin.ext rfl
        rwa [hIdxEq] at hSub
      refine ⟨?_, ?_, ?_⟩
      · have hHeadLen := hPermHead.length_eq
        simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
          at hHeadLen hLenTail ⊢
        omega
      · rw [List.pairwise_append]
        refine ⟨hPairHead, List.pairwise_cons.mpr ⟨hOddLtTail, hPairTail⟩, ?_⟩
        intro x hx y hy
        have hxLt := hHeadLtOdd x hx
        rcases List.mem_cons.mp hy with rfl | hInTail
        · exact hxLt
        · exact lt_trans hxLt (hOddLtTail y hInTail)
      · intro hPosS z hz
        have hPrevLtOdd : v (oddChainElem m k ⟨s - 1, by omega⟩) <
            v (oddChainElem m k ⟨s, hSm⟩) :=
          hOrd ⟨2 * (s - 1) + 1, by omega⟩ ⟨2 * s + 1, by omega⟩
            (show 2 * (s - 1) + 1 < 2 * s + 1 by omega)
        rcases List.mem_append.mp hz with hInHead | hInRest
        · rcases List.mem_cons.mp (hPermHead.mem_iff.mp hInHead) with rfl | hInRun
          · exact hOrd ⟨2 * (s - 1) + 1, by omega⟩ ⟨2 * s, by omega⟩
              (show 2 * (s - 1) + 1 < 2 * s by omega)
          · have hIdxEq : (⟨s - 1, by omega⟩ : Fin m) = ⟨s + 0 - 1, by omega⟩ :=
              Fin.ext rfl
            rw [hIdxEq]
            exact hLoRun (by omega) (by omega) z hInRun
        · rcases List.mem_cons.mp hInRest with rfl | hInTail
          · exact hPrevLtOdd
          · exact lt_trans hPrevLtOdd (hOddLtTail z hInTail)

/-- **Exact Odd Stride-Two Chain Dilation**:
`BatchInsertable m k d → BatchInsertable (2 * m + 1) k (d + k)`. -/
theorem batchInsertable_double_succ {m k d : ℕ} (hBatch : BatchInsertable m k d) :
    BatchInsertable (2 * m + 1) k (d + k) := by
  rcases hBatch with ⟨tSub, hSubSorts, hSubDepth⟩
  let leafStep : List (Fin (m + k)) → PhaseTree ((2 * m + 1) + k) (CompTree ((2 * m + 1) + k)) :=
    fun rawOrder =>
      let buckets := splitOddBuckets m k rawOrder
      if (buckets.map List.length).sum ≤ k then
        .done (mergeOddBuckets m k 0 buckets)
      else
        .done (.leaf [])
  let phase : PhaseTree ((2 * m + 1) + k) (CompTree ((2 * m + 1) + k)) :=
    (liftCompTree (oddSubchainEmbed m k) tSub).bind leafStep
  refine ⟨phase.toCompTree, ?_, ?_⟩
  · intro v hInj hOrd
    dsimp only [phase, leafStep]
    rw [PhaseTree.eval_toCompTree, PhaseTree.eval_bind, eval_liftCompTree]
    have hSubInj : Function.Injective (v ∘ oddSubchainEmbed m k) :=
      hInj.comp (oddSubchainEmbed_injective m k)
    have hSubOrd : ChainOrdered m k (v ∘ oddSubchainEmbed m k) := by
      intro i j hij
      dsimp only [Function.comp_apply, oddSubchainEmbed]
      simp only [Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, oddChainElem]
      have hijNat : (i : ℕ) < (j : ℕ) := hij
      exact hOrd ⟨2 * (i : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ) + 1, by omega⟩
        (show 2 * (i : ℕ) + 1 < 2 * (j : ℕ) + 1 by omega)
    set rawOrder := tSub.eval (v ∘ oddSubchainEmbed m k)
    obtain ⟨hRawPerm, hRawPair⟩ := hSubSorts (v ∘ oddSubchainEmbed m k) hSubInj hSubOrd
    have hFiltEq : rawOrder.filter (fun u : Fin (m + k) => decide (u.val < m)) =
        chainMarkersFrom m k 0 (m - 0) (by omega) := by
      simpa using eq_chainMarkersFrom_of_sorted_cover m k m 0 (by omega)
        (rawOrder.filter (fun u : Fin (m + k) => decide (u.val < m)))
        (fun u hu => by
          have hDec := (List.mem_filter.mp hu).2
          simp only [decide_eq_true_eq] at hDec
          exact ⟨Nat.zero_le _, hDec⟩)
        (by
          rw [List.pairwise_filter]
          refine hRawPair.imp ?_
          intro a b hCmp haDec hbDec
          simp only [decide_eq_true_eq] at haDec hbDec
          by_contra hNotLt
          rcases Nat.eq_or_lt_of_not_lt hNotLt with hEqVal | hGtVal
          · have hab : a = b := Fin.ext hEqVal
            subst hab
            exact lt_irrefl _ hCmp
          · have hOpp : (v ∘ oddSubchainEmbed m k) b < (v ∘ oddSubchainEmbed m k) a := by
              dsimp only [Function.comp_apply, oddSubchainEmbed]
              simp only [haDec, hbDec, ↓reduceDIte, oddChainElem]
              exact hOrd ⟨2 * (b : ℕ) + 1, by omega⟩ ⟨2 * (a : ℕ) + 1, by omega⟩
                (show 2 * (b : ℕ) + 1 < 2 * (a : ℕ) + 1 by omega)
            exact lt_asymm hCmp hOpp)
        (fun i _ => List.mem_filter.mpr
          ⟨hRawPerm.mem_iff.mpr (List.mem_finRange _), by simp [i.isLt]⟩)
    have hRawLen : rawOrder.length = m + k := by simpa using hRawPerm.length_eq
    have hSplitCount := filter_lt_length_add_countP_ge m k rawOrder
    rw [hFiltEq, length_chainMarkersFrom] at hSplitCount
    have hCountGe : rawOrder.countP (fun u : Fin (m + k) => decide (m ≤ u.val)) = k := by omega
    set buckets := splitOddBuckets m k rawOrder
    have hBucketSum : (buckets.map List.length).sum = k := by
      dsimp only [buckets]
      rw [splitOddBuckets_sum_lengths, hCountGe]
    have hBucketLe : (buckets.map List.length).sum ≤ k := le_of_eq hBucketSum
    simp only [buckets, hBucketLe, ↓reduceIte, PhaseTree.eval]
    have hValid := splitOddBuckets_valid m k v rawOrder 0 (Nat.zero_le m) hRawPair hFiltEq
      (fun hPos => absurd hPos (Nat.not_lt_zero 0))
    obtain ⟨hOutLen, hOutPair, _⟩ :=
      mergeOddBuckets_spec m k v hInj hOrd buckets 0 (Nat.zero_le m) hValid
    have hFinalLen : ((mergeOddBuckets m k 0 buckets).eval v).length = (2 * m + 1) + k := by
      omega
    exact ⟨perm_finRange_of_length_and_pairwise hFinalLen hOutPair, hOutPair⟩
  · have hLiftD := depth_liftCompTree (oddSubchainEmbed m k) tSub
    have hPhaseD : phase.depth ≤ (liftCompTree (oddSubchainEmbed m k) tSub).depth + 0 :=
      PhaseTree.depth_bind_le (liftCompTree (oddSubchainEmbed m k) tSub)
        leafStep 0
        (fun rawOrder => by
          dsimp only [leafStep]
          split_ifs <;> exact le_refl 0)
    have hLeafD : ∀ t ∈ phase.leaves, t.depth ≤ k := by
      have hLeavesBind : ∀ {α β : Type} (p : PhaseTree ((2 * m + 1) + k) α)
          (f : α → PhaseTree ((2 * m + 1) + k) β) (z : β),
          z ∈ (p.bind f).leaves → ∃ x ∈ p.leaves, z ∈ (f x).leaves := by
        intro α β p f z hz
        induction p with
        | done val => exact ⟨val, by simp [PhaseTree.leaves], hz⟩
        | step _ _ l rt ihL ihR =>
            simp only [PhaseTree.bind, PhaseTree.leaves, List.mem_append] at hz ⊢
            rcases hz with hL | hR
            · rcases ihL hL with ⟨x, hx, hzx⟩; exact ⟨x, Or.inl hx, hzx⟩
            · rcases ihR hR with ⟨x, hx, hzx⟩; exact ⟨x, Or.inr hx, hzx⟩
      intro t ht
      rcases hLeavesBind (liftCompTree (oddSubchainEmbed m k) tSub) leafStep t ht with
        ⟨rawOrder, _, htLeaf⟩
      dsimp only [leafStep] at htLeaf
      split_ifs at htLeaf with hSumLe
      · simp only [PhaseTree.leaves, List.mem_singleton] at htLeaf
        subst htLeaf
        exact le_trans (depth_mergeOddBuckets_le m k 0 _) hSumLe
      · simp only [PhaseTree.leaves, List.mem_singleton] at htLeaf
        subst htLeaf
        exact Nat.zero_le k
    have hTotal := PhaseTree.depth_toCompTree_le phase k hLeafD
    omega

/-- **Stride-Two Chain Dilation Theorem**:
if `k` unordered elements can be batch-inserted into an `m`-chain in `d` comparisons,
then for every $m' \le 2m + 1$, `k` unordered elements can be batch-inserted into an
$m'$-chain in at most $d + k$ comparisons. -/
theorem batchInsertable_stride_dilation {m m' k d : ℕ} (hm' : m' ≤ 2 * m + 1)
    (hBatch : BatchInsertable m k d) :
    BatchInsertable m' k (d + k) :=
  batchInsertable_anti_chain hm' (batchInsertable_double_succ hBatch)

/-- **Iterated Stride-Two Chain Dilation Theorem**:
for every $r \in \mathbb{N}$ and every $m'$ with $m' + 1 \le 2^r (m + 1)$,
`BatchInsertable m k d → BatchInsertable m' k (d + r * k)`. -/
theorem batchInsertable_iterated_stride_dilation (r : ℕ) :
    ∀ {m m' k d : ℕ}, m' + 1 ≤ 2 ^ r * (m + 1) →
      BatchInsertable m k d → BatchInsertable m' k (d + r * k) := by
  induction r with
  | zero =>
      intro m m' k d hBound hBatch
      have hLe : m' ≤ m := by
        simp only [Nat.pow_zero, Nat.one_mul] at hBound
        omega
      simpa only [Nat.zero_mul, Nat.add_zero] using batchInsertable_anti_chain hLe hBatch
  | succ r' ih =>
      intro m m' k d hBound hBatch
      have hNext := batchInsertable_double_succ hBatch
      have hPow : 2 ^ (r' + 1) * (m + 1) = 2 ^ r' * ((2 * m + 1) + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
        have hTwo : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hTwo]
      have hStep := ih (m := 2 * m + 1) (m' := m') (by omega) hNext
      have hCost : (d + k) + r' * k = d + (r' + 1) * k := by
        rw [Nat.succ_mul]
        omega
      rwa [hCost] at hStep

end TruthMines.MinimumComparisonSorting
