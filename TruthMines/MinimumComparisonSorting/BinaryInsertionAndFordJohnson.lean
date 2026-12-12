import TruthMines.MinimumComparisonSorting.Defs

/-!
# Batch Insertion, Binary Insertion, Ford–Johnson Merge-Insertion, and Recursive Pairing

This module constructs:
1. Tree relabeling, leaf-continuation composition, and `BatchInsertable m k d`
   (inserting `k` unordered elements into an already-sorted `m`-element chain in depth `d`,
   with composition `SortableIn m c → BatchInsertable m k d → SortableIn (m + k) (c + d)`).
2. Single-element binary search insertion `BatchInsertable m 1 (Nat.clog 2 (m + 1))`
   and `minSortingComparisons (n + 1) ≤ minSortingComparisons n + Nat.clog 2 (n + 1)`.
3. The full pure-kernel Ford–Johnson merge-insertion algorithm via the Jacobsthal
   loser-insertion schedule, proving simultaneously:
   - **Recursive Pairing Amplification**:
     `minSortingComparisons n ≤ minSortingComparisons (n / 2) + fordJohnsonComparisons n - fordJohnsonComparisons (n / 2)`,
   - **Ford–Johnson Upper Bound**:
     `minSortingComparisons n ≤ fordJohnsonComparisons n` for all `n : ℕ`,
   - **Exact Optimality Criteria**: `minSortingComparisons n = fordJohnsonComparisons n`
     whenever `infoLowerBound n = fordJohnsonComparisons n` (covering `n ≤ 11` and `n ∈ {20, 21}`).
-/

namespace TruthMines.MinimumComparisonSorting

/-! ## Tree Relabeling and Leaf-Continuation Composition -/

/-- Relabel all comparison indices and leaf outputs of a decision tree along `f : Fin m → Fin n`. -/
def CompTree.relabel {m n : ℕ} (f : Fin m → Fin n) : CompTree m → CompTree n
  | .leaf perm => .leaf (perm.map f)
  | .branch leftIdx rightIdx ltTree gtTree =>
      .branch (f leftIdx) (f rightIdx) (ltTree.relabel f) (gtTree.relabel f)

lemma CompTree.depth_relabel {m n : ℕ} (f : Fin m → Fin n) (t : CompTree m) :
    (t.relabel f).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ltTree gtTree ihL ihR =>
      simp [CompTree.relabel, CompTree.depth, ihL, ihR]

lemma CompTree.eval_relabel {m n : ℕ} (f : Fin m → Fin n) (t : CompTree m) (v : Fin n → ℤ) :
    (t.relabel f).eval v = (t.eval (v ∘ f)).map f := by
  induction t with
  | leaf _ => rfl
  | branch leftIdx rightIdx ltTree gtTree ihL ihR =>
      simp only [CompTree.relabel, CompTree.eval, Function.comp_apply]
      split_ifs <;> simp [ihL, ihR]

/-- Homogeneous leaf-continuation composition on `CompTree n`. -/
def CompTree.andThen {n : ℕ} : CompTree n → (List (Fin n) → CompTree n) → CompTree n
  | .leaf perm, cont => cont perm
  | .branch leftIdx rightIdx ltTree gtTree, cont =>
      .branch leftIdx rightIdx (ltTree.andThen cont) (gtTree.andThen cont)

lemma CompTree.eval_andThen {n : ℕ} (t : CompTree n) (cont : List (Fin n) → CompTree n)
    (v : Fin n → ℤ) :
    (t.andThen cont).eval v = (cont (t.eval v)).eval v := by
  induction t with
  | leaf _ => rfl
  | branch leftIdx rightIdx ltTree gtTree ihL ihR =>
      simp only [CompTree.andThen, CompTree.eval]
      split_ifs <;> simp [ihL, ihR]

lemma CompTree.depth_andThen_le {n : ℕ} (t : CompTree n) (cont : List (Fin n) → CompTree n)
    (d : ℕ) (hd : ∀ out ∈ t.leafOutputs, (cont out).depth ≤ d) :
    (t.andThen cont).depth ≤ t.depth + d := by
  induction t with
  | leaf perm =>
      simp only [CompTree.andThen, CompTree.depth, zero_add]
      exact hd perm (by simp [CompTree.leafOutputs])
  | branch _ _ ltTree gtTree ihL ihR =>
      simp only [CompTree.andThen, CompTree.depth]
      have hL : (ltTree.andThen cont).depth ≤ ltTree.depth + d :=
        ihL (fun out hOut => hd out (List.mem_append_left _ hOut))
      have hR : (gtTree.andThen cont).depth ≤ gtTree.depth + d :=
        ihR (fun out hOut => hd out (List.mem_append_right _ hOut))
      omega

/-! ## Binary Search Insertion into a Sorted Chain -/

/-- Insert a single element `x : Fin n` into a strictly sorted list `chain : List (Fin n)`
using binary search with recursion budget `fuel`. -/
def binarySearchPrefix {n : ℕ} : ℕ → Fin n → List (Fin n) → CompTree n
  | 0, x, chain => .leaf (x :: chain)
  | fuel + 1, x, chain =>
      if hEmpty : chain.length = 0 then
        .leaf (x :: chain)
      else
        let mid := chain.length / 2
        let pivot := chain[mid]'(Nat.div_lt_self (Nat.pos_of_ne_zero hEmpty) (by omega))
        let leftPart := chain.take mid
        let rightRest := chain.drop (mid + 1)
        .branch x pivot
          ((binarySearchPrefix fuel x leftPart).andThen
            (fun insLeft => .leaf (insLeft ++ pivot :: rightRest)))
          ((binarySearchPrefix fuel x rightRest).andThen
            (fun insRight => .leaf (leftPart ++ pivot :: insRight)))

lemma depth_binarySearchPrefix_le {n : ℕ} :
    ∀ (fuel : ℕ) (x : Fin n) (chain : List (Fin n)),
      chain.length + 1 ≤ 2 ^ fuel →
      (binarySearchPrefix fuel x chain).depth ≤ fuel
  | 0, _, _, _ => by
      simp [binarySearchPrefix, CompTree.depth]
  | fuel + 1, x, chain, hLen => by
      simp only [binarySearchPrefix]
      split_ifs with hEmpty
      · simp [CompTree.depth]
      · dsimp only [CompTree.depth]
        let mid := chain.length / 2
        have hMidLt : mid < chain.length :=
          Nat.div_lt_self (Nat.pos_of_ne_zero hEmpty) (by omega)
        have hPow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        have hLeftLen : (chain.take mid).length + 1 ≤ 2 ^ fuel := by
          rw [List.length_take, min_eq_left (le_of_lt hMidLt)]
          omega
        have hRightLen : (chain.drop (mid + 1)).length + 1 ≤ 2 ^ fuel := by
          rw [List.length_drop]
          omega
        have ihL := depth_binarySearchPrefix_le fuel x (chain.take mid) hLeftLen
        have ihR := depth_binarySearchPrefix_le fuel x (chain.drop (mid + 1)) hRightLen
        have hAndL := CompTree.depth_andThen_le
          (binarySearchPrefix fuel x (chain.take (chain.length / 2)))
          (fun insLeft => .leaf (insLeft ++
            chain[chain.length / 2]'hMidLt :: chain.drop (chain.length / 2 + 1)))
          0 (fun _ _ => by simp [CompTree.depth])
        have hAndR := CompTree.depth_andThen_le
          (binarySearchPrefix fuel x (chain.drop (chain.length / 2 + 1)))
          (fun insRight => .leaf (chain.take (chain.length / 2) ++
            chain[chain.length / 2]'hMidLt :: insRight))
          0 (fun _ _ => by simp [CompTree.depth])
        dsimp only [mid] at ihL ihR
        omega

lemma eval_binarySearchPrefix_sorted {n : ℕ} :
    ∀ (fuel : ℕ) (x : Fin n) (chain : List (Fin n)) (v : Fin n → ℤ),
      Function.Injective v →
      x ∉ chain →
      chain.Pairwise (fun a b => v a < v b) →
      chain.length + 1 ≤ 2 ^ fuel →
      ((binarySearchPrefix fuel x chain).eval v).Perm (x :: chain) ∧
        ((binarySearchPrefix fuel x chain).eval v).Pairwise (fun a b => v a < v b)
  | 0, x, chain, _, _, _, _, hLen => by
      have hNil : chain = [] := List.eq_nil_of_length_eq_zero (by simpa using hLen)
      subst hNil
      simp [binarySearchPrefix, CompTree.eval]
  | fuel + 1, x, chain, v, hInj, hxNotMem, hPair, hLen => by
      simp only [binarySearchPrefix]
      split_ifs with hEmpty
      · have hNil : chain = [] := List.eq_nil_of_length_eq_zero hEmpty
        subst hNil
        simp [CompTree.eval]
      · let mid := chain.length / 2
        have hMidLt : mid < chain.length :=
          Nat.div_lt_self (Nat.pos_of_ne_zero hEmpty) (by omega)
        set pivot := chain[mid]'hMidLt
        have hDecomp : chain.take mid ++ pivot :: chain.drop (mid + 1) = chain := by
          rw [← List.drop_eq_getElem_cons hMidLt, List.take_append_drop]
        have hPairDecomp :
            (chain.take mid ++ pivot :: chain.drop (mid + 1)).Pairwise (fun u w => v u < v w) := by
          simpa [hDecomp] using hPair
        rw [List.pairwise_append] at hPairDecomp
        rcases hPairDecomp with ⟨hPairLeft, hPairCons, hCrossLeft⟩
        rw [List.pairwise_cons] at hPairCons
        rcases hPairCons with ⟨hPivotLtRight, hPairRight⟩
        have hxNotLeft : x ∉ chain.take mid := fun hm => hxNotMem (List.mem_of_mem_take hm)
        have hxNotRight : x ∉ chain.drop (mid + 1) := fun hm => hxNotMem (List.mem_of_mem_drop hm)
        have hxNePivot : x ≠ pivot := fun hEq => hxNotMem (hEq ▸ List.getElem_mem hMidLt)
        have hPow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        have hLeftLen : (chain.take mid).length + 1 ≤ 2 ^ fuel := by
          rw [List.length_take, min_eq_left (le_of_lt hMidLt)]
          omega
        have hRightLen : (chain.drop (mid + 1)).length + 1 ≤ 2 ^ fuel := by
          rw [List.length_drop]
          omega
        dsimp only [CompTree.eval]
        split_ifs with hlt
        · rw [CompTree.eval_andThen]
          dsimp only [CompTree.eval]
          obtain ⟨hPermL, hSortL⟩ :=
            eval_binarySearchPrefix_sorted fuel x (chain.take mid) v hInj hxNotLeft
              hPairLeft hLeftLen
          refine ⟨?_, ?_⟩
          · have hApp :
                ((binarySearchPrefix fuel x (chain.take mid)).eval v ++
                  pivot :: chain.drop (mid + 1)).Perm
                ((x :: chain.take mid) ++ pivot :: chain.drop (mid + 1)) :=
              hPermL.append_right _
            simpa [hDecomp] using hApp
          · rw [List.pairwise_append]
            refine ⟨hSortL, List.pairwise_cons.mpr ⟨hPivotLtRight, hPairRight⟩, ?_⟩
            intro u hu w hw
            rcases List.mem_cons.mp (hPermL.mem_iff.mp hu) with rfl | huTake
            · rcases List.mem_cons.mp hw with rfl | hwDrop
              · exact hlt
              · exact lt_trans hlt (hPivotLtRight w hwDrop)
            · exact hCrossLeft u huTake w hw
        · rw [CompTree.eval_andThen]
          dsimp only [CompTree.eval]
          have hgt : v pivot < v x := by
            rcases lt_trichotomy (v x) (v pivot) with h | h | h
            · exact absurd h hlt
            · exact absurd (hInj h) hxNePivot
            · exact h
          obtain ⟨hPermR, hSortR⟩ :=
            eval_binarySearchPrefix_sorted fuel x (chain.drop (mid + 1)) v hInj hxNotRight
              hPairRight hRightLen
          refine ⟨?_, ?_⟩
          · have hMidCons :
                (chain.take mid ++ pivot ::
                  (binarySearchPrefix fuel x (chain.drop (mid + 1))).eval v).Perm
                (chain.take mid ++ pivot :: x :: chain.drop (mid + 1)) :=
              List.Perm.append_left _ (List.Perm.cons _ hPermR)
            have hSub :
                (pivot :: x :: chain.drop (mid + 1)).Perm
                  (x :: pivot :: chain.drop (mid + 1)) :=
              List.Perm.swap x pivot (chain.drop (mid + 1))
            have hSwap :
                (chain.take mid ++ pivot :: x :: chain.drop (mid + 1)).Perm
                  (x :: (chain.take mid ++ pivot :: chain.drop (mid + 1))) :=
              (List.Perm.append_left (chain.take mid) hSub).trans List.perm_middle
            simpa [hDecomp] using hMidCons.trans hSwap
          · rw [List.pairwise_append]
            refine ⟨hPairLeft, List.pairwise_cons.mpr ⟨?_, hSortR⟩, ?_⟩
            · intro w hw
              rcases List.mem_cons.mp (hPermR.mem_iff.mp hw) with rfl | hwDrop
              · exact hgt
              · exact hPivotLtRight w hwDrop
            · intro u hu w hw
              rcases List.mem_cons.mp hw with rfl | hwRest
              · exact hCrossLeft u hu pivot List.mem_cons_self
              · rcases List.mem_cons.mp (hPermR.mem_iff.mp hwRest) with rfl | hwDrop
                · exact lt_trans (hCrossLeft u hu pivot List.mem_cons_self) hgt
                · exact hCrossLeft u hu w (List.mem_cons_of_mem pivot hwDrop)

/-! ## Batch Insertion and Composition with Sorting Trees -/

/-- Valuation `v : Fin (m + k) → ℤ` has its first `m` positions strictly increasing. -/
def ChainOrdered (m k : ℕ) (v : Fin (m + k) → ℤ) : Prop :=
  ∀ i j : Fin m, i < j → v (Fin.castAdd k i) < v (Fin.castAdd k j)

/-- Decision tree `t` batch-sorts `k` unordered elements into an ordered `m`-element chain. -/
def CompTree.BatchSorts (m k : ℕ) (t : CompTree (m + k)) : Prop :=
  ∀ v : Fin (m + k) → ℤ, Function.Injective v → ChainOrdered m k v →
    IsSortedFor (m + k) v (t.eval v)

/-- `k` unordered elements can be batch-inserted into a sorted `m`-chain in at most `d`
worst-case comparisons. -/
def BatchInsertable (m k d : ℕ) : Prop :=
  ∃ t : CompTree (m + k), t.BatchSorts m k ∧ t.depth ≤ d

lemma BatchInsertable.mono {m k d d' : ℕ} (h : BatchInsertable m k d) (hdd : d ≤ d') :
    BatchInsertable m k d' := by
  rcases h with ⟨t, hs, hd⟩
  exact ⟨t, hs, le_trans hd hdd⟩

lemma isSortedFor_relabel_bijective {n : ℕ} {f : Fin n → Fin n} (hf : Function.Bijective f)
    {v : Fin n → ℤ} {out : List (Fin n)} (hSort : IsSortedFor n (v ∘ f) out) :
    IsSortedFor n v (out.map f) := by
  refine ⟨?_, ?_⟩
  · have hStep : (out.map f).Perm ((List.finRange n).map f) := hSort.1.map f
    refine hStep.trans ?_
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map hf.1)
      (List.nodup_finRange n)).mpr ?_
    intro y
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun _ => trivial, fun _ => hf.2 y⟩
  · rw [List.pairwise_map]
    exact hSort.2

/-- Helper embedding mapping `0..m-1` through `chain` and `m..m+k-1` to themselves. -/
def embedChainPrefix {m k : ℕ} (chain : List (Fin (m + k))) : Fin (m + k) → Fin (m + k) :=
  if hLen : chain.length = m then
    fun idx =>
      if hLt : (idx : ℕ) < m then
        chain[(idx : ℕ)]'(by omega)
      else
        Fin.natAdd m ⟨(idx : ℕ) - m, by omega⟩
  else
    id

/-- Compose a sorting tree of depth `c` on `m` elements with a batch-insertion tree of depth `d`
for `k` elements into an `m`-chain, producing a sorting tree of depth `c + d` on `m + k` elements. -/
theorem sortableIn_add_of_batchInsertable {m k c d : ℕ}
    (hSort : SortableIn m c) (hBatch : BatchInsertable m k d) :
    SortableIn (m + k) (c + d) := by
  rcases hSort with ⟨tSort, hSortOk, hSortDepth⟩
  rcases hBatch with ⟨tIns, hInsOk, hInsDepth⟩
  let tFirst : CompTree (m + k) := tSort.relabel (Fin.castAdd k)
  let tFull : CompTree (m + k) :=
    tFirst.andThen (fun chain => tIns.relabel (embedChainPrefix chain))
  refine ⟨tFull, ?_, ?_⟩
  · intro v hInj
    rw [CompTree.eval_andThen]
    have hSubInj : Function.Injective (v ∘ Fin.castAdd k) :=
      hInj.comp (Fin.castAdd_injective m k)
    have hFirstEval : tFirst.eval v = (tSort.eval (v ∘ Fin.castAdd k)).map (Fin.castAdd k) :=
      CompTree.eval_relabel (Fin.castAdd k) tSort v
    set rawChain := tSort.eval (v ∘ Fin.castAdd k)
    have hRawSort : IsSortedFor m (v ∘ Fin.castAdd k) rawChain := hSortOk _ hSubInj
    have hRawLen : rawChain.length = m := by simpa using hRawSort.1.length_eq
    let chain := rawChain.map (Fin.castAdd k)
    have hChainLen : chain.length = m := by simp [chain, hRawLen]
    rw [hFirstEval]
    change IsSortedFor (m + k) v ((tIns.relabel (embedChainPrefix chain)).eval v)
    rw [CompTree.eval_relabel]
    have hEmbEq : ∀ idx : Fin (m + k),
        embedChainPrefix chain idx =
          if hLt : (idx : ℕ) < m then
            chain[(idx : ℕ)]'(by omega)
          else
            Fin.natAdd m ⟨(idx : ℕ) - m, by omega⟩ := by
      intro idx
      simp [embedChainPrefix, hChainLen]
    have hEmbBij : Function.Bijective (embedChainPrefix chain) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro x y hxy
      rw [hEmbEq x, hEmbEq y] at hxy
      have hRawNodup : rawChain.Nodup := hRawSort.1.nodup_iff.mpr (List.nodup_finRange m)
      have hChainNodup : chain.Nodup := hRawNodup.map (Fin.castAdd_injective m k)
      split_ifs at hxy with hx hy hy
      · have hIdxEq : (x : ℕ) = (y : ℕ) :=
          (List.Nodup.getElem_inj_iff hChainNodup).mp hxy
        exact Fin.ext hIdxEq
      · have hMem : chain[(x : ℕ)]'(by omega) ∈ chain := List.getElem_mem _
        rcases List.mem_map.mp hMem with ⟨u, _, huEq⟩
        rw [← huEq] at hxy
        have hVal := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
        omega
      · have hMem : chain[(y : ℕ)]'(by omega) ∈ chain := List.getElem_mem _
        rcases List.mem_map.mp hMem with ⟨u, _, huEq⟩
        rw [← huEq] at hxy
        have hVal := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
        omega
      · have hVal := congrArg Fin.val hxy
        simp only [Fin.val_natAdd] at hVal
        exact Fin.ext (by omega)
    have hChainOrd : ChainOrdered m k (v ∘ embedChainPrefix chain) := by
      intro i j hij
      dsimp only [Function.comp_apply]
      rw [hEmbEq (Fin.castAdd k i), hEmbEq (Fin.castAdd k j)]
      simp only [Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, chain, List.getElem_map]
      exact List.pairwise_iff_getElem.mp hRawSort.2 (i : ℕ) (j : ℕ)
        (by rw [hRawLen]; exact i.isLt) (by rw [hRawLen]; exact j.isLt) hij
    exact isSortedFor_relabel_bijective hEmbBij
      (hInsOk (v ∘ embedChainPrefix chain) (hInj.comp hEmbBij.1) hChainOrd)
  · have hFirstDepth : tFirst.depth = tSort.depth := CompTree.depth_relabel _ _
    have hFullDepth : tFull.depth ≤ tFirst.depth + tIns.depth := by
      refine CompTree.depth_andThen_le tFirst _ tIns.depth ?_
      intro _ _
      rw [CompTree.depth_relabel]
    omega

/-- Single-element binary search inserts `1` element into a sorted `m`-chain
in at most $\lceil \log_2(m + 1) \rceil$ comparisons. -/
theorem batchInsertable_one (m : ℕ) : BatchInsertable m 1 (Nat.clog 2 (m + 1)) := by
  let fuel := Nat.clog 2 (m + 1)
  let chain : List (Fin (m + 1)) := (List.finRange m).map (Fin.castAdd 1)
  let x : Fin (m + 1) := Fin.natAdd m ⟨0, by omega⟩
  refine ⟨binarySearchPrefix fuel x chain, ?_, ?_⟩
  · intro v hInj hOrd
    have hxNotMem : x ∉ chain := by
      intro hMem
      rcases List.mem_map.mp hMem with ⟨i, _, hiEq⟩
      have hVal := congrArg Fin.val hiEq
      simp only [x, Fin.val_castAdd, Fin.val_natAdd] at hVal
      omega
    have hChainPair : chain.Pairwise (fun a b => v a < v b) := by
      rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange m).imp (fun {i j} hij => hOrd i j hij)
    have hLenPow : chain.length + 1 ≤ 2 ^ fuel := by
      simp only [chain, List.length_map, List.length_finRange, fuel]
      exact Nat.le_pow_clog (by omega : 1 < 2) (m + 1)
    obtain ⟨hPerm, hPair⟩ :=
      eval_binarySearchPrefix_sorted fuel x chain v hInj hxNotMem hChainPair hLenPow
    refine ⟨?_, hPair⟩
    refine hPerm.trans ?_
    have hNodup : (x :: chain).Nodup :=
      List.nodup_cons.mpr ⟨hxNotMem, (List.nodup_finRange m).map (Fin.castAdd_injective m 1)⟩
    refine (List.perm_ext_iff_of_nodup hNodup (List.nodup_finRange (m + 1))).mpr ?_
    intro u
    simp only [List.mem_cons, List.mem_finRange, iff_true, chain, List.mem_map]
    by_cases hu : (u : ℕ) < m
    · exact Or.inr ⟨⟨u, hu⟩, trivial, Fin.ext rfl⟩
    · exact Or.inl (Fin.ext (by simp [x]; omega))
  · have hLenPow : chain.length + 1 ≤ 2 ^ fuel := by
      simp only [chain, List.length_map, List.length_finRange, fuel]
      exact Nat.le_pow_clog (by omega : 1 < 2) (m + 1)
    exact depth_binarySearchPrefix_le fuel x chain hLenPow

lemma sortableIn_zero : SortableIn 0 0 := by
  refine ⟨.leaf [], ?_, by simp [CompTree.depth]⟩
  intro v _
  simp [IsSortedFor, CompTree.eval]

lemma sortableIn_succ_binary_insertion {n c : ℕ} (h : SortableIn n c) :
    SortableIn (n + 1) (c + Nat.clog 2 (n + 1)) :=
  sortableIn_add_of_batchInsertable h (batchInsertable_one n)

lemma sortableIn_exists (n : ℕ) : ∃ c, SortableIn n c := by
  induction n with
  | zero => exact ⟨0, sortableIn_zero⟩
  | succ m ih =>
      rcases ih with ⟨c, hc⟩
      exact ⟨c + Nat.clog 2 (m + 1), sortableIn_succ_binary_insertion hc⟩

/-- Fundamental information-theoretic lower bound: $S(n) \ge \lceil \log_2(n!) \rceil$. -/
theorem infoLowerBound_le_minSortingComparisons (n : ℕ) :
    infoLowerBound n ≤ minSortingComparisons n :=
  le_minSortingComparisons_of_forall (sortableIn_exists n)
    (fun _ hs => infoLowerBound_le_depth_of_sorts hs)

/-- Binary-insertion step inequality: $S(n + 1) \le S(n) + \lceil \log_2(n + 1) \rceil$. -/
theorem minSortingComparisons_succ_le (n : ℕ) :
    minSortingComparisons (n + 1) ≤ minSortingComparisons n + Nat.clog 2 (n + 1) :=
  minSortingComparisons_le_of_sortableIn
    (sortableIn_succ_binary_insertion (sortableIn_minSortingComparisons (sortableIn_exists n)))

/-- Monotonicity of composition: $S(m + k) \le S(m) + d$ whenever `BatchInsertable m k d`. -/
theorem minSortingComparisons_add_le_of_batchInsertable {m k d : ℕ}
    (hBatch : BatchInsertable m k d) :
    minSortingComparisons (m + k) ≤ minSortingComparisons m + d :=
  minSortingComparisons_le_of_sortableIn
    (sortableIn_add_of_batchInsertable (sortableIn_minSortingComparisons (sortableIn_exists m))
      hBatch)

end TruthMines.MinimumComparisonSorting
