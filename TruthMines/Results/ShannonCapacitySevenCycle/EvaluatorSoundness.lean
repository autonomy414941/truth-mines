module

public import TruthMines.Results.ShannonCapacitySevenCycle.StrongProductCapacity

/-!
# Soundness of First-Order Data Structures and `2D` Horner-Kronecker Tile Evaluation

Establishes the mathematical soundness of the computable primitives in `GrammarEvaluator.lean`:

1. `BLoop` state-machine invariance (`iterateBLoop_invariant`), list reversal/length/indexing
   identities, and balanced `BST.ofSorted` lookup equivalence (`BST.getD_ofSorted`).
2. `16`-bit packed sequence decoding (`unpackU16Opt_eq_some`), GMP power-of-two separation
   equivalence (`sepBitFast_eq_sepBit`), band-mask symmetry soundness
   (`checkBandsMatchUpperRange_sound`), and range coverage (`checkRangeCovers_sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

/-! ## Kernel `Nat` Primitive Normalization and `BLoop` / List Lemmas -/

@[simp] theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
@[simp] theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
@[simp] theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
@[simp] theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
@[simp] theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

@[simp]
theorem nat_beq_eq_true (a b : ℕ) : (Nat.beq a b = true) ↔ a = b :=
  Iff.of_eq Nat.beq_eq

@[simp]
theorem nat_beq_eq_false (a b : ℕ) : (Nat.beq a b = false) ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]
    intro hab
    have ht : Nat.beq a b = true := Nat.beq_eq.mpr hab
    rw [ht] at h
    contradiction
  · simp only [Bool.true_eq_false, false_iff, Classical.not_not]
    exact Nat.eq_of_beq_eq_true h

@[simp]
theorem nat_ble_eq_true (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

@[simp]
theorem nat_ble_eq_false (a b : ℕ) : (Nat.ble a b = false) ↔ b < a := by
  cases h : Nat.ble a b
  · simp only [true_iff]
    by_contra hnot
    have ht : Nat.ble a b = true := Nat.ble_eq.mpr (Nat.le_of_not_lt hnot)
    rw [ht] at h
    contradiction
  · simp only [Bool.true_eq_false, false_iff, not_lt]
    exact Nat.le_of_ble_eq_true h

@[simp]
theorem bcond_eq_ite {α : Type} (b : Bool) (t e : α) :
    bcond b t e = if b = true then t else e := by
  cases b <;> rfl

@[simp]
theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := rfl

@[simp]
theorem seqList_eq {α β : Type} (xs : List α) (k : List α → β) : seqList xs k = k xs := by
  cases xs <;> rfl

@[simp]
theorem seqProd_eq {α β γ : Type} (p : α × β) (k : α → β → γ) : seqProd p k = k p.1 p.2 := by
  cases p; rfl

@[simp]
theorem seqBST_eq {α β : Type} (t : BST α) (k : BST α → β) : seqBST t k = k t := by
  cases t <;> rfl

/-! ### Definitional Constructor Equations for Direct `.rec` Primitives -/

theorem iterateBLoop_leaf {S : Type} [LoopState S] (step : S → S) (s : S) :
    iterateBLoop step .leaf s = step s := rfl
theorem iterateBLoop_node {S : Type} [LoopState S] (step : S → S) (l r : BLoop) (s : S) :
    iterateBLoop step (.node l r) s =
      LoopState.branchLoop (iterateBLoop step l s) (iterateBLoop step r) := rfl

theorem revList_nil {α : Type} (acc : List α) : revList ([] : List α) acc = acc := rfl
theorem revList_cons {α : Type} (x : α) (xs acc : List α) :
    revList (x :: xs) acc = revList xs (x :: acc) := rfl

theorem lenList_nil {α : Type} (acc : ℕ) : lenList ([] : List α) acc = acc := rfl
theorem lenList_cons {α : Type} (x : α) (xs : List α) (acc : ℕ) :
    lenList (x :: xs) acc = forceNat (Nat.add acc 1) (fun acc' => lenList xs acc') := rfl

theorem repVal_zero {α : Type} (v : α) : repVal 0 v = [] := rfl
theorem repVal_succ {α : Type} (k : ℕ) (v : α) :
    repVal (k + 1) v = seqList (repVal k v) (fun tl => v :: tl) := rfl

theorem zipAddList_nil (ys : List ℕ) : zipAddList [] ys = ys := rfl
theorem zipAddList_cons_nil (x : ℕ) (xs : List ℕ) : zipAddList (x :: xs) [] = x :: xs := rfl
theorem zipAddList_cons_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) :
    zipAddList (x :: xs) (y :: ys) =
      forceNat (Nat.add x y) (fun s => seqList (zipAddList xs ys) (fun tl => s :: tl)) := rfl

theorem zipSubList_nil (ys : List ℕ) : zipSubList [] ys = [] := rfl
theorem zipSubList_cons_nil (x : ℕ) (xs : List ℕ) : zipSubList (x :: xs) [] = x :: xs := rfl
theorem zipSubList_cons_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) :
    zipSubList (x :: xs) (y :: ys) =
      forceNat (Nat.sub x y) (fun d => seqList (zipSubList xs ys) (fun tl => d :: tl)) := rfl

theorem BST.getD_empty {α : Type} (d : α) (idx : ℕ) : (BST.empty : BST α).getD d idx = d := rfl
theorem BST.getD_node {α : Type} (d : α) (k : ℕ) (v : α) (l r : BST α) (idx : ℕ) :
    (BST.node k v l r).getD d idx =
      bcond (Nat.beq idx k) v (bcond (Nat.ble idx k) (l.getD d idx) (r.getD d idx)) := rfl

theorem BST.ofSortedAux_z_zero {α : Type} (xs : List (ℕ × α)) :
    BST.ofSortedAux .z 0 xs = (.empty, xs) := rfl
theorem BST.ofSortedAux_z_succ {α : Type} (n : ℕ) (xs : List (ℕ × α)) :
    BST.ofSortedAux .z (n + 1) xs =
      (match xs with | [] => (.empty, []) | (k, v) :: rxs => (.node k v .empty .empty, rxs)) := rfl
theorem BST.ofSortedAux_s_zero {α : Type} (dep : Depth) (xs : List (ℕ × α)) :
    BST.ofSortedAux (.s dep) 0 xs = (.empty, xs) := rfl
theorem BST.ofSortedAux_s_succ {α : Type} (dep : Depth) (n : ℕ) (xs : List (ℕ × α)) :
    BST.ofSortedAux (.s dep) (n + 1) xs =
      (forceNat (Nat.div (n + 1) 2) fun leftN =>
       forceNat (Nat.sub (Nat.sub (n + 1) 1) leftN) fun rightN =>
       seqProd (BST.ofSortedAux dep leftN xs) fun lTree rem1 =>
       match rem1 with
       | [] => (lTree, [])
       | (k, v) :: rem2 =>
           seqProd (BST.ofSortedAux dep rightN rem2) fun rTree rem3 =>
           seqBST lTree fun lF =>
           seqBST rTree fun rF =>
           (.node k v lF rF, rem3)) := rfl

theorem bstEntries_z_empty (acc : List (ℕ × ℕ)) : bstEntries .z .empty acc = some acc := rfl
theorem bstEntries_z_node (k v : ℕ) (l r : BST ℕ) (acc : List (ℕ × ℕ)) :
    bstEntries .z (.node k v l r) acc = none := rfl
theorem bstEntries_s_empty (d : Depth) (acc : List (ℕ × ℕ)) :
    bstEntries (.s d) .empty acc = some acc := rfl
theorem bstEntries_s_node (d : Depth) (k v : ℕ) (l r : BST ℕ) (acc : List (ℕ × ℕ)) :
    bstEntries (.s d) (.node k v l r) acc =
      (match bstEntries d r acc with
       | none => none
       | some accR => bstEntries d l ((k, v) :: accR)) := rfl

theorem runUnpackP_leaf (st : UnpackPState) : runUnpackP .leaf st = unpackPStep st := rfl
theorem runUnpackP_node (l r : BLoop) (st : UnpackPState) :
    runUnpackP (.node l r) st =
      (match runUnpackP l st with | .done res => .done res | .cont n acc => runUnpackP r (.cont n acc)) := rfl

theorem runUnpackU_leaf (st : UnpackUState) : runUnpackU .leaf st = unpackUStep st := rfl
theorem runUnpackU_node (l r : BLoop) (st : UnpackUState) :
    runUnpackU (.node l r) st =
      (match runUnpackU l st with | .done res => .done res | .cont n acc => runUnpackU r (.cont n acc)) := rfl

theorem isStrictAsc_nil (minX : ℕ) : isStrictAsc [] minX = true := rfl
theorem isStrictAsc_cons (x : ℕ) (xs : List ℕ) (minX : ℕ) :
    isStrictAsc (x :: xs) minX = bcond (Nat.ble minX x) (isStrictAsc xs (Nat.add x 1)) false := rfl

theorem allLtBound_nil (hi : ℕ) : allLtBound hi [] = true := rfl
theorem allLtBound_cons (hi x : ℕ) (xs : List ℕ) :
    allLtBound hi (x :: xs) = bcond (Nat.ble (Nat.add x 1) hi) (allLtBound hi xs) false := rfl

theorem isStrictPairs_nil : isStrictPairs [] = true := rfl
theorem isStrictPairs_singleton (p : ℕ × ℕ) : isStrictPairs [p] = true := rfl
theorem isStrictPairs_cons_cons (p1 p2 : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    isStrictPairs (p1 :: p2 :: rest) =
      bcond (bcond (Nat.beq p1.1 p2.1) (Nat.ble (Nat.add p1.2 1) p2.2) (Nat.ble (Nat.add p1.1 1) p2.1))
        (isStrictPairs (p2 :: rest)) false := rfl

theorem allPairsBound_nil (nL nR : ℕ) : allPairsBound nL nR [] = true := rfl
theorem allPairsBound_cons (nL nR : ℕ) (p : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    allPairsBound nL nR (p :: xs) =
      bcond (Bool.and (Nat.ble (Nat.add p.1 1) nL) (Nat.ble (Nat.add p.2 1) nR))
        (allPairsBound nL nR xs) false := rfl

theorem memPair_nil (a b : ℕ) : memPair a b [] = false := rfl
theorem memPair_cons (a b : ℕ) (p : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    memPair a b (p :: xs) =
      bcond (Bool.and (Nat.beq a p.1) (Nat.beq b p.2)) true (memPair a b xs) := rfl

theorem numberList_nil (i : ℕ) (acc : List (ℕ × ℕ)) : numberList [] i acc = revList acc [] := rfl
theorem numberList_cons (x : ℕ) (xs : List ℕ) (i : ℕ) (acc : List (ℕ × ℕ)) :
    numberList (x :: xs) i acc =
      forceNat (Nat.add i 1) (fun i' => numberList xs i' ((i, x) :: acc)) := rfl

theorem runSmallPow_leaf (N Base : ℕ) (st : SmallPowState) :
    runSmallPow N Base .leaf st = smallPowStep N Base st := rfl
theorem runSmallPow_node (N Base : ℕ) (l r : BLoop) (st : SmallPowState) :
    runSmallPow N Base (.node l r) st =
      (match runSmallPow N Base l st with
       | .done res => .done res
       | .cont i cur acc => runSmallPow N Base r (.cont i cur acc)) := rfl

theorem matchAndAdvanceUpper_nil (v : ℕ) : matchAndAdvanceUpper v [] = none := rfl
theorem matchAndAdvanceUpper_cons (v y : ℕ) (ys : List ℕ) :
    matchAndAdvanceUpper v (y :: ys) =
      bcond (Nat.beq v y) (some ys)
        (bcond (Nat.ble (Nat.add v 1) y) none (matchAndAdvanceUpper v ys)) := rfl

theorem runBandBits_leaf (step : BandBitState → BandBitState) (st : BandBitState) :
    runBandBits step .leaf st = step st := rfl
theorem runBandBits_node (step : BandBitState → BandBitState) (l r : BLoop) (st : BandBitState) :
    runBandBits step (.node l r) st =
      (match runBandBits step l st with
       | .ok rem => .ok rem
       | .fail => .fail
       | .cont off remMask rem => runBandBits step r (.cont off remMask rem)) := rfl

theorem checkBandsForU_nil (nG u uBand uPow2 : ℕ) (sepByA : BST (BST ℕ)) (remUpper : List ℕ) :
    checkBandsForU nG u uBand uPow2 sepByA [] remUpper = true := rfl
theorem checkBandsForU_cons (nG u uBand uPow2 : ℕ) (sepByA : BST (BST ℕ))
    (bm : ℕ × ℕ) (bs : List (ℕ × ℕ)) (remUpper : List ℕ) :
    checkBandsForU nG u uBand uPow2 sepByA (bm :: bs) remUpper =
      (match checkBandBits nG u uBand uPow2 bm.1 remUpper sepByA bm.2 with
       | some remUpper' => checkBandsForU nG u uBand uPow2 sepByA bs remUpper'
       | none => false) := rfl

theorem runLowerBits_leaf (step : LowerBitState → LowerBitState) (st : LowerBitState) :
    runLowerBits step .leaf st = step st := rfl
theorem runLowerBits_node (step : LowerBitState → LowerBitState) (l r : BLoop) (st : LowerBitState) :
    runLowerBits step (.node l r) st =
      (match runLowerBits step l st with
       | .ok => .ok
       | .fail => .fail
       | .cont off remMask => runLowerBits step r (.cont off remMask)) := rfl

theorem checkLowerBandsForU_nil (u uBand uPow2 : ℕ) (sepByA : BST (BST ℕ)) :
    checkLowerBandsForU u uBand uPow2 sepByA [] = true := rfl
theorem checkLowerBandsForU_cons (u uBand uPow2 : ℕ) (sepByA : BST (BST ℕ))
    (bm : ℕ × ℕ) (bs : List (ℕ × ℕ)) :
    checkLowerBandsForU u uBand uPow2 sepByA (bm :: bs) =
      bcond (checkLowerBandBits u uBand uPow2 bm.1 sepByA bm.2)
        (checkLowerBandsForU u uBand uPow2 sepByA bs) false := rfl

theorem evalProdRowSize_nil (sizesL sizesR : BST ℕ) (acc : ℕ) :
    evalProdRowSize sizesL sizesR [] acc = acc := rfl
theorem evalProdRowSize_cons (sizesL sizesR : BST ℕ) (p : ℕ × ℕ) (rs : List (ℕ × ℕ)) (acc : ℕ) :
    evalProdRowSize sizesL sizesR (p :: rs) acc =
      forceNat (Nat.add acc (Nat.mul (sizesL.getD 0 p.1) (sizesR.getD 0 p.2)))
        (fun acc' => evalProdRowSize sizesL sizesR rs acc') := rfl

theorem finishZeroPad_zero (revAcc : List ℕ) : finishZeroPad 0 revAcc = revList revAcc [] := rfl
theorem finishZeroPad_succ (k : ℕ) (revAcc : List ℕ) :
    finishZeroPad (k + 1) revAcc = finishZeroPad k (0 :: revAcc) := rfl

theorem buildWPolyChunks64_nil (tLoop : BLoop) (nCols nChunks vCnt : ℕ)
    (avBST powBBST powX64BST : BST ℕ) (vRowsBST : BST (List (ℕ × ℕ)))
    (minB : ℕ) (wTot : List ℕ) (cnt : ℕ) (acc : List (ℕ × List ℕ)) :
    buildWPolyChunks64 tLoop nCols nChunks vCnt avBST powBBST powX64BST vRowsBST [] minB wTot cnt acc =
      some (BST.ofSorted (revList acc []), wTot, cnt) := rfl
theorem buildWPolyChunks64_cons (tLoop : BLoop) (nCols nChunks vCnt : ℕ)
    (avBST powBBST powX64BST : BST ℕ) (vRowsBST : BST (List (ℕ × ℕ)))
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (minB : ℕ) (wTot : List ℕ) (cnt : ℕ) (acc : List (ℕ × List ℕ)) :
    buildWPolyChunks64 tLoop nCols nChunks vCnt avBST powBBST powX64BST vRowsBST (p :: rest) minB wTot cnt acc =
      (let b1 := p.1; let kjPacked := p.2
       if Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0) then none
       else
         match EvalKJ64State.toOption
             (iterateBLoop (evalKJ64Step b1 nCols nChunks vCnt avBST powBBST powX64BST vRowsBST)
               tLoop (.cont kjPacked 0 0 0 cnt [])) with
         | some (wChunks, cnt') =>
             seqList wChunks fun wcF =>
             seqList (zipAddList wTot wcF) fun wTot' =>
             buildWPolyChunks64 tLoop nCols nChunks vCnt avBST powBBST powX64BST vRowsBST rest
               (Nat.add b1 1) wTot' cnt' ((b1, wcF) :: acc)
         | none => none) := rfl

theorem finishBaseTail_nil (revAcc : List ℕ) : finishBaseTail [] revAcc = revList revAcc [] := rfl
theorem finishBaseTail_cons (b : ℕ) (bs revAcc : List ℕ) :
    finishBaseTail (b :: bs) revAcc = finishBaseTail bs (b :: revAcc) := rfl

theorem buildPreL64_nil (tLoop : BLoop) (nCols : ℕ) (baseChunks : List ℕ)
    (avBST pow2_256BST powX64BST : BST ℕ) (sepLByA : BST (BST ℕ))
    (minA : ℕ) (acc : List (ℕ × List ℕ)) :
    buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA [] minA acc =
      some (BST.ofSorted (revList acc [])) := rfl
theorem buildPreL64_cons (tLoop : BLoop) (nCols : ℕ) (baseChunks : List ℕ)
    (avBST pow2_256BST powX64BST : BST ℕ) (sepLByA : BST (BST ℕ))
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (minA : ℕ) (acc : List (ℕ × List ℕ)) :
    buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA (p :: rest) minA acc =
      (let a := p.1; let ksPacked := p.2
       bcond (Bool.not (Nat.ble minA a)) none
         (bcond (Nat.beq ksPacked 0)
           (buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA rest
             (Nat.add a 1) ((a, baseChunks) :: acc))
           (match baseChunks with
            | [] => none
            | b0 :: rBase =>
                seqBST (sepLByA.getD .empty a) fun aBands =>
                match SubLMaskState.toOption
                    (iterateBLoop (subLMaskStep a nCols avBST pow2_256BST powX64BST aBands)
                      tLoop (.cont ksPacked 0 65536 0 0 b0 rBase [])) with
                | some chunks =>
                    seqList chunks fun chF =>
                    buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA rest
                      (Nat.add a 1) ((a, chF) :: acc)
                | none => none))) := rfl

theorem popPackRows_nil : popPackRows [] = ([], []) := rfl
theorem popPackRows_cons (r : List ℕ) (rs : List (List ℕ)) :
    popPackRows (r :: rs) =
      (seqProd (match r with | [] => (0, []) | x :: rxs => (x, rxs)) fun h t =>
       seqProd (popPackRows rs) fun hs ts => (h :: hs, t :: ts)) := rfl

theorem extractAddDots_nil (Xprev X Z cur : ℕ) : extractAddDots Xprev X Z [] cur = [] := rfl
theorem extractAddDots_cons (Xprev X Z a0 : ℕ) (as_ : List ℕ) (cur : ℕ) :
    extractAddDots Xprev X Z (a0 :: as_) cur =
      (let chunk := Nat.mod cur Z
       let dot := Nat.mod (Nat.div chunk Xprev) X
       forceNat (Nat.add a0 dot) fun s =>
       seqList (extractAddDots Xprev X Z as_ (Nat.div cur Z)) fun tl => s :: tl) := rfl

theorem dotBatch64_nil (Xprev X Z : ℕ) (curRows : List (List ℕ)) (acc : List ℕ) :
    dotBatch64 Xprev X Z curRows [] acc = acc := rfl
theorem dotBatch64_cons (Xprev X Z : ℕ) (curRows : List (List ℕ)) (b : ℕ) (bs acc : List ℕ) :
    dotBatch64 Xprev X Z curRows (b :: bs) acc =
      (seqProd (popPackRows curRows) fun rps remRows =>
       forceNat (packFourRowsZ Z rps) fun mA =>
       forceNat (Nat.mul mA b) fun prod =>
       seqList (extractAddDots Xprev X Z acc prod) fun acc' =>
       dotBatch64 Xprev X Z remRows bs acc') := rfl

theorem pushBatchPairs_nil (zs : List ℕ) (acc : List (ℕ × ℕ)) :
    pushBatchPairs [] zs acc = acc := rfl
theorem pushBatchPairs_cons (a : ℕ) (as_ zs : List ℕ) (acc : List (ℕ × ℕ)) :
    pushBatchPairs (a :: as_) zs acc =
      (match zs with
       | [] => acc
       | z :: rzs => forceNat (Nat.add z 1) fun z1 => pushBatchPairs as_ rzs ((a, z1) :: acc)) := rfl

theorem lookupBatchRows_nil (preLBST : BST (List ℕ)) : lookupBatchRows preLBST [] = some [] := rfl
theorem lookupBatchRows_cons (preLBST : BST (List ℕ)) (a : ℕ) (as_ : List ℕ) :
    lookupBatchRows preLBST (a :: as_) =
      (let r := preLBST.getD [] a
       bcond r.isEmpty none
         (match lookupBatchRows preLBST as_ with
          | none => none
          | some rs => some (r :: rs))) := rfl

theorem evalAllBu64_nil (tUnpack tLoop : BLoop) (Xprev X Z : ℕ) (wTot : List ℕ)
    (wPolyBST : BST (List ℕ)) (sepRPacked : BST ℕ) (preLBST : BST (List ℕ))
    (minB : ℕ) (acc : List (ℕ × BST ℕ)) :
    evalAllBu64 tUnpack tLoop Xprev X Z wTot wPolyBST sepRPacked preLBST [] minB acc =
      some (BST.ofSorted (revList acc [])) := rfl
theorem evalAllBu64_cons (tUnpack tLoop : BLoop) (Xprev X Z : ℕ) (wTot : List ℕ)
    (wPolyBST : BST (List ℕ)) (sepRPacked : BST ℕ) (preLBST : BST (List ℕ))
    (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (minB : ℕ) (acc : List (ℕ × BST ℕ)) :
    evalAllBu64 tUnpack tLoop Xprev X Z wTot wPolyBST sepRPacked preLBST (p :: rest) minB acc =
      (let b := p.1; let qAsPacked := p.2
       bcond (Bool.not (Nat.ble minB b)) none
         (match unpackU16With tUnpack qAsPacked with
          | none => none
          | some qAs =>
              bcond (Bool.or qAs.isEmpty
                  (Bool.or (Bool.not (isStrictAsc qAs 0)) (Bool.not (Nat.ble (lenList qAs 0) 8191))))
                none
                (match SubRState.toOption
                    (iterateBLoop (subRStep b wPolyBST) tLoop (.cont (sepRPacked.getD 0 b) wTot)) with
                 | some preB =>
                     seqList preB fun preB =>
                     match Mul4State.toOption
                         (iterateBLoop (mul4Step Xprev X Z preB preLBST) tLoop (.cont qAs [])) with
                     | some azPairs =>
                         let inner := BST.ofSorted azPairs
                         seqBST inner fun inF =>
                         evalAllBu64 tUnpack tLoop Xprev X Z wTot wPolyBST sepRPacked preLBST rest
                           (Nat.add b 1) ((b, inF) :: acc)
                     | none => none
                 | none => none))) := rfl

theorem sumRowZ_nil (zByBBST : BST (BST ℕ)) (acc : ℕ) : sumRowZ zByBBST [] acc = some acc := rfl
theorem sumRowZ_cons (zByBBST : BST (BST ℕ)) (p : ℕ × ℕ) (rs : List (ℕ × ℕ)) (acc : ℕ) :
    sumRowZ zByBBST (p :: rs) acc =
      (let zv1 := (zByBBST.getD .empty p.2).getD 0 p.1
       bcond (Nat.beq zv1 0) none
         (forceNat (Nat.add acc (Nat.sub zv1 1)) fun acc' => sumRowZ zByBBST rs acc')) := rfl

theorem checkSliceMaskLanes_zero (Yu uIdx vLo B : ℕ) (powBBST : BST ℕ) (j remMask : ℕ) :
    checkSliceMaskLanes 0 Yu uIdx vLo B powBBST j remMask = Nat.beq remMask 0 := rfl
theorem checkSliceMaskLanes_succ (fuel Yu uIdx vLo B : ℕ) (powBBST : BST ℕ) (j remMask : ℕ) :
    checkSliceMaskLanes (fuel + 1) Yu uIdx vLo B powBBST j remMask =
      bcond (Nat.beq remMask 0) true
        (forceNat (Nat.mod remMask 2) fun bit =>
         forceNat (Nat.div remMask 2) fun nxtMask =>
         forceNat (Nat.add j 1) fun j' =>
         bcond (Bool.or (Nat.beq bit 0) (Nat.ble (Nat.add vLo j) uIdx))
           (checkSliceMaskLanes fuel Yu uIdx vLo B powBBST j' nxtMask)
           (let pV := powBBST.getD 0 j
            bcond (Nat.beq (Nat.mod (Nat.div Yu pV) B) 0)
              (checkSliceMaskLanes fuel Yu uIdx vLo B powBBST j' nxtMask) false)) := rfl

theorem tileSpecRects_nil : tileSpecRects [] = [] := rfl
theorem tileSpecRects_cons (t : TileSpec) (ts : List TileSpec) :
    tileSpecRects (t :: ts) = (t.uLo, t.uCnt, t.vLo, t.V) :: tileSpecRects ts := rfl

theorem checkProductTileBatch_nil (sepLByA : BST (BST ℕ)) (sepRPacked rowsPacked : BST ℕ)
    (sepGByA : BST (BST ℕ)) (nG : ℕ) :
    checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG [] = true := rfl
theorem checkProductTileBatch_cons (sepLByA : BST (BST ℕ)) (sepRPacked rowsPacked : BST ℕ)
    (sepGByA : BST (BST ℕ)) (nG : ℕ) (t : TileSpec) (ts : List TileSpec) :
    checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG (t :: ts) =
      bcond (checkProductTile sepLByA sepRPacked rowsPacked sepGByA nG
          t.uLo t.uCnt t.vLo t.V t.wBits t.actAvPacked t.bvGroups t.auHints t.buGroups)
        (checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG ts) false := rfl

class LawfulLoopState (S : Type) [LoopState S] : Prop where
  branchLoop_preserves : ∀ {P : S → Prop} (s : S) (k : S → S),
    P s → (∀ s', P s' → P (k s')) → P (LoopState.branchLoop s k)

instance : LawfulLoopState SymmRangeState where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState ProdSizeState where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState DirectProdState where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState CheckRPackedState where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState EvalKJ64State where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState SubRState where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, seqList_eq, forceNat_eq] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState SubLMaskState where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState Mul4State where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState BuildVRState where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;> first | exact hs | exact hk _ hs

instance : LawfulLoopState VerifyUState where
  branchLoop_preserves s k hs hk := by cases s <;> simp only [LoopState.branchLoop, forceNat_eq] <;> first | exact hs | exact hk _ hs

theorem iterateBLoop_invariant {S : Type} [LoopState S] [LawfulLoopState S] {step : S → S}
    (P : S → Prop) (hstep : ∀ s, P s → P (step s)) :
    ∀ (t : BLoop) (s : S), P s → P (iterateBLoop step t s)
  | .leaf, s, hs => hstep s hs
  | .node l r, s, hs =>
      LawfulLoopState.branchLoop_preserves (iterateBLoop step l s) (iterateBLoop step r)
        (iterateBLoop_invariant P hstep l s hs)
        (fun s' hs' => iterateBLoop_invariant P hstep r s' hs')

theorem iterateBLoop_of_isOk {S : Type} [LoopState S] [LawfulLoopState S] {step : S → S}
    (isOk : S → Bool) (P : S → Prop) {Goal : Prop}
    (t : BLoop) (init : S)
    (hRun : isOk (iterateBLoop step t init) = true)
    (hInit : P init)
    (hStep : ∀ s, P s → P (step s))
    (hExtract : ∀ s, P s → isOk s = true → Goal) : Goal :=
  hExtract (iterateBLoop step t init) (iterateBLoop_invariant P hStep t init hInit) hRun

theorem iterateBLoop_of_toOption {S α : Type} [LoopState S] [LawfulLoopState S] {step : S → S}
    (toOpt : S → Option α) (P : S → Prop) {Goal : Prop} {out : α}
    (t : BLoop) (init : S)
    (hRun : toOpt (iterateBLoop step t init) = some out)
    (hInit : P init)
    (hStep : ∀ s, P s → P (step s))
    (hExtract : ∀ s, P s → toOpt s = some out → Goal) : Goal :=
  hExtract (iterateBLoop step t init) (iterateBLoop_invariant P hStep t init hInit) hRun

@[simp]
theorem revList_eq {α : Type} : ∀ (xs acc : List α), revList xs acc = xs.reverse ++ acc
  | [], acc => rfl
  | x :: xs, acc => by
      rw [revList_cons, revList_eq xs (x :: acc)]
      simp [List.append_assoc]

@[simp]
theorem lenList_eq {α : Type} : ∀ (xs : List α) (acc : ℕ), lenList xs acc = xs.length + acc
  | [], acc => by rw [lenList_nil]; simp
  | _ :: xs, acc => by
      rw [lenList_cons, forceNat_eq, nat_add_eq, lenList_eq xs (acc + 1), List.length_cons]
      omega

@[simp]
theorem listGetD_eq_getD {α : Type} (d : α) :
    ∀ (xs : List α) (i : ℕ), listGetD d xs i = xs.getD i d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetD_eq_getD d xs i

@[simp]
theorem repVal_eq_replicate {α : Type} : ∀ (n : ℕ) (v : α), repVal n v = List.replicate n v
  | 0, _ => rfl
  | k + 1, v => by rw [repVal_succ, seqList_eq, repVal_eq_replicate k v, List.replicate_succ]

theorem memPair_sound {a b : ℕ} :
    ∀ {ps : List (ℕ × ℕ)}, memPair a b ps = true → (a, b) ∈ ps
  | [], h => by simp [memPair] at h
  | (a0, b0) :: rest, h => by
      rw [memPair_cons] at h
      cases hab : Bool.and (Nat.beq a a0) (Nat.beq b b0)
      · rw [hab] at h
        simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte] at h
        exact List.Mem.tail _ (memPair_sound h)
      · simp only [Bool.and_eq_true, nat_beq_eq_true] at hab
        rcases hab with ⟨rfl, rfl⟩
        exact List.Mem.head _

theorem matchAndAdvanceUpper_spec {v : ℕ} :
    ∀ {ys rem : List ℕ},
      matchAndAdvanceUpper v ys = some rem →
      v ∈ ys ∧ ∀ x ∈ rem, x ∈ ys
  | [], _, h => by simp [matchAndAdvanceUpper] at h
  | y :: ys, rem, h => by
      rw [matchAndAdvanceUpper_cons] at h
      cases hxy : Nat.beq v y
      · rw [hxy] at h
        simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte] at h
        cases hle : Nat.ble (Nat.add v 1) y
        · rw [hle] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases matchAndAdvanceUpper_spec h with ⟨hv, hsub⟩
          exact ⟨List.Mem.tail _ hv, fun x hx => List.Mem.tail _ (hsub x hx)⟩
        · rw [hle] at h; simp at h
      · rw [hxy] at h
        simp only [bcond_eq_ite, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hEq : v = y := Nat.eq_of_beq_eq_true hxy
        subst hEq
        exact ⟨List.Mem.head _, fun x hx => List.Mem.tail _ hx⟩

theorem isStrictAsc_spec :
    ∀ {xs : List ℕ} {minX : ℕ},
      isStrictAsc xs minX = true →
      (∀ x ∈ xs, minX ≤ x) ∧ xs.Pairwise (· < ·)
  | [], _, _ => ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  | x :: xs, minX, h => by
      rw [isStrictAsc_cons] at h
      cases hmin : Nat.ble minX x
      · rw [hmin] at h; simp at h
      · rw [hmin] at h
        simp only [bcond_eq_ite, ↓reduceIte] at h
        have hmin' : minX ≤ x := Nat.le_of_ble_eq_true hmin
        rcases isStrictAsc_spec h with ⟨hrest, hp⟩
        refine ⟨fun y hy => ?_, List.Pairwise.cons (fun y hy => hrest y hy) hp⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hmin'
        · exact le_trans hmin' (Nat.le_of_lt (hrest y hy'))

theorem allLtBound_spec {hi : ℕ} :
    ∀ {xs : List ℕ}, allLtBound hi xs = true → ∀ x ∈ xs, x < hi
  | [], _, _, hx => nomatch hx
  | x :: xs, h, y, hy => by
      rw [allLtBound_cons] at h
      cases hx : Nat.ble (Nat.add x 1) hi
      · rw [hx] at h; simp at h
      · rw [hx] at h
        simp only [bcond_eq_ite, ↓reduceIte] at h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_of_ble_eq_true hx
        · exact allLtBound_spec h y hy'

/-- Strict lexicographic order on `(a, b)` pairs. -/
def PairLt (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem PairLt.trans {p q r : ℕ × ℕ} (h1 : PairLt p q) (h2 : PairLt q r) : PairLt p r := by
  unfold PairLt at *
  omega

theorem PairLt.ne {p q : ℕ × ℕ} (h : PairLt p q) : p ≠ q := by
  intro heq
  subst heq
  unfold PairLt at h
  omega

theorem isStrictPairs_spec :
    ∀ {ps : List (ℕ × ℕ)}, isStrictPairs ps = true → ps.Pairwise PairLt
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | (a1, b1) :: (a2, b2) :: rest, h => by
      rw [isStrictPairs_cons_cons] at h
      have h12_and_rest : PairLt (a1, b1) (a2, b2) ∧ isStrictPairs ((a2, b2) :: rest) = true := by
        cases ha : Nat.beq a1 a2
        · rw [ha] at h
          simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte] at h
          cases ha_lt : Nat.ble (Nat.add a1 1) a2
          · rw [ha_lt] at h; simp at h
          · rw [ha_lt] at h
            simp only [↓reduceIte] at h
            exact ⟨Or.inl (Nat.le_of_ble_eq_true ha_lt), h⟩
        · rw [ha] at h
          simp only [bcond_eq_ite, ↓reduceIte] at h
          have ha_eq : a1 = a2 := Nat.eq_of_beq_eq_true ha
          cases hb : Nat.ble (Nat.add b1 1) b2
          · rw [hb] at h; simp at h
          · rw [hb] at h
            simp only [↓reduceIte] at h
            exact ⟨Or.inr ⟨ha_eq, Nat.le_of_ble_eq_true hb⟩, h⟩
      have hp_rest := isStrictPairs_spec h12_and_rest.2
      refine List.Pairwise.cons ?_ hp_rest
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h12_and_rest.1
      · exact PairLt.trans h12_and_rest.1 ((List.pairwise_cons.mp hp_rest).1 q hq')

theorem isStrictPairs_nodup {ps : List (ℕ × ℕ)} (h : isStrictPairs ps = true) : ps.Nodup :=
  (isStrictPairs_spec h).imp fun hpq => hpq.ne

theorem allPairsBound_spec {nL nR : ℕ} :
    ∀ {ps : List (ℕ × ℕ)}, allPairsBound nL nR ps = true → ∀ p ∈ ps, p.1 < nL ∧ p.2 < nR
  | [], _, _, hp => nomatch hp
  | (a, b) :: rest, h, p, hp => by
      rw [allPairsBound_cons] at h
      cases hab : Bool.and (Nat.ble (Nat.add a 1) nL) (Nat.ble (Nat.add b 1) nR)
      · rw [hab] at h; simp at h
      · rw [hab] at h
        simp only [bcond_eq_ite, ↓reduceIte] at h
        simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq] at hab
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp; omega
        · exact allPairsBound_spec h p hp'

/-! ## `BST.ofSorted` and `bstEntries` Soundness -/

/-- Association-list specification for `BST.getD`. -/
def assocGetD {α : Type} (d : α) : List (ℕ × α) → ℕ → α
  | [], _ => d
  | (k, v) :: rest, idx => if idx = k then v else assocGetD d rest idx

theorem assocGetD_eq_default_of_forall_ne {α : Type} (d : α) (idx : ℕ) :
    ∀ (ls : List (ℕ × α)), (∀ p ∈ ls, p.1 ≠ idx) → assocGetD d ls idx = d
  | [], _ => rfl
  | (k, v) :: tl, hls => by
      unfold assocGetD
      have hne : idx ≠ k := (hls (k, v) (List.Mem.head _)).symm
      simp only [hne, ↓reduceIte]
      exact assocGetD_eq_default_of_forall_ne d idx tl (fun p hp => hls p (List.Mem.tail _ hp))

theorem assocGetD_append {α : Type} (d : α) :
    ∀ (xs ys : List (ℕ × α)) (idx : ℕ),
      assocGetD d (xs ++ ys) idx =
        if idx ∈ xs.map Prod.fst then assocGetD d xs idx else assocGetD d ys idx
  | [], _, _ => by simp
  | (k, v) :: xs, ys, idx => by
      simp only [List.cons_append, assocGetD, List.map_cons, List.mem_cons]
      by_cases h : idx = k
      · simp [h]
      · simp only [h, ↓reduceIte, false_or, assocGetD_append d xs ys idx]

/-- Maximum element capacity of a `Depth` tree (`2^(d + 1) - 1`). -/
def Depth.cap : Depth → ℕ
  | .z => 1
  | .s d => 2 * d.cap + 1

theorem BST.ofSortedAux_spec {α : Type} :
    ∀ (dep : Depth) (n : ℕ) (xs : List (ℕ × α)),
      n ≤ xs.length →
      n ≤ dep.cap →
      xs.Pairwise (fun p q => p.1 < q.1) →
      (BST.ofSortedAux dep n xs).2 = xs.drop n ∧
        ∀ (d : α) (idx : ℕ),
          (BST.ofSortedAux dep n xs).1.getD d idx = assocGetD d (xs.take n) idx
  | .z, 0, xs, _, _, _ => by
      simp [BST.ofSortedAux, BST.getD, assocGetD]
  | .z, n + 1, xs, hlen, hcap, _ => by
      unfold Depth.cap at hcap
      have hn0 : n = 0 := by omega
      subst hn0
      cases xs with
      | nil => simp at hlen
      | cons hd tl =>
          rcases hd with ⟨k, v⟩
          refine ⟨rfl, fun d idx => ?_⟩
          rw [BST.ofSortedAux_z_succ]
          dsimp only
          rw [BST.getD_node]
          simp only [List.take_succ_cons, List.take_zero, assocGetD]
          by_cases h : idx = k
          · subst h; simp
          · have hbeq : Nat.beq idx k = false := (nat_beq_eq_false idx k).mpr h
            rw [hbeq]
            simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, h]
            cases Nat.ble idx k <;> rfl
  | .s dep, 0, xs, _, _, _ => by
      simp [BST.ofSortedAux, BST.getD, assocGetD]
  | .s dep, n + 1, xs, hlen, hcap, hsort => by
      unfold Depth.cap at hcap
      let leftN := (n + 1) / 2
      let rightN := n - leftN
      have hLeftCap : leftN ≤ dep.cap := by omega
      have hRightCap : rightN ≤ dep.cap := by omega
      have hSum : leftN + (rightN + 1) = n + 1 := by omega
      have hLeftLen : leftN ≤ xs.length := by omega
      rcases BST.ofSortedAux_spec dep leftN xs hLeftLen hLeftCap hsort with ⟨hRem1, hGetL⟩
      cases hDropEq : xs.drop leftN with
      | nil =>
          have := List.drop_eq_nil_iff.mp hDropEq
          omega
      | cons mid rem2 =>
          rcases mid with ⟨k, v⟩
          have hSplit : xs = xs.take leftN ++ (k, v) :: rem2 := by
            rw [← hDropEq]
            exact (List.take_append_drop leftN xs).symm
          have htkLen : (xs.take leftN).length = leftN := List.length_take_of_le hLeftLen
          have hRem2Len : rightN ≤ rem2.length := by
            have hxl := congrArg List.length hSplit
            simp only [List.length_append, htkLen, List.length_cons] at hxl
            omega
          have hSortSplit : (xs.take leftN ++ (k, v) :: rem2).Pairwise (fun p q => p.1 < q.1) := by
            rwa [← hSplit]
          have hSortRightCons : ((k, v) :: rem2).Pairwise (fun p q => p.1 < q.1) :=
            (List.pairwise_append.mp hSortSplit).2.1
          have hSortRem2 : rem2.Pairwise (fun p q => p.1 < q.1) :=
            (List.pairwise_cons.mp hSortRightCons).2
          have hLeftLtK : ∀ p ∈ xs.take leftN, p.1 < k := fun p hp =>
            (List.pairwise_append.mp hSortSplit).2.2 p hp (k, v) (List.Mem.head _)
          have hKLtRight : ∀ q ∈ rem2, k < q.1 :=
            (List.pairwise_cons.mp hSortRightCons).1
          rcases BST.ofSortedAux_spec dep rightN rem2 hRem2Len hRightCap hSortRem2 with
            ⟨hRem3, hGetR⟩
          have hEval : BST.ofSortedAux (.s dep) (n + 1) xs =
              (.node k v (BST.ofSortedAux dep leftN xs).1
                (BST.ofSortedAux dep rightN rem2).1,
               (BST.ofSortedAux dep rightN rem2).2) := by
            rw [BST.ofSortedAux_s_succ]
            simp only [forceNat_eq, seqProd_eq, nat_div_eq, nat_sub_eq, Nat.add_sub_cancel]
            change (match (BST.ofSortedAux dep leftN xs).2 with
              | [] => ((BST.ofSortedAux dep leftN xs).1, [])
              | (k0, v0) :: r2 =>
                  seqBST (BST.ofSortedAux dep leftN xs).1 fun lF =>
                  seqBST (BST.ofSortedAux dep rightN r2).1 fun rF =>
                  (.node k0 v0 lF rF, (BST.ofSortedAux dep rightN r2).2)) = _
            rw [hRem1, hDropEq]
            dsimp only
            rw [seqBST_eq, seqBST_eq]
          rw [hEval]
          have hTakeDecomp : xs.take (n + 1) = xs.take leftN ++ ((k, v) :: rem2.take rightN) := by
            have h1 : xs.take (n + 1) = (xs.take leftN ++ (k, v) :: rem2).take (leftN + (rightN + 1)) := by
              rw [← hSplit, hSum]
            rw [h1, List.take_append, htkLen]
            have hle : (xs.take leftN).length ≤ leftN + (rightN + 1) := by omega
            rw [List.take_of_length_le hle, Nat.add_sub_cancel_left]
            rfl
          have hDropDecomp : xs.drop (n + 1) = rem2.drop rightN := by
            have h1 : xs.drop (n + 1) = (xs.take leftN ++ (k, v) :: rem2).drop (leftN + (rightN + 1)) := by
              rw [← hSplit, hSum]
            rw [h1, List.drop_append, htkLen]
            have hle : (xs.take leftN).length ≤ leftN + (rightN + 1) := by omega
            rw [List.drop_eq_nil_of_le hle, List.nil_append, Nat.add_sub_cancel_left]
            rfl
          refine ⟨by rw [hRem3, hDropDecomp], fun d idx => ?_⟩
          rw [hTakeDecomp, assocGetD_append]
          rw [BST.getD_node]
          by_cases hEq : idx = k
          · subst hEq
            have hNotInL : idx ∉ (xs.take leftN).map Prod.fst := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨p, hp, hp1⟩
              exact Nat.ne_of_lt (hLeftLtK p hp) hp1
            simp only [Nat.beq_refl, bcond_eq_ite, ↓reduceIte, hNotInL, assocGetD]
          · have hBeqF : Nat.beq idx k = false := (nat_beq_eq_false idx k).mpr hEq
            rw [hBeqF]
            simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte]
            by_cases hLe : idx ≤ k
            · have hLt : idx < k := Nat.lt_of_le_of_ne hLe hEq
              have hBleT : Nat.ble idx k = true := Nat.ble_eq.mpr hLe
              rw [hBleT]
              simp only [↓reduceIte, hGetL]
              by_cases hInL : idx ∈ (xs.take leftN).map Prod.fst
              · simp only [hInL, ↓reduceIte]
              · simp only [hInL, ↓reduceIte, assocGetD, hEq]
                rw [assocGetD_eq_default_of_forall_ne d idx (xs.take leftN),
                    assocGetD_eq_default_of_forall_ne d idx (rem2.take rightN)]
                · intro q hq
                  exact Nat.ne_of_gt (lt_trans hLt (hKLtRight q (List.mem_of_mem_take hq)))
                · intro p hp heq
                  exact hInL (List.mem_map.mpr ⟨p, hp, heq⟩)
            · have hBleF : Nat.ble idx k = false :=
                (nat_ble_eq_false idx k).mpr (Nat.lt_of_not_ge hLe)
              rw [hBleF]
              simp only [Bool.false_eq_true, ↓reduceIte, hGetR]
              have hNotInL : idx ∉ (xs.take leftN).map Prod.fst := by
                intro hmem
                rcases List.mem_map.mp hmem with ⟨p, hp, hp1⟩
                have := hLeftLtK p hp
                omega
              simp only [hNotInL, ↓reduceIte, assocGetD, hEq]

theorem BST.getD_ofSorted {α : Type} (xs : List (ℕ × α))
    (hSort : xs.Pairwise (fun p q => p.1 < q.1)) (hLen : xs.length ≤ 16383)
    (d : α) (idx : ℕ) :
    (BST.ofSorted xs).getD d idx = assocGetD d xs idx := by
  unfold BST.ofSorted
  simp only [seqList_eq, forceNat_eq, lenList_eq, Nat.add_zero]
  have hCapEq : depth13.cap = 16383 := rfl
  have hCap : xs.length ≤ depth13.cap := by omega
  rcases BST.ofSortedAux_spec depth13 xs.length xs (le_refl _) hCap hSort with ⟨_, hGet⟩
  rw [hGet, List.take_length]

theorem assocGetD_eq_of_mem {α : Type} {xs : List (ℕ × α)}
    (hSort : xs.Pairwise (fun p q => p.1 < q.1))
    {k : ℕ} {v : α} (d : α) (hmem : (k, v) ∈ xs) :
    assocGetD d xs k = v := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩
      rcases List.pairwise_cons.mp hSort with ⟨h_lt, htl⟩
      rcases List.mem_cons.mp hmem with hEq | hTail
      · cases hEq
        simp [assocGetD]
      · have hlt : k0 < k := h_lt (k, v) hTail
        have hne : k ≠ k0 := Nat.ne_of_gt hlt
        simp [assocGetD, hne, ih htl hTail]

theorem mem_of_assocGetD_ne {α : Type} (d : α) :
    ∀ {xs : List (ℕ × α)} {k : ℕ},
      assocGetD d xs k ≠ d → (k, assocGetD d xs k) ∈ xs
  | [], _, h => False.elim (h rfl)
  | (k0, _) :: _, k, h => by
      unfold assocGetD at h ⊢
      by_cases hEq : k = k0
      · subst hEq
        simp only [↓reduceIte]
        exact List.Mem.head _
      · simp only [hEq, ↓reduceIte] at h ⊢
        exact List.Mem.tail _ (mem_of_assocGetD_ne d h)

theorem bstEntries_complete :
    ∀ (d : Depth) (t : BST ℕ) (acc out : List (ℕ × ℕ)),
      bstEntries d t acc = some out →
      (∀ p ∈ acc, p ∈ out) ∧ (∀ band : ℕ, t.getD 0 band = 0 ∨ (band, t.getD 0 band) ∈ out)
  | dep, .empty, acc, out, h => by
      cases dep <;> simp only [bstEntries_z_empty, bstEntries_s_empty, Option.some.injEq] at h <;>
        subst h <;> exact ⟨fun _ hp => hp, fun _ => Or.inl rfl⟩
  | .z, .node _ _ _ _, _, _, h => by
      rw [bstEntries_z_node] at h; simp at h
  | .s d, .node k v l r, acc, out, h => by
      rw [bstEntries_s_node] at h
      cases hr : bstEntries d r acc with
      | none => rw [hr] at h; simp at h
      | some accR =>
          rw [hr] at h
          rcases bstEntries_complete d r acc accR hr with ⟨hAccR, hGetR⟩
          rcases bstEntries_complete d l ((k, v) :: accR) out h with ⟨hAccL, hGetL⟩
          refine ⟨fun p hp => hAccL p (List.Mem.tail _ (hAccR p hp)), fun band => ?_⟩
          rw [BST.getD_node]
          cases hEq : Nat.beq band k
          · simp only [bcond_eq_ite, Bool.false_eq_true, ↓reduceIte]
            cases Nat.ble band k
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rcases hGetR band with h0 | hInR
              · exact Or.inl h0
              · exact Or.inr (hAccL _ (List.Mem.tail _ hInR))
            · simp only [↓reduceIte]
              exact hGetL band
          · have hbk : band = k := Nat.eq_of_beq_eq_true hEq
            subst hbk
            simp only [bcond_eq_ite, ↓reduceIte]
            exact Or.inr (hAccL (band, v) (List.Mem.head _))

/-! ## `buildSmallPowBST`, `decodeU16`, `sepBitFast`, and `checkBandsMatchUpperRange` -/

private def BLoop.leafCount : BLoop → ℕ
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

private def SmallPowInv (N Base : ℕ) : SmallPowState → Prop
  | .done res => res = (List.range N).map (fun t => (t, Base ^ t))
  | .cont i cur acc =>
      i ≤ N ∧ cur = Base ^ i ∧ acc.reverse = (List.range i).map (fun t => (t, Base ^ t))

private def SmallPowProg (N : ℕ) : SmallPowState → ℕ
  | .done _ => N + 1
  | .cont i _ _ => i

private theorem smallPowStep_spec (N Base : ℕ) (st : SmallPowState)
    (hInv : SmallPowInv N Base st) :
    SmallPowInv N Base (smallPowStep N Base st) ∧
    min (N + 1) (SmallPowProg N st + 1) ≤ SmallPowProg N (smallPowStep N Base st) := by
  cases st with
  | done res =>
      exact ⟨hInv, by simp [smallPowStep, SmallPowProg]⟩
  | cont i cur acc =>
      rcases hInv with ⟨hiLe, hcur, hacc⟩
      unfold smallPowStep
      cases hle : Nat.ble N i
      · simp only [hle, bcond_eq_ite, Bool.false_eq_true, ↓reduceIte, forceNat_eq, nat_mul_eq,
          nat_add_eq, SmallPowInv, SmallPowProg]
        have hilt : i < N := (nat_ble_eq_false N i).mp hle
        refine ⟨⟨by omega, by rw [hcur, pow_succ], ?_⟩, by omega⟩
        rw [List.reverse_cons, hacc, hcur, List.range_succ, List.map_append, List.map_singleton]
      · simp only [hle, bcond_eq_ite, ↓reduceIte, SmallPowInv, SmallPowProg, revList_eq,
          List.append_nil]
        have hige : N ≤ i := Nat.le_of_ble_eq_true hle
        have hiEq : i = N := by omega
        subst hiEq
        exact ⟨hacc, by omega⟩

private theorem runSmallPow_spec (N Base : ℕ) :
    ∀ (t : BLoop) (st : SmallPowState),
      SmallPowInv N Base st →
      SmallPowInv N Base (runSmallPow N Base t st) ∧
      min (N + 1) (SmallPowProg N st + t.leafCount) ≤ SmallPowProg N (runSmallPow N Base t st)
  | .leaf, st, hInv => by
      simpa [runSmallPow, BLoop.leafCount] using smallPowStep_spec N Base st hInv
  | .node l r, st, hInv => by
      rw [runSmallPow_node]
      rcases runSmallPow_spec N Base l st hInv with ⟨hInvL, hProgL⟩
      cases hrl : runSmallPow N Base l st with
      | done res =>
          rw [hrl] at hInvL hProgL
          simp only [SmallPowProg] at hProgL ⊢
          exact ⟨hInvL, by omega⟩
      | cont i cur acc =>
          rw [hrl] at hInvL hProgL
          rcases runSmallPow_spec N Base r (.cont i cur acc) hInvL with ⟨hInvR, hProgR⟩
          refine ⟨hInvR, ?_⟩
          simp only [BLoop.leafCount, SmallPowProg] at hProgL hProgR ⊢
          omega

theorem buildSmallPowList_spec (N Base : ℕ) (hN : N ≤ 16383) :
    buildSmallPowList N Base = (List.range N).map (fun t => (t, Base ^ t)) := by
  unfold buildSmallPowList
  have hInit : SmallPowInv N Base (.cont 0 1 []) := ⟨Nat.zero_le N, by simp, by simp⟩
  rcases runSmallPow_spec N Base bLoop14 (.cont 0 1 []) hInit with ⟨hInv, hProg⟩
  have hLeaves : bLoop14.leafCount = 16384 := rfl
  rw [hLeaves] at hProg
  cases hrun : runSmallPow N Base bLoop14 (.cont 0 1 []) with
  | done res =>
      rw [hrun] at hInv
      exact hInv
  | cont i cur acc =>
      rw [hrun] at hInv hProg
      rcases hInv with ⟨hiLe, _, _⟩
      simp only [SmallPowProg] at hProg
      omega

theorem buildSmallPowBST_getD (N Base : ℕ) (hN : N ≤ 16383) (d idx : ℕ) :
    (buildSmallPowBST N Base).getD d idx = if idx < N then Base ^ idx else d := by
  unfold buildSmallPowBST
  have hList : buildSmallPowList N Base =
      (List.range N).map (fun t => (t, Base ^ t)) :=
    buildSmallPowList_spec N Base hN
  rw [hList]
  have hSort : ((List.range N).map (fun t => (t, Base ^ t))).Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range
  have hLen : ((List.range N).map (fun t => (t, Base ^ t))).length ≤ 16383 := by
    simpa using hN
  rw [BST.getD_ofSorted _ hSort hLen]
  by_cases hlt : idx < N
  · simp only [hlt, ↓reduceIte]
    apply assocGetD_eq_of_mem hSort
    exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hlt, rfl⟩
  · simp only [hlt, ↓reduceIte]
    apply assocGetD_eq_default_of_forall_ne
    intro p hp
    rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
    have := List.mem_range.mp ht
    omega

/-- Pure recursive specification for base-`65536` packed sequences (`0` terminates). -/
def decodeU16 (n : ℕ) : List ℕ :=
  if n = 0 then []
  else
    let rem := n % 65536
    if rem = 0 then []
    else (rem - 1) :: decodeU16 (n / 65536)
termination_by n
decreasing_by
  have hn : 0 < n := Nat.pos_of_ne_zero ‹n ≠ 0›
  exact Nat.div_lt_self hn (by decide)

theorem decodeU16_zero : decodeU16 0 = [] := by
  rw [decodeU16]
  simp

theorem decodeU16_of_mod_zero (n : ℕ) (hr : n % 65536 = 0) : decodeU16 n = [] := by
  rw [decodeU16]
  by_cases hn : n = 0 <;> simp [hn, hr]

theorem decodeU16_step {n : ℕ} (hn : n ≠ 0) (hr : n % 65536 ≠ 0) :
    decodeU16 n = (n % 65536 - 1) :: decodeU16 (n / 65536) := by
  conv_lhs => rw [decodeU16]
  simp [hn, hr]

theorem decodeU16_lt_65536 : ∀ {n x : ℕ}, x ∈ decodeU16 n → x < 65536 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro x hx
      by_cases hn : n = 0
      · subst hn; rw [decodeU16_zero] at hx; nomatch hx
      · by_cases hr : n % 65536 = 0
        · rw [decodeU16_of_mod_zero n hr] at hx; nomatch hx
        · rw [decodeU16_step hn hr] at hx
          rcases List.mem_cons.mp hx with rfl | htail
          · have : n % 65536 < 65536 := Nat.mod_lt n (by decide)
            omega
          · exact ih (n / 65536) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) htail

def UnpackUInv (n0 : ℕ) : UnpackUState → Prop
  | .done res => res = decodeU16 n0
  | .cont n acc => acc.reverse ++ decodeU16 n = decodeU16 n0

theorem unpackUStep_inv (n0 : ℕ) (st : UnpackUState) (h : UnpackUInv n0 st) :
    UnpackUInv n0 (unpackUStep st) := by
  cases st with
  | done _ => exact h
  | cont n acc =>
      change acc.reverse ++ decodeU16 n = decodeU16 n0 at h
      unfold unpackUStep
      dsimp only
      cases hn : Nat.beq n 0
      · have hne : n ≠ 0 := (nat_beq_eq_false n 0).mp hn
        simp only [bcond_eq_ite, forceNat_eq, Bool.false_eq_true, ↓reduceIte]
        cases hrem : Nat.beq (Nat.mod n 65536) 0
        · have hr_ne : n % 65536 ≠ 0 := (nat_beq_eq_false (n % 65536) 0).mp hrem
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hdec := decodeU16_step hne hr_ne
          cases hn' : Nat.beq (Nat.div n 65536) 0
          · simp only [Bool.false_eq_true, ↓reduceIte, UnpackUInv, List.reverse_cons,
              List.append_assoc, List.singleton_append, nat_mod_eq, nat_sub_eq, nat_div_eq]
            rwa [hdec] at h
          · have hdiv0 : n / 65536 = 0 := Nat.eq_of_beq_eq_true hn'
            simp only [↓reduceIte, UnpackUInv, revList_eq, List.reverse_cons, List.append_nil,
              nat_mod_eq, nat_sub_eq]
            rw [hdec, hdiv0, decodeU16_zero] at h
            exact h
        · have hr0 : n % 65536 = 0 := Nat.eq_of_beq_eq_true hrem
          simp only [↓reduceIte, UnpackUInv, revList_eq, List.append_nil]
          rwa [decodeU16_of_mod_zero n hr0, List.append_nil] at h
      · have hn0 : n = 0 := Nat.eq_of_beq_eq_true hn
        subst hn0
        simp only [bcond_eq_ite, ↓reduceIte, UnpackUInv, revList_eq, List.append_nil]
        rwa [decodeU16_zero, List.append_nil] at h

theorem runUnpackU_inv (n0 : ℕ) :
    ∀ (t : BLoop) (st : UnpackUState), UnpackUInv n0 st → UnpackUInv n0 (runUnpackU t st)
  | .leaf, st, h => unpackUStep_inv n0 st h
  | .node l r, st, h => by
      rw [runUnpackU_node]
      have hl := runUnpackU_inv n0 l st h
      cases hrl : runUnpackU l st with
      | done _ =>
          rw [hrl] at hl
          exact hl
      | cont n acc =>
          rw [hrl] at hl
          exact runUnpackU_inv n0 r (.cont n acc) hl

private theorem unpackU16_run_spec (t : BLoop) (n0 : ℕ) {res : List ℕ}
    (h : (match runUnpackU t (.cont n0 []) with | .done r => some r | .cont _ _ => none) = some res) :
    res = decodeU16 n0 := by
  have hinv := runUnpackU_inv n0 t (.cont n0 []) (by simp [UnpackUInv])
  cases hrun : runUnpackU t (.cont n0 []) with
  | done r =>
      rw [hrun] at h hinv
      injection h with hEq
      rw [← hEq]
      exact hinv
  | cont _ _ =>
      rw [hrun] at h
      simp at h

theorem unpackU16With_eq_some {t : BLoop} {n0 : ℕ} {res : List ℕ}
    (h : unpackU16With t n0 = some res) :
    res = decodeU16 n0 := by
  unfold unpackU16With at h
  cases hrun : runUnpackU t (.cont n0 []) with
  | done r =>
      rw [hrun] at h
      simp only [seqList_eq] at h
      exact unpackU16_run_spec t n0 (by rw [hrun]; exact h)
  | cont _ _ =>
      rw [hrun] at h
      simp at h

theorem unpackU16Opt_eq_some {n0 : ℕ} {res : List ℕ} (h : unpackU16Opt n0 = some res) :
    res = decodeU16 n0 :=
  unpackU16With_eq_some h

theorem testBit_eq_div_pow_mod :
    ∀ (i mask : ℕ), Nat.testBit mask i = Nat.beq ((mask / 2 ^ i) % 2) 1
  | 0, mask => by
      rw [Nat.testBit_zero, pow_zero, Nat.div_one]
      cases h : mask % 2 with
      | zero => simp
      | succ k =>
          have hlt : mask % 2 < 2 := Nat.mod_lt _ (by decide)
          have hk0 : k = 0 := by omega
          subst hk0
          rfl
  | i + 1, mask => by
      rw [Nat.testBit_succ, testBit_eq_div_pow_mod i (mask / 2), Nat.div_div_eq_div_mul,
          show 2 * 2 ^ i = 2 ^ (i + 1) by ring]

theorem sepBitFast_eq_sepBit_of_pow (sepByA : BST (BST ℕ)) (p2BST : BST ℕ)
    (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off) (u v : ℕ) :
    sepBitFast sepByA p2BST u v = sepBit sepByA u v := by
  unfold sepBitFast sepBit
  congr 1
  have hlt : v % 256 < 256 := Nat.mod_lt v (by decide)
  change Nat.beq (((sepByA.getD .empty u).getD 0 (v / 256) / p2BST.getD 1 (v % 256)) % 2) 1 =
    Nat.testBit ((sepByA.getD .empty u).getD 0 (v / 256)) (v % 256)
  rw [hp2 (v % 256) hlt, testBit_eq_div_pow_mod]

theorem sepBitWithUPow_eq_sepBitFast (sepByA : BST (BST ℕ)) (p2BST : BST ℕ) (v u : ℕ) :
    sepBitWithUPow sepByA v u (u / 256) (p2BST.getD 1 (u % 256)) =
      sepBitFast sepByA p2BST v u := rfl

theorem pow256BST_spec (off : ℕ) (hlt : off < 256) :
    pow256BST.getD 1 off = 2 ^ off := by
  unfold pow256BST
  rw [buildSmallPowBST_getD 256 2 (by decide) 1 off]
  simp [hlt]

theorem sepBitFast_eq_sepBit (sepByA : BST (BST ℕ)) (u v : ℕ) :
    sepBitFast sepByA pow256BST u v = sepBit sepByA u v :=
  sepBitFast_eq_sepBit_of_pow sepByA _ pow256BST_spec u v

theorem capRangeEnd_eq_min (hi lo cnt : ℕ) : capRangeEnd hi lo cnt = min hi (lo + cnt) := by
  unfold capRangeEnd
  dsimp only
  cases hle : Nat.ble hi (Nat.add lo cnt)
  · have hgt : lo + cnt < hi := (nat_ble_eq_false hi (lo + cnt)).mp hle
    simp [Nat.min_eq_right (Nat.le_of_lt hgt)]
  · have hle' : hi ≤ lo + cnt := Nat.le_of_ble_eq_true hle
    simp [Nat.min_eq_left hle']

private def BandBitProp (nG u band : ℕ) (upperVs : List ℕ) (sepByA : BST (BST ℕ)) (j : ℕ) : Prop :=
  let v := band * 256 + j
  v < nG ∧ u ≠ v ∧ (u < v → v ∈ upperVs) ∧ (v < u → sepBit sepByA v u = true)

private def BandBitInv (nG u band mask0 : ℕ) (upperVs : List ℕ) (sepByA : BST (BST ℕ)) :
    BandBitState → Prop
  | .ok remUpper =>
      (∀ x ∈ remUpper, x ∈ upperVs) ∧
      ∀ j < 256, Nat.testBit mask0 j = true → BandBitProp nG u band upperVs sepByA j
  | .fail => True
  | .cont curOff remMask remUpper =>
      (∀ x ∈ remUpper, x ∈ upperVs) ∧
      curOff ≤ 256 ∧
      remMask = mask0 / 2 ^ curOff ∧
      ∀ j < curOff, Nat.testBit mask0 j = true → BandBitProp nG u band upperVs sepByA j

private theorem bandBitStep_inv {nG u band mask0 : ℕ} {upperVs : List ℕ} {sepByA : BST (BST ℕ)}
    {p2BST : BST ℕ} (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off)
    (st : BandBitState) (hInv : BandBitInv nG u band mask0 upperVs sepByA st) :
    BandBitInv nG u band mask0 upperVs sepByA
      (bandBitStep nG u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA st) := by
  cases st with
  | ok _ => exact hInv
  | fail => trivial
  | cont curOff remMask remUpper =>
      rcases hInv with ⟨hSub, hLe256, hMask, hPrev⟩
      unfold bandBitStep
      simp only [bcond_eq_ite, forceNat_eq,
        nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, sepBitWithUPow_eq_sepBitFast]
      cases hrem0 : Nat.beq remMask 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h256 : Nat.ble 256 curOff
        · have hlt256 : curOff < 256 := (nat_ble_eq_false 256 curOff).mp h256
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hNxtMask : remMask / 2 = mask0 / 2 ^ (curOff + 1) := by
            rw [hMask, Nat.div_div_eq_div_mul, ← pow_succ]
          cases hmod0 : Nat.beq (remMask % 2) 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            let v := band * 256 + curOff
            cases hbound : Bool.or (Bool.not (Nat.ble (v + 1) nG)) (Nat.beq u v)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_ble_eq_true,
                nat_beq_eq_false] at hbound
              cases hle_uv : Nat.ble (u + 1) v
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases hSep : sepBitFast sepByA p2BST v u
                · trivial
                · simp only [↓reduceIte, BandBitInv]
                  refine ⟨hSub, by omega, hNxtMask, fun j hj hbit => ?_⟩
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | rfl
                  · exact hPrev j hjLt hbit
                  · dsimp only [BandBitProp]
                    have hNotLt : ¬ u < band * 256 + j := by
                      have := (nat_ble_eq_false (u + 1) (band * 256 + j)).mp hle_uv
                      omega
                    refine ⟨hbound.1, hbound.2, fun huv => False.elim (hNotLt huv), fun _ => ?_⟩
                    rwa [sepBitFast_eq_sepBit_of_pow sepByA p2BST hp2] at hSep
              · simp only [↓reduceIte]
                cases hMatch : matchAndAdvanceUpper v remUpper with
                | none => trivial
                | some remUpper' =>
                    rcases matchAndAdvanceUpper_spec hMatch with ⟨hvMem, hSub'⟩
                    simp only [BandBitInv]
                    refine ⟨fun x hx => hSub x (hSub' x hx), by omega, hNxtMask, fun j hj hbit => ?_⟩
                    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | rfl
                    · exact hPrev j hjLt hbit
                    · dsimp only [BandBitProp]
                      have huv : u < band * 256 + j := Nat.le_of_ble_eq_true hle_uv
                      exact ⟨hbound.1, hbound.2, fun _ => hSub v hvMem, fun hvu => by omega⟩
            · simp only [↓reduceIte]; trivial
          · simp only [↓reduceIte, BandBitInv]
            have hremMod0 : remMask % 2 = 0 := Nat.eq_of_beq_eq_true hmod0
            refine ⟨hSub, by omega, hNxtMask, fun j hj hbit => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | rfl
            · exact hPrev j hjLt hbit
            · rw [testBit_eq_div_pow_mod, ← hMask, hremMod0] at hbit
              simp at hbit
        · simp [BandBitInv]
      · simp only [↓reduceIte, BandBitInv]
        have hr0 : remMask = 0 := Nat.eq_of_beq_eq_true hrem0
        refine ⟨hSub, fun j hj hbit => ?_⟩
        by_cases hjLt : j < curOff
        · exact hPrev j hjLt hbit
        · have hjGe : curOff ≤ j := Nat.le_of_not_lt hjLt
          have hdiv : mask0 / 2 ^ j = (mask0 / 2 ^ curOff) / 2 ^ (j - curOff) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hjGe]
          rw [testBit_eq_div_pow_mod, hdiv, ← hMask, hr0, Nat.zero_div] at hbit
          simp at hbit

private theorem runBandBits_inv {nG u band mask0 : ℕ} {upperVs : List ℕ} {sepByA : BST (BST ℕ)}
    {p2BST : BST ℕ} (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off) :
    ∀ (t : BLoop) (st : BandBitState),
      BandBitInv nG u band mask0 upperVs sepByA st →
      BandBitInv nG u band mask0 upperVs sepByA
        (runBandBits (bandBitStep nG u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA) t st)
  | .leaf, st, h => bandBitStep_inv hp2 st h
  | .node l r, st, h => by
      rw [runBandBits_node]
      have hl := runBandBits_inv hp2 l st h
      cases hrl : runBandBits (bandBitStep nG u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA) l st with
      | ok _ => rw [hrl] at hl; exact hl
      | fail => trivial
      | cont off rem remU => rw [hrl] at hl; exact runBandBits_inv hp2 r (.cont off rem remU) hl

theorem checkBandBits_sound {nG u band : ℕ} {upperVs remUpper remUpper' : List ℕ}
    {sepByA : BST (BST ℕ)} {p2BST : BST ℕ} (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off)
    (hSub : ∀ x ∈ remUpper, x ∈ upperVs)
    {mask0 : ℕ}
    (hchk : checkBandBits nG u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band remUpper sepByA mask0 = some remUpper') :
    (∀ x ∈ remUpper', x ∈ upperVs) ∧
    ∀ off < 256, Nat.testBit mask0 off = true →
      let v := band * 256 + off
      v < nG ∧ u ≠ v ∧ (u < v → v ∈ upperVs) ∧ (v < u → sepBit sepByA v u = true) := by
  unfold checkBandBits at hchk
  have hInit : BandBitInv nG u band mask0 upperVs sepByA (.cont 0 mask0 remUpper) :=
    ⟨hSub, by decide, by simp, fun _ hj _ => nomatch hj⟩
  have hInv := runBandBits_inv hp2 bLoop9 (.cont 0 mask0 remUpper) hInit
  cases hrun : runBandBits (bandBitStep nG u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA)
      bLoop9 (.cont 0 mask0 remUpper) with
  | ok remOut =>
      rw [hrun] at hInv hchk
      simp only [BandBitState.toOption, Option.some.injEq] at hchk
      subst hchk
      exact hInv
  | fail => rw [hrun] at hchk; simp [BandBitState.toOption] at hchk
  | cont _ _ _ => rw [hrun] at hchk; simp [BandBitState.toOption] at hchk

theorem checkBandsForU_sound {nG u : ℕ} {upperVs : List ℕ} {sepByA : BST (BST ℕ)}
    {p2BST : BST ℕ} (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off) :
    ∀ {bandList : List (ℕ × ℕ)} {remUpper : List ℕ} {band bMask off : ℕ},
      (∀ x ∈ remUpper, x ∈ upperVs) →
      checkBandsForU nG u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) sepByA bandList remUpper = true →
      (band, bMask) ∈ bandList →
      off < 256 →
      Nat.testBit bMask off = true →
      let v := band * 256 + off
      v < nG ∧ u ≠ v ∧ (u < v → v ∈ upperVs) ∧ (v < u → sepBit sepByA v u = true)
  | [], _, _, _, _, _, _, hmem, _, _ => nomatch hmem
  | (b0, m0) :: _, remUpper, band, bMask, off, hSub, hchk, hmem, hoff, hbit => by
      rw [checkBandsForU_cons] at hchk
      cases h0 : checkBandBits nG u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) b0 remUpper sepByA m0 with
      | none => rw [h0] at hchk; simp at hchk
      | some remUpper' =>
          rw [h0] at hchk
          rcases checkBandBits_sound hp2 hSub h0 with ⟨hSub', hBits0⟩
          rcases List.mem_cons.mp hmem with hEq | hTail
          · cases hEq
            exact hBits0 off hoff hbit
          · exact checkBandsForU_sound hp2 hSub' hchk hTail hoff hbit

/-- Single-row property certified by `symmRangeStep` at `u`. -/
def SymmRowOK (nG : ℕ) (sepUpperPacked : BST ℕ) (sepByA : BST (BST ℕ)) (u : ℕ) : Prop :=
  (∀ x ∈ decodeU16 (sepUpperPacked.getD 0 u), u < x ∧ x < nG) ∧
  (decodeU16 (sepUpperPacked.getD 0 u)).Pairwise (· < ·) ∧
  ∀ v : ℕ, sepBit sepByA u v = true →
    v < nG ∧ u ≠ v ∧
    (u < v → v ∈ decodeU16 (sepUpperPacked.getD 0 u)) ∧
    (v < u → sepBit sepByA v u = true)

private def SymmRangeInv (nG uLo uEnd : ℕ) (sepUpperPacked : BST ℕ) (sepByA : BST (BST ℕ)) :
    SymmRangeState → Prop
  | .ok => ∀ u, uLo ≤ u → u < uEnd → SymmRowOK nG sepUpperPacked sepByA u
  | .fail => True
  | .cont cur => uLo ≤ cur ∧ ∀ u, uLo ≤ u → u < min cur uEnd → SymmRowOK nG sepUpperPacked sepByA u

private theorem symmRangeStep_inv (nG uLo uEnd : ℕ) (sepUpperPacked : BST ℕ)
    (sepByA : BST (BST ℕ)) (p2BST : BST ℕ) (hp2Spec : ∀ off < 256, p2BST.getD 1 off = 2 ^ off)
    (st : SymmRangeState) (hst : SymmRangeInv nG uLo uEnd sepUpperPacked sepByA st) :
    SymmRangeInv nG uLo uEnd sepUpperPacked sepByA
      (symmRangeStep nG uEnd sepUpperPacked sepByA p2BST st) := by
  cases st with
  | ok => exact hst
  | fail => trivial
  | cont cur =>
      rcases hst with ⟨hLo, hPrev⟩
      unfold symmRangeStep
      simp only [bcond_eq_ite, forceNat_eq]
      cases hDone : Nat.ble uEnd cur
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hltEnd : cur < uEnd := (nat_ble_eq_false uEnd cur).mp hDone
        cases hUnp : unpackU16Opt (sepUpperPacked.getD 0 cur) with
        | none => trivial
        | some upperVs =>
            simp only []
            cases hAsc : Bool.not (Bool.and (isStrictAsc upperVs (Nat.add cur 1)) (allLtBound nG upperVs))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.not_eq_false', Bool.and_eq_true] at hAsc
              cases hEnt : bstEntries (mkDepth 8) (sepByA.getD .empty cur) [] with
              | none => trivial
              | some bandList =>
                  simp only []
                  cases hBands : checkBandsForU nG cur (Nat.div cur 256) (p2BST.getD 1 (Nat.mod cur 256))
                      sepByA bandList upperVs
                  · trivial
                  · simp only [↓reduceIte, SymmRangeInv, nat_add_eq]
                    have hDecEq : upperVs = decodeU16 (sepUpperPacked.getD 0 cur) :=
                      unpackU16Opt_eq_some hUnp
                    rcases isStrictAsc_spec hAsc.1 with ⟨hGtCur, hPairwise⟩
                    have hLtNG := allLtBound_spec hAsc.2
                    have hCurOK : SymmRowOK nG sepUpperPacked sepByA cur := by
                      unfold SymmRowOK
                      rw [← hDecEq]
                      refine ⟨fun x hx => ⟨hGtCur x hx, hLtNG x hx⟩, hPairwise, fun v hsep => ?_⟩
                      unfold sepBit at hsep
                      simp only [Bool.and_eq_true, nat_div_eq, nat_mod_eq] at hsep
                      let band := v / 256
                      let off := v % 256
                      let bMask := (sepByA.getD .empty cur).getD 0 band
                      have hMaskNe0 : bMask ≠ 0 := by
                        intro hm0
                        have hfalse : Nat.testBit bMask off = false := by simp [hm0]
                        have hBit : Nat.testBit bMask off = true := hsep.2
                        rw [hfalse] at hBit; simp at hBit
                      rcases (bstEntries_complete _ _ _ _ hEnt).2 band with hm0 | hInList
                      · exact False.elim (hMaskNe0 hm0)
                      · have hoff : off < 256 := Nat.mod_lt v (by decide)
                        have hvEq : band * 256 + off = v := by dsimp [band, off]; omega
                        have hRes := checkBandsForU_sound hp2Spec (fun _ hx => hx) hBands hInList hoff hsep.2
                        simpa [hvEq] using hRes
                    refine ⟨by omega, fun u hu1 hu2 => ?_⟩
                    have huLe : u ≤ cur := by omega
                    rcases Nat.eq_or_lt_of_le huLe with rfl | huLt
                    · exact hCurOK
                    · exact hPrev u hu1 (lt_min huLt (by omega))
            · trivial
      · simp only [↓reduceIte, SymmRangeInv]
        have hge : uEnd ≤ cur := Nat.le_of_ble_eq_true hDone
        intro u hu1 hu2
        exact hPrev u hu1 (lt_min (lt_of_lt_of_le hu2 hge) hu2)

private theorem symmRange_extract {nG uLo uEnd : ℕ} {sepUpperPacked : BST ℕ}
    {sepByA : BST (BST ℕ)} {st : SymmRangeState}
    (hInv : SymmRangeInv nG uLo uEnd sepUpperPacked sepByA st) (hOk : st.isOk = true) :
    ∀ u, uLo ≤ u → u < uEnd → SymmRowOK nG sepUpperPacked sepByA u := by
  cases st with
  | ok => exact hInv
  | fail => simp [SymmRangeState.isOk] at hOk
  | cont _ => simp [SymmRangeState.isOk] at hOk

theorem checkBandsMatchUpperRange_sound {nG uLo uCnt : ℕ}
    {sepUpperPacked : BST ℕ} {sepByA : BST (BST ℕ)}
    (h : checkBandsMatchUpperRange nG uLo uCnt sepUpperPacked sepByA = true) :
    ∀ u, uLo ≤ u → u < min nG (uLo + uCnt) → SymmRowOK nG sepUpperPacked sepByA u := by
  unfold checkBandsMatchUpperRange at *
  simp only [seqBST_eq] at *
  rw [← capRangeEnd_eq_min nG uLo uCnt]
  exact iterateBLoop_of_isOk SymmRangeState.isOk
    (SymmRangeInv nG uLo (capRangeEnd nG uLo uCnt) sepUpperPacked sepByA)
    bLoop12 (.cont uLo) h
    ⟨le_refl _, fun u hu1 hu2 => by omega⟩
    (symmRangeStep_inv nG uLo (capRangeEnd nG uLo uCnt) sepUpperPacked sepByA pow256BST pow256BST_spec)
    (fun _ hInv hOk => symmRange_extract hInv hOk)

/-! ### Fast Lower-Triangular Symmetry Checker Soundness (`checkLowerSymmRange`) -/

private def LowerBitInv (u band mask0 : ℕ) (sepByA : BST (BST ℕ)) : LowerBitState → Prop
  | .ok => ∀ j < 256, band * 256 + j < u → Nat.testBit mask0 j = true →
      sepBit sepByA (band * 256 + j) u = true
  | .fail => True
  | .cont curOff remMask =>
      remMask = mask0 / 2 ^ curOff ∧
      ∀ j < curOff, j < 256 → band * 256 + j < u → Nat.testBit mask0 j = true →
        sepBit sepByA (band * 256 + j) u = true

private theorem lowerBitStep_inv {u band mask0 : ℕ} {sepByA : BST (BST ℕ)} {p2BST : BST ℕ}
    (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off)
    (st : LowerBitState) (hInv : LowerBitInv u band mask0 sepByA st) :
    LowerBitInv u band mask0 sepByA
      (lowerBitStep u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA st) := by
  cases st with
  | ok => exact hInv
  | fail => trivial
  | cont curOff remMask =>
      rcases hInv with ⟨hMask, hPrev⟩
      unfold lowerBitStep
      simp only [bcond_eq_ite, forceNat_eq, nat_div_eq, nat_mod_eq, sepBitWithUPow_eq_sepBitFast]
      cases hStop1 : Bool.or (Nat.beq remMask 0) (Nat.ble 256 curOff)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff, nat_beq_eq_false, nat_ble_eq_false] at hStop1
        rcases hStop1 with ⟨_, hlt256⟩
        cases hStopU : Nat.ble u (Nat.add (Nat.mul band 256) curOff)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hltU : band * 256 + curOff < u :=
            (nat_ble_eq_false u (band * 256 + curOff)).mp hStopU
          have hNxtMask : Nat.div remMask 2 = mask0 / 2 ^ (curOff + 1) := by
            rw [nat_div_eq, hMask, Nat.div_div_eq_div_mul, ← pow_succ]
          cases hmod0 : Nat.beq (Nat.mod remMask 2) 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hSep : sepBitFast sepByA p2BST (Nat.add (Nat.mul band 256) curOff) u
            · trivial
            · simp only [↓reduceIte, LowerBitInv, nat_add_eq]
              refine ⟨hNxtMask, fun j hj hj256 hjU hbit => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | rfl
              · exact hPrev j hjLt hj256 hjU hbit
              · rw [sepBitFast_eq_sepBit_of_pow sepByA p2BST hp2] at hSep
                simpa [nat_add_eq, nat_mul_eq] using hSep
          · simp only [↓reduceIte, LowerBitInv, nat_add_eq]
            have hremMod0 : remMask % 2 = 0 := Nat.eq_of_beq_eq_true hmod0
            refine ⟨hNxtMask, fun j hj hj256 hjU hbit => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | rfl
            · exact hPrev j hjLt hj256 hjU hbit
            · rw [testBit_eq_div_pow_mod, ← hMask, hremMod0] at hbit
              simp at hbit
        · simp only [↓reduceIte, LowerBitInv]
          have hgeU : u ≤ band * 256 + curOff := Nat.le_of_ble_eq_true hStopU
          intro j hj256 hjU hbit
          have hjLt : j < curOff := by omega
          exact hPrev j hjLt hj256 hjU hbit
      · simp only [↓reduceIte, LowerBitInv]
        simp only [Bool.or_eq_true, nat_beq_eq_true, nat_ble_eq_true] at hStop1
        intro j hj256 hjU hbit
        rcases hStop1 with hr0 | hge256
        · by_cases hjLt : j < curOff
          · exact hPrev j hjLt hj256 hjU hbit
          · have hjGe : curOff ≤ j := Nat.le_of_not_lt hjLt
            have hdiv : mask0 / 2 ^ j = (mask0 / 2 ^ curOff) / 2 ^ (j - curOff) := by
              rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hjGe]
            rw [testBit_eq_div_pow_mod, hdiv, ← hMask, hr0, Nat.zero_div] at hbit
            simp at hbit
        · exact hPrev j (lt_of_lt_of_le hj256 hge256) hj256 hjU hbit

private theorem runLowerBits_inv {u band mask0 : ℕ} {sepByA : BST (BST ℕ)} {p2BST : BST ℕ}
    (hp2 : ∀ off < 256, p2BST.getD 1 off = 2 ^ off) :
    ∀ (t : BLoop) (st : LowerBitState),
      LowerBitInv u band mask0 sepByA st →
      LowerBitInv u band mask0 sepByA
        (runLowerBits (lowerBitStep u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA) t st)
  | .leaf, st, h => lowerBitStep_inv hp2 st h
  | .node l r, st, h => by
      rw [runLowerBits_node]
      have hl := runLowerBits_inv hp2 l st h
      cases hrl : runLowerBits (lowerBitStep u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA) l st with
      | ok => rw [hrl] at hl; exact hl
      | fail => trivial
      | cont off rem => rw [hrl] at hl; exact runLowerBits_inv hp2 r (.cont off rem) hl

theorem checkLowerBandBits_sound {u band mask0 off : ℕ} {sepByA : BST (BST ℕ)} {p2BST : BST ℕ}
    (hp2 : ∀ i < 256, p2BST.getD 1 i = 2 ^ i)
    (hoff : off < 256) (hvu : band * 256 + off < u)
    (hchk : checkLowerBandBits u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA mask0 = true)
    (hbit : Nat.testBit mask0 off = true) :
    sepBit sepByA (band * 256 + off) u = true := by
  unfold checkLowerBandBits at hchk
  have hBandLt : Nat.ble u (Nat.mul band 256) = false :=
    (nat_ble_eq_false u (band * 256)).mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hvu)
  rw [hBandLt] at hchk
  dsimp only [bcond] at hchk
  have hInit : LowerBitInv u band mask0 sepByA (.cont 0 mask0) :=
    ⟨by simp, fun _ hj => nomatch hj⟩
  have hInv := runLowerBits_inv hp2 bLoop9 (.cont 0 mask0) hInit
  cases hrun : runLowerBits (lowerBitStep u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) band sepByA)
      bLoop9 (.cont 0 mask0) with
  | ok =>
      rw [hrun] at hInv
      exact hInv off hoff hvu hbit
  | fail => rw [hrun] at hchk; simp [LowerBitState.isOk] at hchk
  | cont _ _ => rw [hrun] at hchk; simp [LowerBitState.isOk] at hchk

theorem checkLowerBandsForU_sound {u : ℕ} {sepByA : BST (BST ℕ)} {p2BST : BST ℕ}
    (hp2 : ∀ i < 256, p2BST.getD 1 i = 2 ^ i) :
    ∀ {bandList : List (ℕ × ℕ)} {band bMask off : ℕ},
      checkLowerBandsForU u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) sepByA bandList = true →
      (band, bMask) ∈ bandList →
      off < 256 →
      band * 256 + off < u →
      Nat.testBit bMask off = true →
      sepBit sepByA (band * 256 + off) u = true
  | [], _, _, _, _, hmem, _, _, _ => nomatch hmem
  | (b0, m0) :: _, band, bMask, off, hchk, hmem, hoff, hvu, hbit => by
      rw [checkLowerBandsForU_cons] at hchk
      cases h0 : checkLowerBandBits u (Nat.div u 256) (p2BST.getD 1 (Nat.mod u 256)) b0 sepByA m0
      · rw [h0] at hchk; simp at hchk
      · rw [h0] at hchk
        simp only [bcond_eq_ite, ↓reduceIte] at hchk
        rcases List.mem_cons.mp hmem with hEq | hTail
        · cases hEq
          exact checkLowerBandBits_sound hp2 hoff hvu h0 hbit
        · exact checkLowerBandsForU_sound hp2 hchk hTail hoff hvu hbit

def LowerSymmRowOK (sepByA : BST (BST ℕ)) (u : ℕ) : Prop :=
  ∀ v < u, sepBit sepByA u v = true → sepBit sepByA v u = true

private def LowerSymmRangeInv (uLo uEnd : ℕ) (sepByA : BST (BST ℕ)) : SymmRangeState → Prop
  | .ok => ∀ u, uLo ≤ u → u < uEnd → LowerSymmRowOK sepByA u
  | .fail => True
  | .cont cur => uLo ≤ cur ∧ ∀ u, uLo ≤ u → u < min cur uEnd → LowerSymmRowOK sepByA u

private theorem lowerSymmStep_inv (uLo uEnd : ℕ) (sepByA : BST (BST ℕ))
    (p2BST : BST ℕ) (hp2Spec : ∀ off < 256, p2BST.getD 1 off = 2 ^ off)
    (st : SymmRangeState) (hst : LowerSymmRangeInv uLo uEnd sepByA st) :
    LowerSymmRangeInv uLo uEnd sepByA (lowerSymmStep uEnd sepByA p2BST st) := by
  cases st with
  | ok => exact hst
  | fail => trivial
  | cont cur =>
      rcases hst with ⟨hLo, hPrev⟩
      unfold lowerSymmStep
      simp only [bcond_eq_ite, forceNat_eq]
      cases hDone : Nat.ble uEnd cur
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hltEnd : cur < uEnd := (nat_ble_eq_false uEnd cur).mp hDone
        cases hEnt : bstEntries (mkDepth 8) (sepByA.getD .empty cur) [] with
        | none => trivial
        | some bandList =>
            simp only []
            cases hBands : checkLowerBandsForU cur (Nat.div cur 256) (p2BST.getD 1 (Nat.mod cur 256))
                sepByA bandList
            · trivial
            · simp only [↓reduceIte, LowerSymmRangeInv, nat_add_eq]
              have hCurOK : LowerSymmRowOK sepByA cur := by
                intro v hvu hsep
                unfold sepBit at hsep
                simp only [Bool.and_eq_true, nat_div_eq, nat_mod_eq] at hsep
                let band := v / 256
                let off := v % 256
                let bMask := (sepByA.getD .empty cur).getD 0 band
                have hMaskNe0 : bMask ≠ 0 := by
                  intro hm0
                  have hfalse : Nat.testBit bMask off = false := by simp [hm0]
                  have hBit : Nat.testBit bMask off = true := hsep.2
                  rw [hfalse] at hBit; simp at hBit
                rcases (bstEntries_complete _ _ _ _ hEnt).2 band with hm0 | hInList
                · exact False.elim (hMaskNe0 hm0)
                · have hoff : off < 256 := Nat.mod_lt v (by decide)
                  have hvEq : band * 256 + off = v := by dsimp [band, off]; omega
                  have hvu' : band * 256 + off < cur := by rw [hvEq]; exact hvu
                  have hRes := checkLowerBandsForU_sound hp2Spec hBands hInList hoff hvu' hsep.2
                  rwa [hvEq] at hRes
              refine ⟨by omega, fun u hu1 hu2 => ?_⟩
              have huLe : u ≤ cur := by omega
              rcases Nat.eq_or_lt_of_le huLe with rfl | huLt
              · exact hCurOK
              · exact hPrev u hu1 (lt_min huLt (by omega))
      · simp only [↓reduceIte, LowerSymmRangeInv]
        have hge : uEnd ≤ cur := Nat.le_of_ble_eq_true hDone
        intro u hu1 hu2
        exact hPrev u hu1 (lt_min (lt_of_lt_of_le hu2 hge) hu2)

theorem checkLowerSymmRange_sound {nG uLo uCnt : ℕ} {sepByA : BST (BST ℕ)}
    (h : checkLowerSymmRange nG uLo uCnt sepByA = true) :
    ∀ u, uLo ≤ u → u < min nG (uLo + uCnt) → LowerSymmRowOK sepByA u := by
  unfold checkLowerSymmRange at h
  simp only [seqBST_eq] at h
  rw [← capRangeEnd_eq_min nG uLo uCnt]
  exact iterateBLoop_of_isOk SymmRangeState.isOk
    (LowerSymmRangeInv uLo (capRangeEnd nG uLo uCnt) sepByA)
    bLoop13 (.cont uLo) h
    ⟨le_refl _, fun u hu1 hu2 => by omega⟩
    (lowerSymmStep_inv uLo (capRangeEnd nG uLo uCnt) sepByA pow256BST pow256BST_spec)
    (fun st hInv hOk => by
      cases st with
      | ok => exact hInv
      | fail => simp [SymmRangeState.isOk] at hOk
      | cont _ => simp [SymmRangeState.isOk] at hOk)

theorem checkRangeCovers_sound {nG : ℕ} {Q : ℕ → Prop} :
    ∀ (cur : ℕ) (chunks : List (ℕ × ℕ)),
      checkRangeCovers nG cur chunks = true →
      (∀ u < min nG cur, Q u) →
      (∀ p ∈ chunks, ∀ u, p.1 ≤ u → u < min nG (p.1 + p.2) → Q u) →
      ∀ u < nG, Q u
  | cur, [], hcov, hcur, _ => by
      unfold checkRangeCovers at hcov
      have hge : nG ≤ cur := Nat.le_of_ble_eq_true hcov
      intro u hu
      exact hcur u (lt_min hu (lt_of_lt_of_le hu hge))
  | cur, (uLo, uCnt) :: rest, hcov, hcur, hchunks => by
      unfold checkRangeCovers at hcov
      cases hle : Nat.ble uLo cur
      · rw [hle] at hcov; simp at hcov
      · rw [hle] at hcov
        simp only [↓reduceIte] at hcov
        have huLo : uLo ≤ cur := Nat.le_of_ble_eq_true hle
        let cur' := if Nat.ble cur (Nat.add uLo uCnt) then Nat.add uLo uCnt else cur
        refine checkRangeCovers_sound cur' rest hcov (fun u hu => ?_)
          (fun p hp => hchunks p (List.Mem.tail _ hp))
        by_cases hltCur : u < cur
        · exact hcur u (lt_min (lt_of_lt_of_le hu (min_le_left _ _)) hltCur)
        · have hgeCur : cur ≤ u := Nat.le_of_not_lt hltCur
          by_cases hbleP : cur ≤ uLo + uCnt
          · have hbleT : Nat.ble cur (Nat.add uLo uCnt) = true := Nat.ble_eq.mpr hbleP
            have hcurEq : cur' = uLo + uCnt := by simp [cur', hbleP]
            rw [hcurEq] at hu
            exact hchunks (uLo, uCnt) (List.Mem.head _) u (le_trans huLo hgeCur) hu
          · have hcurEq : cur' = cur := by simp [cur', hbleP]
            rw [hcurEq] at hu
            have : u < cur := lt_of_lt_of_le hu (min_le_right _ _)
            omega

/-- Soundness predicate for `sepRPacked`: every `b < nR` unpacks to a duplicate-free list of
indices `b1 < nR` satisfying `sepBit sepRByA b b1 = true`. -/
def RPackedSoundProp (nR : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ)) : Prop :=
  ∀ b < nR,
    (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
    ∀ b1 ∈ decodeU16 (sepRPacked.getD 0 b), b1 < nR ∧ sepBit sepRByA b b1 = true

private def CheckRPackedInv (nR : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ)) :
    CheckRPackedState → Prop
  | .ok => RPackedSoundProp nR sepRPacked sepRByA
  | .fail => True
  | .cont cur => ∀ b < min cur nR,
      (decodeU16 (sepRPacked.getD 0 b)).Nodup ∧
      ∀ b1 ∈ decodeU16 (sepRPacked.getD 0 b), b1 < nR ∧ sepBit sepRByA b b1 = true

private theorem checkRPackedStep_inv (nR : ℕ) (sepRPacked : BST ℕ) (sepRByA : BST (BST ℕ))
    (p2BST : BST ℕ) (hp2Spec : ∀ off < 256, p2BST.getD 1 off = 2 ^ off)
    (st : CheckRPackedState) (hst : CheckRPackedInv nR sepRPacked sepRByA st) :
    CheckRPackedInv nR sepRPacked sepRByA (checkRPackedStep nR sepRPacked sepRByA p2BST st) := by
  cases st with
  | ok => exact hst
  | fail => trivial
  | cont cur =>
      unfold checkRPackedStep
      dsimp only
      cases hDone : Nat.ble nR cur
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hltNR : cur < nR := (nat_ble_eq_false nR cur).mp hDone
        cases hUnp : unpackU16Opt (sepRPacked.getD 0 cur) with
        | none => trivial
        | some bs =>
            simp only []
            cases hAsc : Bool.not (Bool.and (isStrictAsc bs 0) (allLtBound nR bs))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.not_eq_false', Bool.and_eq_true] at hAsc
              have hAllSep_lem : ∀ ls : List ℕ,
                  checkRPackedStep.allSep sepRByA p2BST cur ls = true →
                  ∀ b1 ∈ ls, sepBit sepRByA cur b1 = true := by
                intro ls hls b1 hb1
                induction ls with
                | nil => nomatch hb1
                | cons hd tl ih =>
                    unfold checkRPackedStep.allSep at hls
                    cases hhd : sepBitFast sepRByA p2BST cur hd
                    · rw [hhd] at hls; simp at hls
                    · rw [hhd] at hls
                      simp only [↓reduceIte] at hls
                      rcases List.mem_cons.mp hb1 with rfl | htl
                      · rwa [sepBitFast_eq_sepBit_of_pow sepRByA p2BST hp2Spec] at hhd
                      · exact ih hls htl
              cases hSep : checkRPackedStep.allSep sepRByA p2BST cur bs
              · trivial
              · simp only [↓reduceIte, CheckRPackedInv, nat_add_eq]
                have hDec : bs = decodeU16 (sepRPacked.getD 0 cur) := unpackU16Opt_eq_some hUnp
                have hNodup : bs.Nodup :=
                  ((isStrictAsc_spec hAsc.1).2).imp fun hxy => Nat.ne_of_lt hxy
                have hLt := allLtBound_spec hAsc.2
                have hSepOk := hAllSep_lem bs hSep
                intro b hb
                have hbLe : b ≤ cur := by omega
                rcases Nat.eq_or_lt_of_le hbLe with rfl | hbLt
                · rw [← hDec]
                  exact ⟨hNodup, fun b1 hb1 => ⟨hLt b1 hb1, hSepOk b1 hb1⟩⟩
                · exact hst b (lt_min hbLt (by omega))
            · trivial
      · simp only [↓reduceIte, CheckRPackedInv]
        have hge : nR ≤ cur := Nat.le_of_ble_eq_true hDone
        intro b hb
        exact hst b (lt_min (lt_of_lt_of_le hb hge) hb)

private theorem checkRPacked_extract {nR : ℕ} {sepRPacked : BST ℕ} {sepRByA : BST (BST ℕ)}
    {st : CheckRPackedState}
    (hInv : CheckRPackedInv nR sepRPacked sepRByA st) (hOk : st.isOk = true) :
    RPackedSoundProp nR sepRPacked sepRByA := by
  cases st with
  | ok => exact hInv
  | fail => simp [CheckRPackedState.isOk] at hOk
  | cont _ => simp [CheckRPackedState.isOk] at hOk

theorem checkRPackedSound_sound {nR : ℕ} {sepRPacked : BST ℕ} {sepRByA : BST (BST ℕ)}
    (h : checkRPackedSound nR sepRPacked sepRByA = true) :
    RPackedSoundProp nR sepRPacked sepRByA := by
  unfold checkRPackedSound at h
  rw [seqBST_eq] at h
  exact iterateBLoop_of_isOk CheckRPackedState.isOk
    (CheckRPackedInv nR sepRPacked sepRByA)
    bLoop13 (.cont 0) h
    (fun b hb => by omega)
    (checkRPackedStep_inv nR sepRPacked sepRByA pow256BST pow256BST_spec)
    (fun _ hInv hOk => checkRPacked_extract hInv hOk)

end TruthMines.ShannonCapacitySevenCycle
