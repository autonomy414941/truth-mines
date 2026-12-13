import TruthMines.RealGrothendieckConstant.OuterHermiteOddFactorChecker

/-!
# Outer Hermite Left-Factor Row-`ℓ¹` and Gershgorin Column-`ℓ²` Pure-Kernel Certificate
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

/-- `O(log count)` divide-and-conquer `36`-bit biased (`+ 2^35`) absolute slot sum (zero `Nat.succ` boxing). -/
def sumAbs36Tree : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | 0, _, u =>
      let v := u &&& 0xfffffffff
      if v < 0x800000000 then 0x800000000 - v else v - 0x800000000
  | d + 1, count, u =>
      let half := 1 <<< d
      if count <= half then
        sumAbs36Tree d count u
      else
        let halfBits := half * 36
        withStrictNat (u &&& ((1 <<< halfBits) - 1)) fun uLo =>
        withStrictNat (u >>> halfBits) fun uHi =>
        withStrictNat (sumAbs36Tree d half uLo) fun sLo =>
        withStrictNat (sumAbs36Tree d (count - half) uHi) fun sHi =>
        sLo + sHi

def checkAll1472RowsL1 (rows : List Nat) : Bool :=
  let rec go : List Nat → Bool
    | [] => true
    | r :: rs =>
        if sumAbs36Tree 7 104 r < 0x200000000 then go rs else false
  (rows.length == 1472) && go rows

private theorem checkRowsGo_append : ∀ (xs ys : List Nat),
    checkAll1472RowsL1.go xs = true →
    checkAll1472RowsL1.go ys = true →
    checkAll1472RowsL1.go (xs ++ ys) = true
  | [], _, _, hy => hy
  | x :: xs, ys, hx, hy => by
      simp only [List.cons_append]
      unfold checkAll1472RowsL1.go at hx ⊢
      by_cases hlt : sumAbs36Tree 7 104 x < 0x200000000
      · simp only [hlt, ↓reduceIte] at hx ⊢
        exact checkRowsGo_append xs ys hx hy
      · simp [hlt] at hx

private theorem checkRowsGo_split (k : Nat) (xs : List Nat)
    (h1 : checkAll1472RowsL1.go (xs.take k) = true)
    (h2 : checkAll1472RowsL1.go (xs.drop k) = true) :
    checkAll1472RowsL1.go xs = true := by
  rw [← List.take_append_drop k xs]
  exact checkRowsGo_append (xs.take k) (xs.drop k) h1 h2

/-- `O(log L)` divide-and-conquer weighted squared `36`-bit slot sum `∑ dq * |slot - 2^35|^2`. -/
def weightedSq36Tree : Nat → List Nat → Nat → Nat
  | _, [], _ => 0
  | 0, dq :: _, u =>
      let v := u &&& 0xfffffffff
      let mag := if v < 0x800000000 then 0x800000000 - v else v - 0x800000000
      dq * mag * mag
  | d + 1, ws, u =>
      let half := 1 <<< d
      if ws.length <= half then
        weightedSq36Tree d ws u
      else
        let halfBits := half * 36
        withStrictNat (u &&& ((1 <<< halfBits) - 1)) fun uLo =>
        withStrictNat (u >>> halfBits) fun uHi =>
        withStrictNat (weightedSq36Tree d (ws.take half) uLo) fun sLo =>
        withStrictNat (weightedSq36Tree d (ws.drop half) uHi) fun sHi =>
        sLo + sHi

def checkOuterGershColNormsStrict (de dOdd : List Nat) : Bool :=
  let rec checkCols : List Nat → List Nat → List Nat → Bool
    | veP :: ves, voP :: vos, hi :: his =>
        withStrictNat (weightedSq36Tree 7 de veP) fun sqEv =>
        withStrictNat (weightedSq36Tree 7 dOdd voP) fun sqOd =>
        if sqEv + sqOd <= (hi * hi) <<< 64 then checkCols ves vos his else false
    | [], [], [] => true
    | _, _, _ => false
  (de.length == 104) && (dOdd.length == 104) &&
    (vePackedCols36.length == 633) && (voPackedCols36.length == 633) &&
    (outerGershColNormHi32.length == 633) &&
    checkCols vePackedCols36 voPackedCols36 outerGershColNormHi32

private theorem checkCols_append (de dOdd : List Nat) :
    ∀ (veA veB voA voB hiA hiB : List Nat),
      veA.length = voA.length → voA.length = hiA.length →
      checkOuterGershColNormsStrict.checkCols de dOdd veA voA hiA = true →
      checkOuterGershColNormsStrict.checkCols de dOdd veB voB hiB = true →
      checkOuterGershColNormsStrict.checkCols de dOdd (veA ++ veB) (voA ++ voB) (hiA ++ hiB) = true
  | [], veB, [], voB, [], hiB, _, _, _, hB => hB
  | _ :: _, _, [], _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _, _ :: _, _, [], _, _, h2, _, _ => by simp at h2
  | veP :: ves, veB, voP :: vos, voB, hi :: his, hiB, h1, h2, hA, hB => by
      simp only [List.cons_append]
      unfold checkOuterGershColNormsStrict.checkCols at hA ⊢
      simp only [withStrictNat_eq] at hA ⊢
      by_cases hle : weightedSq36Tree 7 de veP + weightedSq36Tree 7 dOdd voP <= (hi * hi) <<< 64
      · simp only [hle, ↓reduceIte] at hA ⊢
        exact checkCols_append de dOdd ves veB vos voB his hiB
          (Nat.succ.inj h1) (Nat.succ.inj h2) hA hB
      · simp [hle] at hA

private theorem checkCols_split (de dOdd : List Nat) (k : Nat) (ve vo hi : List Nat)
    (hlen1 : ve.length = vo.length) (hlen2 : vo.length = hi.length)
    (h1 : checkOuterGershColNormsStrict.checkCols de dOdd (ve.take k) (vo.take k) (hi.take k) = true)
    (h2 : checkOuterGershColNormsStrict.checkCols de dOdd (ve.drop k) (vo.drop k) (hi.drop k) = true) :
    checkOuterGershColNormsStrict.checkCols de dOdd ve vo hi = true := by
  rw [← List.take_append_drop k ve, ← List.take_append_drop k vo, ← List.take_append_drop k hi]
  refine checkCols_append de dOdd _ _ _ _ _ _ ?_ ?_ h1 h2
  · simp [hlen1]
  · simp [hlen2]

private theorem outerUeRowsFloor_ok :
    checkAll1472RowsL1.go (uePackedRows36.take 368) = true := by decide +kernel
private theorem outerUeRowsLowerMid_ok :
    checkAll1472RowsL1.go ((uePackedRows36.drop 368).take 368) = true := by decide +kernel
private theorem outerUeRowsUpperMid_ok :
    checkAll1472RowsL1.go (((uePackedRows36.drop 368).drop 368).take 368) = true := by decide +kernel
private theorem outerUeRowsApex_ok :
    checkAll1472RowsL1.go (((uePackedRows36.drop 368).drop 368).drop 368) = true := by decide +kernel

private theorem outerUeRowsLen_ok : (uePackedRows36.length == 1472) = true := by decide +kernel

theorem outerLeftFactorUeL1_ok :
    checkAll1472RowsL1 uePackedRows36 = true := by
  unfold checkAll1472RowsL1
  rw [Bool.and_eq_true]
  refine ⟨outerUeRowsLen_ok, ?_⟩
  exact checkRowsGo_split 368 _ outerUeRowsFloor_ok
    (checkRowsGo_split 368 _ outerUeRowsLowerMid_ok
      (checkRowsGo_split 368 _ outerUeRowsUpperMid_ok outerUeRowsApex_ok))

private theorem outerUoRowsFloor_ok :
    checkAll1472RowsL1.go (uoPackedRows36.take 368) = true := by decide +kernel
private theorem outerUoRowsLowerMid_ok :
    checkAll1472RowsL1.go ((uoPackedRows36.drop 368).take 368) = true := by decide +kernel
private theorem outerUoRowsUpperMid_ok :
    checkAll1472RowsL1.go (((uoPackedRows36.drop 368).drop 368).take 368) = true := by decide +kernel
private theorem outerUoRowsApex_ok :
    checkAll1472RowsL1.go (((uoPackedRows36.drop 368).drop 368).drop 368) = true := by decide +kernel

private theorem outerUoRowsLen_ok : (uoPackedRows36.length == 1472) = true := by decide +kernel

theorem outerLeftFactorUoL1_ok :
    checkAll1472RowsL1 uoPackedRows36 = true := by
  unfold checkAll1472RowsL1
  rw [Bool.and_eq_true]
  refine ⟨outerUoRowsLen_ok, ?_⟩
  exact checkRowsGo_split 368 _ outerUoRowsFloor_ok
    (checkRowsGo_split 368 _ outerUoRowsLowerMid_ok
      (checkRowsGo_split 368 _ outerUoRowsUpperMid_ok outerUoRowsApex_ok))

private theorem outerGershHeader_ok :
    ((outerGershEvenWeights104.length == 104) &&
     (outerGershOddWeights104.length == 104) &&
     (vePackedCols36.length == 633) &&
     (voPackedCols36.length == 633) &&
     (outerGershColNormHi32.length == 633)) = true := by decide +kernel

private theorem outerGershColsFloor_ok :
    checkOuterGershColNormsStrict.checkCols outerGershEvenWeights104 outerGershOddWeights104
      (vePackedCols36.take 160) (voPackedCols36.take 160) (outerGershColNormHi32.take 160) = true := by
  decide +kernel

private theorem outerGershColsLowerMid_ok :
    checkOuterGershColNormsStrict.checkCols outerGershEvenWeights104 outerGershOddWeights104
      ((vePackedCols36.drop 160).take 160) ((voPackedCols36.drop 160).take 160)
      ((outerGershColNormHi32.drop 160).take 160) = true := by
  decide +kernel

private theorem outerGershColsUpperMid_ok :
    checkOuterGershColNormsStrict.checkCols outerGershEvenWeights104 outerGershOddWeights104
      (((vePackedCols36.drop 160).drop 160).take 160) (((voPackedCols36.drop 160).drop 160).take 160)
      (((outerGershColNormHi32.drop 160).drop 160).take 160) = true := by
  decide +kernel

private theorem outerGershColsApex_ok :
    checkOuterGershColNormsStrict.checkCols outerGershEvenWeights104 outerGershOddWeights104
      (((vePackedCols36.drop 160).drop 160).drop 160) (((voPackedCols36.drop 160).drop 160).drop 160)
      (((outerGershColNormHi32.drop 160).drop 160).drop 160) = true := by
  decide +kernel

theorem outerGershColNorms_ok :
    checkOuterGershColNormsStrict outerGershEvenWeights104 outerGershOddWeights104 = true := by
  have hh := outerGershHeader_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  rcases hh with ⟨⟨⟨⟨hd1, hd2⟩, hve⟩, hvo⟩, hhi⟩
  unfold checkOuterGershColNormsStrict
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨hd1, hd2⟩, hve⟩, hvo⟩, hhi⟩, ?_⟩
  have hl1 : vePackedCols36.length = voPackedCols36.length := by omega
  have hl2 : voPackedCols36.length = outerGershColNormHi32.length := by omega
  refine checkCols_split _ _ 160 _ _ _ hl1 hl2 outerGershColsFloor_ok ?_
  have hl1' : (vePackedCols36.drop 160).length = (voPackedCols36.drop 160).length := by simp [hl1]
  have hl2' : (voPackedCols36.drop 160).length = (outerGershColNormHi32.drop 160).length := by simp [hl2]
  refine checkCols_split _ _ 160 _ _ _ hl1' hl2' outerGershColsLowerMid_ok ?_
  have hl1'' : ((vePackedCols36.drop 160).drop 160).length =
      ((voPackedCols36.drop 160).drop 160).length := by simp [hl1]
  have hl2'' : ((voPackedCols36.drop 160).drop 160).length =
      ((outerGershColNormHi32.drop 160).drop 160).length := by simp [hl2]
  exact checkCols_split _ _ 160 _ _ _ hl1'' hl2'' outerGershColsUpperMid_ok outerGershColsApex_ok

def allShrZero (sh : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if (x >>> sh) == 0 then allShrZero sh xs else false

def sumAllRows104Acc : List Nat → Nat → Nat
  | [], acc => acc
  | r :: rs, acc =>
      withStrictNat (acc + sumAbs36Tree 7 104 r) fun acc' =>
      sumAllRows104Acc rs acc'

private theorem sumAllRows104Acc_append : ∀ (xs ys : List Nat) (acc : Nat),
    sumAllRows104Acc (xs ++ ys) acc = sumAllRows104Acc ys (sumAllRows104Acc xs acc)
  | [], _, _ => rfl
  | r :: rs, ys, acc => by
      simp only [List.cons_append, sumAllRows104Acc, withStrictNat_eq]
      exact sumAllRows104Acc_append rs ys (acc + sumAbs36Tree 7 104 r)

private theorem sumAllRows104Acc_split (k : Nat) (xs : List Nat) (acc mid out : Nat)
    (h1 : decide (sumAllRows104Acc (xs.take k) acc = mid) = true)
    (h2 : sumAllRows104Acc (xs.drop k) mid = out) :
    sumAllRows104Acc xs acc = out := by
  rw [decide_eq_true_eq] at h1
  rw [← List.take_append_drop k xs, sumAllRows104Acc_append, h1, h2]

private theorem outerBitRangesOnly_ok :
    (allShrZero 3744 uePackedRows36 &&
     allShrZero 3744 uoPackedRows36 &&
     allShrZero 3744 vePackedCols36 &&
     allShrZero 3744 voPackedCols36 &&
     allShrZero 22788 vePackedRows36 &&
     allShrZero 22788 voPackedRows36) = true := by
  decide +kernel

private theorem outerUeSumFloor_ok :
    decide (sumAllRows104Acc (uePackedRows36.take 368) 0 = 312245038301) = true := by decide +kernel
private theorem outerUeSumLowerMid_ok :
    decide (sumAllRows104Acc ((uePackedRows36.drop 368).take 368) 312245038301 = 460723694636) = true := by decide +kernel
private theorem outerUeSumUpperMid_ok :
    decide (sumAllRows104Acc (((uePackedRows36.drop 368).drop 368).take 368) 460723694636 = 574450956366) = true := by decide +kernel
private theorem outerUeSumApex_ok :
    decide (sumAllRows104Acc (((uePackedRows36.drop 368).drop 368).drop 368) 574450956366 = 673226329634) = true := by decide +kernel

private theorem outerUoSumFloor_ok :
    decide (sumAllRows104Acc (uoPackedRows36.take 368) 0 = 310016055163) = true := by decide +kernel
private theorem outerUoSumLowerMid_ok :
    decide (sumAllRows104Acc ((uoPackedRows36.drop 368).take 368) 310016055163 = 458728111463) = true := by decide +kernel
private theorem outerUoSumUpperMid_ok :
    decide (sumAllRows104Acc (((uoPackedRows36.drop 368).drop 368).take 368) 458728111463 = 572187275192) = true := by decide +kernel
private theorem outerUoSumApex_ok :
    decide (sumAllRows104Acc (((uoPackedRows36.drop 368).drop 368).drop 368) 572187275192 = 671455260819) = true := by decide +kernel

def checkOuterFactorBitRangesAndTotalL1 : Bool :=
  allShrZero 3744 uePackedRows36 &&
  allShrZero 3744 uoPackedRows36 &&
  allShrZero 3744 vePackedCols36 &&
  allShrZero 3744 voPackedCols36 &&
  allShrZero 22788 vePackedRows36 &&
  allShrZero 22788 voPackedRows36 &&
  (sumAllRows104Acc uePackedRows36 0 < 0xb400000000) &&
  (sumAllRows104Acc uoPackedRows36 0 < 0xb400000000)

theorem outerFactorBitRangesAndTotalL1_ok :
    checkOuterFactorBitRangesAndTotalL1 = true := by
  have hb := outerBitRangesOnly_ok
  have hue : sumAllRows104Acc uePackedRows36 0 = 673226329634 :=
    sumAllRows104Acc_split 368 _ 0 312245038301 673226329634 outerUeSumFloor_ok
      (sumAllRows104Acc_split 368 _ 312245038301 460723694636 673226329634 outerUeSumLowerMid_ok
        (sumAllRows104Acc_split 368 _ 460723694636 574450956366 673226329634 outerUeSumUpperMid_ok
          (decide_eq_true_eq.mp outerUeSumApex_ok)))
  have huo : sumAllRows104Acc uoPackedRows36 0 = 671455260819 :=
    sumAllRows104Acc_split 368 _ 0 310016055163 671455260819 outerUoSumFloor_ok
      (sumAllRows104Acc_split 368 _ 310016055163 458728111463 671455260819 outerUoSumLowerMid_ok
        (sumAllRows104Acc_split 368 _ 458728111463 572187275192 671455260819 outerUoSumUpperMid_ok
          (decide_eq_true_eq.mp outerUoSumApex_ok)))
  unfold checkOuterFactorBitRangesAndTotalL1
  simp only [Bool.and_eq_true] at hb ⊢
  refine ⟨⟨hb, ?_⟩, ?_⟩
  · rw [hue]; decide
  · rw [huo]; decide

end TruthMines.RealGrothendieckConstant
