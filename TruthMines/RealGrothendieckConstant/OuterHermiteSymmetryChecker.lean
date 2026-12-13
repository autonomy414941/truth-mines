import TruthMines.RealGrothendieckConstant.OuterHermiteHighDegreeChecker

/-!
# Outer Hermite Recurrence Conjugate-Symmetry and Headroom Pure-Kernel Certificate (`0 ≤ k ≤ 2942`)

Certifies via an `11`-step `O(log L)` butterfly limb reversal and guarded SWAR `ℓ¹` check that
every packed `1,441`-limb wave `currL` visited during `runOuterRecSteps` across `0 ≤ k ≤ 2942`
is strictly conjugate-symmetric (`c_{-n} = c_n` for even `k`, `c_{-n} = -c_n` with `c_0 = 0` for
odd `k`), has all unsigned-biased limbs strictly below `2^255`, and satisfies
`∑_{n=0}^{720} |c_n| < 2^120`.
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

def mkRev2048Steps256 : List (Nat × Nat) :=
  let rec go : Nat → List (Nat × Nat)
    | 0 => []
    | rem + 1 =>
        let d := rem
        let halfBits := (1 <<< d) * 256
        let blockW := 2 * halfBits
        let numBlocks := 1 <<< (10 - d)
        withStrictNat ((1 <<< halfBits) - 1) fun mHalf =>
        withStrictNat (repLimbMaskStrict numBlocks blockW mHalf) fun comb =>
        (comb, halfBits) :: go rem
  go 11

def applyRevSteps256 : List (Nat × Nat) → Nat → Nat
  | [], u => u >>> (607 * 256)
  | (comb, hb) :: rest, u =>
      withStrictNat u fun uS =>
      withStrictNat (((uS &&& comb) <<< hb) + ((uS >>> hb) &&& comb)) fun uNext =>
      applyRevSteps256 rest uNext

structure OuterSymCtx where
  modL      : Nat
  maskL     : Nat
  biasL     : Nat
  low255L   : Nat
  twoBiasL  : Nat
  rHalfL    : Nat
  kShiftL   : Nat
  bAfterL   : Nat
  modP      : Nat
  maskP     : Nat
  biasP     : Nat
  dUP       : Nat
  negDUP    : Nat
  spec721   : SwarSumSpec
  revSteps  : List (Nat × Nat)

def mkOuterSymCtxCPS {α : Type} (k : OuterSymCtx → α) : α :=
  let (dUList, _) := buildOuterDUSpec
  let biasVal := 1 <<< 254
  let dU65 := packIntListPow2 256 biasVal dUList
  let mask65 := (1 <<< (65 * 256)) - 1
  let bias65 := repLimbMaskStrict 65 256 biasVal
  let uDU65 := (dU65 + bias65) &&& mask65
  withStrictNat (1 <<< (1441 * 256)) fun modL =>
  withStrictNat (modL - 1) fun maskL =>
  withStrictNat (repLimbMaskStrict 1441 256 biasVal) fun biasL =>
  withStrictNat (repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) fun low255L =>
  withStrictNat (repLimbMaskStrict 1441 256 (1 <<< 255)) fun twoBiasL =>
  withStrictNat (repLimbMaskStrict 1441 256 (1 <<< 111)) fun rHalfL =>
  withStrictNat (repLimbMaskStrict 1441 256 ((1 <<< 144) - 1)) fun kShiftL =>
  withStrictNat (repLimbMaskStrict 1441 256 (1 <<< 142)) fun bAfterL =>
  withStrictNat (1 <<< (1505 * 256)) fun modP =>
  withStrictNat (modP - 1) fun maskP =>
  withStrictNat (repLimbMaskStrict 1505 256 biasVal) fun biasP =>
  withStrictNat ((uDU65 + modP - bias65) &&& maskP) fun dUP =>
  withStrictNat ((modP - dUP) &&& maskP) fun negDUP =>
  let spec721 := mkSwarSumSpecStrict 721 256 254 10
  let revSteps := mkRev2048Steps256
  k { modL := modL, maskL := maskL, biasL := biasL, low255L := low255L, twoBiasL := twoBiasL,
      rHalfL := rHalfL, kShiftL := kShiftL, bAfterL := bAfterL,
      modP := modP, maskP := maskP, biasP := biasP,
      dUP := dUP, negDUP := negDUP, spec721 := spec721, revSteps := revSteps }

def checkOuterSymChunk (ctx : OuterSymCtx) :
    Nat → Nat → List (Nat × Nat × Nat × Nat × Nat) → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | steps + 1, k, witList, currL, prevL =>
      withStrictNat ((currL + ctx.biasL) &&& ctx.maskL) fun uAll =>
      withStrictBool ((uAll &&& ctx.low255L) == uAll) fun okLow =>
      withStrictNat (uAll >>> (720 * 256)) fun uPos =>
      swarSumAbsCPS ctx.spec721 uPos fun gPos sumPos =>
      withStrictNat (applyRevSteps256 ctx.revSteps uAll) fun uRev =>
      let symOk :=
        if k % 2 == 0 then uRev == uAll
        else (uAll + uRev) == ctx.twoBiasL
      if !(okLow && gPos && (sumPos < (1 <<< 120)) && symOk) then false
      else if k == 2942 then true
      else
        let (invKp1, cPrev, _, _, _) := witList.headD (0, 0, 0, 0, 0)
        withStrictNat ((uAll + ctx.modP - ctx.biasL) &&& ctx.maskP) fun currP =>
        let multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
        withStrictNat ((multU * currP) &&& ctx.maskP) fun rawP =>
        withStrictNat ((rawP + ctx.biasP) &&& ctx.maskP) fun uP =>
        withStrictNat ((uP >>> (32 * 256)) &&& ctx.maskL) fun centralU =>
        withStrictNat (((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL) fun uphiSh =>
        withStrictNat ((uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL) fun uphiL =>
        withStrictNat ((uphiL * invKp1 + (ctx.modL - ((prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL) fun combMod =>
        withStrictNat ((combMod + ctx.biasL) &&& ctx.maskL) fun uComb =>
        withStrictNat (((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL) fun nxtSh =>
        withStrictNat ((nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL) fun nxtL =>
        checkOuterSymChunk ctx steps (k + 1) (witList.drop 1) nxtL currL

def runSymSlice (steps kStart : Nat) (st : OuterRecState) : Bool :=
  mkOuterSymCtxCPS fun ctx =>
  checkOuterSymChunk ctx steps kStart (outerRecStepWitnesses.drop kStart) st.currL st.prevL

theorem outerSymFundamentalBase_ok : runSymSlice 184 0 outerCheckpointState0 = true := by decide +kernel
theorem outerSymFundamentalLowerMid_ok : runSymSlice 184 184 outerCheckpointState184 = true := by decide +kernel
theorem outerSymFundamentalUpperMid_ok : runSymSlice 184 368 outerCheckpointState368 = true := by decide +kernel
theorem outerSymFundamentalTop_ok : runSymSlice 183 552 outerCheckpointState552 = true := by decide +kernel

theorem outerSymLowDegreeBase_ok : runSymSlice 184 735 outerCheckpointState735 = true := by decide +kernel
theorem outerSymLowDegreeLowerMid_ok : runSymSlice 184 919 outerCheckpointState919 = true := by decide +kernel
theorem outerSymLowDegreeUpperMid_ok : runSymSlice 184 1103 outerCheckpointState1103 = true := by decide +kernel
theorem outerSymLowDegreeTop_ok : runSymSlice 184 1287 outerCheckpointState1287 = true := by decide +kernel

theorem outerSymTransitionBase_ok : runSymSlice 184 1471 outerCheckpointState1471 = true := by decide +kernel
theorem outerSymTransitionLowerMid_ok : runSymSlice 184 1655 outerCheckpointState1655 = true := by decide +kernel
theorem outerSymTransitionUpperMid_ok : runSymSlice 184 1839 outerCheckpointState1839 = true := by decide +kernel
theorem outerSymTransitionTop_ok : runSymSlice 184 2023 outerCheckpointState2023 = true := by decide +kernel

theorem outerSymHighDegreeBase_ok : runSymSlice 184 2207 outerCheckpointState2207 = true := by decide +kernel
theorem outerSymHighDegreeLowerMid_ok : runSymSlice 184 2391 outerCheckpointState2391 = true := by decide +kernel
theorem outerSymHighDegreeUpperMid_ok : runSymSlice 184 2575 outerCheckpointState2575 = true := by decide +kernel
theorem outerSymHighDegreeFinal_ok : runSymSlice 184 2759 outerCheckpointState2759 = true := by decide +kernel

end TruthMines.RealGrothendieckConstant
