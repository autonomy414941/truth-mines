import TruthMines.RealGrothendieckConstant.HeadContractionSuperRankLemmas

/-!
# End-to-End Equivalence Proof Between `computeMiniBandSuperRank` and `computeMiniBandAll128`
-/

set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace TruthMines.RealGrothendieckConstant

/-! ### Stage-One to Stage-Two End-to-End Structural Gluing (`O(1)` Per-Octet Helpers) -/

private def toColFromPrim (c : PrimColRecord) : Col128 :=
  .mk c.heVal c.hoVal (mkWeightAtShifts c.veRaw) (mkWeightAtShifts c.voRaw)

private theorem strictRevPrimCols_map {β : Type} (xs acc : List PrimColRecord)
    (k : List Col128 → β) :
    strictRevPrimCols xs acc (fun pcols => k (pcols.map toColFromPrim)) =
      strictRevCols128 (xs.map toColFromPrim) (acc.map toColFromPrim) k := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)

private theorem prepColsPrim_eq (subBias : Nat) (expSteps : List (Nat × Nat × Nat))
    (hes hos ves vos : List Nat) (acc : List PrimColRecord) (k : List Col128 → Nat) :
    prepColsPrim subBias expSteps hes hos ves vos acc (fun pcols => k (pcols.map toColFromPrim)) =
      prepCols128 subBias expSteps hes hos ves vos (acc.map toColFromPrim) k := by
  induction hes generalizing hos ves vos acc with
  | nil => exact strictRevPrimCols_map [] acc k
  | cons he hes ih =>
      cases hos with
      | nil => exact strictRevPrimCols_map [] acc k
      | cons ho hos =>
          cases ves with
          | nil => exact strictRevPrimCols_map [] acc k
          | cons ve ves =>
              cases vos with
              | nil => exact strictRevPrimCols_map [] acc k
              | cons vo vos =>
                  unfold prepColsPrim prepCols128
                  elim_nat_strict
                  simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr, prim_zero, applyStepsPrim_eq, unpackFull_spec]
                  exact ih hos ves vos (.mk (applyStrideSteps expSteps (he - subBias))
                                            (applyStrideSteps expSteps (ho - subBias)) ve vo :: acc)

private def collectStagePairsList (ctx : MiniBandCtx128) :
    Bool → Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) →
    Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) →
    List PrimColRecord → List StagePairRecord
  | _, _, _, _, _, _, _, _, _, [] => []
  | isDiag, heL, meTop, meSub, meQ, hoL, moTop, moSub, moQ, (.mk heR hoR veR voR) :: rest =>
      let mFull := ctx.mask128
      let bFull := ctx.bias128Full
      let kpMid := ctx.keep74_128
      let adMid := ctx.addAfter54_128
      let accUe := ((heR &&& meTop) <<< 1) + (heR &&& meSub)
      let prodUe := bitSlice4Strict meQ heR accUe
      let aS := (((((prodUe + ctx.hadOffset128 - ((heL + heR) <<< 33)) >>> 10) &&& ctx.keep118_128) + ctx.negBias116_128) &&& mFull)
      let accUo := ((hoR &&& moTop) <<< 1) + (hoR &&& moSub)
      let prodUo := bitSlice4Strict moQ hoR accUo
      let dS := (((((prodUo + ctx.hadOffset128 - ((hoL + hoR) <<< 33)) >>> 10) &&& ctx.keep118_128) + ctx.negBias116_128) &&& mFull)
      let aSq := (((((((aS * aS) &&& mFull) + bFull) &&& mFull) >>> 54) &&& kpMid) + adMid) &&& mFull
      let dSq := (((((((dS * dS) &&& mFull) + bFull) &&& mFull) >>> 54) &&& kpMid) + adMid) &&& mFull
      let adProd := (((((((aS * dS) &&& mFull) + bFull) &&& mFull) >>> 54) &&& kpMid) + adMid) &&& mFull
      let uDSq := (dSq <<< 128) &&& mFull
      let sumAD := (aSq + uDSq) &&& mFull
      let shFactor := Bool.casesOn isDiag 3 2
      let adSumShift := ((adProd * sumAD) &&& mFull) <<< shFactor
      let mEv := ((((((adSumShift &&& mFull) + bFull) &&& mFull) >>> 54) &&& kpMid) + adMid) &&& mFull
      let sSq := (sumAD * sumAD) &&& mFull
      let pSq := (aSq * uDSq) &&& mFull
      let modRaw := Bool.casesOn isDiag ((sSq <<< 1) + (pSq <<< 3)) (sSq + (pSq <<< 2))
      let mOd := ((((((modRaw &&& mFull) + bFull) &&& mFull) >>> 54) &&& kpMid) + adMid) &&& mFull
      .mk mEv veR mOd voR ::
        collectStagePairsList ctx false heL meTop meSub meQ hoL moTop moSub moQ rest

private theorem strictRevStagePairs_eq {β : Type} (xs acc : List StagePairRecord)
    (k : List StagePairRecord → β) :
    strictRevStagePairs xs acc k = k (List.reverseAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)

private theorem collectStagePairsAux_eq (ctx : MiniBandCtx128)
    (isDiag : Bool) (heL meTop meSub : Nat) (meQ : List (Nat × Nat × Nat × Nat))
    (hoL moTop moSub : Nat) (moQ : List (Nat × Nat × Nat × Nat))
    (pcols : List PrimColRecord) (acc : List StagePairRecord)
    (k : List StagePairRecord → Nat) :
    collectStagePairsAux ctx isDiag heL meTop meSub meQ hoL moTop moSub moQ pcols acc k =
      k (List.reverseAux acc
          (collectStagePairsList ctx isDiag heL meTop meSub meQ hoL moTop moSub moQ pcols)) := by
  induction pcols generalizing isDiag acc with
  | nil =>
      unfold collectStagePairsAux collectStagePairsList
      rw [strictRevStagePairs_eq]
  | cons c rest ih =>
      rcases c with ⟨heR, hoR, veR, voR⟩
      unfold collectStagePairsAux collectStagePairsList
      elim_nat_strict
      simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr, prim_zero, bitSliceQuadPrim_eq]
      rw [ih]
      rfl

private theorem collectStagePairsList_bounded (ctx : MiniBandCtx128)
    (isDiag : Bool) (heL meTop meSub : Nat) (meQ : List (Nat × Nat × Nat × Nat))
    (hoL moTop moSub : Nat) (moQ : List (Nat × Nat × Nat × Nat))
    (pcols : List PrimColRecord) :
    PairsBounded ctx.mask128
      (collectStagePairsList ctx isDiag heL meTop meSub meQ hoL moTop moSub moQ pcols) := by
  induction pcols generalizing isDiag with
  | nil => exact True.intro
  | cons c rest ih =>
      rcases c with ⟨heR, hoR, veR, voR⟩
      unfold collectStagePairsList PairsBounded
      exact ⟨Nat.and_le_right, Nat.and_le_right, ih false⟩

private def foldOctetEvOne (base : Nat) (ps : List StagePairRecord) (b : Block8) : Block8 :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  .mk (foldCoordEvOne bHalf mSlot base ps b.a0)
      (foldCoordEvOne bHalf mSlot (base + 36) ps b.a1)
      (foldCoordEvOne bHalf mSlot (base + 72) ps b.a2)
      (foldCoordEvOne bHalf mSlot (base + 108) ps b.a3)
      (foldCoordEvOne bHalf mSlot (base + 144) ps b.a4)
      (foldCoordEvOne bHalf mSlot (base + 180) ps b.a5)
      (foldCoordEvOne bHalf mSlot (base + 216) ps b.a6)
      (foldCoordEvOne bHalf mSlot (base + 252) ps b.a7)

private def foldOctetOdOne (base : Nat) (ps : List StagePairRecord) (b : Block8) : Block8 :=
  let bHalf := 1 <<< 35
  let mSlot := (1 <<< 36) - 1
  .mk (foldCoordOdOne bHalf mSlot base ps b.a0)
      (foldCoordOdOne bHalf mSlot (base + 36) ps b.a1)
      (foldCoordOdOne bHalf mSlot (base + 72) ps b.a2)
      (foldCoordOdOne bHalf mSlot (base + 108) ps b.a3)
      (foldCoordOdOne bHalf mSlot (base + 144) ps b.a4)
      (foldCoordOdOne bHalf mSlot (base + 180) ps b.a5)
      (foldCoordOdOne bHalf mSlot (base + 216) ps b.a6)
      (foldCoordOdOne bHalf mSlot (base + 252) ps b.a7)

private def foldVecEvOne (ps : List StagePairRecord) (v : Vec104) : Vec104 :=
  .mk (foldOctetEvOne 0 ps v.b0) (foldOctetEvOne 288 ps v.b1) (foldOctetEvOne 576 ps v.b2)
      (foldOctetEvOne 864 ps v.b3) (foldOctetEvOne 1152 ps v.b4) (foldOctetEvOne 1440 ps v.b5)
      (foldOctetEvOne 1728 ps v.b6) (foldOctetEvOne 2016 ps v.b7) (foldOctetEvOne 2304 ps v.b8)
      (foldOctetEvOne 2592 ps v.b9) (foldOctetEvOne 2880 ps v.b10) (foldOctetEvOne 3168 ps v.b11)
      (foldOctetEvOne 3456 ps v.b12)

private def foldVecOdOne (ps : List StagePairRecord) (v : Vec104) : Vec104 :=
  .mk (foldOctetOdOne 0 ps v.b0) (foldOctetOdOne 288 ps v.b1) (foldOctetOdOne 576 ps v.b2)
      (foldOctetOdOne 864 ps v.b3) (foldOctetOdOne 1152 ps v.b4) (foldOctetOdOne 1440 ps v.b5)
      (foldOctetOdOne 1728 ps v.b6) (foldOctetOdOne 2016 ps v.b7) (foldOctetOdOne 2304 ps v.b8)
      (foldOctetOdOne 2592 ps v.b9) (foldOctetOdOne 2880 ps v.b10) (foldOctetOdOne 3168 ps v.b11)
      (foldOctetOdOne 3456 ps v.b12)

private def addBlockCPS {α : Type} (mVal : Nat) (w : Weight8) (b : Block8) (k : Block8 → α) : α :=
  match w, b with
  | .mk sA vA sB vB sC vC sD vD sE vE sF vF sG vG sH vH,
    .mk aA aB aC aD aE aF aG aH =>
  letStrict rA := Nat.casesOn vA aA (fun _ => Bool.casesOn sA (aA + vA * mVal) (aA - vA * mVal)) ;
  letStrict rB := Nat.casesOn vB aB (fun _ => Bool.casesOn sB (aB + vB * mVal) (aB - vB * mVal)) ;
  letStrict rC := Nat.casesOn vC aC (fun _ => Bool.casesOn sC (aC + vC * mVal) (aC - vC * mVal)) ;
  letStrict rD := Nat.casesOn vD aD (fun _ => Bool.casesOn sD (aD + vD * mVal) (aD - vD * mVal)) ;
  letStrict rE := Nat.casesOn vE aE (fun _ => Bool.casesOn sE (aE + vE * mVal) (aE - vE * mVal)) ;
  letStrict rF := Nat.casesOn vF aF (fun _ => Bool.casesOn sF (aF + vF * mVal) (aF - vF * mVal)) ;
  letStrict rG := Nat.casesOn vG aG (fun _ => Bool.casesOn sG (aG + vG * mVal) (aG - vG * mVal)) ;
  letStrict rH := Nat.casesOn vH aH (fun _ => Bool.casesOn sH (aH + vH * mVal) (aH - vH * mVal)) ;
  k (.mk rA rB rC rD rE rF rG rH)

private def addBlockVal (mVal : Nat) (w : Weight8) (b : Block8) : Block8 :=
  .mk (stepSignedVal w.s0 w.v0 mVal b.a0)
      (stepSignedVal w.s1 w.v1 mVal b.a1)
      (stepSignedVal w.s2 w.v2 mVal b.a2)
      (stepSignedVal w.s3 w.v3 mVal b.a3)
      (stepSignedVal w.s4 w.v4 mVal b.a4)
      (stepSignedVal w.s5 w.v5 mVal b.a5)
      (stepSignedVal w.s6 w.v6 mVal b.a6)
      (stepSignedVal w.s7 w.v7 mVal b.a7)

private theorem addBlockCPS_eq {α : Type} (mVal : Nat) (w : Weight8) (b : Block8) (k : Block8 → α) :
    addBlockCPS mVal w b k = k (addBlockVal mVal w b) := by
  cases w; cases b
  unfold addBlockCPS addBlockVal stepSignedVal
  elim_nat_strict
  simp only [Nat.mul_comm]

private theorem addVec_eq_blocks (mVal : Nat) (w : Weight104) (v : Vec104) :
    addVec104 mVal w v =
      Vec104.mk (addBlockVal mVal w.w0 v.b0) (addBlockVal mVal w.w1 v.b1)
                (addBlockVal mVal w.w2 v.b2) (addBlockVal mVal w.w3 v.b3)
                (addBlockVal mVal w.w4 v.b4) (addBlockVal mVal w.w5 v.b5)
                (addBlockVal mVal w.w6 v.b6) (addBlockVal mVal w.w7 v.b7)
                (addBlockVal mVal w.w8 v.b8) (addBlockVal mVal w.w9 v.b9)
                (addBlockVal mVal w.w10 v.b10) (addBlockVal mVal w.w11 v.b11)
                (addBlockVal mVal w.w12 v.b12) := by
  have hStep : ∀ {α : Type} (wb : Weight8) (b : Block8) (cont : Block8 → α),
      (match wb, b with
       | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7,
         .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
         cont (Block8.mk
           (Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)))
           (Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)))
           (Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)))
           (Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)))
           (Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)))
           (Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)))
           (Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)))
           (Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal))))) =
      cont (addBlockVal mVal wb b) := by
    intro α wb b cont; cases wb; cases b; rfl
  unfold addVec104
  elim_nat_strict
  iterate 13 rw [hStep]

private theorem foldOctetEvOne_cons (base : Nat) (p : StagePairRecord) (ps : List StagePairRecord) (b : Block8) :
    foldOctetEvOne base (p :: ps) b = foldOctetEvOne base ps (addBlockVal p.evVal (mkOctetAtShift p.veRaw base) b) := by
  unfold foldOctetEvOne addBlockVal mkOctetAtShift mkSlotSign mkSlotMag stepSignedVal
  unfold foldCoordEvOne; unfold foldCoordEvOne; unfold foldCoordEvOne; unfold foldCoordEvOne
  elim_nat_strict
  simp only [ natRec_const_zero, letPrimNat_eval, prim_add, prim_sub, prim_mul, prim_zero, Nat.mul_comm]

private theorem foldOctetOdOne_cons (base : Nat) (p : StagePairRecord) (ps : List StagePairRecord) (b : Block8) :
    foldOctetOdOne base (p :: ps) b = foldOctetOdOne base ps (addBlockVal p.odVal (mkOctetAtShift p.voRaw base) b) := by
  unfold foldOctetOdOne addBlockVal mkOctetAtShift mkSlotSign mkSlotMag stepSignedVal
  unfold foldCoordOdOne; unfold foldCoordOdOne; unfold foldCoordOdOne; unfold foldCoordOdOne
  elim_nat_strict
  simp only [ natRec_const_zero, letPrimNat_eval, prim_add, prim_sub, prim_mul, prim_zero, Nat.mul_comm]

private theorem foldVecEvOne_cons (p : StagePairRecord) (ps : List StagePairRecord) (v : Vec104) :
    foldVecEvOne (p :: ps) v = foldVecEvOne ps (addVec104 p.evVal (mkWeightAtShifts p.veRaw) v) := by
  rw [addVec_eq_blocks]
  unfold foldVecEvOne mkWeightAtShifts
  dsimp only
  simp only [foldOctetEvOne_cons]

private theorem foldVecOdOne_cons (p : StagePairRecord) (ps : List StagePairRecord) (v : Vec104) :
    foldVecOdOne (p :: ps) v = foldVecOdOne ps (addVec104 p.odVal (mkWeightAtShifts p.voRaw) v) := by
  rw [addVec_eq_blocks]
  unfold foldVecOdOne mkWeightAtShifts
  dsimp only
  simp only [foldOctetOdOne_cons]

private theorem foldVecEvOne_nil (v : Vec104) : foldVecEvOne [] v = v := by
  cases v with
  | mk bZero bOne bTwo bThree bFour bFive bSix bSeven bEight bNine bTen bEleven bTwelve =>
    have hOct : ∀ base b, foldOctetEvOne base [] b = b := fun _ b => by cases b; rfl
    simp only [foldVecEvOne, hOct]

private theorem foldVecOdOne_nil (v : Vec104) : foldVecOdOne [] v = v := by
  cases v with
  | mk bZero bOne bTwo bThree bFour bFive bSix bSeven bEight bNine bTen bEleven bTwelve =>
    have hOct : ∀ base b, foldOctetOdOne base [] b = b := fun _ b => by cases b; rfl
    simp only [foldVecOdOne, hOct]

private theorem innerPairs_eq_foldVec (ctx : MiniBandCtx128)
    (isDiag : Bool) (heL meTop meSub : Nat) (meQ : List (Nat × Nat × Nat × Nat))
    (hoL moTop moSub : Nat) (moQ : List (Nat × Nat × Nat × Nat))
    (pcols : List PrimColRecord) (tE tO : Vec104) :
    innerPairs128 ctx isDiag heL meTop meSub meQ hoL moTop moSub moQ
        (pcols.map toColFromPrim) tE tO =
      .mk (foldVecEvOne (collectStagePairsList ctx isDiag heL meTop meSub meQ hoL moTop moSub moQ pcols) tE)
          (foldVecOdOne (collectStagePairsList ctx isDiag heL meTop meSub meQ hoL moTop moSub moQ pcols) tO) := by
  induction pcols generalizing isDiag tE tO with
  | nil =>
      simp only [List.map_nil, innerPairs128, collectStagePairsList, foldVecEvOne_nil, foldVecOdOne_nil]
  | cons c rest ih =>
      rcases c with ⟨heR, hoR, veR, voR⟩
      simp (config := { zeta := false, zetaDelta := false }) only [List.map_cons, toColFromPrim]
      unfold innerPairs128 collectStagePairsList
      elim_nat_strict
      rw [foldVecEvOne_cons, foldVecOdOne_cons]
      cases addVec104 _ (mkWeightAtShifts veR) tE
      cases addVec104 _ (mkWeightAtShifts voR) tO
      exact ih false _ _

private theorem buildOctetEvFromPairs_eq {cap : Nat} (base initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    buildOctetEvFromPairs (withinPairCap 1024 ps) (1 <<< 35) ((1 <<< 36) - 1) base initSlack ps =
      foldOctetEvOne base ps (.mk initSlack initSlack initSlack initSlack
                                  initSlack initSlack initSlack initSlack) := by
  unfold buildOctetEvFromPairs foldOctetEvOne
  elim_nat_strict
  simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
  rw [foldCoordEvChecked_eq base initSlack ps hbd hslack,
      foldCoordEvChecked_eq (base + 36) initSlack ps hbd hslack,
      foldCoordEvChecked_eq (base + 72) initSlack ps hbd hslack,
      foldCoordEvChecked_eq (base + 108) initSlack ps hbd hslack,
      foldCoordEvChecked_eq (base + 144) initSlack ps hbd hslack,
      foldCoordEvChecked_eq (base + 180) initSlack ps hbd hslack,
      foldCoordEvChecked_eq (base + 216) initSlack ps hbd hslack,
      foldCoordEvChecked_eq (base + 252) initSlack ps hbd hslack]
  rfl

private theorem buildOctetOdFromPairs_eq {cap : Nat} (base initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    buildOctetOdFromPairs (withinPairCap 1024 ps) (1 <<< 35) ((1 <<< 36) - 1) base initSlack ps =
      foldOctetOdOne base ps (.mk initSlack initSlack initSlack initSlack
                                  initSlack initSlack initSlack initSlack) := by
  unfold buildOctetOdFromPairs foldOctetOdOne
  elim_nat_strict
  simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
  rw [foldCoordOdChecked_eq base initSlack ps hbd hslack,
      foldCoordOdChecked_eq (base + 36) initSlack ps hbd hslack,
      foldCoordOdChecked_eq (base + 72) initSlack ps hbd hslack,
      foldCoordOdChecked_eq (base + 108) initSlack ps hbd hslack,
      foldCoordOdChecked_eq (base + 144) initSlack ps hbd hslack,
      foldCoordOdChecked_eq (base + 180) initSlack ps hbd hslack,
      foldCoordOdChecked_eq (base + 216) initSlack ps hbd hslack,
      foldCoordOdChecked_eq (base + 252) initSlack ps hbd hslack]
  rfl

private theorem buildVecEvFromPairs_eq {cap : Nat} (initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    buildVecEvFromPairs (withinPairCap 1024 ps) initSlack ps =
      foldVecEvOne ps (mkConstVec104 initSlack) := by
  unfold buildVecEvFromPairs foldVecEvOne mkConstVec104
  dsimp only
  rw [buildOctetEvFromPairs_eq 0 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 288 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 576 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 864 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 1152 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 1440 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 1728 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 2016 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 2304 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 2592 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 2880 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 3168 initSlack ps hbd hslack,
      buildOctetEvFromPairs_eq 3456 initSlack ps hbd hslack]
  rfl

private theorem buildVecOdFromPairs_eq {cap : Nat} (initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    buildVecOdFromPairs (withinPairCap 1024 ps) initSlack ps =
      foldVecOdOne ps (mkConstVec104 initSlack) := by
  unfold buildVecOdFromPairs foldVecOdOne mkConstVec104
  dsimp only
  rw [buildOctetOdFromPairs_eq 0 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 288 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 576 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 864 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 1152 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 1440 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 1728 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 2016 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 2304 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 2592 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 2880 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 3168 initSlack ps hbd hslack,
      buildOctetOdFromPairs_eq 3456 initSlack ps hbd hslack]
  rfl

private theorem buildRowsPrim_eq (ctx : MiniBandCtx128)
    (hvec : ctx.initVec128 = mkConstVec104 ctx.initSlack128)
    (hslack : 1024 * ((1 <<< 35) * ctx.mask128) ≤ ctx.initSlack128)
    (rem : Nat) (pcols : List PrimColRecord) (acc : List RowResult128)
    (k : List RowResult128 → Nat) :
    buildRowsPrim ctx rem pcols acc k =
      buildRows128 ctx rem (pcols.map toColFromPrim) acc k := by
  induction rem generalizing pcols acc with
  | zero => exact strictRevRowsPrim_eq acc [] k
  | succ rem ih =>
      cases pcols with
      | nil => exact strictRevRowsPrim_eq acc [] k
      | cons c cRest =>
          rcases c with ⟨heL, hoL, veL, voL⟩
          simp only [List.map_cons, toColFromPrim]
          unfold buildRowsPrim buildRows128
          rw [extractMasksPrimCPS_eq]
          congr 1; funext meTop; congr 1; funext meSub; congr 1; funext meQ
          rw [extractMasksPrimCPS_eq]
          congr 1; funext moTop; congr 1; funext moSub; congr 1; funext moQ
          rw [collectStagePairsAux_eq]
          simp only [List.reverseAux, boolRec_const, letPrimBool_eval, unpackFullPrimCPS_eq, unpackFull_spec]
          let ps := collectStagePairsList ctx true heL meTop meSub meQ hoL moTop moSub moQ
            (.mk heL hoL veL voL :: cRest)
          have hps : PairsBounded ctx.mask128 ps :=
            collectStagePairsList_bounded ctx true heL meTop meSub meQ hoL moTop moSub moQ _
          have hip := innerPairs_eq_foldVec ctx true heL meTop meSub meQ hoL moTop moSub moQ
            (.mk heL hoL veL voL :: cRest) ctx.initVec128 ctx.initVec128
          simp only [List.map_cons, toColFromPrim] at hip
          rw [hip, hvec,
              buildVecEvFromPairs_eq ctx.initSlack128 ps hps hslack,
              buildVecOdFromPairs_eq ctx.initSlack128 ps hps hslack,
              shrVecPrim_eq, shrVecPrim_eq]
          cases shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128
            (foldVecEvOne ps (mkConstVec104 ctx.initSlack128))
          cases shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128
            (foldVecOdOne ps (mkConstVec104 ctx.initSlack128))
          exact ih cRest _


private theorem strictRevRowRes_congr {cap : Nat} (xs acc : List RowResult128)
    (f g : List RowResult128 → Nat)
    (hfg : ∀ rows, RowsBounded cap rows → f rows = g rows)
    (hxs : RowsBounded cap xs) (hacc : RowsBounded cap acc) :
    strictRevRowRes128 xs acc f = strictRevRowRes128 xs acc g := by
  rw [strictRevRowRes_continuation xs acc f, strictRevRowRes_continuation xs acc g]
  exact hfg _ (strictRevRows_bounded xs acc hxs hacc)

private theorem buildRows_congr (ctx : MiniBandCtx128)
    (rem : Nat) (cols : List Col128) (acc : List RowResult128)
    (f g : List RowResult128 → Nat)
    (hfg : ∀ rows, RowsBounded ctx.mask128 rows → f rows = g rows)
    (hacc : RowsBounded ctx.mask128 acc) :
    buildRows128 ctx rem cols acc f = buildRows128 ctx rem cols acc g := by
  induction rem generalizing cols acc with
  | zero => exact strictRevRowRes_congr acc [] f g hfg hacc True.intro
  | succ rem ih =>
      cases cols with
      | nil => exact strictRevRowRes_congr acc [] f g hfg hacc True.intro
      | cons c cRest =>
          rcases c with ⟨heL, hoL, veL, voL⟩
          unfold buildRows128
          congr 1; funext meTop; congr 1; funext meSub; congr 1; funext meQ
          congr 1; funext moTop; congr 1; funext moSub; congr 1; funext moQ
          cases innerPairs128 ctx true heL meTop meSub meQ hoL moTop moSub moQ
            (.mk heL hoL veL voL :: cRest) ctx.initVec128 ctx.initVec128 with
          | mk tE tO =>
            have hE : VecBounded ctx.mask128
                (shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tE) :=
              shrVec_bounded _ _ _ _ tE
            have hO : VecBounded ctx.mask128
                (shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tO) :=
              shrVec_bounded _ _ _ _ tO
            revert hE hO
            cases shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tE
            cases shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tO
            intro hE hO
            exact ih cRest _ ⟨hE, hO, hacc⟩

/-! ### Stage-Three Outer Loop Equivalence and Main Theorem -/

private theorem sumRowsAtStepPrim_eq {cap : Nat}
    (initSlack mK bK kpHiK adHiK kpMidK adMidK ueP uoP : Nat)
    (rs : List RowResult128) (hrs : RowsBounded cap rs)
    (hslack : 104 * ((1 <<< 35) * cap) ≤ initSlack) (accEv accOd : Nat) :
    sumRowsAtStepPrim initSlack mK bK kpHiK adHiK kpMidK adMidK ueP uoP
        (mkWeightAtShifts ueP) (mkWeightAtShifts uoP) rs accEv accOd =
      sumRowsAtA128 initSlack mK bK kpHiK adHiK kpMidK adMidK
        (mkWeightAtShifts ueP) (mkWeightAtShifts uoP) rs accEv accOd := by
  induction rs generalizing accEv accOd with
  | nil =>
      unfold sumRowsAtStepPrim sumRowsAtA128
      elim_nat_strict
      simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
      rfl
  | cons r rs ih =>
      rcases r with ⟨veW, voW, tE, tO⟩
      rcases hrs with ⟨hE, hO, hrs'⟩
      unfold sumRowsAtStepPrim sumRowsAtA128
      rw [dotWeightPrim_eq, dotWeightPrim_eq]
      cases dotWeight104Shr10 (mkWeightAtShifts ueP) veW
      cases dotWeight104Shr10 (mkWeightAtShifts uoP) voW
      elim_nat_strict
      simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
      rw [dotPolyTreePrim_eq initSlack mK ueP hE hslack,
          dotPolyTreePrim_eq initSlack mK uoP hO hslack]
      exact ih hrs' _ _

private theorem outerStepLoopPrim_eq (ctx : MiniBandCtx128)
    (hslack : 104 * ((1 <<< 35) * ctx.mask128) ≤ ctx.initSlack128)
    (ues : List Nat) :
    ∀ (aIdx : Nat) (rowsCur : List RowResult128),
      RowsBounded ctx.mask128 rowsCur →
      ∀ (mK bK rhK kpHiK adHiK kpMidK adMidK curEvQ : Nat) (uos : List Nat) (accOut : Nat),
        outerStepLoopPrim ctx aIdx rowsCur mK bK rhK kpHiK adHiK kpMidK adMidK curEvQ ues uos accOut =
          outerALoop128 ctx aIdx rowsCur mK bK rhK kpHiK adHiK kpMidK adMidK curEvQ ues uos accOut := by
  induction ues with
  | nil =>
      intro aIdx rowsCur _ mK bK rhK kpHiK adHiK kpMidK adMidK curEvQ uos accOut
      rfl
  | cons ueP ues ih =>
      intro aIdx rowsCur hrows mK bK rhK kpHiK adHiK kpMidK adMidK curEvQ uos accOut
      cases uos with
      | nil => rfl
      | cons uoP uos =>
          unfold outerStepLoopPrim outerALoop128
          have hcond :
              (Nat.casesOn aIdx false (fun _ => Nat.beq (Nat.land aIdx 63) 0)) =
              (Nat.casesOn aIdx false (fun _ => Nat.beq (aIdx &&& 63) 0)) := rfl
          rw [hcond]
          cases (Nat.casesOn aIdx false (fun _ => Nat.beq (aIdx &&& 63) 0))
          · elim_nat_strict
            simp only [Bool.casesOn, unpackFullPrimCPS_eq, unpackFull_spec, natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr, prim_zero]
            rw [sumRowsAtStepPrim_eq _ _ _ _ _ _ _ ueP uoP rowsCur hrows hslack]
            cases sumRowsAtA128 ctx.initSlack128 mK bK kpHiK adHiK kpMidK adMidK
              (mkWeightAtShifts ueP) (mkWeightAtShifts uoP) rowsCur ctx.initSlack128 ctx.initSlack128
            elim_nat_strict
            simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
            exact ih (aIdx + 1) rowsCur hrows mK bK rhK kpHiK adHiK kpMidK adMidK _ uos _
          · elim_nat_strict
            simp only [Bool.casesOn, natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr, prim_zero, repLimbPrim_eq, maskRowsPrim_eq]
            let nmK := (1 <<< ((1472 - aIdx) * 128)) - 1
            rw [maskRowResults_continuation nmK rowsCur [],
                maskRowResults_continuation nmK rowsCur []]
            have hshrunk : RowsBounded ctx.mask128 (maskRowResults128 nmK rowsCur [] id) :=
              maskRowResults_bounded nmK rowsCur [] hrows True.intro
            simp only [unpackFullPrimCPS_eq, unpackFull_spec]
            rw [sumRowsAtStepPrim_eq _ _ _ _ _ _ _ ueP uoP _ hshrunk hslack]
            cases sumRowsAtA128 ctx.initSlack128 nmK _ _ _ _ _
              (mkWeightAtShifts ueP) (mkWeightAtShifts uoP)
              (maskRowResults128 nmK rowsCur [] id) ctx.initSlack128 ctx.initSlack128
            elim_nat_strict
            simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
            exact ih (aIdx + 1) _ hshrunk nmK _ _ _ _ _ _ _ uos _

private theorem mkMiniBandCtx_congr (f g : MiniBandCtx128 → Nat)
    (hfg : ∀ ctx : MiniBandCtx128,
      ctx.initVec128 = mkConstVec104 ctx.initSlack128 →
      1024 * ((1 <<< 35) * ctx.mask128) ≤ ctx.initSlack128 →
      104 * ((1 <<< 35) * ctx.mask128) ≤ ctx.initSlack128 →
      f ctx = g ctx) :
    mkMiniBandCtx128CPS f = mkMiniBandCtx128CPS g := by
  unfold mkMiniBandCtx128CPS
  generalize (1 <<< (1472 * 128)) = modFull
  generalize repLimbMaskStrict 1472 36 ((1 <<< 35) - (1 <<< 33)) = subBias
  generalize repLimbMaskStrict 1472 128 1 = oneLimb
  generalize repLimbMaskStrict 1472 128 ((1 <<< 126) + (1 <<< 66)) = hadOff
  generalize repLimbMaskStrict 1472 128 ((1 <<< 118) - 1) = keepWide
  generalize repLimbMaskStrict 1472 128 (1 <<< 116) = bWide
  generalize repLimbMaskStrict 1472 128 (1 <<< 126) = biasFull
  generalize repLimbMaskStrict 1472 128 (1 <<< 53) = rHalf
  generalize repLimbMaskStrict 1472 128 ((1 <<< 74) - 1) = keepMid
  generalize repLimbMaskStrict 1472 128 (1 <<< 72) = bMid
  generalize repLimbMaskStrict 1472 128 ((1 <<< 96) - 1) = keepHi
  generalize repLimbMaskStrict 1472 128 (1 <<< 94) = bHi
  generalize repLimbMaskStrict 41 128 (1 <<< 126) = bPeng
  rcases packTreeConsume 128 (1 <<< 126) 6 mkPengQ1Scaled54 with ⟨uPeng, _, _⟩
  elim_nat_strict
  simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval]
  apply hfg
  · rfl
  · have hmask_le : modFull - 1 ≤ modFull := Nat.sub_le modFull 1
    have hslack_eq : modFull <<< 68 = (1 <<< 68) * modFull := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm]; rfl
    have hmul : 1024 * ((1 <<< 35) * (modFull - 1)) ≤ (1024 * (1 <<< 35)) * modFull := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (1024 * (1 <<< 35)) hmask_le
    have hconst : 1024 * (1 <<< 35) ≤ 1 <<< 68 := by decide
    rw [hslack_eq]
    exact Nat.le_trans hmul (Nat.mul_le_mul_right modFull hconst)
  · have hmask_le : modFull - 1 ≤ modFull := Nat.sub_le modFull 1
    have hslack_eq : modFull <<< 68 = (1 <<< 68) * modFull := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm]; rfl
    have hmul : 104 * ((1 <<< 35) * (modFull - 1)) ≤ (104 * (1 <<< 35)) * modFull := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (104 * (1 <<< 35)) hmask_le
    have hconst : 104 * (1 <<< 35) ≤ 1 <<< 68 := by decide
    rw [hslack_eq]
    exact Nat.le_trans hmul (Nat.mul_le_mul_right modFull hconst)

/-- Exact unconditional equality between the zero-cache primitive-reduction engine
`computeMiniBandSuperRank` and `computeMiniBandAll128` for all `(n1Lo, count)`. -/
theorem computeMiniBandSuperRank_eq (n1Lo count : Nat) :
    computeMiniBandSuperRank n1Lo count = computeMiniBandAll128 n1Lo count := by
  unfold computeMiniBandSuperRank computeMiniBandAll128
  rw [mkExpandStepsPrim_eq, mkCtxPrimCPS_eq]
  refine mkMiniBandCtx_congr _ _ (fun ctxVal hvec hslackStageTwo hslackStageThree => ?_)
  have hprep :=
    prepColsPrim_eq ctxVal.sub35To33 (mkExpandStrideSteps 11 36 128)
      (allInnerEvenRows36.drop n1Lo) (allInnerOddRows36.drop n1Lo)
      (vePackedCols36.drop n1Lo) (voPackedCols36.drop n1Lo) []
      (fun cols =>
        buildRows128 ctxVal count cols [] fun initRows =>
        outerALoop128 ctxVal 0 initRows ctxVal.mask128 ctxVal.bias128Full ctxVal.rHalf54_128
          ctxVal.keep96_128 ctxVal.addAfter32_128 ctxVal.keep74_128 ctxVal.addAfter54_128
          (1 <<< 54) uePackedRows36 uoPackedRows36 0)
  rw [← hprep]
  congr 1; funext pcols
  rw [buildRowsPrim_eq ctxVal hvec hslackStageTwo count pcols []]
  refine buildRows_congr ctxVal count (pcols.map toColFromPrim) [] _ _ (fun initRows hrows => ?_) True.intro
  exact outerStepLoopPrim_eq ctxVal hslackStageThree uePackedRows36 0 initRows hrows
    ctxVal.mask128 ctxVal.bias128Full ctxVal.rHalf54_128
    ctxVal.keep96_128 ctxVal.addAfter32_128 ctxVal.keep74_128 ctxVal.addAfter54_128
    (1 <<< 54) uoPackedRows36 0

end TruthMines.RealGrothendieckConstant
