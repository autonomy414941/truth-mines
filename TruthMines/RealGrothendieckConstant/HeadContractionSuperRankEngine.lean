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
  | nil => exact strictRevPrimCols_map acc [] k
  | cons he hes ih =>
      cases hos with
      | nil => exact strictRevPrimCols_map acc [] k
      | cons ho hos =>
          cases ves with
          | nil => exact strictRevPrimCols_map acc [] k
          | cons ve ves =>
              cases vos with
              | nil => exact strictRevPrimCols_map acc [] k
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
      let shFactor := @Bool.casesOn (fun _ => Nat) isDiag 3 2
      let adSumShift := ((adProd * sumAD) &&& mFull) <<< shFactor
      let mEv := ((((((adSumShift &&& mFull) + bFull) &&& mFull) >>> 54) &&& kpMid) + adMid) &&& mFull
      let sSq := (sumAD * sumAD) &&& mFull
      let pSq := (aSq * uDSq) &&& mFull
      let modRaw := @Bool.casesOn (fun _ => Nat) isDiag ((sSq <<< 1) + (pSq <<< 3)) (sSq + (pSq <<< 2))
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

private def addBlockVal (mVal : Nat) (w : Weight8) (b : Block8) : Block8 :=
  .mk (stepSignedVal w.s0 w.v0 mVal b.a0)
      (stepSignedVal w.s1 w.v1 mVal b.a1)
      (stepSignedVal w.s2 w.v2 mVal b.a2)
      (stepSignedVal w.s3 w.v3 mVal b.a3)
      (stepSignedVal w.s4 w.v4 mVal b.a4)
      (stepSignedVal w.s5 w.v5 mVal b.a5)
      (stepSignedVal w.s6 w.v6 mVal b.a6)
      (stepSignedVal w.s7 w.v7 mVal b.a7)

private theorem addVec_eq_blocks (mVal : Nat) (w : Weight104) (v : Vec104) :
    addVec104 mVal w v =
      Vec104.mk (addBlockVal mVal w.w0 v.b0) (addBlockVal mVal w.w1 v.b1)
                (addBlockVal mVal w.w2 v.b2) (addBlockVal mVal w.w3 v.b3)
                (addBlockVal mVal w.w4 v.b4) (addBlockVal mVal w.w5 v.b5)
                (addBlockVal mVal w.w6 v.b6) (addBlockVal mVal w.w7 v.b7)
                (addBlockVal mVal w.w8 v.b8) (addBlockVal mVal w.w9 v.b9)
                (addBlockVal mVal w.w10 v.b10) (addBlockVal mVal w.w11 v.b11)
                (addBlockVal mVal w.w12 v.b12) := by
  elim_all_lets_unfold

private theorem block8_mk_congr {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : Nat}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) :
    Block8.mk a0 a1 a2 a3 a4 a5 a6 a7 = Block8.mk b0 b1 b2 b3 b4 b5 b6 b7 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

private theorem foldCoordEvOne_cons_step (bHalf mSlot sh : Nat) (p : StagePairRecord)
    (ps : List StagePairRecord) (a : Nat) :
    foldCoordEvOne bHalf mSlot sh (p :: ps) a =
      foldCoordEvOne bHalf mSlot sh ps
        (stepSignedVal (mkSlotSign bHalf mSlot p.veRaw sh) (mkSlotMag bHalf mSlot p.veRaw sh) p.evVal a) :=
  letPrimNat_eval _ (fun accNext => foldCoordEvOne bHalf mSlot sh ps accNext)

private theorem foldCoordOdOne_cons_step (bHalf mSlot sh : Nat) (p : StagePairRecord)
    (ps : List StagePairRecord) (a : Nat) :
    foldCoordOdOne bHalf mSlot sh (p :: ps) a =
      foldCoordOdOne bHalf mSlot sh ps
        (stepSignedVal (mkSlotSign bHalf mSlot p.voRaw sh) (mkSlotMag bHalf mSlot p.voRaw sh) p.odVal a) :=
  letPrimNat_eval _ (fun accNext => foldCoordOdOne bHalf mSlot sh ps accNext)

private theorem foldOctetEvOne_cons (base : Nat) (p : StagePairRecord) (ps : List StagePairRecord) (b : Block8) :
    foldOctetEvOne base (p :: ps) b = foldOctetEvOne base ps (addBlockVal p.evVal (mkOctetAtShift p.veRaw base) b) :=
  block8_mk_congr
    (foldCoordEvOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) base p ps b.a0)
    (foldCoordEvOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 36) p ps b.a1)
    (foldCoordEvOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 72) p ps b.a2)
    (foldCoordEvOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 108) p ps b.a3)
    (foldCoordEvOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 144) p ps b.a4)
    (foldCoordEvOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 180) p ps b.a5)
    (foldCoordEvOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 216) p ps b.a6)
    (foldCoordEvOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 252) p ps b.a7)

private theorem foldOctetOdOne_cons (base : Nat) (p : StagePairRecord) (ps : List StagePairRecord) (b : Block8) :
    foldOctetOdOne base (p :: ps) b = foldOctetOdOne base ps (addBlockVal p.odVal (mkOctetAtShift p.voRaw base) b) :=
  block8_mk_congr
    (foldCoordOdOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) base p ps b.a0)
    (foldCoordOdOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 36) p ps b.a1)
    (foldCoordOdOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 72) p ps b.a2)
    (foldCoordOdOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 108) p ps b.a3)
    (foldCoordOdOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 144) p ps b.a4)
    (foldCoordOdOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 180) p ps b.a5)
    (foldCoordOdOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 216) p ps b.a6)
    (foldCoordOdOne_cons_step (1 <<< 35) ((1 <<< 36) - 1) (base + 252) p ps b.a7)

private theorem vec104_mk_congr
    {a0 c0 a1 c1 a2 c2 a3 c3 a4 c4 a5 c5 a6 c6 a7 c7 a8 c8 a9 c9 a10 c10 a11 c11 a12 c12 : Block8}
    (h0 : a0 = c0) (h1 : a1 = c1) (h2 : a2 = c2) (h3 : a3 = c3) (h4 : a4 = c4)
    (h5 : a5 = c5) (h6 : a6 = c6) (h7 : a7 = c7) (h8 : a8 = c8) (h9 : a9 = c9)
    (h10 : a10 = c10) (h11 : a11 = c11) (h12 : a12 = c12) :
    Vec104.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
      Vec104.mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; rfl

private theorem foldVecEvOne_cons (p : StagePairRecord) (ps : List StagePairRecord) (v : Vec104) :
    foldVecEvOne (p :: ps) v = foldVecEvOne ps (addVec104 p.evVal (mkWeightAtShifts p.veRaw) v) := by
  rw [addVec_eq_blocks]
  exact vec104_mk_congr
    (foldOctetEvOne_cons 0 p ps v.b0) (foldOctetEvOne_cons 288 p ps v.b1)
    (foldOctetEvOne_cons 576 p ps v.b2) (foldOctetEvOne_cons 864 p ps v.b3)
    (foldOctetEvOne_cons 1152 p ps v.b4) (foldOctetEvOne_cons 1440 p ps v.b5)
    (foldOctetEvOne_cons 1728 p ps v.b6) (foldOctetEvOne_cons 2016 p ps v.b7)
    (foldOctetEvOne_cons 2304 p ps v.b8) (foldOctetEvOne_cons 2592 p ps v.b9)
    (foldOctetEvOne_cons 2880 p ps v.b10) (foldOctetEvOne_cons 3168 p ps v.b11)
    (foldOctetEvOne_cons 3456 p ps v.b12)

private theorem foldVecOdOne_cons (p : StagePairRecord) (ps : List StagePairRecord) (v : Vec104) :
    foldVecOdOne (p :: ps) v = foldVecOdOne ps (addVec104 p.odVal (mkWeightAtShifts p.voRaw) v) := by
  rw [addVec_eq_blocks]
  exact vec104_mk_congr
    (foldOctetOdOne_cons 0 p ps v.b0) (foldOctetOdOne_cons 288 p ps v.b1)
    (foldOctetOdOne_cons 576 p ps v.b2) (foldOctetOdOne_cons 864 p ps v.b3)
    (foldOctetOdOne_cons 1152 p ps v.b4) (foldOctetOdOne_cons 1440 p ps v.b5)
    (foldOctetOdOne_cons 1728 p ps v.b6) (foldOctetOdOne_cons 2016 p ps v.b7)
    (foldOctetOdOne_cons 2304 p ps v.b8) (foldOctetOdOne_cons 2592 p ps v.b9)
    (foldOctetOdOne_cons 2880 p ps v.b10) (foldOctetOdOne_cons 3168 p ps v.b11)
    (foldOctetOdOne_cons 3456 p ps v.b12)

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
      change PairVec104.mk tE tO = PairVec104.mk (foldVecEvOne [] tE) (foldVecOdOne [] tO)
      rw [foldVecEvOne_nil, foldVecOdOne_nil]
  | cons c rest ih =>
      rcases c with ⟨heR, hoR, veR, voR⟩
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
      let shFactor := @Bool.casesOn (fun _ => Nat) isDiag 3 2
      let adSumShift := ((adProd * sumAD) &&& mFull) <<< shFactor
      let mEv := ((((((adSumShift &&& mFull) + bFull) &&& mFull) >>> 54) &&& kpMid) + adMid) &&& mFull
      let sSq := (sumAD * sumAD) &&& mFull
      let pSq := (aSq * uDSq) &&& mFull
      let modRaw := @Bool.casesOn (fun _ => Nat) isDiag ((sSq <<< 1) + (pSq <<< 3)) (sSq + (pSq <<< 2))
      let mOd := ((((((modRaw &&& mFull) + bFull) &&& mFull) >>> 54) &&& kpMid) + adMid) &&& mFull
      change innerPairs128 ctx false heL meTop meSub meQ hoL moTop moSub moQ (rest.map toColFromPrim)
          (addVec104 mEv (mkWeightAtShifts veR) tE) (addVec104 mOd (mkWeightAtShifts voR) tO) =
        PairVec104.mk
          (foldVecEvOne (.mk mEv veR mOd voR :: collectStagePairsList ctx false heL meTop meSub meQ hoL moTop moSub moQ rest) tE)
          (foldVecOdOne (.mk mEv veR mOd voR :: collectStagePairsList ctx false heL meTop meSub meQ hoL moTop moSub moQ rest) tO)
      exact (ih false (addVec104 mEv (mkWeightAtShifts veR) tE) (addVec104 mOd (mkWeightAtShifts voR) tO)).trans
        (congrArg₂ PairVec104.mk
          (foldVecEvOne_cons (.mk mEv veR mOd voR) _ tE).symm
          (foldVecOdOne_cons (.mk mEv veR mOd voR) _ tO).symm)

private theorem buildOctetEvFromPairs_raw (wCap : Bool) (bHalf mSlot base initSlack : Nat)
    (ps : List StagePairRecord) :
    buildOctetEvFromPairs wCap bHalf mSlot base initSlack ps =
      .mk (foldCoordEvChecked wCap bHalf mSlot base ps initSlack)
          (foldCoordEvChecked wCap bHalf mSlot (base + 36) ps initSlack)
          (foldCoordEvChecked wCap bHalf mSlot (base + 72) ps initSlack)
          (foldCoordEvChecked wCap bHalf mSlot (base + 108) ps initSlack)
          (foldCoordEvChecked wCap bHalf mSlot (base + 144) ps initSlack)
          (foldCoordEvChecked wCap bHalf mSlot (base + 180) ps initSlack)
          (foldCoordEvChecked wCap bHalf mSlot (base + 216) ps initSlack)
          (foldCoordEvChecked wCap bHalf mSlot (base + 252) ps initSlack) := by
  elim_all_lets_unfold

private theorem buildOctetOdFromPairs_raw (wCap : Bool) (bHalf mSlot base initSlack : Nat)
    (ps : List StagePairRecord) :
    buildOctetOdFromPairs wCap bHalf mSlot base initSlack ps =
      .mk (foldCoordOdChecked wCap bHalf mSlot base ps initSlack)
          (foldCoordOdChecked wCap bHalf mSlot (base + 36) ps initSlack)
          (foldCoordOdChecked wCap bHalf mSlot (base + 72) ps initSlack)
          (foldCoordOdChecked wCap bHalf mSlot (base + 108) ps initSlack)
          (foldCoordOdChecked wCap bHalf mSlot (base + 144) ps initSlack)
          (foldCoordOdChecked wCap bHalf mSlot (base + 180) ps initSlack)
          (foldCoordOdChecked wCap bHalf mSlot (base + 216) ps initSlack)
          (foldCoordOdChecked wCap bHalf mSlot (base + 252) ps initSlack) := by
  elim_all_lets_unfold

private theorem buildOctetEvFromPairs_eq {cap : Nat} (base initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    buildOctetEvFromPairs (withinPairCap 1024 ps) (1 <<< 35) ((1 <<< 36) - 1) base initSlack ps =
      foldOctetEvOne base ps (.mk initSlack initSlack initSlack initSlack
                                  initSlack initSlack initSlack initSlack) :=
  (buildOctetEvFromPairs_raw (withinPairCap 1024 ps) (1 <<< 35) ((1 <<< 36) - 1) base initSlack ps).trans
    (block8_mk_congr
      (foldCoordEvChecked_eq base initSlack ps hbd hslack)
      (foldCoordEvChecked_eq (base + 36) initSlack ps hbd hslack)
      (foldCoordEvChecked_eq (base + 72) initSlack ps hbd hslack)
      (foldCoordEvChecked_eq (base + 108) initSlack ps hbd hslack)
      (foldCoordEvChecked_eq (base + 144) initSlack ps hbd hslack)
      (foldCoordEvChecked_eq (base + 180) initSlack ps hbd hslack)
      (foldCoordEvChecked_eq (base + 216) initSlack ps hbd hslack)
      (foldCoordEvChecked_eq (base + 252) initSlack ps hbd hslack))

private theorem buildOctetOdFromPairs_eq {cap : Nat} (base initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    buildOctetOdFromPairs (withinPairCap 1024 ps) (1 <<< 35) ((1 <<< 36) - 1) base initSlack ps =
      foldOctetOdOne base ps (.mk initSlack initSlack initSlack initSlack
                                  initSlack initSlack initSlack initSlack) :=
  (buildOctetOdFromPairs_raw (withinPairCap 1024 ps) (1 <<< 35) ((1 <<< 36) - 1) base initSlack ps).trans
    (block8_mk_congr
      (foldCoordOdChecked_eq base initSlack ps hbd hslack)
      (foldCoordOdChecked_eq (base + 36) initSlack ps hbd hslack)
      (foldCoordOdChecked_eq (base + 72) initSlack ps hbd hslack)
      (foldCoordOdChecked_eq (base + 108) initSlack ps hbd hslack)
      (foldCoordOdChecked_eq (base + 144) initSlack ps hbd hslack)
      (foldCoordOdChecked_eq (base + 180) initSlack ps hbd hslack)
      (foldCoordOdChecked_eq (base + 216) initSlack ps hbd hslack)
      (foldCoordOdChecked_eq (base + 252) initSlack ps hbd hslack))

private theorem buildVecEvFromPairs_eq {cap : Nat} (initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    buildVecEvFromPairs (withinPairCap 1024 ps) initSlack ps =
      foldVecEvOne ps (mkConstVec104 initSlack) :=
  vec104_mk_congr
    (buildOctetEvFromPairs_eq 0 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 288 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 576 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 864 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 1152 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 1440 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 1728 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 2016 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 2304 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 2592 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 2880 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 3168 initSlack ps hbd hslack)
    (buildOctetEvFromPairs_eq 3456 initSlack ps hbd hslack)

private theorem buildVecOdFromPairs_eq {cap : Nat} (initSlack : Nat)
    (ps : List StagePairRecord) (hbd : PairsBounded cap ps)
    (hslack : 1024 * ((1 <<< 35) * cap) ≤ initSlack) :
    buildVecOdFromPairs (withinPairCap 1024 ps) initSlack ps =
      foldVecOdOne ps (mkConstVec104 initSlack) :=
  vec104_mk_congr
    (buildOctetOdFromPairs_eq 0 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 288 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 576 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 864 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 1152 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 1440 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 1728 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 2016 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 2304 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 2592 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 2880 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 3168 initSlack ps hbd hslack)
    (buildOctetOdFromPairs_eq 3456 initSlack ps hbd hslack)

private theorem buildRows128_succ_cons (ctx : MiniBandCtx128) (rem : Nat)
    (he1 ho1 : Nat) (ve1 vo1 : Weight104) (cRest : List Col128)
    (acc : List RowResult128) (k : List RowResult128 → Nat) :
    buildRows128 ctx (rem + 1) (.mk he1 ho1 ve1 vo1 :: cRest) acc k =
      extractBitMasks128CPS ctx.one128 ctx.limbMask128 he1 fun me33 me32 meQ =>
      extractBitMasks128CPS ctx.one128 ctx.limbMask128 ho1 fun mo33 mo32 moQ =>
      match innerPairs128 ctx true he1 me33 me32 meQ ho1 mo33 mo32 moQ
              (.mk he1 ho1 ve1 vo1 :: cRest) ctx.initVec128 ctx.initVec128 with
      | .mk tE tO =>
        buildRows128 ctx rem cRest
          (.mk ve1 vo1
            (shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tE)
            (shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tO) :: acc) k := by
  rfl

private theorem buildRowsPrim_succ_cons (ctx : MiniBandCtx128) (rem : Nat)
    (heL hoL veL voL : Nat) (cRest : List PrimColRecord)
    (acc : List RowResult128) (k : List RowResult128 → Nat) :
    buildRowsPrim ctx (rem + 1) (.mk heL hoL veL voL :: cRest) acc k =
      extractMasksPrimCPS ctx.one128 ctx.limbMask128 heL fun meTop meSub meQ =>
      extractMasksPrimCPS ctx.one128 ctx.limbMask128 hoL fun moTop moSub moQ =>
      collectStagePairsAux ctx true heL meTop meSub meQ hoL moTop moSub moQ
        (.mk heL hoL veL voL :: cRest) [] fun pairs =>
      let okCap := withinPairCap 1024 pairs
      let tE := buildVecEvFromPairs okCap ctx.initSlack128 pairs
      let tO := buildVecOdFromPairs okCap ctx.initSlack128 pairs
      unpackFullPrimCPS veL fun veW =>
      unpackFullPrimCPS voL fun voW =>
      buildRowsPrim ctx rem cRest
        (.mk veW voW
          (shrVecPrim ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tE)
          (shrVecPrim ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tO) :: acc) k := by
  change (extractMasksPrimCPS ctx.one128 ctx.limbMask128 heL fun meTop meSub meQ =>
    extractMasksPrimCPS ctx.one128 ctx.limbMask128 hoL fun moTop moSub moQ =>
    collectStagePairsAux ctx true heL meTop meSub meQ hoL moTop moSub moQ
      (.mk heL hoL veL voL :: cRest) [] fun pairs => _) = _
  congr 1; funext meTop meSub meQ
  congr 1; funext moTop moSub moQ
  congr 1; funext pairs
  cases withinPairCap 1024 pairs <;> rfl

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
          change buildRowsPrim ctx (rem + 1) (.mk heL hoL veL voL :: cRest) acc k =
            buildRows128 ctx (rem + 1)
              (.mk heL hoL (mkWeightAtShifts veL) (mkWeightAtShifts voL) :: cRest.map toColFromPrim) acc k
          rw [buildRowsPrim_succ_cons, buildRows128_succ_cons]
          rw [extractMasksPrimCPS_eq]
          congr 1; funext meTop meSub meQ
          rw [extractMasksPrimCPS_eq]
          congr 1; funext moTop moSub moQ
          rw [collectStagePairsAux_eq]
          dsimp only [List.reverseAux]
          rw [unpackFullPrimCPS_eq, unpackFull_spec, unpackFullPrimCPS_eq, unpackFull_spec]
          let ps := collectStagePairsList ctx true heL meTop meSub meQ hoL moTop moSub moQ
            (.mk heL hoL veL voL :: cRest)
          have hps : PairsBounded ctx.mask128 ps :=
            collectStagePairsList_bounded ctx true heL meTop meSub meQ hoL moTop moSub moQ _
          have hip := innerPairs_eq_foldVec ctx true heL meTop meSub meQ hoL moTop moSub moQ
            (.mk heL hoL veL voL :: cRest) ctx.initVec128 ctx.initVec128
          change innerPairs128 ctx true heL meTop meSub meQ hoL moTop moSub moQ
            (.mk heL hoL (mkWeightAtShifts veL) (mkWeightAtShifts voL) :: cRest.map toColFromPrim)
            ctx.initVec128 ctx.initVec128 = _ at hip
          rw [hip]
          dsimp only []
          rw [hvec,
              buildVecEvFromPairs_eq ctx.initSlack128 ps hps hslack,
              buildVecOdFromPairs_eq ctx.initSlack128 ps hps hslack,
              shrVecPrim_eq, shrVecPrim_eq]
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
          rw [buildRows128_succ_cons, buildRows128_succ_cons]
          congr 1; funext meTop meSub meQ
          congr 1; funext moTop moSub moQ
          cases innerPairs128 ctx true heL meTop meSub meQ hoL moTop moSub moQ
            (.mk heL hoL veL voL :: cRest) ctx.initVec128 ctx.initVec128 with
          | mk tE tO =>
            exact ih cRest _ ⟨shrVec_bounded _ _ _ _ tE, shrVec_bounded _ _ _ _ tO, hacc⟩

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
      generalize mkWeightAtShifts ueP = ueW
      generalize mkWeightAtShifts uoP = uoW
      unfold sumRowsAtStepPrim sumRowsAtA128
      elim_nat_strict
      simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
  | cons r rs ih =>
      rcases r with ⟨veW, voW, tE, tO⟩
      rcases hrs with ⟨hE, hO, hrs'⟩
      unfold sumRowsAtStepPrim sumRowsAtA128
      rw [dotWeightPrim_eq, dotWeightPrim_eq]
      cases dotWeight104Shr10 (mkWeightAtShifts ueP) veW
      cases dotWeight104Shr10 (mkWeightAtShifts uoP) voW
      generalize hueW : mkWeightAtShifts ueP = ueW
      generalize huoW : mkWeightAtShifts uoP = uoW
      elim_nat_strict
      simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
      rw [← hueW, ← huoW,
          dotPolyTreePrim_eq initSlack mK ueP hE hslack,
          dotPolyTreePrim_eq initSlack mK uoP hO hslack]
      exact ih hrs' _ _

open Lean Meta Elab Tactic in
private partial def stepBrecOnce (e : Expr) : MetaM Expr :=
  withConfig (fun c => { c with zeta := false, zetaDelta := false }) do
    let mut cur := e.headBeta
    for _ in [0:12] do
      if cur.isLet then break
      let fn := cur.getAppFn
      if fn.isConstOf ``Bool.casesOn || fn.isConstOf ``Bool.rec then break
      if let Expr.const nm us := fn then
        if nm == ``outerStepLoopPrim || nm == ``outerALoop128 ||
           nm.toString.endsWith "._f" ||
           (match nm with | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn_" | _ => false) then
          if let some ci := (← getEnv).find? nm then
            if ci.hasValue then
              cur := (ci.instantiateValueLevelParams! us).beta cur.getAppArgs
              continue
      let nxt ← whnfCore cur
      if nxt == cur then break
      cur := nxt.headBeta
    return cur

open Lean Meta Elab Tactic in
elab "step_outer_loop" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := tgt.eq? | throwError "expected eq"
  let lhs' ← stepBrecOnce lhs
  let rhs' ← stepBrecOnce rhs
  let newGoal ← goal.replaceTargetDefEq (← mkEq lhs' rhs')
  replaceMainGoal [newGoal]

open Lean Meta Elab Tactic in
elab "exact_outer_ih " ihStx:ident ppSpace hrStx:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← withConfig (fun c => { c with zeta := false, zetaDelta := false }) (whnfCore (← instantiateMVars (← goal.getType)))
  let some (_, lhs0, _) := tgt.eq? | throwError m!"expected eq, got {tgt}"
  let mut lhs := lhs0.consumeMData.headBeta.consumeMData
  for _ in [0:16] do
    lhs := lhs.consumeMData
    if let Expr.letE _ _ v b _ := lhs then
      lhs := (b.instantiate1 v).headBeta
    else if lhs.isHeadBetaTarget then
      lhs := lhs.headBeta
    else
      break
  let args := lhs.consumeMData.getAppArgs
  if args.size < 12 then throwError m!"unexpected arg count {args.size} on {lhs}"
  let base := args.size - 12
  let ihExpr ← elabTerm ihStx none
  let hrExpr ← elabTerm hrStx none
  let prf := mkAppN ihExpr #[
    args[base]!, args[base + 1]!, hrExpr,
    args[base + 2]!, args[base + 3]!, args[base + 4]!, args[base + 5]!,
    args[base + 6]!, args[base + 7]!, args[base + 8]!, args[base + 9]!,
    args[base + 10]!, args[base + 11]!
  ]
  goal.assign prf
  replaceMainGoal []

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
          step_outer_loop
          have hcond :
              (@Nat.casesOn (fun _ => Bool) aIdx false (fun _ => Nat.beq (Nat.land aIdx 63) 0)) =
              (@Nat.casesOn (fun _ => Bool) aIdx false (fun _ => Nat.beq (aIdx &&& 63) 0)) := rfl
          rw [hcond]
          cases (@Nat.casesOn (fun _ => Bool) aIdx false (fun _ => Nat.beq (aIdx &&& 63) 0))
          · elim_nat_strict
            simp only [Bool.casesOn, unpackFullPrimCPS_eq, unpackFull_spec, natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr, prim_zero]
            rw [sumRowsAtStepPrim_eq _ _ _ _ _ _ _ ueP uoP rowsCur hrows hslack]
            cases sumRowsAtA128 ctx.initSlack128 mK bK kpHiK adHiK kpMidK adMidK
              (mkWeightAtShifts ueP) (mkWeightAtShifts uoP) rowsCur ctx.initSlack128 ctx.initSlack128
            elim_nat_strict
            simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
            exact_outer_ih ih hrows
          · dsimp (config := { zeta := false, zetaDelta := false }) only [Bool.casesOn]
            simp (config := { zeta := false, zetaDelta := false }) only [prim_sub, prim_mul, prim_shl, repLimbPrim_eq]
            generalize (1 <<< 94) = c94
            generalize (1 <<< 72) = c72
            elim_nat_strict
            simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_shl, prim_shr, prim_zero, maskRowsPrim_eq]
            let nmK := (1 <<< ((1472 - aIdx) * 128)) - 1
            conv_lhs => rw [maskRowResults_continuation nmK rowsCur []]
            conv_rhs => rw [maskRowResults_continuation nmK rowsCur []]
            have hshrunk : RowsBounded ctx.mask128 (maskRowResults128 nmK rowsCur [] id) :=
              maskRowResults_bounded nmK rowsCur [] hrows True.intro
            simp only [unpackFullPrimCPS_eq, unpackFull_spec]
            rw [sumRowsAtStepPrim_eq _ _ _ _ _ _ _ ueP uoP _ hshrunk hslack]
            cases sumRowsAtA128 ctx.initSlack128 nmK _ _ _ _ _
              (mkWeightAtShifts ueP) (mkWeightAtShifts uoP)
              (maskRowResults128 nmK rowsCur [] id) ctx.initSlack128 ctx.initSlack128
            elim_nat_strict
            simp only [natRec_const_zero, natRec_const_lit, letPrimNat_eval, letStrict_eval, prim_add, prim_sub, prim_mul, prim_land, prim_lor, prim_shl, prim_shr, prim_beq, prim_zero]
            exact_outer_ih ih hshrunk

private theorem shift_bound_1024 : 1024 * (1 <<< 35) ≤ 1 <<< 68 := by
  have h1 : 1024 = 2 ^ 10 := rfl
  rw [h1, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by decide)

private theorem shift_bound_104 : 104 * (1 <<< 35) ≤ 1 <<< 68 :=
  Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 104 ≤ 1024)) shift_bound_1024

private theorem slack_bound_1024 (mod128 : Nat) :
    1024 * ((1 <<< 35) * (mod128 - 1)) ≤ mod128 <<< 68 := by
  have hmask_le : mod128 - 1 ≤ mod128 := Nat.sub_le mod128 1
  have hslack_eq : mod128 <<< 68 = (1 <<< 68) * mod128 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm]
  have hmul : 1024 * ((1 <<< 35) * (mod128 - 1)) ≤ (1024 * (1 <<< 35)) * mod128 := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (1024 * (1 <<< 35)) hmask_le
  rw [hslack_eq]
  exact Nat.le_trans hmul (Nat.mul_le_mul_right mod128 shift_bound_1024)

private theorem slack_bound_104 (mod128 : Nat) :
    104 * ((1 <<< 35) * (mod128 - 1)) ≤ mod128 <<< 68 := by
  have hmask_le : mod128 - 1 ≤ mod128 := Nat.sub_le mod128 1
  have hslack_eq : mod128 <<< 68 = (1 <<< 68) * mod128 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm]
  have hmul : 104 * ((1 <<< 35) * (mod128 - 1)) ≤ (104 * (1 <<< 35)) * mod128 := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (104 * (1 <<< 35)) hmask_le
  rw [hslack_eq]
  exact Nat.le_trans hmul (Nat.mul_le_mul_right mod128 shift_bound_104)

private def theMiniBandCtx128Val : MiniBandCtx128 :=
  let sub35To33 := repLimbMaskStrict 1472 36 ((1 <<< 35) - (1 <<< 33))
  let one128 := repLimbMaskStrict 1472 128 1
  let limbMask128 := (1 <<< 128) - 1
  let mod128 := 1 <<< (1472 * 128)
  let mask128 := mod128 - 1
  let initSlack128 := mod128 <<< 68
  let initVec128 := mkConstVec104 initSlack128
  let hadOffset128 := repLimbMaskStrict 1472 128 ((1 <<< 126) + (1 <<< 66))
  let keep118_128 := repLimbMaskStrict 1472 128 ((1 <<< 118) - 1)
  let negBias116_128 := mod128 - repLimbMaskStrict 1472 128 (1 <<< 116)
  let bias128Full := repLimbMaskStrict 1472 128 (1 <<< 126)
  let rHalf54_128 := repLimbMaskStrict 1472 128 (1 <<< 53)
  let keep74_128 := repLimbMaskStrict 1472 128 ((1 <<< 74) - 1)
  let addAfter54_128 := mod128 - repLimbMaskStrict 1472 128 (1 <<< 72)
  let keep96_128 := repLimbMaskStrict 1472 128 ((1 <<< 96) - 1)
  let addAfter32_128 := mod128 - repLimbMaskStrict 1472 128 (1 <<< 94)
  let u41 := (packTreeConsume 128 (1 <<< 126) 6 mkPengQ1Scaled54).1
  let q1Packed41_128 := (u41 + mod128 - repLimbMaskStrict 41 128 (1 <<< 126)) &&& mask128
  { sub35To33 := sub35To33, one128 := one128, limbMask128 := limbMask128,
    mod128 := mod128, mask128 := mask128, initSlack128 := initSlack128,
    initVec128 := initVec128, hadOffset128 := hadOffset128,
    keep118_128 := keep118_128, negBias116_128 := negBias116_128,
    bias128Full := bias128Full, rHalf54_128 := rHalf54_128,
    keep74_128 := keep74_128, addAfter54_128 := addAfter54_128,
    keep96_128 := keep96_128, addAfter32_128 := addAfter32_128,
    q1Packed41_128 := q1Packed41_128 }

private theorem mkMiniBandCtx128CPS_eval (k : MiniBandCtx128 → Nat) :
    mkMiniBandCtx128CPS k = k theMiniBandCtx128Val := by
  elim_all_lets_unfold

private theorem mkMiniBandCtx_congr (f g : MiniBandCtx128 → Nat)
    (hfg : ∀ ctx : MiniBandCtx128,
      ctx.initVec128 = mkConstVec104 ctx.initSlack128 →
      1024 * ((1 <<< 35) * ctx.mask128) ≤ ctx.initSlack128 →
      104 * ((1 <<< 35) * ctx.mask128) ≤ ctx.initSlack128 →
      f ctx = g ctx) :
    mkMiniBandCtx128CPS f = mkMiniBandCtx128CPS g :=
  (mkMiniBandCtx128CPS_eval f).trans
    ((hfg theMiniBandCtx128Val rfl
        (slack_bound_1024 (1 <<< (1472 * 128)))
        (slack_bound_104 (1 <<< (1472 * 128)))).trans
      (mkMiniBandCtx128CPS_eval g).symm)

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
  dsimp only [List.map] at hprep
  rw [← hprep]
  congr 1; funext pcols
  rw [buildRowsPrim_eq ctxVal hvec hslackStageTwo count pcols []]
  refine buildRows_congr ctxVal count (pcols.map toColFromPrim) [] _ _ (fun initRows hrows => ?_) True.intro
  exact outerStepLoopPrim_eq ctxVal hslackStageThree uePackedRows36 0 initRows hrows
    ctxVal.mask128 ctxVal.bias128Full ctxVal.rHalf54_128
    ctxVal.keep96_128 ctxVal.addAfter32_128 ctxVal.keep74_128 ctxVal.addAfter54_128
    (1 <<< 54) uoPackedRows36 0

end TruthMines.RealGrothendieckConstant
