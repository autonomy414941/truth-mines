import TruthMines.RealGrothendieckConstant.InnerWaveGaussModeChecker

/-!
# Fast Pure-Kernel Windowed 4-Stream `272`-Bit × `32`-Mode Super-Channel Inner-Wave Stage Engine

Drop-in bit-identical acceleration of `runInnerStageSteps`:
1. Splits each `68`-bit packed active-window Gaussian row `(rLo, p68)` directly by its relative
   offset `272 * ((rLo >>> 2) - qMin)` into four `272`-bit-stride residue-mod-4 degree streams
   (zero `100,000`-bit temporary shifts at stage init) and packs `32` modes per tile via a depth-`5`
   balanced binary tree into `16` windowed super-channel tiles (`tilesOk` certified).
2. Contracts all `511` active Fourier modes per frequency step via `16` reversed `32`-channel
   windowed super-limb products (`128` bignum multiplications per step instead of `512`) and merges
   the `4` `272`-bit streams once at the end of the step via `mkExpandStrideSteps 9 272 768`.
3. `sumSqCeilDiff192FastCPS` evaluates the `1,472`-degree `ℓ²` residual via an `11`-step butterfly
   reversal `applyRev2048To1472_192` and a single reversed Kronecker self-dot product
   `((d64P * d64Rev) >>> (1471 * 192)) &&& limbMask192`.
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

def withStrictList {α β : Type} (xs : List α) (f : List α → β) : β :=
  match xs with
  | [] => f []
  | h :: t => f (h :: t)

@[simp] theorem withStrictList_eq {α β : Type} (xs : List α) (f : List α → β) :
    withStrictList xs f = f xs := by
  cases xs <;> rfl

def dropStrict : {α : Type} → Nat → List α → List α
  | _, 0, xs => xs
  | _, _ + 1, [] => []
  | _, k + 1, _ :: xs => dropStrict k xs

theorem dropStrict_nil {α : Type} : ∀ k : Nat, dropStrict k ([] : List α) = []
  | 0 => rfl
  | _ + 1 => rfl

theorem dropStrict_add {α : Type} : ∀ (a b : Nat) (xs : List α),
    dropStrict a (dropStrict b xs) = dropStrict (b + a) xs
  | _, 0, _ => by simp [dropStrict]
  | a, b + 1, [] => by
      rw [Nat.succ_add]
      simp [dropStrict, dropStrict_nil]
  | a, b + 1, _ :: xs => by
      rw [Nat.succ_add]
      exact dropStrict_add a b xs

def strictRevNatsCPS {α : Type} : List Nat → List Nat → (List Nat → α) → α
  | [], acc, k => k acc
  | x :: xs, acc, k =>
      withStrictNat x fun xS =>
      strictRevNatsCPS xs (xS :: acc) k

def takeStrictRevCPS {α : Type} : Nat → List Nat → List Nat → (List Nat → α) → α
  | 0, _, acc, k => k acc
  | _, [], acc, k => k acc
  | cnt + 1, x :: xs, acc, k =>
      withStrictNat x fun xS =>
      takeStrictRevCPS cnt xs (xS :: acc) k

def takeDropStrictNatCPS {α : Type} (nDrop nTake : Nat) (xs : List Nat)
    (k : List Nat → α) : α :=
  withStrictList (dropStrict nDrop xs) fun rem =>
  takeStrictRevCPS nTake rem [] fun rev =>
  strictRevNatsCPS rev [] k

def strictRevTriples {α : Type} :
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → (List (Nat × Nat × Nat) → α) → α
  | [], acc, f => f acc
  | (a, b, c) :: xs, acc, f =>
      withStrictNat a fun aS =>
      withStrictNat b fun bS =>
      withStrictNat c fun cS =>
      strictRevTriples xs ((aS, bS, cS) :: acc) f

def withStrictTripleList {α : Type} (xs : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → α) : α :=
  strictRevTriples xs [] (fun rev => strictRevTriples rev [] f)

def withStrictSwarSumSpec {α : Type} (s : SwarSumSpec) (f : SwarSumSpec → α) : α :=
  withStrictNat s.biasBit fun biasBitS =>
  withStrictNat s.oneK fun oneKS =>
  withStrictNat s.mLow fun mLowS =>
  withStrictNat s.lowMaskK fun lowMaskKS =>
  withStrictNat s.capMaskK fun capMaskKS =>
  withStrictPairList s.folds fun foldsS =>
  f { biasBit  := biasBitS
      oneK     := oneKS
      mLow     := mLowS
      lowMaskK := lowMaskKS
      capMaskK := capMaskKS
      folds    := foldsS }

/-- `9`-step butterfly limb reversal on `512` `160`-bit limbs. -/
def mkRev512Steps160 : List (Nat × Nat) :=
  let rec go : Nat → List (Nat × Nat)
    | 0 => []
    | rem + 1 =>
        let d := rem
        let halfBits := (1 <<< d) * 160
        let blockW := 2 * halfBits
        let numBlocks := 1 <<< (8 - d)
        withStrictNat ((1 <<< halfBits) - 1) fun mHalf =>
        withStrictNat (repLimbMaskStrict numBlocks blockW mHalf) fun comb =>
        (comb, halfBits) :: go rem
  go 9

def applyRev512_160 : List (Nat × Nat) → Nat → Nat
  | [], u => u
  | (comb, hb) :: rest, u =>
      withStrictNat u fun uS =>
      withStrictNat (((uS &&& comb) <<< hb) + ((uS >>> hb) &&& comb)) fun uNext =>
      applyRev512_160 rest uNext

/-- `11`-step butterfly limb reversal on `1,472` `192`-bit limbs (`2048 -> 1472`). -/
def mkRev2048Steps192 : List (Nat × Nat) :=
  let rec go : Nat → List (Nat × Nat)
    | 0 => []
    | rem + 1 =>
        let d := rem
        let halfBits := (1 <<< d) * 192
        let blockW := 2 * halfBits
        let numBlocks := 1 <<< (10 - d)
        withStrictNat ((1 <<< halfBits) - 1) fun mHalf =>
        withStrictNat (repLimbMaskStrict numBlocks blockW mHalf) fun comb =>
        (comb, halfBits) :: go rem
  go 11

def applyRev2048To1472_192 : List (Nat × Nat) → Nat → Nat
  | [], u => u >>> (576 * 192)
  | (comb, hb) :: rest, u =>
      withStrictNat u fun uS =>
      withStrictNat (((uS &&& comb) <<< hb) + ((uS >>> hb) &&& comb)) fun uNext =>
      applyRev2048To1472_192 rest uNext

/-- Four `272`-bit-stride residue-mod-4 streams of a single mode row. -/
inductive Quad272 where
  | mk (s0 s1 s2 s3 : Nat)

/-- Relative-shifted residue-mod-4 split (`O(window)` bit-width, zero `100,000`-bit shifts). -/
def splitRow68ToQuad272Rel (comb272 qMin rLo p68 : Nat) : Quad272 :=
  if p68 == 0 then .mk 0 0 0 0
  else
    let qLo := rLo >>> 2
    let rem4 := rLo &&& 3
    let relSh := 272 * (qLo - qMin)
    withStrictNat (p68 <<< (68 * rem4)) fun pAl =>
    withStrictNat ((pAl &&& comb272) <<< relSh) fun s0 =>
    withStrictNat (((pAl >>> 68) &&& comb272) <<< relSh) fun s1 =>
    withStrictNat (((pAl >>> 136) &&& comb272) <<< relSh) fun s2 =>
    withStrictNat (((pAl >>> 204) &&& comb272) <<< relSh) fun s3 =>
    .mk s0 s1 s2 s3

/-- One windowed `32`-mode super-channel group (`4` streams sharing `(shBits, chBits)`). -/
structure SuperGroup32_272 where
  shBits     : Nat
  chBits     : Nat
  topShift31 : Nat
  chMask     : Nat
  m0         : Nat
  m1         : Nat
  m2         : Nat
  m3         : Nat

/-- One `32`-mode super-channel tile carrying windowed even and odd `SuperGroup32_272`s. -/
structure SuperTile32_272 where
  ev : SuperGroup32_272
  od : SuperGroup32_272

def minQList : Nat → Nat → List (Nat × Nat) → Nat
  | 0, cur, _ => if cur == 368 then 0 else cur
  | _, cur, [] => if cur == 368 then 0 else cur
  | k + 1, cur, (r, p) :: xs =>
      let next := if p == 0 then cur else let q := r >>> 2; if q < cur then q else cur
      minQList k next xs

def findChLen272 (mv : Nat) : Nat :=
  let rec bsearch : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo + 2
    | fuel + 1, lo, hi =>
        if lo + 1 >= hi then lo + 2
        else
          let mid := (lo + hi) >>> 1
          if mv >= (1 <<< (mid * 272)) then bsearch fuel mid hi
          else bsearch fuel lo mid
  if mv < (1 <<< (64 * 272)) then bsearch 7 0 64
  else bsearch 10 64 369

def maxNat4 (a b c d : Nat) : Nat :=
  let m1 := if a >= b then a else b
  let m2 := if c >= d then c else d
  if m1 >= m2 then m1 else m2

def revQuad272 : List Quad272 → List Quad272 → List Quad272
  | [], acc => acc
  | q :: qs, acc => revQuad272 qs (q :: acc)

inductive Collect32Res where
  | mk (quads : List Quad272) (maxMv sA sB sC sD : Nat) (okQ : Bool) (rem : List (Nat × Nat))

def collect32Quads (comb272 qMin : Nat) :
    Nat → List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Bool → List Quad272 → Collect32Res
  | 0, xs, mv, sA, sB, sC, sD, okQ, qRev =>
      .mk (revQuad272 qRev []) mv sA sB sC sD okQ xs
  | k + 1, [], mv, sA, sB, sC, sD, okQ, qRev =>
      collect32Quads comb272 qMin k [] mv sA sB sC sD okQ (.mk 0 0 0 0 :: qRev)
  | k + 1, (r, p) :: xs, mv, sA, sB, sC, sD, okQ, qRev =>
      let okHere := (p == 0) || decide (qMin <= (r >>> 2))
      match splitRow68ToQuad272Rel comb272 qMin r p with
      | .mk sa sb sc sd =>
        let mRow := maxNat4 sa sb sc sd
        let mv' := if mRow >= mv then mRow else mv
        withStrictNat mv' fun mvS =>
        withStrictNat (sA + sa) fun sAS =>
        withStrictNat (sB + sb) fun sBS =>
        withStrictNat (sC + sc) fun sCS =>
        withStrictNat (sD + sd) fun sDS =>
        withStrictBool (okQ && okHere) fun okQS =>
        collect32Quads comb272 qMin k xs mvS sAS sBS sCS sDS okQS (.mk sa sb sc sd :: qRev)

inductive PackQuadTreeRes where
  | mk (m0 m1 m2 m3 : Nat) (ok : Bool) (rem : List Quad272)

def packQuadTree (chBits cap : Nat) :
    Nat → List Quad272 → PackQuadTreeRes
  | 0, (.mk a b c d) :: rest =>
      let ok := (a < cap) && (b < cap) && (c < cap) && (d < cap)
      withStrictBool ok fun okS =>
      .mk a b c d okS rest
  | 0, [] => .mk 0 0 0 0 true []
  | d + 1, qs =>
      match packQuadTree chBits cap d qs with
      | .mk aLo bLo cLo dLo okLo qsMid =>
        match packQuadTree chBits cap d qsMid with
        | .mk aHi bHi cHi dHi okHi qsOut =>
          let sh := (1 <<< d) * chBits
          withStrictNat (aLo + (aHi <<< sh)) fun m0 =>
          withStrictNat (bLo + (bHi <<< sh)) fun m1 =>
          withStrictNat (cLo + (cHi <<< sh)) fun m2 =>
          withStrictNat (dLo + (dHi <<< sh)) fun m3 =>
          withStrictBool (okLo && okHi) fun okS =>
          .mk m0 m1 m2 m3 okS qsOut

inductive Pop32GroupRes where
  | mk (grp : SuperGroup32_272) (okGrp : Bool) (sum0 sum1 sum2 sum3 : Nat) (rem : List (Nat × Nat))

def pop32ToGroup (comb272 : Nat)
    (xs : List (Nat × Nat)) (acc0 acc1 acc2 acc3 : Nat) : Pop32GroupRes :=
  withStrictNat (minQList 32 368 xs) fun qMin =>
  withStrictNat (qMin * 272) fun shBits =>
  match collect32Quads comb272 qMin 32 xs 0 0 0 0 0 true [] with
  | .mk quads mv sA sB sC sD okQ rem =>
    withStrictNat (findChLen272 mv) fun chLen =>
    withStrictNat (chLen * 272) fun chBits =>
    withStrictNat (31 * chBits) fun topShift31 =>
    withStrictNat ((1 <<< chBits) - 1) fun chMask =>
    withStrictNat (1 <<< ((chLen - 2) * 272 + 68)) fun cap =>
    match packQuadTree chBits cap 5 quads with
    | .mk m0 m1 m2 m3 okCap _ =>
      let okAll := okQ && okCap && decide (qMin + chLen <= 369)
      withStrictBool okAll fun okS =>
      withStrictNat (acc0 + (sA <<< shBits)) fun n0 =>
      withStrictNat (acc1 + (sB <<< shBits)) fun n1 =>
      withStrictNat (acc2 + (sC <<< shBits)) fun n2 =>
      withStrictNat (acc3 + (sD <<< shBits)) fun n3 =>
      .mk { shBits := shBits, chBits := chBits, topShift31 := topShift31, chMask := chMask,
            m0 := m0, m1 := m1, m2 := m2, m3 := m3 } okS n0 n1 n2 n3 rem

def build4SuperTilesCPS {α : Type} (comb272 : Nat) :
    Nat → List (Nat × Nat) → List (Nat × Nat) →
    Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    List SuperTile32_272 →
    (List SuperTile32_272 → Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) → α
  | 0, _, _, okAcc, se0, se1, se2, se3, so0, so1, so2, so3, acc, k =>
      k acc okAcc se0 se1 se2 se3 so0 so1 so2 so3
  | cnt + 1, ges, gos, okAcc, se0, se1, se2, se3, so0, so1, so2, so3, acc, k =>
      match pop32ToGroup comb272 ges se0 se1 se2 se3 with
      | .mk grpE okE nse0 nse1 nse2 nse3 ges' =>
        match pop32ToGroup comb272 gos so0 so1 so2 so3 with
        | .mk grpO okO nso0 nso1 nso2 nso3 gos' =>
          withStrictBool (okAcc && okE && okO) fun okNext =>
          build4SuperTilesCPS comb272 cnt ges' gos' okNext
            nse0 nse1 nse2 nse3 nso0 nso1 nso2 nso3
            ({ ev := grpE, od := grpO } :: acc) k

def strictRevSuperTilesCPS {α : Type} :
    List SuperTile32_272 → List SuperTile32_272 → (List SuperTile32_272 → α) → α
  | [], acc, k => k acc
  | t :: ts, acc, k => strictRevSuperTilesCPS ts (t :: acc) k

inductive PeelOneModeRes where
  | mk (cB sB csAbs uHiNext uLoNext : Nat)

def peelOneMode160 (m160 twoB b72 uHi uLo : Nat) : PeelOneModeRes :=
  withStrictNat (uHi &&& m160) fun uP =>
  withStrictNat (uLo &&& m160) fun uN =>
  withStrictNat (uHi >>> 160) fun uHi' =>
  withStrictNat (uLo >>> 160) fun uLo' =>
  let sumPN := uP + uN
  let cmAbs := if sumPN >= twoB then sumPN - twoB else twoB - sumPN
  let smAbs := if uP >= uN then uP - uN else uN - uP
  withStrictNat ((sumPN + b72) - twoB) fun cB =>
  withStrictNat ((uP + b72) - uN) fun sB =>
  withStrictNat (cmAbs + smAbs) fun csAbs =>
  .mk cB sB csAbs uHi' uLo'

inductive PeelRevRes where
  | mk (cRev sRev csSum uHiOut uLoOut : Nat)

def peelRevTree (m160 twoB b72 eChBits oChBits : Nat) :
    Nat → Nat → Nat → PeelRevRes
  | 0, uHi, uLo =>
      match peelOneMode160 m160 twoB b72 uHi uLo with
      | .mk cB sB csAbs uHi' uLo' => .mk cB sB csAbs uHi' uLo'
  | d + 1, uHi, uLo =>
      match peelRevTree m160 twoB b72 eChBits oChBits d uHi uLo with
      | .mk cLo sLo aLo uHiMid uLoMid =>
        match peelRevTree m160 twoB b72 eChBits oChBits d uHiMid uLoMid with
        | .mk cHi sHi aHi uHiOut uLoOut =>
          let eSh := (1 <<< d) * eChBits
          let oSh := (1 <<< d) * oChBits
          withStrictNat (cHi + (cLo <<< eSh)) fun cRev =>
          withStrictNat (sHi + (sLo <<< oSh)) fun sRev =>
          withStrictNat (aLo + aHi) fun aTot =>
          .mk cRev sRev aTot uHiOut uLoOut

inductive SuperContractRes where
  | mk (ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS : Nat)

def addSuperProdShifted (shBits topShift31 chMask acc mul mat : Nat) : Nat :=
  if mat == 0 then acc
  else acc + ((((mul * mat) >>> topShift31) &&& chMask) <<< shBits)

def contractSuperTiles16 (m160 twoB b72 : Nat) :
    List SuperTile32_272 → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → SuperContractRes
  | [], _, _, ae0, ae1, ae2, ae3, ao0, ao1, ao2, ao3, sCS =>
      .mk ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS
  | (.mk (.mk esh ech ets31 ecm em0 em1 em2 em3)
         (.mk osh och ots31 ocm om0 om1 om2 om3)) :: ts,
    uHi, uLo, ae0, ae1, ae2, ae3, ao0, ao1, ao2, ao3, sCS =>
      match peelRevTree m160 twoB b72 ech och 5 uHi uLo with
      | .mk cRev sRev a32 uHi' uLo' =>
        withStrictNat (sCS + a32) fun sCS' =>
        withStrictNat (addSuperProdShifted esh ets31 ecm ae0 cRev em0) fun ae0' =>
        withStrictNat (addSuperProdShifted esh ets31 ecm ae1 cRev em1) fun ae1' =>
        withStrictNat (addSuperProdShifted esh ets31 ecm ae2 cRev em2) fun ae2' =>
        withStrictNat (addSuperProdShifted esh ets31 ecm ae3 cRev em3) fun ae3' =>
        withStrictNat (addSuperProdShifted osh ots31 ocm ao0 sRev om0) fun ao0' =>
        withStrictNat (addSuperProdShifted osh ots31 ocm ao1 sRev om1) fun ao1' =>
        withStrictNat (addSuperProdShifted osh ots31 ocm ao2 sRev om2) fun ao2' =>
        withStrictNat (addSuperProdShifted osh ots31 ocm ao3 sRev om3) fun ao3' =>
        contractSuperTiles16 m160 twoB b72 ts uHi' uLo'
          ae0' ae1' ae2' ae3' ao0' ao1' ao2' ao3' sCS'

def merge4Streams272To192Mod (st : InnerPowerStage) (rep368_272_b190 : Nat)
    (exp272To768 : List (Nat × Nat × Nat))
    (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : Nat :=
  withStrictNat (applyStrideSteps exp272To768 ((a0 + rep368_272_b190) - b0)) fun u0 =>
  withStrictNat (applyStrideSteps exp272To768 ((a1 + rep368_272_b190) - b1)) fun u1 =>
  withStrictNat (applyStrideSteps exp272To768 ((a2 + rep368_272_b190) - b2)) fun u2 =>
  withStrictNat (applyStrideSteps exp272To768 ((a3 + rep368_272_b190) - b3)) fun u3 =>
  withStrictNat (u0 + (u1 <<< 192) + (u2 <<< 384) + (u3 <<< 576)) fun uAll192 =>
  ((uAll192 + st.mod192Full - st.bias192Full) &&& st.mask192Full)

/-- Fast stage context carrying the strictly forced `InnerPowerStage`, `16` windowed `32`-mode
super-channel tiles, `11`-step `192`-bit reversal masks, and `51,360`-bit signed-magnitude `e1Mag`. -/
structure InnerFastStage where
  base            : InnerPowerStage
  e1Neg           : Bool
  e1Mag           : Nat
  g0P             : Nat
  limbMask192     : Nat
  rep1472_192_m40 : Nat
  rev512_160      : List (Nat × Nat)
  rev2048_192     : List (Nat × Nat)
  rep368_272_b190 : Nat
  exp272To768     : List (Nat × Nat × Nat)
  tilesOk         : Bool
  tiles16         : List SuperTile32_272
  biasE0          : Nat
  biasE1          : Nat
  biasE2          : Nat
  biasE3          : Nat
  biasO0          : Nat
  biasO1          : Nat
  biasO2          : Nat
  biasO3          : Nat

def withStrictFastStage {α : Type} (fst : InnerFastStage) (k : InnerFastStage → α) : α :=
  InnerFastStage.casesOn fst fun a b c d e g h i j l m n o p q r s t u v =>
    k (.mk a b c d e g h i j l m n o p q r s t u v)

@[simp] theorem withStrictFastStage_eq {α : Type}
    (fst : InnerFastStage) (k : InnerFastStage → α) :
    withStrictFastStage fst k = k fst := by
  cases fst; rfl

def mkInnerFastStageCPS {α : Type} (mBuf depthL e1Twos321 : Nat)
    (k : InnerFastStage → α) : α :=
  mkInnerPowerStageCPS mBuf depthL e1Twos321 fun base0 =>
  withStrictNat base0.mBuf fun mBufS =>
  withStrictNat base0.lBuf fun lBufS =>
  withStrictSwarSumSpec base0.specL fun specLS =>
  withStrictSwarSumSpec base0.specTail fun specTailS =>
  withStrictSwarSumSpec base0.spec192 fun spec192S =>
  withStrictTripleList base0.exp36To192 fun exp36To192S =>
  let base : InnerPowerStage := {
    base0 with
    mBuf       := mBufS
    lBuf       := lBufS
    specL      := specLS
    specTail   := specTailS
    spec192    := spec192S
    exp36To192 := exp36To192S
  }
  let biasIn := 1 <<< 158
  withStrictNat (repLimbMaskStrict 321 160 biasIn) fun bias321 =>
  withStrictNat ((e1Twos321 + bias321) &&& ((1 <<< (321 * 160)) - 1)) fun uE1 =>
  let e1Neg := uE1 < bias321
  let e1Mag0 := if e1Neg then bias321 - uE1 else uE1 - bias321
  withStrictBool e1Neg fun e1Neg =>
  withStrictNat e1Mag0 fun e1Mag =>
  withStrictNat (1 <<< 64) fun g0P =>
  withStrictNat ((1 <<< 192) - 1) fun limbMask192 =>
  withStrictNat (repLimbMaskStrict 1472 192 ((1 <<< 40) - 1)) fun rep1472_192_m40 =>
  withStrictPairList mkRev512Steps160 fun rev512_160 =>
  withStrictPairList mkRev2048Steps192 fun rev2048_192 =>
  withStrictNat (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) fun comb272 =>
  withStrictNat (repLimbMaskStrict 368 272 (1 <<< 190)) fun rep368_272_b190 =>
  withStrictTripleList (mkExpandStrideSteps 9 272 768) fun exp272To768 =>
  build4SuperTilesCPS comb272 4
    innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
    fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
  build4SuperTilesCPS comb272 4
    innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
    fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
  build4SuperTilesCPS comb272 4
    innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
    fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
  build4SuperTilesCPS comb272 4
    innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
    fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
  strictRevSuperTilesCPS t4 [] fun tiles16 =>
  withStrictNat (se0 <<< 72) fun biasE0 =>
  withStrictNat (se1 <<< 72) fun biasE1 =>
  withStrictNat (se2 <<< 72) fun biasE2 =>
  withStrictNat (se3 <<< 72) fun biasE3 =>
  withStrictNat (so0 <<< 72) fun biasO0 =>
  withStrictNat (so1 <<< 72) fun biasO1 =>
  withStrictNat (so2 <<< 72) fun biasO2 =>
  withStrictNat (so3 <<< 72) fun biasO3 =>
  k { base := base, e1Neg := e1Neg, e1Mag := e1Mag, g0P := g0P,
      limbMask192 := limbMask192, rep1472_192_m40 := rep1472_192_m40,
      rev512_160 := rev512_160, rev2048_192 := rev2048_192,
      rep368_272_b190 := rep368_272_b190, exp272To768 := exp272To768,
      tilesOk := tilesOk, tiles16 := tiles16,
      biasE0 := biasE0, biasE1 := biasE1, biasE2 := biasE2, biasE3 := biasE3,
      biasO0 := biasO0, biasO1 := biasO1, biasO2 := biasO2, biasO3 := biasO3 }

def mkInnerFastStageVal (mBuf depthL e1Twos321 : Nat) : InnerFastStage :=
  mkInnerFastStageCPS mBuf depthL e1Twos321 id

/-- `13`-op reversed Kronecker self-dot sum-of-squares replacing `40`-bit-plane slicing. -/
def sumSqCeilDiff192FastCPS {α : Type} (fst : InnerFastStage) (radCoord64 diffMod : Nat)
    (k : Bool → Nat → α) : α :=
  let st := fst.base
  withStrictNat ((diffMod + st.bias192Full) &&& st.mask192Full) fun uDiff =>
  withStrictNat (swarAbsPackedStrict st.spec192 uDiff) fun absP =>
  withStrictNat ((((absP + st.rep1472_192_sfMinus1) >>> 64) &&& st.rep1472_192_mask120) +
                 st.rep1472_192_1 * radCoord64) fun d64P =>
  withStrictBool (((uDiff &&& st.spec192.lowMaskK) == uDiff) &&
                  ((absP &&& st.spec192.capMaskK) == absP) &&
                  (radCoord64 < (1 <<< 38)) &&
                  ((d64P &&& fst.rep1472_192_m40) == d64P)) fun gOk =>
  withStrictNat (applyRev2048To1472_192 fst.rev2048_192 d64P) fun d64Rev =>
  withStrictNat (((d64P * d64Rev) >>> (1471 * 192)) &&& fst.limbMask192) fun sumSq =>
  k gOk sumSq

/-- One single inner frequency verification step (`16` windowed `32`-mode super-channel tiles). -/
def innerFastOneStep (fst : InnerFastStage) (errE1 n : Nat)
    (hevRem hodRem etaRem colRem : List Nat) (state : InnerWaveState) : InnerWaveState :=
  if !(state.okAll && fst.tilesOk) then { state with okAll := false }
  else
    let st := fst.base
    let sf := 1 <<< 64
    let m160 := (1 <<< 160) - 1
    let bias160 := 1 <<< 158
    let twoB := 1 <<< 159
    let b72 := 1 <<< 72
    withStrictNat ((state.curMod + st.biasL) &&& st.maskL) fun uAll =>
    swarSumAbsCPS st.specL uAll fun gOkL w1N =>
    withStrictNat (uAll >>> ((st.mBuf - 511) * 160)) fun uFromM511 =>
    withStrictNat (uFromM511 &&& ((1 <<< (511 * 160)) - 1)) fun uLo511 =>
    withStrictNat ((uFromM511 >>> (511 * 160)) &&& m160) fun c0U =>
    withStrictNat ((uFromM511 >>> (512 * 160)) &&& ((1 <<< (511 * 160)) - 1)) fun uHi511 =>
    withStrictNat (uHi511 + (bias160 <<< (511 * 160))) fun uHi512 =>
    withStrictNat (applyRev512_160 fst.rev512_160 (bias160 + (uLo511 <<< 160))) fun uLoFwd512 =>
    let c0Abs0 := if c0U >= bias160 then c0U - bias160 else bias160 - c0U
    let c0Mod0 :=
      if c0U > bias160 then (c0U - bias160) * fst.g0P
      else if c0U < bias160 then (st.mod192Full - (((bias160 - c0U) * fst.g0P) &&& st.mask192Full)) &&& st.mask192Full
      else 0
    withStrictNat c0Abs0 fun c0Abs =>
    withStrictNat c0Mod0 fun c0Mod =>
    match contractSuperTiles16 m160 twoB b72 fst.tiles16 uHi512 uLoFwd512 0 0 0 0 0 0 0 0 0 with
    | .mk ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 treeCS =>
      withStrictNat (merge4Streams272To192Mod st fst.rep368_272_b190 fst.exp272To768
        ae0 ae1 ae2 ae3 fst.biasE0 fst.biasE1 fst.biasE2 fst.biasE3) fun evModesMod =>
      withStrictNat (merge4Streams272To192Mod st fst.rep368_272_b190 fst.exp272To768
        ao0 ao1 ao2 ao3 fst.biasO0 fst.biasO1 fst.biasO2 fst.biasO3) fun odModesMod =>
      withStrictNat (c0Abs + treeCS) fun sumAbsCS =>
      withStrictNat (expandAlt36To192 st (hevRem.headD 0)) fun tEvP =>
      withStrictNat (expandAlt36To192 st (hodRem.headD 0)) fun tOdP =>
      withStrictNat ((c0Mod + evModesMod + (st.mod192Full - tEvP)) &&& st.mask192Full) fun diffEvMod =>
      withStrictNat ((odModesMod + (st.mod192Full - tOdP)) &&& st.mask192Full) fun diffOdMod =>
      withStrictNat ((sumAbsCS * 65536 + sf - 1) >>> 64) fun radCoord64 =>
      sumSqCeilDiff192FastCPS fst radCoord64 diffEvMod fun gDiffEv sqEv =>
      sumSqCeilDiff192FastCPS fst radCoord64 diffOdMod fun gDiffOd sqOd =>
      withStrictNat (sqEv + sqOd) fun sqDisc64 =>
      let etaWit := etaRem.headD 0
      let okEta := (w1N < (1 <<< 71)) && (etaWit >= state.errCur + 1) &&
        (let budgetDisc := etaWit - state.errCur - 1; sqDisc64 <= budgetDisc * budgetDisc)
      withStrictNat (state.propAcc96 + 4 * etaWit * (colRem.headD 0)) fun propAcc' =>
      let mkNext (nextMod nextErr : Nat) (gOkTail : Bool) : InnerWaveState := {
        curMod    := nextMod
        errCur    := nextErr
        propAcc96 := propAcc'
        okAll     := state.okAll && fst.tilesOk && gOkL && gDiffEv && gDiffOd && gOkTail && okEta
      }
      if n < 632 then
        let curNeg := uAll < st.biasL
        let curMag0 := if curNeg then st.biasL - uAll else uAll - st.biasL
        withStrictNat curMag0 fun curMag =>
        withStrictNat ((curMag * fst.e1Mag) &&& st.maskP) fun magProd =>
        withStrictNat (if curNeg != fst.e1Neg then (st.modP - magProd) &&& st.maskP else magProd) fun rawP =>
        withStrictNat ((rawP + st.biasP) &&& st.maskP) fun uP =>
        withStrictNat (uP &&& st.maskTail) fun uTLo =>
        withStrictNat (uP >>> ((160 + st.lBuf) * 160)) fun uTHi =>
        swarSumAbsCPS st.specTail uTLo fun gTLo tailLo =>
        swarSumAbsCPS st.specTail uTHi fun gTHi tailHi =>
        withStrictNat ((tailLo + tailHi + sf - 1) >>> 64) fun eTail =>
        withStrictNat ((uP >>> (160 * 160)) &&& st.maskL) fun centralU =>
        withStrictNat (((centralU + st.rHalfL) >>> 64) &&& st.kShiftL) fun nxtSh =>
        withStrictNat ((nxtSh + st.modL - st.bAfterL) &&& st.maskL) fun nxtM =>
        let eStep := eTail + (st.mBuf + 1)
        withStrictNat (state.errCur + ((w1N * errE1 + sf - 1) >>> 64) + eStep) fun nErr =>
        mkNext nxtM nErr (gTLo && gTHi)
      else
        mkNext state.curMod state.errCur true

/-- Bit-identical accelerated inner frequency verification loop (`16` windowed `32`-mode super-tiles). -/
def runInnerStageStepsFast (fst : InnerFastStage) (errE1 : Nat) :
    Nat → Nat → List Nat → List Nat → List Nat → List Nat → InnerWaveState → InnerWaveState
  | 0, _, _, _, _, _, state => state
  | steps + 1, n, hevRem, hodRem, etaRem, colRem, state =>
      withStrictInnerWaveState (innerFastOneStep fst errE1 n hevRem hodRem etaRem colRem state) fun stS =>
      withStrictNat (n + 1) fun nNext =>
      withStrictList (dropStrict 1 hevRem) fun hevNext =>
      withStrictList (dropStrict 1 hodRem) fun hodNext =>
      withStrictList (dropStrict 1 etaRem) fun etaNext =>
      withStrictList (dropStrict 1 colRem) fun colNext =>
        runInnerStageStepsFast fst errE1 steps nNext hevNext hodNext etaNext colNext stS

theorem runInnerStageStepsFast_add (fst : InnerFastStage) (errE1 : Nat) :
    ∀ (s1 s2 n : Nat) (hev hod eta col : List Nat) (st : InnerWaveState),
      runInnerStageStepsFast fst errE1 (s1 + s2) n hev hod eta col st =
        runInnerStageStepsFast fst errE1 s2 (n + s1)
          (dropStrict s1 hev) (dropStrict s1 hod) (dropStrict s1 eta) (dropStrict s1 col)
          (runInnerStageStepsFast fst errE1 s1 n hev hod eta col st)
  | 0, _, _, _, _, _, _, _ => by
      rw [Nat.zero_add, Nat.add_zero]; rfl
  | s1 + 1, s2, n, hev, hod, eta, col, st => by
      rw [Nat.succ_add]
      simp only [runInnerStageStepsFast, withStrictInnerWaveState_eq,
        withStrictNat_eq, withStrictList_eq]
      rw [runInnerStageStepsFast_add fst errE1 s1 s2 (n + 1)
        (dropStrict 1 hev) (dropStrict 1 hod) (dropStrict 1 eta) (dropStrict 1 col)
        (innerFastOneStep fst errE1 n hev hod eta col st)]
      simp only [dropStrict_add]
      have h1 : n + 1 + s1 = n + (s1 + 1) := by omega
      have h2 : 1 + s1 = s1 + 1 := by omega
      rw [h1, h2]

/-- Top-level CPS runner for a stage slice. -/
def runInnerFastSliceCPS {α : Type} (mBuf depthL steps nStart : Nat)
    (initFn : InnerFastStage → InnerWaveState)
    (k : InnerWaveState → α) : α :=
  withStrictFastStage (mkInnerFastStageVal mBuf depthL innerSeedE1Twos321) fun fst =>
  withStrictList (dropStrict nStart allInnerEvenRows36) fun hevSlice =>
  withStrictList (dropStrict nStart allInnerOddRows36) fun hodSlice =>
  withStrictList (dropStrict (nStart - 1) innerEtaHi64) fun etaSlice =>
  withStrictList (dropStrict nStart outerGershColNormHi32) fun colSlice =>
  withStrictInnerWaveState (initFn fst) fun initSt =>
  k (runInnerStageStepsFast fst innerSeedErrE1 steps nStart
      hevSlice hodSlice etaSlice colSlice initSt)

theorem chainInnerFastSlice (mBuf depthL s1 s2 nStart : Nat)
    (hn : 1 ≤ nStart)
    (initFn : InnerFastStage → InnerWaveState)
    (ckptMid : InnerWaveState)
    (endPred : InnerWaveState → Bool)
    (h1 : runInnerFastSliceCPS mBuf depthL s1 nStart initFn (fun sMid => decide (sMid = ckptMid)) = true)
    (h2 : runInnerFastSliceCPS mBuf depthL s2 (nStart + s1) (fun _ => ckptMid) endPred = true) :
    runInnerFastSliceCPS mBuf depthL (s1 + s2) nStart initFn endPred = true := by
  simp only [runInnerFastSliceCPS, withStrictFastStage_eq, withStrictList_eq,
    withStrictInnerWaveState_eq, decide_eq_true_eq] at h1 h2 ⊢
  rw [runInnerStageStepsFast_add, h1]
  simp only [dropStrict_add]
  have heta : nStart - 1 + s1 = nStart + s1 - 1 := by omega
  rw [heta]
  exact h2

end TruthMines.RealGrothendieckConstant
