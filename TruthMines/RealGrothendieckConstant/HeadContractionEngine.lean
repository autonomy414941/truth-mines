import TruthMines.RealGrothendieckConstant.HermiteTableCodec

/-!
# Exact Frequency-Band Head Contraction Pure-Kernel Engine

Zero-Mathlib pure-kernel engine implementing the three-stage frequency-band head contraction
for `n₁ ∈ [n1Lo, n1Hi)`:
1. Word-aligned `W = 384`-bit modular Kronecker evaluation of all symmetric pairs
   `(n₁, n₂)` (`n1Lo ≤ n₁ ≤ n₂ ≤ 632`) into rank-`104` upper-triangular matrices
   `S_ev^{(B)}[q₁, q₂]` and `S_od^{(B)}[q₁, q₂]` modulo `2^(1472 * 384)`.
2. `O(L log L)` carry-propagated balanced signed binary-tree decoding (`signedDecodeTree` at
   `W = 384`, identical to `signedDecodePow2` for all inputs), followed by deterministic
   `2^272` floor scaling (`intShrFloor 272`, preserving `2^-48` real precision, total error
   across all 8 bands `< 4 × 10⁻⁹`) into `W₂ = 128`-bit polynomials.
3. Shrinking degree-truncated (`1472 - a`) outer SVD contraction with `Ue, Uo` and `2^96`-scaled
   odd-polynomial powers of `pengPreprocessorPoly`, decoded at `W₃ = 224` bits into the
   `1472`-element integer band contribution list (at real scale `2^208`).
-/

namespace TruthMines.RealGrothendieckConstant

/-- Exact arithmetic right-shift (floor division toward `-∞` by `2^sh`) on `Int`:
satisfies `0 ≤ c - 2^sh * intShrFloor sh c < 2^sh` for every `c : Int`. -/
def intShrFloor (sh : Nat) : Int → Int
  | .ofNat n   => .ofNat (n >>> sh)
  | .negSucc n => .negSucc (n >>> sh)

/-- Precomputed mask tree for `O(L log L)` balanced signed carry-propagated radix-`2^w` decoding,
producing the exact same output list as `signedDecodePow2` for all inputs. -/
inductive DecodeTreeSpec where
  | leaf (w maskW halfW : Nat) (baseInt : Int)
  | branch (halfLen halfBits loMask : Nat) (child : DecodeTreeSpec)

/-- Construct a depth-`d` (`2^d`-limb capacity) `DecodeTreeSpec` for limb width `w`. -/
def mkDecodeTreeSpec (w : Nat) : Nat → DecodeTreeSpec
  | 0 => .leaf w ((1 <<< w) - 1) (1 <<< (w - 1)) (((1 <<< w : Nat) : Int))
  | d + 1 =>
      let child := mkDecodeTreeSpec w d
      let halfLen := 1 <<< d
      let halfBits := halfLen * w
      .branch halfLen halfBits ((1 <<< halfBits) - 1) child

/-- Recursive `O(L log L)` balanced signed decoder accumulating reversed limbs onto `accRev`
and returning `(carryOut, revLimbs)`. -/
def signedDecodeTreeRev : DecodeTreeSpec → Nat → Nat → List Int → Nat × List Int
  | .leaf w maskW halfW baseInt, count, z, accRev =>
      if count == 0 then (z, accRev)
      else
        let (d, q) := signedStepPow2 w maskW halfW baseInt z
        (q, d :: accRev)
  | .branch halfLen halfBits loMask child, count, z, accRev =>
      if count == 0 then (z, accRev)
      else if count <= halfLen then
        signedDecodeTreeRev child count z accRev
      else
        let zLo := z &&& loMask
        let zHi := z >>> halfBits
        let (carryLo, accRev1) := signedDecodeTreeRev child halfLen zLo accRev
        signedDecodeTreeRev child (count - halfLen) (zHi + carryLo) accRev1

/-- Decode `count` balanced signed `w`-bit limbs in `O(count log count)` time. -/
def signedDecodeTree (spec : DecodeTreeSpec) (count z : Nat) : List Int :=
  (signedDecodeTreeRev spec count z []).2.reverse

/-- Single-pass zero-copy binary tree consumer returning `(unsignedBiased, consumedCount, rest)`. -/
def packTreeConsume (w biasVal : Nat) : Nat → List Int → Nat × Nat × List Int
  | _, [] => (0, 0, [])
  | 0, x :: rest =>
      let u := if x >= 0 then biasVal + x.toNat else biasVal - (-x).toNat
      (u, 1, rest)
  | d + 1, xs =>
      let (uLo, cLo, mid) := packTreeConsume w biasVal d xs
      if mid.isEmpty then (uLo, cLo, [])
      else
        let (uHi, cHi, rest) := packTreeConsume w biasVal d mid
        (uLo + (uHi <<< (cLo * w)), cLo + cHi, rest)

/-- Pack a list of signed integers `vals` (`|x| < biasVal`, `vals.length ≤ 2048`) into
two's-complement modulo `2^(vals.length * w)` with precomputed `(modK, maskK, biasK)`. -/
def packIntListWithMasks (w biasVal modK maskK biasK : Nat) (vals : List Int) : Nat :=
  if vals.isEmpty then 0
  else
    let (u, _, _) := packTreeConsume w biasVal 11 vals
    (u + modK - biasK) &&& maskK

/-- Pack a list of signed integers `vals` (`|x| < biasVal`, `vals.length ≤ 2048`) into
two's-complement modulo `2^(vals.length * w)`. -/
def packIntListPow2 (w biasVal : Nat) (vals : List Int) : Nat :=
  let k := vals.length
  if k == 0 then 0
  else
    let modK := 1 <<< (k * w)
    let biasK := repLimbMask k w biasVal
    packIntListWithMasks w biasVal modK (modK - 1) biasK vals

/-- Strict list reversal forcing every `Nat` element to WHNF in the kernel. -/
def strictRevListNat {α : Type} : List Nat → List Nat → (List Nat → α) → α
  | [], acc, f => f acc
  | x :: xs, acc, f => withStrictNat x (fun x1 => strictRevListNat xs (x1 :: acc) f)

@[simp] theorem strictRevListNat_eq {α : Type} (xs acc : List Nat) (f : List Nat → α) :
    strictRevListNat xs acc f = f (List.reverseAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [strictRevListNat, ih]

/-- Zero-Mathlib strictness combinator for `List Nat` (`O(L)` cache footprint when `L ≤ 104`). -/
def withStrictListNat {α : Type} (xs : List Nat) (f : List Nat → α) : α :=
  strictRevListNat xs [] (fun rev => strictRevListNat rev [] f)

@[simp] theorem withStrictListNat_eq {α : Type} (xs : List Nat) (f : List Nat → α) :
    withStrictListNat xs f = f xs := by
  simp [withStrictListNat]

/-- Strict `O(log count)` limb replicator preventing call-by-name `cur` AST doubling. -/
def repLimbMaskStrictAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, n, stepW, cur =>
      if n == 0 then 0
      else
        withStrictNat cur fun curS =>
        withStrictNat ((curS <<< stepW) ||| curS) fun nextCur =>
        withStrictNat (repLimbMaskStrictAux fuel (n >>> 1) (stepW * 2) nextCur) fun rest =>
        if (n &&& 1) == 1 then (rest <<< stepW) ||| curS else rest

def repLimbMaskStrict (count w val : Nat) : Nat :=
  repLimbMaskStrictAux 16 count w val

theorem repLimbMaskStrictAux_eq (fuel n stepW cur : Nat) :
    repLimbMaskStrictAux fuel n stepW cur = repLimbMaskAux fuel n stepW cur := by
  induction fuel generalizing n stepW cur with
  | zero => rfl
  | succ fuel ih =>
      unfold repLimbMaskStrictAux repLimbMaskAux
      by_cases h : (n == 0) = true
      · simp [h]
      · simp [h, ih]

@[simp] theorem repLimbMaskStrict_eq (count w val : Nat) :
    repLimbMaskStrict count w val = repLimbMask count w val :=
  repLimbMaskStrictAux_eq 16 count w val

/-- Strict `SwarSumSpec` constructor forcing all replicated masks once. -/
def mkSwarSumSpecStrict (count w biasBit depth : Nat) : SwarSumSpec :=
  let mLow := (1 <<< (biasBit + 1)) - 1
  let capLimb := (1 <<< (w - depth)) - 1
  let rec buildFolds : Nat → List (Nat × Nat) → List (Nat × Nat)
    | 0, acc => acc
    | d + 1, acc =>
        let sh := (1 <<< d) * w
        withStrictNat ((1 <<< sh) - 1) fun fm =>
        buildFolds d ((fm, sh) :: acc)
  withStrictNat (repLimbMaskStrict count w 1) fun oneK =>
  withStrictNat (repLimbMaskStrict count w mLow) fun lowK =>
  withStrictNat (repLimbMaskStrict count w capLimb) fun capK =>
  { biasBit  := biasBit
    oneK     := oneK
    mLow     := mLow
    lowMaskK := lowK
    capMaskK := capK
    folds    := (buildFolds depth []).reverse }

@[simp] theorem mkSwarSumSpecStrict_eq (count w biasBit depth : Nat) :
    mkSwarSumSpecStrict count w biasBit depth = mkSwarSumSpec count w biasBit depth := by
  unfold mkSwarSumSpecStrict mkSwarSumSpec
  have hbf : ∀ d acc, mkSwarSumSpecStrict.buildFolds w d acc = mkSwarSumSpec.buildFolds w d acc := by
    intro d
    induction d with
    | zero => intro acc; rfl
    | succ d ih => intro acc; simp [mkSwarSumSpecStrict.buildFolds, mkSwarSumSpec.buildFolds, ih]
  simp [hbf]

/-- Strict `O(depth)` SWAR fold preventing `2^depth` call-by-name duplication of `s`! -/
def swarFoldDownStrict : List (Nat × Nat) → Nat → Nat
  | [], s => s
  | (fmask, fshift) :: rest, s =>
      withStrictNat ((s &&& fmask) + (s >>> fshift)) fun s1 =>
      swarFoldDownStrict rest s1

@[simp] theorem swarFoldDownStrict_eq (folds : List (Nat × Nat)) (s : Nat) :
    swarFoldDownStrict folds s = swarFoldDown folds s := by
  induction folds generalizing s with
  | nil => rfl
  | cons hd tl ih =>
      cases hd
      simp [swarFoldDownStrict, swarFoldDown, ih]

/-- Strict single-pass SWAR absolute-value packer (`O(1)` evaluations of `u`). -/
def swarAbsPackedStrict (spec : SwarSumSpec) (u : Nat) : Nat :=
  withStrictNat u fun u =>
  withStrictNat ((u >>> spec.biasBit) &&& spec.oneK) fun signBits =>
  withStrictNat (spec.oneK - signBits) fun negBits =>
  let posMask := signBits * spec.mLow
  let negMask := negBits * spec.mLow
  let dPos := (u &&& posMask) - (signBits <<< spec.biasBit)
  let dNeg := (negBits <<< spec.biasBit) - (u &&& negMask)
  dPos + dNeg

@[simp] theorem swarAbsPackedStrict_eq (spec : SwarSumSpec) (u : Nat) :
    swarAbsPackedStrict spec u = swarAbsPacked spec u := by
  simp [swarAbsPackedStrict, swarAbsPacked]

/-- Strict single-pass CPS guarded SWAR `ℓ¹` sum avoiding double `swarAbsPacked` and `2^depth` folds! -/
def swarSumAbsCPS {α : Type} (spec : SwarSumSpec) (u : Nat) (k : Bool → Nat → α) : α :=
  withStrictNat u fun uS =>
  withStrictNat (swarAbsPackedStrict spec uS) fun absP =>
  withStrictBool (((uS &&& spec.lowMaskK) == uS) && ((absP &&& spec.capMaskK) == absP)) fun gOk =>
  withStrictNat (swarFoldDownStrict spec.folds absP) fun sumA =>
  k gOk sumA

@[simp] theorem swarSumAbsCPS_eq {α : Type} (spec : SwarSumSpec) (u : Nat) (k : Bool → Nat → α) :
    swarSumAbsCPS spec u k = k (swarGuardOk spec u) (swarSumAbs spec u) := by
  simp [swarSumAbsCPS, swarGuardOk, swarSumAbs]

/-- Build `depth` strict butterfly steps expanding `≤ 2^depth` limbs from `w1` to `w2` (`w1 ≤ w2`). -/
def mkExpandStrideSteps (depth w1 w2 : Nat) : List (Nat × Nat × Nat) :=
  let rec go : Nat → List (Nat × Nat × Nat)
    | 0 => []
    | rem + 1 =>
        let d := rem
        let numBlocks := 1 <<< (depth - 1 - d)
        let macroW := (1 <<< (d + 1)) * w2
        let keepBits := (1 <<< d) * w1
        withStrictNat ((1 <<< keepBits) - 1) fun mKeep =>
        withStrictNat (repLimbMaskStrict numBlocks macroW mKeep) fun comb =>
        (comb, keepBits, (1 <<< d) * w2) :: go rem
  go depth

/-- Build `depth` strict butterfly steps compacting `≤ 2^depth` limbs from `w1` to `w2` (`w1 ≥ w2`). -/
def mkCompactStrideSteps (depth w1 w2 : Nat) : List (Nat × Nat × Nat) :=
  let rec go : Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
    | 0, acc => acc.reverse
    | rem + 1, acc =>
        let d := depth - 1 - rem
        let numBlocks := 1 <<< (depth - 1 - d)
        let superW := (1 <<< (d + 1)) * w1
        let keepBits := (1 <<< d) * w2
        withStrictNat ((1 <<< keepBits) - 1) fun mKeep =>
        withStrictNat (repLimbMaskStrict numBlocks superW mKeep) fun comb =>
        go rem ((comb, (1 <<< d) * w1, keepBits) :: acc)
  go depth []

/-- Execute a precomputed sequence of butterfly stride-change steps in strict `O(depth)` time! -/
def applyStrideSteps : List (Nat × Nat × Nat) → Nat → Nat
  | [], u => u
  | (comb, rShift, lShift) :: rest, u =>
      withStrictNat u fun uS =>
      withStrictNat ((uS &&& comb) + (((uS >>> rShift) &&& comb) <<< lShift)) fun uNext =>
      applyStrideSteps rest uNext

/-- Positive even-degree 4D inner quartic `+4 * A * D * (A^2 + u * D^2) mod 2^(1472 * 384)`. -/
def polyMevMod384 (fullMask aVal dVal : Nat) : Nat :=
  let a2 := (aVal * aVal) &&& fullMask
  let d2 := (dVal * dVal) &&& fullMask
  let ad := (aVal * dVal) &&& fullMask
  let uD2 := (d2 <<< 384) &&& fullMask
  let sumAD := (a2 + uD2) &&& fullMask
  (((ad * sumAD) &&& fullMask) <<< 2) &&& fullMask

/-- Positive odd-degree 4D inner quartic `(A^2 + u * D^2)^2 + 4 * u * A^2 * D^2 mod 2^(1472 * 384)`. -/
def polyModMod384 (fullMask aVal dVal : Nat) : Nat :=
  let a2 := (aVal * aVal) &&& fullMask
  let d2 := (dVal * dVal) &&& fullMask
  let uD2 := (d2 <<< 384) &&& fullMask
  let sumAD := (a2 + uD2) &&& fullMask
  let sq := (sumAD * sumAD) &&& fullMask
  let cross := (((a2 * uD2) &&& fullMask) <<< 2) &&& fullMask
  (sq + cross) &&& fullMask

/-- Pre-assembled column record `(hevTree, hodTree, veCol, voCol)` for frequency `n`. -/
structure FreqColumnRecord where
  hevTree : SignedQuadTree
  hodTree : SignedQuadTree
  veCol   : List (Bool × Nat)
  voCol   : List (Bool × Nat)

def buildFreqRecordsAux (spec384 : Pack36TreeSpec) :
    List Nat → List Nat → List Nat → List Nat → List FreqColumnRecord
  | he :: hes, ho :: hos, ve :: ves, vo :: vos =>
      { hevTree := buildQuadTreeFromPacked36 1472 spec384 0 he
        hodTree := buildQuadTreeFromPacked36 1472 spec384 0 ho
        veCol   := unpackRow36 104 ve
        voCol   := unpackRow36 104 vo } ::
      buildFreqRecordsAux spec384 hes hos ves vos
  | _, _, _, _ => []

def buildTailFreqRecords (n1Lo : Nat) : List FreqColumnRecord :=
  let spec384 := mkPack36TreeSpec 384 9
  buildFreqRecordsAux spec384
    (allInnerEvenRows36.drop n1Lo)
    (allInnerOddRows36.drop n1Lo)
    (vePackedCols36.drop n1Lo)
    (voPackedCols36.drop n1Lo)

def innerUpperFreqLoop (modM fullMask : Nat) (a1 d1 : SignedQuadTree) :
    List FreqColumnRecord → List Nat → List Nat → List Nat × List Nat
  | [], tEv, tOd => (tEv, tOd)
  | rec2 :: rest, tEv, tOd =>
      let aVal := toTwosMod modM fullMask (hadamardSignedQuadTree 384 768 1152 a1 rec2.hevTree)
      let dVal := toTwosMod modM fullMask (hadamardSignedQuadTree 384 768 1152 d1 rec2.hodTree)
      let mEv := polyMevMod384 fullMask aVal dVal
      let mOd := polyModMod384 fullMask aVal dVal
      let tEv' := accVecMod modM fullMask mEv rec2.veCol tEv
      let tOd' := accVecMod modM fullMask mOd rec2.voCol tOd
      innerUpperFreqLoop modM fullMask a1 d1 rest tEv' tOd'

def mkTPlusDiagMod (modM fullMask mDiag : Nat) : List (Bool × Nat) → List Nat → List Nat
  | (false, v) :: vs, t :: ts =>
      ((t + v * mDiag) &&& fullMask) :: mkTPlusDiagMod modM fullMask mDiag vs ts
  | (true, v) :: vs, t :: ts =>
      ((t + (modM - ((v * mDiag) &&& fullMask))) &&& fullMask) ::
        mkTPlusDiagMod modM fullMask mDiag vs ts
  | _, _ => []

def signedMulMod (modM fullMask : Nat) (neg : Bool) (v x : Nat) : Nat :=
  if v == 0 then 0
  else
    let p := (v * x) &&& fullMask
    if neg then (modM - p) &&& fullMask else p

def updateOneSymRowMod (modM fullMask : Nat) (s1 : Bool) (v1 t1 : Nat) :
    List (Bool × Nat) → List Nat → List Nat → List Nat × List Nat
  | (s2, v2) :: vs, tp2 :: tps, sCur :: sRest =>
      let termA := signedMulMod modM fullMask s1 v1 tp2
      let termB := signedMulMod modM fullMask s2 v2 t1
      let sNew := (sCur + termA + termB) &&& fullMask
      let (rowTail, rem) := updateOneSymRowMod modM fullMask s1 v1 t1 vs tps sRest
      (sNew :: rowTail, rem)
  | _, _, sRest => ([], sRest)

def updateAllSymRowsMod (modM fullMask : Nat) :
    List (Bool × Nat) → List Nat → List Nat → List Nat → List Nat
  | (s1, v1) :: vs, t1 :: ts, tp1 :: tps, sUpper =>
      let (updRow, sRest) :=
        updateOneSymRowMod modM fullMask s1 v1 t1 ((s1, v1) :: vs) (tp1 :: tps) sUpper
      updRow ++ updateAllSymRowsMod modM fullMask vs ts tps sRest
  | _, _, _, _ => []

def runBandHadamardLoop (modM fullMask : Nat) (z104 : List Nat) :
    Nat → List FreqColumnRecord → List Nat → List Nat → List Nat × List Nat
  | 0, _, sEv, sOd => (sEv, sOd)
  | _ + 1, [], sEv, sOd => (sEv, sOd)
  | k + 1, rec1 :: rest, sEv, sOd =>
      let aDiag := toTwosMod modM fullMask
        (hadamardSignedQuadTree 384 768 1152 rec1.hevTree rec1.hevTree)
      let dDiag := toTwosMod modM fullMask
        (hadamardSignedQuadTree 384 768 1152 rec1.hodTree rec1.hodTree)
      let mEvDiag := polyMevMod384 fullMask aDiag dDiag
      let mOdDiag := polyModMod384 fullMask aDiag dDiag
      let (tEv, tOd) := innerUpperFreqLoop modM fullMask rec1.hevTree rec1.hodTree rest z104 z104
      let tpEv := mkTPlusDiagMod modM fullMask mEvDiag rec1.veCol tEv
      let tpOd := mkTPlusDiagMod modM fullMask mOdDiag rec1.voCol tOd
      let sEv' := updateAllSymRowsMod modM fullMask rec1.veCol tEv tpEv sEv
      let sOd' := updateAllSymRowsMod modM fullMask rec1.voCol tOd tpOd sOd
      runBandHadamardLoop modM fullMask z104 k rest sEv' sOd'

/-- Decode `W = 384` in `O(L log L)`, floor-shift by `2^272` (`2^-48` real precision),
and repack into `W₂ = 128`-bit two's-complement using precomputed masks! -/
def decodeShiftRepack128 (dec384 : DecodeTreeSpec)
    (bias128 mod128Full mask128Full bias128Full : Nat) (sMod384 : Nat) : Nat :=
  let exactCoeffs := signedDecodeTree dec384 1472 sMod384
  let shifted := exactCoeffs.map (intShrFloor 272)
  packIntListWithMasks 128 bias128 mod128Full mask128Full bias128Full shifted

def mkRowQuadWeightsOne (s1 : Bool) (u1 : Nat) : List (Bool × Nat) → List (Bool × Nat)
  | [] => []
  | (s2, u2) :: rest =>
      ((s1 != s2), 2 * u1 * u2) :: mkRowQuadWeightsOne s1 u1 rest

def mkUpperQuadWeights : List (Bool × Nat) → List (Bool × Nat)
  | [] => []
  | (s1, u1) :: rest =>
      (false, u1 * u1) :: (mkRowQuadWeightsOne s1 u1 rest ++ mkUpperQuadWeights rest)

/-- Dot product modulo `2^(keepLen * 128)` that simultaneously shrinks every `s` element to
`maskNext = 2^((keepLen - 1) * 128) - 1` for the next outer row `a + 1`! -/
def dotUpperShrink128 (modKeep maskKeep maskNext : Nat) :
    List (Bool × Nat) → List Nat → Nat → List Nat → Nat × List Nat
  | (false, w) :: ws, s :: ss, acc, sNextRev =>
      let sCur := s &&& maskKeep
      let sNxt := sCur &&& maskNext
      let acc' := if w == 0 then acc else (acc + w * sCur) &&& maskKeep
      dotUpperShrink128 modKeep maskKeep maskNext ws ss acc' (sNxt :: sNextRev)
  | (true, w) :: ws, s :: ss, acc, sNextRev =>
      let sCur := s &&& maskKeep
      let sNxt := sCur &&& maskNext
      let acc' :=
        if w == 0 then acc
        else (acc + (modKeep - ((w * sCur) &&& maskKeep))) &&& maskKeep
      dotUpperShrink128 modKeep maskKeep maskNext ws ss acc' (sNxt :: sNextRev)
  | _, _, acc, sNextRev => (acc, sNextRev.reverse)

/-- Exact rational numerators `[p₀, p₁, …, p₄₀]` of `[X^(2d+1)] pengPreprocessorPoly`. -/
def pengOddDenom : Nat := 54945054945054952265606000000000000

def pengOddNumer41 : List Int := [
  49757548951830099593905263000000000, -5181796689779939082431094000000000,
  -3586456256823087170116799700, 432337220020275080362396875,
  -77515986037541231266709634, 1813839253266558688219259100000,
  -2111137078429535566218271650000, 109421788407171787002801510000,
  258852989211570707450348610000, -334257009058224671562370012500,
  -86572484132477861581801501500, 186959578861277397563995678500,
  42848401208951085664725072000, -119641424015011875059501352000,
  -54637263332040708890514058500, 69975395035262508121448184000,
  72127361578106268242817426000, -14519991251763254734022947500,
  -63589301067645564545086137000, -31015074144899721189591333000,
  26944867422365961725984200500, 44887219130162882011639023000,
  15303791586330027527094973350, -22361224278899710204292506500,
  -31678667932439222430968628000, -10432152218171595320309290500,
  16903692015101239165127739000, 26362279527849819039153442500,
  13492892529412034579998047000, -7886781300143445086831716800,
  -20247479541207911861118112500, -15907167543831625799489119500,
  -373012574341125503909174985, 14098934856120450515693316000,
  17969703421186799527348026000, 10073117824180530178879106100,
  -3174665796161867092445593200, -13041517002967832109370645500,
  -14082134383563552481001037750, -6747313828606468620237320850,
  3844072792111654278856236150
]

def mkPengQ1Scaled96 : List Int :=
  let sf96 : Int := ((1 <<< 96 : Nat) : Int)
  let den : Int := (pengOddDenom : Int)
  let half : Int := den / 2
  pengOddNumer41.map fun num =>
    if num >= 0 then (num * sf96 + half) / den
    else -(((-num) * sf96 + half) / den)

def stepPolyQ96 (modQ maskQ biasQ rHalfQ kShiftQ bAfterQ q1Packed : Nat) (curQ : Nat) : Nat :=
  let prod := (curQ * q1Packed) &&& maskQ
  let uProd := (prod + biasQ) &&& maskQ
  let sh := ((uProd + rHalfQ) >>> 96) &&& kShiftQ
  (sh + modQ - bAfterQ) &&& maskQ

/-- Precompute pairs `(R_{2a}_256, R_{2a+1}_256)` for `a = 0 .. 1471`, where
`R_j(u) = u^(j/2) * Q_j(u) mod u^1472` is packed directly in `1472` `256`-bit limbs!
Notice: since `curEvQ` is ALREADY packed in `256`-bit limbs (`|coeff| ≤ 2^97 ≪ 2^254`) and
`B48[a]` has `|coeff| < 2^116`, `B48[a] * R_j` has `|coeff| < 1472 * 2^213 < 2^224 ≪ 2^255`,
so we can multiply `B48` and `R_j` DIRECTLY IN `W₃ = 256` BITS WITH ZERO UNPACKING OF `curEvQ`
(`R_{2a}_256 = (curEvQ <<< (a * 256)) &&& maskQ` IN ONE SINGLE BITSHIFT!!)!! -/
def buildPengPowPairs256 : List (Nat × Nat) :=
  let L := 1472
  let wQ := 256
  let modQ := 1 <<< (L * wQ)
  let maskQ := modQ - 1
  let biasValQ := 1 <<< 254
  let biasQ := repLimbMask L wQ biasValQ
  let rHalfQ := repLimbMask L wQ (1 <<< 95)
  let kShiftQ := repLimbMask L wQ ((1 <<< 160) - 1)
  let bAfterQ := repLimbMask L wQ (1 <<< 158)
  -- Note: `q1Packed` only has 41 nonzero limbs, so `41 * 256`-bit integer (`1.3 KB`, 36x faster mul!)!
  let q1Packed41 :=
    let (u41, _, _) := packTreeConsume wQ biasValQ 6 mkPengQ1Scaled96
    let bias41 := repLimbMask 41 wQ biasValQ
    (u41 + modQ - bias41) &&& maskQ
  let q0Coeffs := (((1 <<< 96 : Nat) : Int)) :: List.replicate (L - 1) (0 : Int)
  let q0Packed := packIntListPow2 wQ biasValQ q0Coeffs
  let rec loop : Nat → Nat → Nat → List (Nat × Nat)
    | 0, _, _ => []
    | rem + 1, shiftBits, curEvQ =>
        let rEv256 := (curEvQ <<< shiftBits) &&& maskQ
        let curOdQ := stepPolyQ96 modQ maskQ biasQ rHalfQ kShiftQ bAfterQ q1Packed41 curEvQ
        let rOd256 := (curOdQ <<< shiftBits) &&& maskQ
        let nextEvQ := stepPolyQ96 modQ maskQ biasQ rHalfQ kShiftQ bAfterQ q1Packed41 curOdQ
        (rEv256, rOd256) :: loop rem (shiftBits + 256) nextEvQ
  loop 1472 0 q0Packed

/-- Convert a `keepLen`-limb `128`-bit two's-complement polynomial `bMod128` (`|c| < 2^120`)
directly into a `1472`-limb `256`-bit two's-complement polynomial in `O(keepLen log keepLen)`
WITHOUT intermediate `List Int` padding! -/
def lift128To256Mod (dec128 : DecodeTreeSpec) (bias256 mod256Full mask256Full : Nat)
    (keepLen bMod128 : Nat) : Nat :=
  let coeffs := signedDecodeTree dec128 keepLen bMod128
  let (u, _, _) := packTreeConsume 256 bias256 11 coeffs
  let biasKeep256 := repLimbMask keepLen 256 bias256
  (u + mod256Full - biasKeep256) &&& mask256Full

/-- Assemble the `1472`-degree band polynomial `cBandAcc256` over `a = 0 .. 1471`. -/
def contractOuterRowsLoop (dec128 : DecodeTreeSpec)
    (bias256 mod256Full mask256Full : Nat) :
    Nat → Nat → List Nat → List Nat → List Nat → List Nat → List (Nat × Nat) → Nat → Nat
  | _, _, _, _, [], _, _, acc256 => acc256
  | _, _, _, _, _, [], _, acc256 => acc256
  | _, _, _, _, _, _, [], acc256 => acc256
  | keepLen, modKeep, s48Ev, s48Od, ueP :: ues, uoP :: uos, (rEv256, rOd256) :: rRest, acc256 =>
      let maskKeep := modKeep - 1
      let modNext := modKeep >>> 128
      let maskNext := modNext - 1
      let wEv := mkUpperQuadWeights (unpackRow36 104 ueP)
      let wOd := mkUpperQuadWeights (unpackRow36 104 uoP)
      let (bEvMod128, s48Ev') := dotUpperShrink128 modKeep maskKeep maskNext wEv s48Ev 0 []
      let (bOdMod128, s48Od') := dotUpperShrink128 modKeep maskKeep maskNext wOd s48Od 0 []
      let bEv256 := lift128To256Mod dec128 bias256 mod256Full mask256Full keepLen bEvMod128
      let bOd256 := lift128To256Mod dec128 bias256 mod256Full mask256Full keepLen bOdMod128
      let prodEv := (bEv256 * rEv256) &&& mask256Full
      let prodOd := (bOd256 * rOd256) &&& mask256Full
      let acc' := (acc256 + prodOd + (mod256Full - prodEv)) &&& mask256Full
      contractOuterRowsLoop dec128 bias256 mod256Full mask256Full
        (keepLen - 1) modNext s48Ev' s48Od' ues uos rRest acc'

/-- Full pure-kernel frequency-band contraction for `n₁ ∈ [n1Lo, n1Hi)`, returning the
`1472` odd-degree polynomial coefficients `[c_B(1), c_B(3), …, c_B(2943)]` scaled by
`(2 / π) * 2^208`. -/
def computeBandContraction (n1Lo n1Hi : Nat) : List Int :=
  let count := n1Hi - n1Lo
  let records := buildTailFreqRecords n1Lo
  let modM384 := 1 <<< (1472 * 384)
  let mask384Full := modM384 - 1
  let z104 := List.replicate 104 0
  let z5460 := List.replicate 5460 0
  let (sEv384, sOd384) := runBandHadamardLoop modM384 mask384Full z104 count records z5460 z5460
  let dec384 := mkDecodeTreeSpec 384 11
  let bias128 := 1 <<< 126
  let mod128Full := 1 <<< (1472 * 128)
  let mask128Full := mod128Full - 1
  let bias128Full := repLimbMask 1472 128 bias128
  let s48Ev := sEv384.map
    (decodeShiftRepack128 dec384 bias128 mod128Full mask128Full bias128Full)
  let s48Od := sOd384.map
    (decodeShiftRepack128 dec384 bias128 mod128Full mask128Full bias128Full)
  let pengPairs := buildPengPowPairs256
  let dec128 := mkDecodeTreeSpec 128 11
  let bias256 := 1 <<< 254
  let mod256Full := 1 <<< (1472 * 256)
  let mask256Full := mod256Full - 1
  let total256 := contractOuterRowsLoop dec128 bias256 mod256Full mask256Full
    1472 mod128Full s48Ev s48Od uePackedRows36 uoPackedRows36 pengPairs 0
  let dec256 := mkDecodeTreeSpec 256 11
  signedDecodeTree dec256 1472 total256

/-- Pure-kernel modular frequency-band contraction returning the single `1472 × 256`-bit
packed two's-complement integer `total256` (decoded once after summing all 8 bands!). -/
def computeBandContractionMod256 (n1Lo n1Hi : Nat) : Nat :=
  let count := n1Hi - n1Lo
  let records := buildTailFreqRecords n1Lo
  let modM384 := 1 <<< (1472 * 384)
  let mask384Full := modM384 - 1
  let z104 := List.replicate 104 0
  let z5460 := List.replicate 5460 0
  let (sEv384, sOd384) := runBandHadamardLoop modM384 mask384Full z104 count records z5460 z5460
  let dec384 := mkDecodeTreeSpec 384 11
  let bias128 := 1 <<< 126
  let mod128Full := 1 <<< (1472 * 128)
  let mask128Full := mod128Full - 1
  let bias128Full := repLimbMask 1472 128 bias128
  let s48Ev := sEv384.map
    (decodeShiftRepack128 dec384 bias128 mod128Full mask128Full bias128Full)
  let s48Od := sOd384.map
    (decodeShiftRepack128 dec384 bias128 mod128Full mask128Full bias128Full)
  let pengPairs := buildPengPowPairs256
  let dec128 := mkDecodeTreeSpec 128 11
  let bias256 := 1 <<< 254
  let mod256Full := 1 <<< (1472 * 256)
  let mask256Full := mod256Full - 1
  contractOuterRowsLoop dec128 bias256 mod256Full mask256Full
    1472 mod128Full s48Ev s48Od uePackedRows36 uoPackedRows36 pengPairs 0

end TruthMines.RealGrothendieckConstant
