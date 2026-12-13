import TruthMines.RealGrothendieckConstant.HeadContractionEngine
import TruthMines.RealGrothendieckConstant.OuterHermiteWitnessTables

/-!
# Zero-List Strict SWAR Outer Hermite–Fourier Pure-Kernel Verification Engine

Pure-kernel verification routines (zero Mathlib imports, zero `List Int` convolution loops,
strict `O(log L)` SWAR folds and butterfly stride expansions) for:
1. Pure-`Nat` SWAR degree-10 Taylor + 10-squaring Gaussian profile seed `φ(U(s))` and 60-term
   Kummer `erf` profile `q₀(U(s))` at scale `2^112` across `[-720, 720]`.
2. Algebraic verification of all `2,944` rational `π` / square-root scale brackets and
   `2,942` recurrence step square-root witnesses.
3. Zero-unpack strict SWAR 2,943-step Turán quadratic Lyapunov recurrence checking the `ℓ¹` Fourier
   residual against the rank-`104` SVD tables `(Ue, Ve)` and `(Uo, Vo)` across all `721` modes
   using `80`-bit unsigned-biased right-factor rows and `10`-step butterfly stride expansion.
4. Pure-`Nat` unsigned-biased Kronecker Gram matrix + Gershgorin column-norm and right-factor `ℓ¹` checks.
-/

namespace TruthMines.RealGrothendieckConstant

/-- Round-to-nearest signed integer division `round(val / denom)` returning `(quot, |rem|)`. -/
def roundDivSigned (val : Int) (denom : Nat) : Int × Nat :=
  let d : Int := (denom : Int)
  let half : Int := ((denom / 2 : Nat) : Int)
  let q : Int :=
    if val >= 0 then (val + half) / d
    else -(((-val) + half) / d)
  let rem : Int := val - q * d
  (q, rem.natAbs)

/-- Strict pair of `Nat`s whose fields are pre-forced to WHNF before construction. -/
structure StrictPairNat where
  fst : Nat
  snd : Nat

/-- Pure-`Nat` strict round-to-nearest signed division on a `256`-bit `+ 2^254`-biased limb `uLimb`. -/
def roundDivBiased256 (uLimb denom : Nat) : StrictPairNat :=
  let bias := 1 <<< 254
  let half := denom / 2
  if uLimb >= bias then
    let mag := uLimb - bias
    let qMag := (mag + half) / denom
    let qProd := qMag * denom
    let rem := if mag >= qProd then mag - qProd else qProd - mag
    withStrictNat (bias + qMag) fun uOut =>
    withStrictNat rem fun remS => .mk uOut remS
  else
    let mag := bias - uLimb
    let qMag := (mag + half) / denom
    let qProd := qMag * denom
    let rem := if mag >= qProd then mag - qProd else qProd - mag
    withStrictNat (bias - qMag) fun uOut =>
    withStrictNat rem fun remS => .mk uOut remS

/-- Pure-`Nat` `O(log count)`-depth divide-and-conquer window rounder over `count` (`≤ 2^d`)
`256`-bit `+ 2^254`-biased limbs (zero CPS continuations, zero `Prod` projection duplication). -/
def roundWindow256 (denom m256 : Nat) : Nat → Nat → Nat → StrictPairNat
  | _, 0, _ => .mk 0 0
  | 0, _, u => roundDivBiased256 (u &&& m256) denom
  | d + 1, count, u =>
      let half := 1 <<< d
      if count <= half then
        roundWindow256 denom m256 d count u
      else
        withStrictNat u fun uS =>
        let halfBits := half * 256
        withStrictNat (uS &&& ((1 <<< halfBits) - 1)) fun uLo =>
        withStrictNat (uS >>> halfBits) fun uHi =>
        match roundWindow256 denom m256 d half uLo with
        | .mk outLo remLo =>
          match roundWindow256 denom m256 d (count - half) uHi with
          | .mk outHi remHi =>
            withStrictNat (outLo + (outHi <<< halfBits)) fun merged =>
            withStrictNat (remLo + remHi) fun remTot =>
            .mk merged remTot

/-- Guarded pure-`Nat` CPS `ℓ¹` norm of a `(2*m + 1)`-limb `256`-bit two's-complement polynomial. -/
def sumAbsTwos256CPS {α : Type} (m polyTwos : Nat) (k : Bool → Nat → α) : α :=
  let len := 2 * m + 1
  withStrictNat ((1 <<< (len * 256)) - 1) fun mask =>
  withStrictNat (repLimbMaskStrict len 256 (1 <<< 254)) fun bias =>
  withStrictNat ((polyTwos + bias) &&& mask) fun u =>
  swarSumAbsCPS (mkSwarSumSpecStrict len 256 254 11) u k

/-- Add `ntTwos` (`[-mnt .. mnt]`) centered into `accTwos` (`[-fkeep .. fkeep]`) in pure `Nat` CPS. -/
def addCenteredTwos256CPS {α : Type} (fkeep mnt accTwos ntTwos : Nat)
    (k : Bool → Nat → α) : α :=
  let lnt := 2 * mnt + 1
  let lkeep := 2 * fkeep + 1
  let pad := fkeep - mnt
  let biasVal := 1 <<< 254
  withStrictNat ((1 <<< (lnt * 256)) - 1) fun maskNt =>
  withStrictNat (repLimbMaskStrict lnt 256 biasVal) fun biasNt =>
  withStrictNat (repLimbMaskStrict lnt 256 ((1 <<< 255) - 1)) fun lowNt =>
  withStrictNat ((ntTwos + biasNt) &&& maskNt) fun uNt =>
  withStrictBool ((uNt &&& lowNt) == uNt) fun gOk =>
  withStrictNat (1 <<< (lkeep * 256)) fun modKeep =>
  withStrictNat (modKeep - 1) fun maskKeep =>
  let padBits := pad * 256
  withStrictNat ((accTwos + (uNt <<< padBits) + modKeep - (biasNt <<< padBits)) &&& maskKeep) fun res =>
  k gOk res

/-- Pure-`Nat` CPS symmetric seed convolution at `W = 256, SF = 2^112`. -/
def convOuterSeedCPS {α : Type} (aTwos ma bTwos mb mkeep : Nat) (negate : Bool) (extraDiv : Nat)
    (k : Bool → Nat → Nat → Nat → α) : α :=
  let sf := 1 <<< 112
  let biasVal := 1 <<< 254
  let la := 2 * ma + 1
  let lb := 2 * mb + 1
  let lc := la + lb - 1
  withStrictNat (1 <<< (lc * 256)) fun modC =>
  withStrictNat (modC - 1) fun maskC =>
  withStrictNat ((1 <<< (la * 256)) - 1) fun maskA =>
  withStrictNat (repLimbMaskStrict la 256 biasVal) fun biasA =>
  withStrictNat (repLimbMaskStrict la 256 ((1 <<< 255) - 1)) fun lowA =>
  withStrictNat ((aTwos + biasA) &&& maskA) fun ua =>
  withStrictBool ((ua &&& lowA) == ua) fun gA =>
  withStrictNat ((ua + modC - biasA) &&& maskC) fun pa0 =>
  withStrictNat (if negate then (modC - pa0) &&& maskC else pa0) fun pa =>
  withStrictNat ((1 <<< (lb * 256)) - 1) fun maskB =>
  withStrictNat (repLimbMaskStrict lb 256 biasVal) fun biasB =>
  withStrictNat (repLimbMaskStrict lb 256 ((1 <<< 255) - 1)) fun lowB =>
  withStrictNat ((bTwos + biasB) &&& maskB) fun ub =>
  withStrictBool ((ub &&& lowB) == ub) fun gB =>
  withStrictNat ((ub + modC - biasB) &&& maskC) fun pb =>
  withStrictNat ((pa * pb) &&& maskC) fun prod =>
  withStrictNat (repLimbMaskStrict lc 256 biasVal) fun biasC =>
  withStrictNat (repLimbMaskStrict lc 256 ((1 <<< 255) - 1)) fun lowC =>
  withStrictNat ((prod + biasC) &&& maskC) fun uProd =>
  withStrictBool ((uProd &&& lowC) == uProd) fun gC =>
  let mc := ma + mb
  let mout := if mc <= mkeep then mc else mkeep
  let loIdx := mc - mout
  let winLen := 2 * mout + 1
  let runRest (gTail : Bool) (errTail : Nat) : α :=
    let denom := extraDiv * sf
    withStrictNat ((1 <<< (winLen * 256)) - 1) fun maskOut =>
    withStrictNat ((uProd >>> (loIdx * 256)) &&& maskOut) fun uWin =>
    match roundWindow256 denom ((1 <<< 256) - 1) 11 winLen uWin with
    | .mk uOut errWin =>
    withStrictNat (1 <<< (winLen * 256)) fun modOut =>
    withStrictNat (repLimbMaskStrict winLen 256 biasVal) fun biasOut =>
    withStrictNat ((uOut + modOut - biasOut) &&& maskOut) fun outTwos =>
    withStrictNat ((errTail + errWin + denom - 1) / denom) fun errTot =>
    withStrictBool (gA && gB && gC && gTail) fun gAll =>
    k gAll outTwos mout errTot
  if loIdx == 0 then
    runRest true 0
  else
    let specT := mkSwarSumSpecStrict loIdx 256 254 10
    withStrictNat (uProd &&& ((1 <<< (loIdx * 256)) - 1)) fun uLo =>
    withStrictNat (uProd >>> ((loIdx + winLen) * 256)) fun uHi =>
    swarSumAbsCPS specT uLo fun g1 s1 =>
    swarSumAbsCPS specT uHi fun g2 s2 =>
    runRest (g1 && g2) (s1 + s2)

/-- Sum of `x.natAbs` over `List Int` (used only on tiny 65-element static `dU` spec). -/
def sumNatAbs (xs : List Int) : Nat :=
  xs.foldl (fun acc x => acc + x.natAbs) 0

/-- Build quantized `d_U` (`[-32 .. 32]`) at `SF = 2^112` and its quantization ULP count `uQErr`. -/
def buildOuterDUSpec : List Int × Nat :=
  let sf : Int := ((1 <<< 112 : Nat) : Int)
  let modes : List (Nat × Int × Nat) := [
    (1,  1225, 256),
    (3,  -245, 768),
    (5,  49,   1280),
    (7,  -5,   1792),
    (8,  -683664790512221,  5000000000000000),
    (16, 210251029030421,   2500000000000000),
    (24, -2136926142618817, 50000000000000000),
    (32, 3815733882548219,  250000000000000000)
  ]
  let rec setAt : List Int → Nat → Int → List Int
    | [], _, _ => []
    | _ :: xs, 0, v => v :: xs
    | x :: xs, i + 1, v => x :: setAt xs i v
  let init := List.replicate 65 (0 : Int)
  modes.foldl (fun (arr, qErr) (m, num, den) =>
    let (q, rem) := roundDivSigned (num * sf) (2 * den)
    let arr1 := setAt arr (32 + m) q
    let arr2 := setAt arr1 (32 - m) (-q)
    let qErr' := if rem != 0 then qErr + 2 else qErr
    (arr2, qErr')) (init, 0)

/-- Verify all `2,944` rational `π`/sqrt scale brackets in `outerScaleBrackets64`. -/
def verifyOuterScaleBrackets : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | j, (lo, hi) :: rest =>
      let piLo := 314159265358979323846
      let piHi := 314159265358979323847
      let piDen := 100000000000000000000
      let twoPiDenSgSq := 2 * piDen * (1 <<< 128)
      let ok :=
        if j == 0 then
          (lo < hi) && (lo * lo * piHi <= twoPiDenSgSq) && (twoPiDenSgSq <= hi * hi * piLo)
        else
          (lo < hi) && (lo * lo * j * piHi <= twoPiDenSgSq) &&
            (twoPiDenSgSq <= hi * hi * j * piLo)
      ok && verifyOuterScaleBrackets (j + 1) rest

/-- Verify all `2,942` recurrence square-root witnesses in `outerRecStepWitnesses`. -/
def verifyOuterRecWitnesses : Nat → List (Nat × Nat × Nat × Nat × Nat) → Bool
  | _, [] => true
  | k, (invKp1, cPrev, sqrtKp1Hi, aux1, aux2) :: rest =>
      let sfSq := 1 <<< 224
      let okInv := (invKp1 * invKp1 * (k + 1) <= sfSq) &&
                   (sfSq < (invKp1 + 1) * (invKp1 + 1) * (k + 1))
      let okPrev := (cPrev * cPrev * (k + 1) <= sfSq * k) &&
                    (sfSq * k < (cPrev + 1) * (cPrev + 1) * (k + 1))
      let okSqrt := ((k + 1) * (1 <<< 40) <= sqrtKp1Hi * sqrtKp1Hi)
      let okAux :=
        if k + 1 <= 36 then
          (k * (1 <<< 40) <= aux1 * aux1) && ((1 <<< 40) <= aux2 * aux2 * (k + 1))
        else
          ((2 <<< 40) <= aux1 * aux1 * (k + 1))
      okInv && okPrev && okSqrt && okAux && verifyOuterRecWitnesses (k + 1) rest

/-- Unpack `count` raw unsigned `36`-bit slots `[v_0, ..., v_{count-1}]` from `packed`. -/
def unpackRawSlots36 (mask36 : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, u => (u &&& mask36) :: unpackRawSlots36 mask36 k (u >>> 36)

/-- Extract the `36`-bit unsigned-biased column slice at bit offset `qShift` across `rows`. -/
def extractColSlots36 (qShift mask36 : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps =>
      withStrictNat ((p >>> qShift) &&& mask36) fun v =>
      v :: extractColSlots36 qShift mask36 ps

/-- Single bottom-up pairwise merge pass at bit stride `curStride` (`O(L)` small strict ops, zero closures). -/
def mergePairsStride (curStride : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x0 :: x1 :: rest =>
      withStrictNat (x0 + (x1 <<< curStride)) fun m =>
      m :: mergePairsStride curStride rest

/-- Bottom-up balanced binary tree packer (`O(L log L)` bit complexity, zero CPS continuations):
packs `xs = [v_0, ..., v_{L-1}]` (`L ≤ 2^fuel`) into `∑_{i=0}^{L-1} v_i * 2^(i * stride)`. -/
def packSlotsTree (stride : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, xs =>
      packSlotsTree (stride * 2) fuel (mergePairsStride stride xs)

def buildPackedRows104Aux (stride depth mask36 : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | rem + 1, qShift, cols =>
      let slots := extractColSlots36 qShift mask36 cols
      withStrictNat (packSlotsTree stride (depth + 1) slots) fun rowNat =>
      rowNat :: buildPackedRows104Aux stride depth mask36 rem (qShift + 36) cols

/-- Expand `36`-bit biased rows (`633` modes) into `80`-bit biased rows via `10`-step strict butterfly (`0.04s`, `15 MB`!). -/
def expandRows36To80Aux (exp36To80 : List (Nat × Nat × Nat)) : List Nat → List Nat
  | [] => []
  | r :: rs =>
      withStrictNat (applyStrideSteps exp36To80 r) fun r80 =>
      r80 :: expandRows36To80Aux exp36To80 rs

def buildPackedVRowsBiased80 (rowsPacked36 : List Nat) : List Nat :=
  let exp36To80 := mkExpandStrideSteps 10 36 80
  withStrictListNat (expandRows36To80Aux exp36To80 rowsPacked36) id

/-- Certify that `rowsPacked36.drop qLo` (`qCount` rows) equals the exact `36`-bit transpose of `colsPacked36`. -/
def checkRows36MatchColsSlice (qLo qCount : Nat) (rowsPacked36 colsPacked36 : List Nat) : Bool :=
  let built := buildPackedRows104Aux 36 10 ((1 <<< 36) - 1) qCount (qLo * 36) colsPacked36
  built == (rowsPacked36.drop qLo).take qCount

/-- Certify that all `104` rows in `rowsPacked36` equal the exact `36`-bit transpose of `colsPacked36`. -/
def checkRows36MatchCols (rowsPacked36 colsPacked36 : List Nat) : Bool :=
  (rowsPacked36.length == 104) && (colsPacked36.length == 633) &&
    checkRows36MatchColsSlice 0 104 rowsPacked36 colsPacked36

/-- Carry-free, borrow-free CPS `80`-bit unsigned-biased dot product of a `104`-slot `36`-bit row
`uRow36` with `vRows80`, expanded via `10`-step butterfly and shifted by `2^112` into `721 × 256`-bit
two's-complement! -/
def dotRow80ToScaled721CPS {α : Type} (mod721 mask721 rep633_80_1 rep633_256_190 : Nat)
    (exp80To256 : List (Nat × Nat × Nat)) (uRow36 : Nat) (vRows80 : List Nat)
    (k : Bool → Nat → α) : α :=
  let m36 := (1 <<< 36) - 1
  let b35 := 1 <<< 35
  let rec loop : Nat → List Nat → Nat → Nat → Nat → Nat → α
    | _, [], posAcc, negAcc, sumPos, sumNeg =>
        withStrictNat sumPos fun sumPos =>
        withStrictNat sumNeg fun sumNeg =>
        let okSum := (sumPos + sumNeg) < (1 <<< 40)
        if !okSum then k false 0
        else
          withStrictNat (rep633_80_1 * ((1 <<< 78) + (sumNeg <<< 35))) fun addTerm =>
          withStrictNat (negAcc + rep633_80_1 * (sumPos <<< 35)) fun subTerm =>
          withStrictNat ((posAcc + addTerm) - subTerm) fun gBiased80 =>
          withStrictNat (applyStrideSteps exp80To256 gBiased80) fun gExp256 =>
          withStrictNat (((gExp256 <<< 112) + mod721 - rep633_256_190) &&& mask721) fun gScaled =>
          k true gScaled
    | uRem, vRow :: vs, posAcc, negAcc, sumPos, sumNeg =>
        withStrictNat uRem fun uRemS =>
        let slot := uRemS &&& m36
        let uNext := uRemS >>> 36
        if slot == b35 then
          loop uNext vs posAcc negAcc sumPos sumNeg
        else if slot > b35 then
          let mag := slot - b35
          withStrictNat (posAcc + mag * vRow) fun p1 =>
          loop uNext vs p1 negAcc (sumPos + mag) sumNeg
        else
          let mag := b35 - slot
          withStrictNat (negAcc + mag * vRow) fun n1 =>
          loop uNext vs posAcc n1 sumPos (sumNeg + mag)
  withStrictNat uRow36 fun uRowS =>
  loop uRowS vRows80 0 0 0 0

/-- Constants bundle for the zero-unpack strict SWAR outer Hermite–Fourier recurrence. -/
structure OuterRecContext where
  modL           : Nat
  maskL          : Nat
  biasL          : Nat
  rHalfL         : Nat
  kShiftL        : Nat
  bAfterL        : Nat
  modP           : Nat
  maskP          : Nat
  biasP          : Nat
  dUP            : Nat
  negDUP         : Nat
  dU65           : Nat
  w1DU           : Nat
  uQErr          : Nat
  mod721         : Nat
  mask721        : Nat
  bias721        : Nat
  rep633_80_1    : Nat
  rep633_256_190 : Nat
  exp80To256     : List (Nat × Nat × Nat)
  mask32         : Nat
  spec721        : SwarSumSpec
  spec32         : SwarSumSpec
  veRows80       : List Nat
  voRows80       : List Nat

/-- Force EVERY big-`Nat` field of `OuterRecContext` once before running `runOuterRecSteps`! -/
def withStrictOuterRecContext {α : Type} (ctx : OuterRecContext) (f : OuterRecContext → α) : α :=
  withStrictNat ctx.modL fun modL =>
  withStrictNat ctx.maskL fun maskL =>
  withStrictNat ctx.biasL fun biasL =>
  withStrictNat ctx.rHalfL fun rHalfL =>
  withStrictNat ctx.kShiftL fun kShiftL =>
  withStrictNat ctx.bAfterL fun bAfterL =>
  withStrictNat ctx.modP fun modP =>
  withStrictNat ctx.maskP fun maskP =>
  withStrictNat ctx.biasP fun biasP =>
  withStrictNat ctx.dUP fun dUP =>
  withStrictNat ctx.negDUP fun negDUP =>
  withStrictNat ctx.dU65 fun dU65 =>
  withStrictNat ctx.w1DU fun w1DU =>
  withStrictNat ctx.uQErr fun uQErr =>
  withStrictNat ctx.mod721 fun mod721 =>
  withStrictNat ctx.mask721 fun mask721 =>
  withStrictNat ctx.bias721 fun bias721 =>
  withStrictNat ctx.rep633_80_1 fun r80 =>
  withStrictNat ctx.rep633_256_190 fun r256 =>
  withStrictNat ctx.mask32 fun mask32 =>
  withStrictListNat ctx.veRows80 fun veS =>
  withStrictListNat ctx.voRows80 fun voS =>
  f { modL := modL, maskL := maskL, biasL := biasL, rHalfL := rHalfL,
      kShiftL := kShiftL, bAfterL := bAfterL, modP := modP, maskP := maskP,
      biasP := biasP, dUP := dUP, negDUP := negDUP, dU65 := dU65,
      w1DU := w1DU, uQErr := uQErr, mod721 := mod721, mask721 := mask721,
      bias721 := bias721, rep633_80_1 := r80, rep633_256_190 := r256,
      exp80To256 := ctx.exp80To256, mask32 := mask32,
      spec721 := ctx.spec721, spec32 := ctx.spec32,
      veRows80 := veS, voRows80 := voS }

@[simp] theorem withStrictOuterRecContext_eq {α : Type}
    (ctx : OuterRecContext) (f : OuterRecContext → α) :
    withStrictOuterRecContext ctx f = f ctx := by
  cases ctx; simp [withStrictOuterRecContext]

/-- Construct `OuterRecContext` using `O(log L)` strict replicators and CPS transpose. -/
def mkOuterRecContext : OuterRecContext :=
  let (dUList, uQErr) := buildOuterDUSpec
  let w1DU := sumNatAbs dUList
  let biasVal := 1 <<< 254
  let dU65 := packIntListPow2 256 biasVal dUList
  let mask65 := (1 <<< (65 * 256)) - 1
  let bias65 := repLimbMaskStrict 65 256 biasVal
  let uDU65 := (dU65 + bias65) &&& mask65
  let modL := 1 <<< (1441 * 256)
  let maskL := modL - 1
  let biasL := repLimbMaskStrict 1441 256 biasVal
  let rHalfL := repLimbMaskStrict 1441 256 (1 <<< 111)
  let kShiftL := repLimbMaskStrict 1441 256 ((1 <<< 144) - 1)
  let bAfterL := repLimbMaskStrict 1441 256 (1 <<< 142)
  let modP := 1 <<< (1505 * 256)
  let maskP := modP - 1
  let biasP := repLimbMaskStrict 1505 256 biasVal
  let dUP := (uDU65 + modP - bias65) &&& maskP
  let negDUP := (modP - dUP) &&& maskP
  let mod721 := 1 <<< (721 * 256)
  let mask721 := mod721 - 1
  let bias721 := repLimbMaskStrict 721 256 biasVal
  { modL           := modL
    maskL          := maskL
    biasL          := biasL
    rHalfL         := rHalfL
    kShiftL        := kShiftL
    bAfterL        := bAfterL
    modP           := modP
    maskP          := maskP
    biasP          := biasP
    dUP            := dUP
    negDUP         := negDUP
    dU65           := dU65
    w1DU           := w1DU
    uQErr          := uQErr
    mod721         := mod721
    mask721        := mask721
    bias721        := bias721
    rep633_80_1    := repLimbMaskStrict 633 80 1
    rep633_256_190 := repLimbMaskStrict 633 256 (1 <<< 190)
    exp80To256     := mkExpandStrideSteps 10 80 256
    mask32         := (1 <<< (32 * 256)) - 1
    spec721        := mkSwarSumSpecStrict 721 256 254 10
    spec32         := mkSwarSumSpecStrict 32  256 254 5
    veRows80       := buildPackedVRowsBiased80 vePackedRows36
    voRows80       := buildPackedVRowsBiased80 voPackedRows36 }

/-- State of the outer Hermite–Fourier recurrence at index `k`. -/
structure OuterRecState where
  currL   : Nat
  prevL   : Nat
  w1Prev  : Nat
  dCurr   : Nat
  dPrev   : Nat
  bTuran  : Nat
  sumSq64 : Nat
  guardOk : Bool
  deriving DecidableEq

/-- Force every field of `OuterRecState` to WHNF between recurrence steps. -/
def withStrictOuterRecState {α : Type} (st : OuterRecState) (f : OuterRecState → α) : α :=
  withStrictNat st.currL fun currS =>
  withStrictNat st.prevL fun prevS =>
  withStrictNat st.w1Prev fun w1S =>
  withStrictNat st.dCurr fun dCurrS =>
  withStrictNat st.dPrev fun dPrevS =>
  withStrictNat st.bTuran fun bTS =>
  withStrictNat st.sumSq64 fun sqS =>
  withStrictBool st.guardOk fun gS =>
  f { currL := currS, prevL := prevS, w1Prev := w1S, dCurr := dCurrS,
      dPrev := dPrevS, bTuran := bTS, sumSq64 := sqS, guardOk := gS }

@[simp] theorem withStrictOuterRecState_eq {α : Type}
    (st : OuterRecState) (f : OuterRecState → α) :
    withStrictOuterRecState st f = f st := by
  cases st; simp [withStrictOuterRecState]

/-- Compute initial `OuterRecState` at `k = 0` in pure `Nat` CPS SWAR. -/
def seedOuterRecState (ctx : OuterRecContext) : OuterRecState :=
  let sf := 1 <<< 112
  convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048 fun gW0 w0Twos mw0 ew0c =>
  let errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
  let errW0 := (errU2In + 2047) / 2048 + ew0c
  sumAbsTwos256CPS mw0 w0Twos fun gW0Abs w1W0 =>
  let tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
  let sfTwos0 := sf
  addCenteredTwos256CPS 720 0 0 sfTwos0 fun _ acc0Twos =>
  let rec taylorLoop {α : Type} :
      Nat → Nat → Nat → Nat → Nat → Nat → Bool → (Bool → Nat → Nat → α) → α
    | 0, _, _, _, acc, errT, gAcc, k => k gAcc acc errT
    | rem + 1, m, term, mTerm, acc, errT, gAcc, k =>
        convOuterSeedCPS term mTerm w0Twos mw0 720 false m fun gC nt mNt eS =>
        withStrictNat ((errT * w1W0 + m * sf - 1) / (m * sf) + eS) fun errT' =>
        addCenteredTwos256CPS 720 mNt acc nt fun gAdd acc' =>
        withStrictBool (gAcc && gC && gAdd) fun gNext =>
        taylorLoop rem (m + 1) nt mNt acc' errT' gNext k
  taylorLoop 10 1 sfTwos0 0 acc0Twos 0 (gW0 && gW0Abs) fun gTay eTay errTay =>
  let rec sqLoop {α : Type} :
      Nat → Nat → Nat → Bool → (Bool → Nat → Nat → α) → α
    | 0, eCur, errCur, gAcc, k => k gAcc eCur errCur
    | rem + 1, eCur, errCur, gAcc, k =>
        sumAbsTwos256CPS 720 eCur fun gE w1E =>
        convOuterSeedCPS eCur 720 eCur 720 720 false 1 fun gSq eNext _ eSq =>
        withStrictNat ((errCur * (2 * w1E + errCur) + sf - 1) / sf + eSq) fun errNext =>
        withStrictBool (gAcc && gE && gSq) fun gNext =>
        sqLoop rem eNext errNext gNext k
  sqLoop 10 eTay (2 * errW0 + errTay + tayRem) gTay fun gPhi phi0Twos errPhi0 =>
  convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 fun gU2 u2Twos mu2 eu2 =>
  withStrictNat (errU2In + eu2) fun errU2 =>
  sumAbsTwos256CPS mu2 u2Twos fun gU2Abs w1U2 =>
  let rec kummerLoop {α : Type} :
      Nat → Nat → Nat → Nat → Bool → (Bool → Nat → Nat → α) → α
    | 0, hh, _, errHh, gAcc, k => k gAcc hh errHh
    | kRem + 1, hh, mHh, errHh, gAcc, k =>
        let divD := 2 * kRem + 3
        sumAbsTwos256CPS mHh hh fun gHhA w1Hh =>
        convOuterSeedCPS hh mHh u2Twos mu2 720 false divD fun gNh nh mNh eS =>
        addCenteredTwos256CPS mNh 0 nh sfTwos0 fun gAdd nhPlus =>
        withStrictNat (((errU2 * w1Hh + (w1U2 + errU2) * errHh + sf - 1) / sf +
          divD - 1) / divD + eS) fun errHh' =>
        withStrictBool (gAcc && gHhA && gNh && gAdd) fun gNext =>
        kummerLoop kRem nhPlus mNh errHh' gNext k
  kummerLoop 60 sfTwos0 0 0 (gPhi && gU2 && gU2Abs) fun gKum hhTwos errHh =>
  sumAbsTwos256CPS 720 hhTwos fun gHhTot w1HhFinal =>
  sumAbsTwos256CPS 720 phi0Twos fun gPhiTot w1Phi0 =>
  convOuterSeedCPS phi0Twos 720 hhTwos 720 720 false 1 fun gPH pHTwos mpH epH =>
  sumAbsTwos256CPS mpH pHTwos fun gPHTot w1PH =>
  withStrictNat ((errPhi0 * w1HhFinal + (w1Phi0 + errPhi0) * errHh + sf - 1) / sf + epH) fun errPH =>
  convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 fun gQ0 q0Twos _ eq0 =>
  withStrictNat ((ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf + eq0) fun errQ0U =>
  withStrictNat ((q0Twos + ctx.biasL) &&& ctx.maskL) fun uQ0All =>
  let uQ0From1 := uQ0All >>> (721 * 256)
  withStrictNat ((1 <<< 254) + (uQ0From1 <<< 256)) fun uQ0Pos =>
  swarSumAbsCPS ctx.spec721 uQ0Pos fun gQ0Pos sumQ0Pos =>
  let w1Q0Pos := 2 * sumQ0Pos
  withStrictNat ((uQ0Pos + ctx.mod721 - ctx.bias721) &&& ctx.mask721) fun q0PosTwos =>
  let (sc0Lo, sc0Hi) := outerScaleBrackets64.headD (0, 0)
  withStrictNat ((q0PosTwos * (2 * sc0Lo)) &&& ctx.mask721) fun scaledQ0 =>
  dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
    ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 fun gDot0 g0Scaled =>
  withStrictNat ((scaledQ0 + (ctx.mod721 - g0Scaled)) &&& ctx.mask721) fun diff0 =>
  withStrictNat ((diff0 + ctx.bias721) &&& ctx.mask721) fun uDiff0 =>
  swarSumAbsCPS ctx.spec721 uDiff0 fun gOk0 svdTail0 =>
  withStrictNat (((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000) fun err0_64 =>
  let st0 : OuterRecState := {
    currL   := phi0Twos
    prevL   := 0
    w1Prev  := 0
    dCurr   := errPhi0
    dPrev   := 0
    bTuran  := 0
    sumSq64 := err0_64 * err0_64
    guardOk := gKum && gHhTot && gPhiTot && gPH && gPHTot && gQ0 && gQ0Pos && gDot0 && gOk0
  }
  withStrictOuterRecState st0 id

/-- Run `steps` iterations of the zero-unpack strict SWAR outer recurrence starting at index `k`. -/
def runOuterRecSteps (ctx : OuterRecContext) :
    Nat → Nat → List (Nat × Nat) → List (Nat × Nat × Nat × Nat × Nat) →
    List Nat → List Nat → OuterRecState → OuterRecState
  | 0, _, _, _, _, _, st => st
  | steps + 1, k, scList, witList, ueRem, uoRem, st =>
      let sf := 1 <<< 112
      let biasVal := 1 <<< 254
      let limbMask := (1 <<< 256) - 1
      withStrictNat ((st.currL + ctx.biasL) &&& ctx.maskL) fun uAll =>
      withStrictNat (uAll >>> (720 * 256)) fun uPos =>
      swarSumAbsCPS ctx.spec721 uPos fun gOkPos rawPosSum =>
      withStrictNat (uPos &&& limbMask) fun c0U =>
      let s0Neg := c0U < biasVal
      let c0Abs := if s0Neg then biasVal - c0U else c0U - biasVal
      withStrictNat c0Abs fun c0Abs =>
      withStrictNat (2 * rawPosSum - c0Abs) fun w1C =>
      withStrictNat ((uPos + ctx.mod721 - ctx.bias721) &&& ctx.mask721) fun posTwos =>
      let (scLo, scHi) := scList.headD (0, 0)
      withStrictNat scLo fun scLo =>
      withStrictNat scHi fun scHi =>
      let contAfterDot (scaledPos : Nat) (gDotOk : Bool) (gScaled : Nat)
          (ueNext uoNext : List Nat) : OuterRecState :=
        withStrictNat ((scaledPos + (ctx.mod721 - gScaled)) &&& ctx.mask721) fun diffTwos =>
        withStrictNat ((diffTwos + ctx.bias721) &&& ctx.mask721) fun uDiff =>
        swarSumAbsCPS ctx.spec721 uDiff fun gOkDiff svdTail176 =>
        withStrictNat ((st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 + sf - 1) >>> 112) fun errJ64 =>
        withStrictNat (st.sumSq64 + errJ64 * errJ64) fun sumSq' =>
        if k == 2942 then
          withStrictOuterRecState
            { st with sumSq64 := sumSq', guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff } id
        else
          let (invKp1, cPrev, sqrtKp1Hi, aux1, aux2) := witList.headD (0, 0, 0, 0, 0)
          withStrictNat ((uAll + ctx.modP - ctx.biasL) &&& ctx.maskP) fun currP =>
          let multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
          withStrictNat ((multU * currP) &&& ctx.maskP) fun rawP =>
          withStrictNat ((rawP + ctx.biasP) &&& ctx.maskP) fun uP =>
          withStrictNat (uP &&& ctx.mask32) fun uTailLo =>
          withStrictNat (uP >>> ((32 + 1441) * 256)) fun uTailHi =>
          swarSumAbsCPS ctx.spec32 uTailLo fun gTL sTL =>
          swarSumAbsCPS ctx.spec32 uTailHi fun gTH sTH =>
          let gOkTail := gTL && gTH
          withStrictNat ((sTL + sTH + sf - 1) >>> 112) fun tailErrSf =>
          withStrictNat ((uP >>> (32 * 256)) &&& ctx.maskL) fun centralU =>
          withStrictNat (((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL) fun uphiSh =>
          withStrictNat ((uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL) fun uphiL =>
          let eMul := tailErrSf + 721
          withStrictNat ((uphiL * invKp1 + (ctx.modL - ((st.prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL) fun combMod =>
          withStrictNat ((combMod + ctx.biasL) &&& ctx.maskL) fun uComb =>
          withStrictNat (((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL) fun nxtSh =>
          withStrictNat ((nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL) fun nxtL =>
          let w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
          let eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
            ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
          let rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
          let (dNext, bTuran') :=
            if k + 1 <= 36 then
              let dn := ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 +
                (1 <<< 20) - 1) >>> 20
              let bt := if k + 1 == 36 then 7 * dn + 6 * st.dCurr else st.bTuran
              (dn, bt)
            else
              let bPlus := st.bTuran + 3 * rk
              let dn := (aux1 * bPlus + (1 <<< 20) - 1) >>> 20
              let bt := ((k + 2) * bPlus + k) / (k + 1)
              (dn, bt)
          let st' : OuterRecState := {
            currL   := nxtL
            prevL   := st.currL
            w1Prev  := w1C
            dCurr   := dNext
            dPrev   := st.dCurr
            bTuran  := bTuran'
            sumSq64 := sumSq'
            guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff && gOkTail
          }
          withStrictOuterRecState st' fun stS =>
            runOuterRecSteps ctx steps (k + 1) (scList.drop 1) (witList.drop 1) ueNext uoNext stS
      if k % 2 == 0 then
        let adj0 := if s0Neg then c0Abs * scLo else ctx.mod721 - ((c0Abs * scLo) &&& ctx.mask721)
        withStrictNat (((posTwos * (2 * scLo)) + adj0) &&& ctx.mask721) fun sp =>
        dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
          ctx.exp80To256 (uoRem.headD 0) ctx.voRows80 fun gOkD gs =>
        contAfterDot sp gOkD gs ueRem (uoRem.drop 1)
      else
        let negSc := (ctx.mod721 - ((posTwos * (2 * scLo)) &&& ctx.mask721)) &&& ctx.mask721
        let adj0 := if s0Neg then ctx.mod721 - ((2 * c0Abs * scLo) &&& ctx.mask721) else 2 * c0Abs * scLo
        withStrictNat ((negSc + adj0) &&& ctx.mask721) fun sp =>
        dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
          ctx.exp80To256 (ueRem.headD 0) ctx.veRows80 fun gOkD gs =>
        contAfterDot sp gOkD gs (ueRem.drop 1) uoRem

/-- Direct unpacked column-by-column `Nat` accumulator of the `104` row `ℓ¹` norms
`acc[q] = ∑_{c ∈ cols} |(unpackRow36 104 c)[q]|` (independent of packed SWAR folding). -/
def addUnpackedRow36Mags (mask36 bias35 : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | k + 1, u, a :: as =>
      let v := u &&& mask36
      let mag := if v < bias35 then bias35 - v else v - bias35
      withStrictNat (a + mag) fun a' =>
      a' :: addUnpackedRow36Mags mask36 bias35 k (u >>> 36) as

def sumAbsUnpackedCols104 : Nat → List Nat → List Nat → List Nat
  | _, [], acc => withStrictListNat acc id
  | step, p :: ps, acc =>
      withStrictNat p fun pS =>
      let acc' := addUnpackedRow36Mags ((1 <<< 36) - 1) (1 <<< 35) 104 pS acc
      sumAbsUnpackedCols104 (step + 1) ps acc'

/-- Direct unpacked check that `∀ q < 104, ∑_{n=0}^{632} |V_{q,n}| < 2^33`. -/
def checkRightFactorL1Bound (colsPacked36 : List Nat) : Bool :=
  let sums := sumAbsUnpackedCols104 0 colsPacked36 (List.replicate 104 0)
  (sums.length == 104) && sums.all (fun s => s < (1 <<< 33))

/-- Pure-`Nat` `104` Gershgorin diagonal weights `D_q = (U^T U)_{q,q} + ∑_{p ≠ q} |(U^T U)_{q,p}|`
via `96`-bit unsigned-biased (`+ 2^35`) Kronecker reversed-column products (`0` `List Int`s!). -/
def computeGershgorinWeights104 (uPackedRows36 : List Nat) : List Nat :=
  let m36 := (1 <<< 36) - 1
  let exp36To64 := mkExpandStrideSteps 7 36 64
  let sum64 :=
    let rec sumLoop : List Nat → Nat → Nat
      | [], acc => acc
      | p :: ps, acc =>
          withStrictNat (acc + applyStrideSteps exp36To64 p) fun acc1 => sumLoop ps acc1
    sumLoop uPackedRows36 0
  withStrictNat sum64 fun sum64 =>
  let m64 := (1 <<< 64) - 1
  let rec extract104 : Nat → Nat → List Nat
    | 0, _ => []
    | k + 1, u => (u &&& m64) :: extract104 k (u >>> 64)
  withStrictListNat (extract104 104 sum64) fun colBiasedSums =>
  withStrictListNat uPackedRows36 fun uRowsS =>
  withStrictListNat (buildPackedRows104Aux 96 11 m36 104 0 uRowsS) fun uFwd =>
  withStrictListNat uRowsS.reverse fun uRowsRevS =>
  withStrictListNat (buildPackedRows104Aux 96 11 m36 104 0 uRowsRevS) fun uRev =>
  let mask96 := (1 <<< 96) - 1
  let shTop := 1471 * 96
  let baseConst := 1472 <<< 70
  let rec mkTriples : List Nat → List Nat → List Nat → List (Nat × Nat × Nat)
    | a :: as, b :: bs, c :: cs => (a, b, c) :: mkTriples as bs cs
    | _, _, _ => []
  let triples := mkTriples colBiasedSums uFwd uRev
  let rec outerSym : List (Nat × Nat × Nat) → List Nat → List Nat → List Nat
    | [], _, doneRev => doneRev.reverse
    | (s1, f1, r1) :: rest, accHead :: accTail, doneRev =>
        withStrictNat s1 fun s1 =>
        withStrictNat f1 fun f1 =>
        withStrictNat r1 fun r1 =>
        let rawDiag := ((f1 * r1) >>> shTop) &&& mask96
        let subDiag := (s1 + s1) <<< 35
        let diagVal := (rawDiag + baseConst) - subDiag
        withStrictNat (accHead + diagVal) fun d1Init =>
        let rec innerSym : List (Nat × Nat × Nat) → List Nat → Nat → List Nat → (Nat → List Nat → List Nat) → List Nat
          | (s2, _, r2) :: rs, a2 :: as, d1Cur, tailRev, k =>
              let rawTop := ((f1 * r2) >>> shTop) &&& mask96
              let posSide := rawTop + baseConst
              let negSide := (s1 + s2) <<< 35
              let absDot := if posSide >= negSide then posSide - negSide else negSide - posSide
              withStrictNat (d1Cur + absDot) fun d1Next =>
              withStrictNat (a2 + absDot) fun a2Next =>
              innerSym rs as d1Next (a2Next :: tailRev) k
          | _, _, d1Cur, tailRev, k =>
              withStrictListNat tailRev.reverse fun tailS => k d1Cur tailS
        innerSym rest accTail d1Init [] fun d1Done accTail' =>
        outerSym rest accTail' (d1Done :: doneRev)
    | _, [], doneRev => doneRev.reverse
  outerSym triples (List.replicate 104 0) []

/-- Verify right-factor `ℓ¹` bounds (`< 2^33`), `Ve[:, 0] = 0`, and Gershgorin column `ℓ²` bounds. -/
def verifyOuterFactorNormBounds : Bool :=
  let b35 := 1 <<< 35
  let zero104_36 := repLimbMaskStrict 104 36 b35
  let okVe0 := (vePackedCols36.headD 0 == zero104_36)
  let okVeL1 := checkRightFactorL1Bound vePackedCols36
  let okVoL1 := checkRightFactorL1Bound voPackedCols36
  withStrictListNat (computeGershgorinWeights104 uePackedRows36) fun de =>
  withStrictListNat (computeGershgorinWeights104 uoPackedRows36) fun dOdd =>
  let m36 := (1 <<< 36) - 1
  let rec weightedSq36 : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | dq :: ds, u, acc =>
        let slot := u &&& m36
        let v := if slot < b35 then b35 - slot else slot - b35
        withStrictNat (acc + dq * v * v) fun acc1 =>
        weightedSq36 ds (u >>> 36) acc1
  let rec checkCols : List Nat → List Nat → List Nat → Bool
    | veP :: ves, voP :: vos, hi :: his =>
        withStrictNat veP fun veP =>
        withStrictNat voP fun voP =>
        withStrictNat hi fun hi =>
        let sqEv := weightedSq36 de veP 0
        let sqOd := weightedSq36 dOdd voP 0
        (sqEv + sqOd <= hi * hi * (1 <<< 64)) && checkCols ves vos his
    | [], [], [] => true
    | _, _, _ => false
  okVe0 && okVeL1 && okVoL1 &&
    (vePackedCols36.length == 633) && (voPackedCols36.length == 633) &&
    (outerGershColNormHi32.length == 633) &&
    checkCols vePackedCols36 voPackedCols36 outerGershColNormHi32


/-- Sub-checkpoint 1 of `seedOuterRecState`: `(phi0Twos, errPhi0, u2Twos, mu2, errU2, w1U2, guardOk)`. -/
structure OuterSeedPhiState where
  phi0Twos : Nat
  errPhi0  : Nat
  u2Twos   : Nat
  mu2      : Nat
  errU2    : Nat
  w1U2     : Nat
  guardOk  : Bool
  deriving DecidableEq

/-- Sub-checkpoint 2 of `seedOuterRecState` at midpoint of 60-step Kummer loop (`30` steps remaining). -/
structure OuterSeedKummerState where
  hhTwos  : Nat
  mHh     : Nat
  errHh   : Nat
  guardOk : Bool
  deriving DecidableEq

def computeOuterSeedPhi (ctx : OuterRecContext) : OuterSeedPhiState :=
  let sf := 1 <<< 112
  convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048 fun gW0 w0Twos mw0 ew0c =>
  let errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
  let errW0 := (errU2In + 2047) / 2048 + ew0c
  sumAbsTwos256CPS mw0 w0Twos fun gW0Abs w1W0 =>
  let tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
  let sfTwos0 := sf
  addCenteredTwos256CPS 720 0 0 sfTwos0 fun _ acc0Twos =>
  let rec taylorLoop {α : Type} :
      Nat → Nat → Nat → Nat → Nat → Nat → Bool → (Bool → Nat → Nat → α) → α
    | 0, _, _, _, acc, errT, gAcc, k => k gAcc acc errT
    | rem + 1, m, term, mTerm, acc, errT, gAcc, k =>
        convOuterSeedCPS term mTerm w0Twos mw0 720 false m fun gC nt mNt eS =>
        withStrictNat ((errT * w1W0 + m * sf - 1) / (m * sf) + eS) fun errT' =>
        addCenteredTwos256CPS 720 mNt acc nt fun gAdd acc' =>
        withStrictBool (gAcc && gC && gAdd) fun gNext =>
        taylorLoop rem (m + 1) nt mNt acc' errT' gNext k
  taylorLoop 10 1 sfTwos0 0 acc0Twos 0 (gW0 && gW0Abs) fun gTay eTay errTay =>
  let rec sqLoop {α : Type} :
      Nat → Nat → Nat → Bool → (Bool → Nat → Nat → α) → α
    | 0, eCur, errCur, gAcc, k => k gAcc eCur errCur
    | rem + 1, eCur, errCur, gAcc, k =>
        sumAbsTwos256CPS 720 eCur fun gE w1E =>
        convOuterSeedCPS eCur 720 eCur 720 720 false 1 fun gSq eNext _ eSq =>
        withStrictNat ((errCur * (2 * w1E + errCur) + sf - 1) / sf + eSq) fun errNext =>
        withStrictBool (gAcc && gE && gSq) fun gNext =>
        sqLoop rem eNext errNext gNext k
  sqLoop 10 eTay (2 * errW0 + errTay + tayRem) gTay fun gPhi phi0Twos errPhi0 =>
  convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 fun gU2 u2Twos mu2 eu2 =>
  withStrictNat (errU2In + eu2) fun errU2 =>
  sumAbsTwos256CPS mu2 u2Twos fun gU2Abs w1U2 =>
  { phi0Twos := phi0Twos, errPhi0 := errPhi0, u2Twos := u2Twos,
    mu2 := mu2, errU2 := errU2, w1U2 := w1U2, guardOk := gPhi && gU2 && gU2Abs }

def runOuterKummerChunk (u2Twos mu2 errU2 w1U2 kOffset : Nat) :
    Nat → OuterSeedKummerState → OuterSeedKummerState
  | 0, st => st
  | kRem + 1, st =>
      let sf := 1 <<< 112
      let divD := 2 * (kRem + kOffset) + 3
      sumAbsTwos256CPS st.mHh st.hhTwos fun gHhA w1Hh =>
      convOuterSeedCPS st.hhTwos st.mHh u2Twos mu2 720 false divD fun gNh nh mNh eS =>
      addCenteredTwos256CPS mNh 0 nh sf fun gAdd nhPlus =>
      withStrictNat (((errU2 * w1Hh + (w1U2 + errU2) * st.errHh + sf - 1) / sf +
        divD - 1) / divD + eS) fun errHh' =>
      withStrictBool (st.guardOk && gHhA && gNh && gAdd) fun gNext =>
      runOuterKummerChunk u2Twos mu2 errU2 w1U2 kOffset kRem
        { hhTwos := nhPlus, mHh := mNh, errHh := errHh', guardOk := gNext }

def finalizeOuterSeedFromKummer (ctx : OuterRecContext)
    (ps : OuterSeedPhiState) (ks : OuterSeedKummerState) : OuterRecState :=
  let sf := 1 <<< 112
  sumAbsTwos256CPS 720 ks.hhTwos fun gHhTot w1HhFinal =>
  sumAbsTwos256CPS 720 ps.phi0Twos fun gPhiTot w1Phi0 =>
  convOuterSeedCPS ps.phi0Twos 720 ks.hhTwos 720 720 false 1 fun gPH pHTwos mpH epH =>
  sumAbsTwos256CPS mpH pHTwos fun gPHTot w1PH =>
  withStrictNat ((ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ks.errHh + sf - 1) / sf + epH) fun errPH =>
  convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 fun gQ0 q0Twos _ eq0 =>
  withStrictNat ((ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf + eq0) fun errQ0U =>
  withStrictNat ((q0Twos + ctx.biasL) &&& ctx.maskL) fun uQ0All =>
  let uQ0From1 := uQ0All >>> (721 * 256)
  withStrictNat ((1 <<< 254) + (uQ0From1 <<< 256)) fun uQ0Pos =>
  swarSumAbsCPS ctx.spec721 uQ0Pos fun gQ0Pos sumQ0Pos =>
  let w1Q0Pos := 2 * sumQ0Pos
  withStrictNat ((uQ0Pos + ctx.mod721 - ctx.bias721) &&& ctx.mask721) fun q0PosTwos =>
  let (sc0Lo, sc0Hi) := outerScaleBrackets64.headD (0, 0)
  withStrictNat ((q0PosTwos * (2 * sc0Lo)) &&& ctx.mask721) fun scaledQ0 =>
  dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
    ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 fun gDot0 g0Scaled =>
  withStrictNat ((scaledQ0 + (ctx.mod721 - g0Scaled)) &&& ctx.mask721) fun diff0 =>
  withStrictNat ((diff0 + ctx.bias721) &&& ctx.mask721) fun uDiff0 =>
  swarSumAbsCPS ctx.spec721 uDiff0 fun gOk0 svdTail0 =>
  withStrictNat (((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000) fun err0_64 =>
  let st0 : OuterRecState := {
    currL   := ps.phi0Twos
    prevL   := 0
    w1Prev  := 0
    dCurr   := ps.errPhi0
    dPrev   := 0
    bTuran  := 0
    sumSq64 := err0_64 * err0_64
    guardOk := ks.guardOk && gHhTot && gPhiTot && gPH && gPHTot && gQ0 && gQ0Pos && gDot0 && gOk0
  }
  withStrictOuterRecState st0 id

end TruthMines.RealGrothendieckConstant
