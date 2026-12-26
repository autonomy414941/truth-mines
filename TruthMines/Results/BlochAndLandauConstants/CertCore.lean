module

/-!
# Zero-Mathlib Biased-`Nat` Dual-LP and Primal Branch-and-Bound Core

Pure `Nat`/`Int`/`Bool` fixed-point arithmetic and certificate checkers for:
1. Infinite-dimensional Bloch dual linear-programming certificates at scale `certScale = 2 ^ 160`,
   evaluated via lockstep biased-`Nat` rational stepping (`biasNat = 2 ^ 180`) with zero `Int`
   case splits inside the inner degree loop and closed-form `Nat.pow` Cauchy coefficient bounds.
2. Closed-form analytic strip certification via `shifted_affine_ge_of_explicit_center` on the inner
   and lower-middle `‖a₃‖` strips (requiring zero 3D branch-and-bound boxes).
3. Three-parameter (`(r₂, u₃, v₃)`) dyadic branch-and-bound trees with eight-octant Chebyshev
   unit-circle enclosures at scale `primalScale = 2 ^ 40` on the upper-middle and outer strips.

This module imports no Mathlib modules, so every `decide +kernel` certificate shard compiles in
seconds using direct C++ GMP `Nat` kernel primitives. Soundness theorems connecting these checkers
to `ℝ` and `ℂ` are proved in `DualCertificate.lean` and `PrimalTree.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

/-! ## Primitive Integer & Biased-`Nat` Operations -/

def intBle : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble n m

def intBlt (a b : Int) : Bool :=
  intBle (Int.add a 1) b

def imin (a b : Int) : Int :=
  if intBle a b then a else b

def imax (a b : Int) : Int :=
  if intBle a b then b else a

def fastMulInt : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.mul m n)
  | .ofNat m, .negSucc n => Int.negOfNat (Nat.mul m (Nat.succ n))
  | .negSucc m, .ofNat n => Int.negOfNat (Nat.mul (Nat.succ m) n)
  | .negSucc m, .negSucc n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))

def intAbsNat : Int → Nat
  | .ofNat m => m
  | .negSucc m => Nat.succ m

def divFloor (a b : Int) : Int :=
  Int.ediv a b

def divCeil (a b : Int) : Int :=
  Int.neg (Int.ediv (Int.neg a) b)

def natDivCeil (a d : Nat) : Nat :=
  Nat.div (Nat.add a (Nat.sub d 1)) d

/-! ## `2 ^ 160` Biased-`Nat` Dual-LP Evaluator -/

/-- Exact `Nat` literal `2 ^ 160`. -/
def certScaleNat : Nat := 0x10000000000000000000000000000000000000000

/-- Fixed-point denominator `S = 2 ^ 160`. -/
def certScale : Int := Int.ofNat certScaleNat

/-- Unsigned bias `B = 2 ^ 180 = 2 ^ 20 * certScaleNat` shifting signed intervals into `Nat`. -/
def biasNat : Nat := 0x1000000000000000000000000000000000000000000000

def bias2Nat : Nat := Nat.mul 2 biasNat

def biasToInt (u : Nat) : Int :=
  Int.sub (Int.ofNat u) (Int.ofNat biasNat)

def biasedAbsHiNat (uLo uHi : Nat) : Nat :=
  let a1 := if Nat.ble biasNat uHi then Nat.sub uHi biasNat else 0
  let a2 := if Nat.ble uLo biasNat then Nat.sub biasNat uLo else 0
  if Nat.ble a1 a2 then a2 else a1

def stereoM : Int := 1024
def stereoMSq : Int := 1048576
def stereoInfTag : Int := 1000000000

/-- Exact signed rational representation `((sx, mx), (sy, my), den)` of `stereoUnit t`,
meaning `((if sx then +mx else -mx) / den, (if sy then +my else -my) / den)` with `den > 0`. -/
def stereoNumDen (t : Int) : (Bool × Nat) × (Bool × Nat) × Nat :=
  if t == stereoInfTag then
    ((false, 1), (true, 0), 1)
  else
    let tAbs := intAbsNat t
    let t2 := Nat.mul tAbs tAbs
    let den := Nat.add 1048576 t2
    let xPair :=
      if Nat.ble t2 1048576 then (true, Nat.sub 1048576 t2)
      else (false, Nat.sub t2 1048576)
    let yPair := (intBle 0 t, Nat.mul 2048 tAbs)
    (xPair, yPair, den)

def certSigmaNumNat : Nat := 995
def certSigmaDenNat : Nat := 1000
def certSigmaNum : Int := 995
def certSigmaDen : Int := 1000

/-- Specification of a dual LP row (`ρ = rho_num / 1000`, `ζ = stereoUnit tz`,
`ω = stereoUnit tw`, `λ = lam / certScaleNat`). -/
structure RowSpec where
  rho_num : Nat
  tz : Int
  tw : Int
  lam : Nat
  deriving DecidableEq, Repr

/-- Closed-form floor `⌊S · (995 / 1000)^(K + 1) · (1 - (995 / 1000)^2)⌋`. -/
def sigTailDenLo (K : Nat) : Nat :=
  Nat.div
    (Nat.mul (Nat.mul certScaleNat 9975) (Nat.pow 995 (K + 1)))
    (Nat.pow 1000 (K + 3))

/-- Integer denominator shared by radius selection and the Cauchy check. -/
def cauchyDen (rc_num k : Nat) : Nat :=
  Nat.mul (Nat.pow rc_num k) (Nat.sub 1000000 (Nat.mul rc_num rc_num))

/-- Closed-form ceiling `⌈S / ((rc / 1000)^k · (1 - (rc / 1000)^2))⌉`. -/
def cauchyBoundHi (rc_num : Nat) (k : Nat) : Option Nat :=
  if Nat.blt 0 rc_num && Nat.blt rc_num 1000 then
    let den := cauchyDen rc_num k
    if Nat.blt 0 den then
      let num := Nat.mul certScaleNat (Nat.pow 1000 (k + 2))
      some (natDivCeil num den)
    else none
  else none

def buildCauchyTableAux (K : Nat) (rc_fn : Nat → Nat) : Nat → Option (List Nat)
  | 0 => some []
  | n + 1 =>
    let k := K + 1 - (n + 1)
    if Nat.blt k 4 then
      match buildCauchyTableAux K rc_fn n with
      | none => none
      | some rest => some (0 :: rest)
    else
      match cauchyBoundHi (rc_fn k) k, buildCauchyTableAux K rc_fn n with
      | some bhi, some rest => some (bhi :: rest)
      | _, _ => none

def pBoundLoNat : Nat := 0xffffc0000000000000000000000000000000000000000 -- B - 4*S
def pBoundHiNat : Nat := 0x1000040000000000000000000000000000000000000000 -- B + 4*S
def aBoundLoNat : Nat := 0x800000000000000000000000000000000000000000000 -- B / 2
def aBoundHiNat : Nat := 0x1800000000000000000000000000000000000000000000 -- 3 * B / 2
def wMaxNat : Nat := 0x1000000000000000000000000000000000000000000 -- 256 * S
def scaleMinus1Nat : Nat := 0xffffffffffffffffffffffffffffffffffffffff -- S - 1

def smulBiasedLo (sgn : Bool) (mag uLo uHi : Nat) : Nat :=
  bif sgn then Nat.mul mag uLo else Nat.mul mag (Nat.sub bias2Nat uHi)

def smulBiasedHi (sgn : Bool) (mag uLo uHi : Nat) : Nat :=
  bif sgn then Nat.mul mag uHi else Nat.mul mag (Nat.sub bias2Nat uLo)

def linCombDivLo (s1 : Bool) (m1 : Nat) (s2 : Bool) (m2 den denB m12B u1Lo u1Hi u2Lo u2Hi : Nat) :
    Nat :=
  Nat.div
    (Nat.sub
      (Nat.add (Nat.add (smulBiasedLo s1 m1 u1Lo u1Hi) (smulBiasedLo s2 m2 u2Lo u2Hi)) denB)
      m12B)
    den

def linCombDivHi (s1 : Bool) (m1 : Nat) (s2 : Bool)
    (m2 den denM1 denB m12B u1Lo u1Hi u2Lo u2Hi : Nat) : Nat :=
  Nat.div
    (Nat.add
      (Nat.sub
        (Nat.add (Nat.add (smulBiasedHi s1 m1 u1Lo u1Hi) (smulBiasedHi s2 m2 u2Lo u2Hi)) denB)
        m12B)
      denM1)
    den

def scaleSignedLo (wLo wHi reLo : Nat) : Nat :=
  bif Nat.ble biasNat reLo then
    Nat.add biasNat (Nat.div (Nat.mul wLo (Nat.sub reLo biasNat)) certScaleNat)
  else
    Nat.sub biasNat
      (Nat.div (Nat.add (Nat.mul wHi (Nat.sub biasNat reLo)) scaleMinus1Nat) certScaleNat)

def scaleSignedHi (wLo wHi reHi : Nat) : Nat :=
  bif Nat.ble biasNat reHi then
    Nat.add biasNat
      (Nat.div (Nat.add (Nat.mul wHi (Nat.sub reHi biasNat)) scaleMinus1Nat) certScaleNat)
  else
    Nat.sub biasNat (Nat.div (Nat.mul wLo (Nat.sub biasNat reHi)) certScaleNat)

/-- Adds a single dual-LP row directly into the biased accumulator list `(aLo, aHi)` in lockstep
with zero `Option` wrappers inside the inner loop. Any domain violation truncates the list so
`out.1.length < accQ.length`. -/
def addRowInPlace
    (rhoNum : Nat)
    (szx : Bool) (mzx : Nat) (szy : Bool) (mzy : Nat) (nszy : Bool)
    (denZ denZm1 denZB mzzB : Nat)
    (swx : Bool) (mwx : Nat) (swy : Bool) (mwy : Nat)
    (denW denWm1 denWB mwwB : Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) × Nat
  | [], _, wHi, _, _, _, _ => ([], wHi)
  | (aLo, aHi) :: rest, wLo, wHi, pxLo, pxHi, pyLo, pyHi =>
    let reLo := linCombDivLo swx mwx swy mwy denW denWB mwwB pxLo pxHi pyLo pyHi
    let reHi := linCombDivHi swx mwx swy mwy denW denWm1 denWB mwwB pxLo pxHi pyLo pyHi
    let nLo := Nat.sub (Nat.add aLo (scaleSignedLo wLo wHi reLo)) biasNat
    let nHi := Nat.sub (Nat.add aHi (scaleSignedHi wLo wHi reHi)) biasNat
    let npxLo := linCombDivLo szx mzx nszy mzy denZ denZB mzzB pxLo pxHi pyLo pyHi
    let npxHi := linCombDivHi szx mzx nszy mzy denZ denZm1 denZB mzzB pxLo pxHi pyLo pyHi
    let npyLo := linCombDivLo szy mzy szx mzx denZ denZB mzzB pxLo pxHi pyLo pyHi
    let npyHi := linCombDivHi szy mzy szx mzx denZ denZm1 denZB mzzB pxLo pxHi pyLo pyHi
    let nwLo := Nat.div (Nat.mul wLo rhoNum) 1000
    let nwHi := Nat.div (Nat.add (Nat.mul wHi rhoNum) 999) 1000
    bif Nat.ble aBoundLoNat aLo && Nat.ble aLo aHi && Nat.ble aHi aBoundHiNat &&
        Nat.ble pBoundLoNat pxLo && Nat.ble pxLo pxHi && Nat.ble pxHi pBoundHiNat &&
        Nat.ble pBoundLoNat pyLo && Nat.ble pyLo pyHi && Nat.ble pyHi pBoundHiNat &&
        Nat.ble nLo nHi && Nat.ble npxLo npxHi && Nat.ble npyLo npyHi then
      let tail := addRowInPlace rhoNum szx mzx szy mzy nszy denZ denZm1 denZB mzzB
        swx mwx swy mwy denW denWm1 denWB mwwB
        rest nwLo nwHi npxLo npxHi npyLo npyHi
      ((nLo, nHi) :: tail.1, tail.2)
    else ([], 0)

def evalRowStep (sden : Nat) (accQ : List (Nat × Nat)) (accCost : Nat) (row : RowSpec) :
    Option (List (Nat × Nat) × Nat) :=
  if Nat.blt row.rho_num 995 && Nat.blt 0 sden then
    let omrNum := Nat.sub 1000000 (Nat.mul row.rho_num row.rho_num)
    let w0Lo := Nat.div (Nat.mul row.lam omrNum) 1000000
    let w0Hi := natDivCeil (Nat.mul row.lam omrNum) 1000000
    if Nat.ble w0Hi wMaxNat then
      let zND := stereoNumDen row.tz
      let wND := stereoNumDen row.tw
      let szx := zND.1.1; let mzx := zND.1.2
      let szy := zND.2.1.1; let mzy := zND.2.1.2; let denZ := zND.2.2
      let swx := wND.1.1; let mwx := wND.1.2
      let swy := wND.2.1.1; let mwy := wND.2.1.2; let denW := wND.2.2
      let denZm1 := Nat.sub denZ 1
      let denZB := Nat.mul denZ biasNat
      let mzzB := Nat.mul (Nat.add mzx mzy) biasNat
      let denWm1 := Nat.sub denW 1
      let denWB := Nat.mul denW biasNat
      let mwwB := Nat.mul (Nat.add mwx mwy) biasNat
      let oneU := Nat.add biasNat certScaleNat
      let res := addRowInPlace row.rho_num szx mzx szy mzy (!szy) denZ denZm1 denZB mzzB
        swx mwx swy mwy denW denWm1 denWB mwwB
        accQ w0Lo w0Hi oneU oneU biasNat biasNat
      if Nat.beq res.1.length accQ.length then
        let tailDen := Nat.mul sden (Nat.sub 995 row.rho_num)
        if Nat.blt 0 tailDen then
          let tailCostHi := natDivCeil
            (Nat.mul (Nat.mul 995 res.2) certScaleNat) tailDen
          let nextCost := Nat.add accCost (Nat.add row.lam tailCostHi)
          if Nat.ble nextCost nextCost then
            some (res.1, nextCost)
          else none
        else none
      else none
    else none
  else none

def evalRowsLoop (sden : Nat) :
    List RowSpec → List (Nat × Nat) → Nat → Option (List (Nat × Nat) × Nat)
  | [], accQ, accCost => some (accQ, accCost)
  | r :: rs, accQ, accCost =>
    match evalRowStep sden accQ accCost r with
    | none => none
    | some (nextQ, nextCost) => evalRowsLoop sden rs nextQ nextCost

def evalRowsBiasedCached (K : Nat) (sden : Nat) (rows : List RowSpec) :
    Option (List (Nat × Nat) × Nat) :=
  if Nat.blt 0 sden then
    evalRowsLoop sden rows (List.replicate (K + 1) (biasNat, biasNat)) 0
  else none

def evalRowsBiased (K : Nat) (rows : List RowSpec) : Option (List (Nat × Nat) × Nat) :=
  evalRowsBiasedCached K (sigTailDenLo K) rows

/-- Lockstep `O(K)` tail penalty `∑_{k = 4}^K ⌈bTable[k] · |d_k| / S⌉`. -/
def tailPenaltyBiasedAux : Nat → List Nat → List (Nat × Nat) → Nat → Nat
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | k, b :: bs, (dLo, dHi) :: ds, acc =>
    let nextAcc :=
      if Nat.blt k 4 then acc
      else Nat.add acc (natDivCeil (Nat.mul b (biasedAbsHiNat dLo dHi)) certScaleNat)
    tailPenaltyBiasedAux (k + 1) bs ds nextAcc

def checkThirdCoeffUpperCached (K : Nat) (sden : Nat) (bTable : List Nat) (rows : List RowSpec)
    (c_num c_den : Nat) : Bool :=
  if Nat.ble 3 K && Nat.blt 0 c_den && Nat.beq bTable.length (K + 1) then
    match evalRowsBiasedCached K sden rows with
    | some (qList, costHi) =>
      let q0 := qList.getD 0 (biasNat, biasNat)
      let q2 := qList.getD 2 (biasNat, biasNat)
      let q3 := qList.getD 3 (biasNat, biasNat)
      let pen := tailPenaltyBiasedAux 0 bTable qList 0
      let q0Int := biasToInt q0.1
      let q2Abs := Int.ofNat (biasedAbsHiNat q2.1 q2.2)
      let q3LoInt := biasToInt q3.1
      let numHiInt := Int.add (Int.add (Int.sub (Int.ofNat costHi) q0Int) q2Abs) (Int.ofNat pen)
      intBlt 0 q3LoInt &&
        intBle (fastMulInt numHiInt (Int.ofNat c_den)) (fastMulInt (Int.ofNat c_num) q3LoInt)
    | none => false
  else false

/-- Add successive enclosed powers divided by `D k` to the dual coefficients,
and return the upper endpoint of the next power. The initial interval and
divisor distinguish the point and integral evaluations. -/
def buildPowerDList (r_num r_den : Nat) (D : Nat → Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → Option (List (Nat × Nat) × Nat)
  | _, _, rHi, [] => some ([], rHi)
  | k, rLo, rHi, (qLo, qHi) :: qs =>
    let wLo := Nat.div rLo (D k)
    let wHi := natDivCeil rHi (D k)
    let dLo := Nat.add qLo wLo
    let dHi := Nat.add qHi wHi
    if Nat.ble dLo dHi && Nat.ble dHi bias2Nat then
      let nrLo := Nat.div (Nat.mul rLo r_num) r_den
      let nrHi := natDivCeil (Nat.mul rHi r_num) r_den
      match buildPowerDList r_num r_den D (k + 1) nrLo nrHi qs with
      | none => none
      | some (rest, rEndHi) => some ((dLo, dHi) :: rest, rEndHi)
    else none

/-- Incremental lockstep `w_k + q_k` for `w_k = r^(k + 1) / (k + 1)` (`k = 0..K`),
also returning `rHi^(K + 2)`. -/
def buildIntegralDList (r_num r_den : Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → Option (List (Nat × Nat) × Nat) :=
  buildPowerDList r_num r_den (fun k => k + 1)

def evalIntegralMinorantCached (K : Nat) (sden : Nat) (bTable : List Nat)
    (r_num r_den : Nat) (rows : List RowSpec) : Option (Int × Int × Int) :=
  if Nat.ble 3 K && Nat.blt 0 r_num && Nat.blt r_num r_den &&
      Nat.blt (Nat.mul 1000 r_num) (Nat.mul 995 r_den) &&
      Nat.blt 0 sden && Nat.beq bTable.length (K + 1) then
    match evalRowsBiasedCached K sden rows with
    | some (qList, costHi) =>
      let r1Lo := Nat.div (Nat.mul r_num certScaleNat) r_den
      let r1Hi := natDivCeil (Nat.mul r_num certScaleNat) r_den
      match buildIntegralDList r_num r_den 0 r1Lo r1Hi qList with
      | none => none
      | some (dList, rK2Hi) =>
        let t0Den := Nat.mul (Nat.mul sden (Nat.sub (Nat.mul 995 r_den) (Nat.mul 1000 r_num))) (K + 2)
        if Nat.blt 0 t0Den then
          let t0Hi := natDivCeil (Nat.mul (Nat.mul (Nat.mul 995 r_den) rK2Hi) certScaleNat) t0Den
          let pen := tailPenaltyBiasedAux 0 bTable dList 0
          let d0Lo := biasToInt (dList.getD 0 (biasNat, biasNat)).1
          let d2 := dList.getD 2 (biasNat, biasNat)
          let d3 := dList.getD 3 (biasNat, biasNat)
          let d2Lo := biasToInt d2.1; let d2Hi := biasToInt d2.2
          let d3Lo := biasToInt d3.1; let d3Hi := biasToInt d3.2
          let e0Lo := Int.sub (Int.sub (Int.sub d0Lo (Int.ofNat costHi)) (Int.ofNat pen))
            (Int.ofNat t0Hi)
          let pInt := divFloor (Int.add d2Lo d2Hi) 2
          let qInt := divFloor (Int.add d3Lo d3Hi) 2
          let dp := imax (Int.sub pInt d2Lo) (Int.sub d2Hi pInt)
          let dq := imax (Int.sub qInt d3Lo) (Int.sub d3Hi qInt)
          let eSafe := Int.sub (Int.sub e0Lo dp) (divCeil (fastMulInt 33 dq) 10)
          some (eSafe, pInt, qInt)
        else none
    | none => none
  else none

/-- Incremental lockstep `x^k + q_k` (`k = 0..K`), also returning `xHi^(K + 1)`. -/
def buildPointDList (x_num x_den : Nat) :
    Nat → Nat → List (Nat × Nat) → Option (List (Nat × Nat) × Nat) :=
  buildPowerDList x_num x_den (fun _ => 1) 0

def evalPointLowerCached (K : Nat) (sden : Nat) (bTable : List Nat)
    (b3_num b3_den x_num x_den : Nat) (rows : List RowSpec) : Option Int :=
  if Nat.ble 3 K && Nat.blt 0 b3_den && Nat.blt 0 x_num && Nat.blt x_num x_den &&
      Nat.blt (Nat.mul 1000 x_num) (Nat.mul 995 x_den) &&
      Nat.blt 0 sden && Nat.beq bTable.length (K + 1) then
    match evalRowsBiasedCached K sden rows with
    | some (qList, costHi) =>
      match buildPointDList x_num x_den certScaleNat certScaleNat qList with
      | none => none
      | some (dList, xK1Hi) =>
        let tptDen := Nat.mul sden (Nat.sub (Nat.mul 995 x_den) (Nat.mul 1000 x_num))
        if Nat.blt 0 tptDen then
          let tptHi := natDivCeil (Nat.mul (Nat.mul (Nat.mul 995 x_den) xK1Hi) certScaleNat) tptDen
          let pen := tailPenaltyBiasedAux 0 bTable dList 0
          let d0Lo := biasToInt (dList.getD 0 (biasNat, biasNat)).1
          let d2 := dList.getD 2 (biasNat, biasNat)
          let d3 := dList.getD 3 (biasNat, biasNat)
          let d2Abs := biasedAbsHiNat d2.1 d2.2
          let d3Abs := biasedAbsHiNat d3.1 d3.2
          let b3Term := natDivCeil (Nat.mul b3_num d3Abs) b3_den
          let subTot := Nat.add (Nat.add (Nat.add (Nat.add costHi pen) tptHi) d2Abs) b3Term
          some (Int.sub d0Lo (Int.ofNat subTot))
        else none
    | none => none
  else none

structure PointSlice where
  xa_num : Nat
  xb_num : Nat
  rows : List RowSpec
  deriving DecidableEq, Repr

def checkSinglePointSliceCached (K : Nat) (sden : Nat) (bTable : List Nat)
    (b3_num b3_den x_den : Nat) (sl : PointSlice) : Bool :=
  if Nat.blt 0 x_den && Nat.ble sl.xa_num sl.xb_num &&
      Nat.ble (Nat.mul 5 sl.xb_num) (Nat.mul 3 x_den) then
    match evalPointLowerCached K sden bTable b3_num b3_den
        (Nat.add sl.xa_num sl.xb_num) (Nat.mul 2 x_den) sl.rows with
    | some ptLo =>
      let lhs := Int.ofNat
        (Nat.mul (Nat.mul 125 (Nat.sub sl.xb_num sl.xa_num)) certScaleNat)
      intBlt lhs (fastMulInt (Int.ofNat (Nat.mul 18 x_den)) ptLo)
    | none => false
  else false

def checkSliceChainCached (K : Nat) (sden : Nat) (bTable : List Nat)
    (b3_num b3_den x_den cur_num target_num : Nat) : List PointSlice → Bool
  | [] => Nat.ble target_num cur_num
  | sl :: rest =>
    Nat.ble sl.xa_num cur_num && Nat.ble cur_num sl.xb_num &&
      checkSinglePointSliceCached K sden bTable b3_num b3_den x_den sl &&
      checkSliceChainCached K sden bTable b3_num b3_den x_den sl.xb_num target_num rest

def checkBallPositivityCached (K : Nat) (sden : Nat) (bTable : List Nat)
    (b3_num b3_den r_num r_den x_den start_num : Nat) (slices : List PointSlice) : Bool :=
  if Nat.blt 0 r_den && Nat.blt 0 x_den && Nat.blt 0 start_num &&
      Nat.blt (Nat.mul 3 (Nat.mul start_num start_num)) (Nat.mul x_den x_den) then
    let target_num := natDivCeil (Nat.mul r_num x_den) r_den
    checkSliceChainCached K sden bTable b3_num b3_den x_den start_num target_num slices
  else false

def checkMinorantListCached (K : Nat) (sden : Nat) (bTable : List Nat) (r_num r_den : Nat) :
    List (List RowSpec) → List (Int × Int × Int) → Bool
  | [], [] => true
  | rs :: rss, v :: vs =>
    (evalIntegralMinorantCached K sden bTable r_num r_den rs == some v) &&
      checkMinorantListCached K sden bTable r_num r_den rss vs
  | _, _ => false

/-- Closed-form certificate for an analytic near/mid strip `0 ≤ ‖a₃‖ ≤ b3_num / b3_den` via
`shifted_affine_ge_of_explicit_center` (`c = q(u₃ - 3 i v₃)`), requiring zero 3D boxes. -/
def checkAnalyticMinorant (v : Int × Int × Int) (b3_num b3_den rho_num rho_den : Nat) : Bool :=
  let eI := v.1
  let pI := v.2.1
  let qI := v.2.2
  let qAbs := Int.ofNat (intAbsNat qI)
  let b3n := Int.ofNat b3_num
  let b3d := Int.ofNat b3_den
  let rhn := Int.ofNat rho_num
  let rhd := Int.ofNat rho_den
  Nat.blt 0 b3_den && Nat.blt 0 rho_num && Nat.blt 0 rho_den &&
    intBle 0 pI &&
    intBle (fastMulInt rhn certScale) (fastMulInt (Int.sub eI pI) rhd) &&
    intBle (fastMulInt (fastMulInt rhn b3d) certScale)
      (fastMulInt (Int.sub (fastMulInt eI b3d) (fastMulInt (fastMulInt 4 qAbs) b3n)) rhd) &&
    intBlt (fastMulInt (fastMulInt 4 qAbs) b3n) (fastMulInt (Int.sub eI pI) b3d)

/-! ## `2 ^ 40` Fixed-Point 3D + 8-Octant Primal Branch-and-Bound Engine (`PVal`) -/

def primalScaleNat : Nat := 0x10000000000
def primalScale : Int := Int.ofNat primalScaleNat
def primalStepNat : Nat := 0x1000000000000000000000000000000
def primalStep : Int := Int.ofNat primalStepNat

def pFloorScale : Int → Int
  | .ofNat m => .ofNat (Nat.div m primalScaleNat)
  | .negSucc m => .negSucc (Nat.div m primalScaleNat)

def pCeilScale (a : Int) : Int :=
  Int.neg (pFloorScale (Int.neg a))

structure PVal where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace PVal

def pt (n : Int) : PVal := ⟨n, n⟩

def ofRat (num den : Int) : PVal :=
  let ns := fastMulInt num primalScale
  ⟨divFloor ns den, divCeil ns den⟩

def neg (A : PVal) : PVal := ⟨Int.neg A.hi, Int.neg A.lo⟩

def add (A B : PVal) : PVal := ⟨Int.add A.lo B.lo, Int.add A.hi B.hi⟩

def sub (A B : PVal) : PVal := ⟨Int.sub A.lo B.hi, Int.sub A.hi B.lo⟩

def mul (A B : PVal) : PVal :=
  let p1 := fastMulInt A.lo B.lo
  let p2 := fastMulInt A.lo B.hi
  let p3 := fastMulInt A.hi B.lo
  let p4 := fastMulInt A.hi B.hi
  let m12 := imin p1 p2
  let m34 := imin p3 p4
  let x12 := imax p1 p2
  let x34 := imax p3 p4
  ⟨pFloorScale (imin m12 m34), pCeilScale (imax x12 x34)⟩

def sq (A : PVal) : PVal :=
  let loA := imax 0 (imax A.lo (Int.neg A.hi))
  let hiA := imax (Int.neg A.lo) A.hi
  ⟨pFloorScale (fastMulInt loA loA), pCeilScale (fastMulInt hiA hiA)⟩

def mid (A : PVal) : Int :=
  divFloor (Int.add A.lo A.hi) 2

def leftHalf (A : PVal) : PVal := ⟨A.lo, A.mid⟩

def rightHalf (A : PVal) : PVal := ⟨A.mid, A.hi⟩

end PVal

def coarsenMinorantToP (t : Int × Int × Int) : Int × Int × Int :=
  let pC := divFloor t.2.1 primalStep
  let qC := divFloor t.2.2 primalStep
  let remP := Int.sub t.2.1 (fastMulInt pC primalStep)
  let remQ := Int.sub t.2.2 (fastMulInt qC primalStep)
  let eC := divFloor (Int.sub (Int.sub t.1 remP) (divCeil (fastMulInt 33 remQ) 10)) primalStep
  (eC, pC, qC)

def nthOptCore {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOptCore xs n

def pOctantXY (oct : Nat) (S T : PVal) : PVal × PVal :=
  match oct with
  | 0 => (T, S)
  | 1 => (T.neg, S)
  | 2 => (T, S.neg)
  | 3 => (T.neg, S.neg)
  | 4 => (S, T)
  | 5 => (S, T.neg)
  | 6 => (S.neg, T)
  | _ => (S.neg, T.neg)

def evalPMinorant (m : Int × Int × Int) (b0 b1 b2 ux uy : PVal) : PVal :=
  let uy2 := uy.sq
  let cos2 := (PVal.pt primalScale).sub ((PVal.pt (fastMulInt 2 primalScale)).mul uy2)
  let cos3 := ux.mul ((PVal.pt primalScale).sub ((PVal.pt (fastMulInt 4 primalScale)).mul uy2))
  let sin3 := uy.mul
    ((PVal.pt (fastMulInt 3 primalScale)).sub ((PVal.pt (fastMulInt 4 primalScale)).mul uy2))
  let b2Iv := b0.neg.mul cos2
  let b3Iv := (b1.mul cos3).sub (b2.mul sin3)
  ((PVal.pt m.1).add ((PVal.pt m.2.1).mul b2Iv)).add ((PVal.pt m.2.2).mul b3Iv)

inductive PArcTree where
  | leaf (shiftIdx minIdx : Nat) (tLo tHi : Int)
  | split (left right : PArcTree)
  deriving DecidableEq, Repr

def pArcRoot : PVal :=
  ⟨0, divFloor (fastMulInt 3 primalScale) 4⟩

def checkPArcTree (minorants : List (Int × Int × Int)) (b0 b1 b2 : PVal)
    (cxP cyP rMinP rhoNum rhoDen : Int) (oct : Nat) : PArcTree → PVal → Bool
  | .leaf shiftIdx minIdx tLo tHi, S =>
    let pSq := fastMulInt primalScale primalScale
    if intBle 0 S.lo && intBle S.lo S.hi && intBle 0 tLo && intBle tLo tHi &&
        intBle (Int.add (fastMulInt tLo tLo) (fastMulInt S.hi S.hi)) pSq &&
        intBle pSq (Int.add (fastMulInt tHi tHi) (fastMulInt S.lo S.lo)) then
      match nthOptCore minorants shiftIdx, nthOptCore minorants minIdx with
      | some mShift, some mMin =>
        let T : PVal := ⟨tLo, tHi⟩
        let U := pOctantXY oct S T
        let rawShift := evalPMinorant mShift b0 b1 b2 U.1 U.2
        let rawMin := evalPMinorant mMin b0 b1 b2 U.1 U.2
        let cShift := ((PVal.pt cxP).mul U.1).add ((PVal.pt cyP).mul U.2)
        let shLo := (rawShift.sub cShift).lo
        intBle rMinP rawMin.lo &&
          intBle (fastMulInt rhoNum primalScale) (fastMulInt rhoDen shLo)
      | _, _ => false
    else false
  | .split l r, S =>
    checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen oct l S.leftHalf &&
      checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen oct r S.rightHalf

structure POctantTrees where
  t0 : PArcTree
  t1 : PArcTree
  t2 : PArcTree
  t3 : PArcTree
  t4 : PArcTree
  t5 : PArcTree
  t6 : PArcTree
  t7 : PArcTree
  deriving DecidableEq, Repr

def checkPOctantTrees (minorants : List (Int × Int × Int)) (b0 b1 b2 : PVal)
    (cxP cyP rMinP rhoNum rhoDen : Int) (ts : POctantTrees) : Bool :=
  checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen 0 ts.t0 pArcRoot &&
  checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen 1 ts.t1 pArcRoot &&
  checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen 2 ts.t2 pArcRoot &&
  checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen 3 ts.t3 pArcRoot &&
  checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen 4 ts.t4 pArcRoot &&
  checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen 5 ts.t5 pArcRoot &&
  checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen 6 ts.t6 pArcRoot &&
  checkPArcTree minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen 7 ts.t7 pArcRoot

def checkPLinearCut (b0 b1 b2 : PVal) (rhoNum rhoDen m tz : Int) : Bool :=
  if intBlt 0 rhoNum && intBlt 0 rhoDen &&
      intBlt (fastMulInt 11 rhoNum) (fastMulInt 9 rhoDen) then
    let zTriple : Int × Int × Int :=
      if intBle m 0 then (-1, 0, 1)
      else
        let m2 := fastMulInt m m
        let tz2 := fastMulInt tz tz
        (Int.sub m2 tz2, fastMulInt (fastMulInt 2 m) tz, Int.add m2 tz2)
    let nx := zTriple.1
    let ny := zTriple.2.1
    let dz := zTriple.2.2
    let nx2 := fastMulInt nx nx
    let ny2 := fastMulInt ny ny
    let dz2 := fastMulInt dz dz
    let dz3 := fastMulInt dz2 dz
    let c2Iv := PVal.ofRat (Int.neg (Int.sub nx2 ny2)) dz2
    let re3Num := fastMulInt nx (Int.sub nx2 (fastMulInt 3 ny2))
    let im3Num := fastMulInt ny (Int.sub (fastMulInt 3 nx2) ny2)
    let den3 := fastMulInt rhoDen dz3
    let c3xIv := PVal.ofRat (fastMulInt rhoNum re3Num) den3
    let c3yIv := PVal.ofRat (Int.neg (fastMulInt rhoNum im3Num)) den3
    let lhsIv := ((c2Iv.mul b0).add (c3xIv.mul b1)).add (c3yIv.mul b2)
    let rd2 := fastMulInt rhoDen rhoDen
    let rn2 := fastMulInt rhoNum rhoNum
    let rhs1Iv := PVal.ofRat rd2 (Int.sub rd2 rn2)
    let rhs2Num := fastMulInt 1771561 rn2
    let rhs2Den := fastMulInt (fastMulInt 29160 rhoDen)
      (Int.sub (fastMulInt 9 rhoDen) (fastMulInt 11 rhoNum))
    let rhs2Iv := PVal.ofRat rhs2Num rhs2Den
    let rhsIv := rhs1Iv.add rhs2Iv
    intBlt rhsIv.hi lhsIv.lo
  else false

inductive PPrimalLeaf where
  | bandLoOut
  | bandHiOut
  | linearCut (rhoNum rhoDen m tz : Int)
  | certified (cxP cyP rMinP : Int) (octTrees : POctantTrees)
  deriving DecidableEq, Repr

inductive PPrimalTree where
  | leaf (w : PPrimalLeaf)
  | split (axis : Nat) (left right : PPrimalTree)
  deriving DecidableEq, Repr

/-! ## Compact witnesses for the two primal strip certificates

Only the arc subdivision and choice of minorant need to be stored. Every arc uses the
same minorant for the shift and the minimum. The checker still validates both bounds,
all square comparisons and the cover of the eight octants on the resulting ordinary
trees. None of its soundness arguments rely on the encoding or the Newton iteration.
-/

namespace PArcTree

/-- Five integer Newton steps from the unit radius. This only proposes a witness for
the transverse coordinate on the dyadic grid of depth at most nine. -/
def transverse (s : Int) : Nat :=
  let q := Nat.sub (Nat.mul primalScaleNat primalScaleNat) (Nat.mul s.toNat s.toNat)
  let step := fun x => Nat.div (Nat.add x (Nat.div q x)) 2
  step (step (step (step (step primalScaleNat))))

/-- The upper endpoint at the origin is exact. Round all other upper
endpoints up by one unit. -/
def leafAt (s : PVal) (i : Nat) : PArcTree :=
  let hi := if intBle s.lo 0 then primalScaleNat else Nat.succ (transverse s.lo)
  .leaf i i (.ofNat (transverse s.hi)) (.ofNat hi)

/-- Decode a terminal arc and advance past its tag and index. -/
def unpackLeaf (s : PVal) (code : Nat) : PArcTree × Nat :=
  (leafAt s (Nat.div (Nat.mod code 128) 2), Nat.div code 128)

/-- Read a dyadic tree and return both the unread suffix and the last index.
Only leaf coding varies between single arcs and a stream of eight octants. -/
def readArc (finish : PVal → Nat → Nat → PArcTree × Nat × Nat) :
    Nat → PVal → Nat → Nat → PArcTree × Nat × Nat
  | 0, s, code, prev => finish s code prev
  | d + 1, s, code, prev =>
    bif Nat.beq (Nat.mod code 2) 1 then finish s code prev
    else
      let l := readArc finish d s.leftHalf (Nat.div code 2) prev
      let r := readArc finish d s.rightHalf l.2.1 l.2.2
      (.split l.1 r.1, r.2)

/-- Read an individual preorder code, low bit first. A zero denotes a split,
a one is followed by six bits of minorant index. -/
def unpack : Nat → PVal → Nat → PArcTree × Nat := fun d s code =>
  let t := readArc (fun v w i => let a := unpackLeaf v w; (a.1, a.2, i)) d s code 0
  (t.1, t.2.1)

/-- A terminal in the stream uses low bits `01` to repeat the index and
`11` followed by six bits to set it. Use the same transverse witnesses as
for an individual arc. -/
def readRun (s : PVal) (code prev : Nat) : PArcTree × Nat × Nat :=
  let change := Nat.beq (Nat.mod code 4) 3
  let i := bif change then Nat.div (Nat.mod code 256) 4 else prev
  let tail := Nat.div code (bif change then 256 else 4)
  (leafAt s i, tail, i)

/-- Read the octants in checker order, carrying the last index across boundaries. -/
def octants (bits : Nat) : POctantTrees :=
  let arc := fun w : Nat × Nat => readArc readRun 9 pArcRoot w.1 w.2
  let a := arc (bits, 0)
  let b := arc a.2
  let c := arc b.2
  let d := arc c.2
  let e := arc d.2
  let f := arc e.2
  let g := arc f.2
  let h := arc g.2
  ⟨a.1, b.1, c.1, d.1, e.1, f.1, g.1, h.1⟩


end PArcTree

/-- A certified primal leaf with one compact arc code per octant, in checker order. -/
def PPrimalTree.box (cx cy radius : Int) (a b c d e f g h : Nat) : PPrimalTree :=
  let arc := fun code => (PArcTree.unpack 9 pArcRoot code).1
  .leaf (.certified cx cy radius ⟨arc a, arc b, arc c, arc d, arc e, arc f, arc g, arc h⟩)

namespace PPrimalTree

/-- Three ten-hex-digit fields (low to high) give the first coordinate,
the magnitude of the nonpositive second coordinate and the radius, all
at primal scale. The remaining bits describe the eight octants. -/
def readBox (w : Nat) : PPrimalTree :=
  let coord := fun n => Int.ofNat (Nat.mod n primalScaleNat)
  let y := Nat.div w primalScaleNat
  let r := Nat.div y primalScaleNat
  .leaf (.certified (coord w) (Int.neg (coord y)) (coord r)
    (PArcTree.octants (Nat.div r primalScaleNat)))

/-- One digit for each kind of terminal other than a box. The linear cuts
share the denominator and first direction parameter. -/
def cut (tag : Nat) : PPrimalLeaf :=
  match tag with
  | 4 => .bandLoOut
  | 5 => .bandHiOut
  | 6 => .linearCut 8 1000 64 64
  | 7 => .linearCut 15 1000 64 64
  | 8 => .linearCut 30 1000 64 64
  | 9 => .linearCut 60 1000 64 64
  | 10 => .linearCut 110 1000 64 64
  | 11 => .linearCut 110 1000 64 71
  | _ => .linearCut 110 1000 64 58

/-- Read preorder digits from the low end. A split reads its two children,
a box consumes one word and all other terminals are self-contained. -/
def readNode : Nat → Nat → List Nat → PPrimalTree × Nat × List Nat
  | 0, code, ws => (.leaf .bandLoOut, code, ws)
  | d + 1, code, ws =>
    let tag := Nat.mod code 16
    let tail := Nat.div code 16
    bif Nat.blt tag 3 then
      let l := readNode d tail ws
      let r := readNode d l.2.1 l.2.2
      (.split tag l.1 r.1, r.2)
    else bif Nat.beq tag 3 then (readBox (ws.headD 0), tail, ws.tail)
    else (.leaf (cut tag), tail, ws)

/-- This only supplies a candidate. Even malformed data or exhausted fuel
must produce a tree accepted by `checkPPrimalTree` in the kernel. -/
def fromWords (digits : Nat) (boxes : List Nat) : PPrimalTree :=
  (readNode 32 digits boxes).1

end PPrimalTree


def pBandRoot (rootHiNum rootHiDen : Int) : PVal × PVal × PVal :=
  let hiP := divCeil (fastMulInt rootHiNum primalScale) rootHiDen
  (⟨0, primalScale⟩, ⟨0, hiP⟩, ⟨0, hiP⟩)

def checkPPrimalLeaf (minorants : List (Int × Int × Int))
    (eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen : Int)
    (b0 b1 b2 : PVal) : PPrimalLeaf → Bool
  | .bandLoOut =>
    let sqIv := b1.sq.add b2.sq
    intBlt (fastMulInt sqIv.hi (fastMulInt eLoDen eLoDen))
      (fastMulInt (fastMulInt eLoNum eLoNum) primalScale)
  | .bandHiOut =>
    let sqIv := b1.sq.add b2.sq
    intBlt (fastMulInt (fastMulInt eHiNum eHiNum) primalScale)
      (fastMulInt sqIv.lo (fastMulInt eHiDen eHiDen))
  | .linearCut cutRhoNum cutRhoDen m tz =>
    checkPLinearCut b0 b1 b2 cutRhoNum cutRhoDen m tz
  | .certified cxP cyP rMinP octTrees =>
    intBlt 0 rMinP &&
      intBlt (Int.add (fastMulInt cxP cxP) (fastMulInt cyP cyP)) (fastMulInt rMinP rMinP) &&
      checkPOctantTrees minorants b0 b1 b2 cxP cyP rMinP rhoNum rhoDen octTrees

def checkPPrimalTree (minorants : List (Int × Int × Int))
    (eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen : Int) :
    PPrimalTree → PVal → PVal → PVal → Bool
  | .leaf w, b0, b1, b2 =>
    checkPPrimalLeaf minorants eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen b0 b1 b2 w
  | .split axis l r, b0, b1, b2 =>
    match axis with
    | 0 =>
      checkPPrimalTree minorants eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen l b0.leftHalf b1 b2 &&
      checkPPrimalTree minorants eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen r b0.rightHalf b1 b2
    | 1 =>
      checkPPrimalTree minorants eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen l b0 b1.leftHalf b2 &&
      checkPPrimalTree minorants eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen r b0 b1.rightHalf b2
    | _ =>
      checkPPrimalTree minorants eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen l b0 b1 b2.leftHalf &&
      checkPPrimalTree minorants eLoNum eLoDen eHiNum eHiDen rhoNum rhoDen r b0 b1 b2.rightHalf

/-!
## Composing checked boxes

A shard records the exact box on which its tree passes the primal checker. The
three combinators require the two halves of the *same* box, with the split
coordinate explicit. This keeps the large kernel computations local to small
subtrees without storing separate equality proofs for every dyadic endpoint.
-/

structure PrimalShard (ms : List (Int × Int × Int)) (a b c d p q : Int) (x y z : PVal) where
  tree : PPrimalTree
  ok : checkPPrimalTree ms a b c d p q tree x y z = true

namespace PrimalShard

/-- Subtree domains have endpoints at integer multiples of one dyadic step. -/
abbrev gridInterval (step i j : Nat) : PVal :=
  ⟨.ofNat (Nat.mul i step), .ofNat (Nat.mul j step)⟩

variable {ms : List (Int × Int × Int)} {a b c d p q : Int} {x y z : PVal}

def splitX (l : PrimalShard ms a b c d p q x.leftHalf y z)
    (r : PrimalShard ms a b c d p q x.rightHalf y z) :
    PrimalShard ms a b c d p q x y z :=
  ⟨.split 0 l.tree r.tree, by simp [checkPPrimalTree, l.ok, r.ok]⟩

def splitY (l : PrimalShard ms a b c d p q x y.leftHalf z)
    (r : PrimalShard ms a b c d p q x y.rightHalf z) :
    PrimalShard ms a b c d p q x y z :=
  ⟨.split 1 l.tree r.tree, by simp [checkPPrimalTree, l.ok, r.ok]⟩

def splitZ (l : PrimalShard ms a b c d p q x y z.leftHalf)
    (r : PrimalShard ms a b c d p q x y z.rightHalf) :
    PrimalShard ms a b c d p q x y z :=
  ⟨.split 2 l.tree r.tree, by simp [checkPPrimalTree, l.ok, r.ok]⟩

end PrimalShard

end TruthMines.Results.BlochAndLandauConstants
