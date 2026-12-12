import TruthMines.UnitDistanceDensity4D.IntervalChecker
import TruthMines.UnitDistanceDensity2D.GraphChecker

/-!
# Pure-Kernel Radial Bessel `J₀` Interval & Tail Verifier for `X₃₁`

Reuses the degree-30 alternating series Horner evaluators (`evalJ0SmallLo`), range-reduced
minimax trigonometric evaluator (`evalSinCosNat4`), and `M = 3` Hankel polynomials
(`evalHankelP1Q1`, `evalHankelP2Q2`) from `TruthMines.UnitDistanceDensity4D.IntervalChecker`
via the Bessel recurrence `J₀(x) = Ω₄(x) - J₂(x)`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

open TruthMines.UnitDistanceDensity4D

def T_TAIL_1024 : Nat := 4194304
def T_SPLIT_1024 : Nat := 1048576
def SHIFT38_2D : Nat := 274877906944
def SHIFT46_2D : Nat := 70368744177664
def SHIFT80_2D : Nat := 1208925819614629174706176
def SHIFT160_2D : Nat := 1461501637330902918203684832716283019655932542976
def SHIFT176_2D : Nat := 95780971304118053647396689196894323976171195136475136
def SHIFT340_2D : Nat := 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776
def LIM_16_SQ_2D : Nat := 4951760157141521099596496896
def LIM_4_SQ_2D : Nat := 309485009821345068724781056

def SQRT3_LO80 : Nat := 2093920942154385339393396
def SQRT11_LO80 : Nat := 4009553343034599421369929
def SQRT33_LO80 : Nat := 6944750105793569610744967

def checkQuadSqrt80 (m sLo : Nat) : Bool :=
  let target := Nat.mul m SHIFT160_2D
  let sHi := Nat.add sLo 1
  Nat.ble (Nat.mul sLo sLo) target &&
  Nat.ble (Nat.add target 1) (Nat.mul sHi sHi)

def checkAllQuadSqrts80 : Bool :=
  checkQuadSqrt80 3 SQRT3_LO80 &&
  checkQuadSqrt80 11 SQRT11_LO80 &&
  checkQuadSqrt80 33 SQRT33_LO80

structure RadiusEntry2D where
  qa : Int
  qb : Int
  qc : Int
  qd : Int
  wNeg : Bool
  wMag : Nat
  r2Lo64 : Nat
  rHi : Nat
  w12Lo : Nat
  w12Ub : Nat
  w32Lo : Nat
  w32Ub : Nat
  curvMaxUb : Nat
  curvDecayUb : Nat

def quadBounds80 (qa qb qc qd : Int) : Int × Int :=
  let s80I : Int := Int.ofNat SHIFT80_2D
  let base : Int := qa * s80I
  let addTerm (coeff : Int) (sLo : Nat) (lh : Int × Int) : Int × Int :=
    let sL : Int := Int.ofNat sLo
    let sH : Int := Int.ofNat (Nat.add sLo 1)
    if decide (0 ≤ coeff) then (lh.1 + coeff * sL, lh.2 + coeff * sH)
    else (lh.1 + coeff * sH, lh.2 + coeff * sL)
  addTerm qd SQRT33_LO80 (addTerm qc SQRT11_LO80 (addTerm qb SQRT3_LO80 (base, base)))

def pow4Nat (x : Nat) : Nat :=
  let x2 := Nat.mul x x
  Nat.mul x2 x2

def pow3Nat (x : Nat) : Nat :=
  Nat.mul x (Nat.mul x x)

def checkRadiusEntry2D (qExpected : QQuad4) (wExpected : Bool × Nat) (e : RadiusEntry2D) : Bool :=
  let matchQ :=
    decide (e.qa = qExpected.a) && decide (e.qb = qExpected.b) &&
    decide (e.qc = qExpected.c) && decide (e.qd = qExpected.d) &&
    boolEqB e.wNeg wExpected.1 && Nat.beq e.wMag wExpected.2
  let (loI, hiI) := quadBounds80 e.qa e.qb e.qc e.qd
  let numLo := Int.toNat loI
  let numHi := Int.toNat hiI
  let posOk :=
    decide (Int.ofNat numLo = loI) && decide (Int.ofNat numHi = hiI) &&
    Nat.ble 1 numLo && Nat.ble numLo numHi && Nat.ble 1 e.wMag
  let div64 := 9437184 -- 144 * 2^16
  let r2Ok :=
    Nat.ble (Nat.mul div64 e.r2Lo64) numLo &&
    Nat.ble numHi (Nat.mul div64 (Nat.add e.r2Lo64 1))
  let rHi1 := Nat.add e.rHi 1
  let rHiOk :=
    Nat.ble (Nat.mul 144 (Nat.mul e.rHi e.rHi)) (Nat.mul numLo 65536) &&
    Nat.ble (Nat.mul numHi 65536) (Nat.mul 144 (Nat.mul rHi1 rHi1)) &&
    Nat.ble B_HI (Nat.mul 1024 e.rHi)
  let w4 := pow4Nat e.wMag
  let numW12 := Nat.mul (Nat.mul 144 SHIFT160_2D) w4
  let w12Ok :=
    Nat.ble 1 e.w12Lo && Nat.ble e.w12Lo e.w12Ub &&
    Nat.ble (Nat.mul (pow4Nat e.w12Lo) numHi) numW12 &&
    Nat.ble numW12 (Nat.mul (pow4Nat e.w12Ub) numLo)
  let numW32 := Nat.mul (Nat.mul 2985984 SHIFT340_2D) w4 -- 144^3 = 2985984
  let w32Ok :=
    Nat.ble 1 e.w32Lo && Nat.ble e.w32Lo e.w32Ub &&
    Nat.ble (Nat.mul (pow4Nat e.w32Lo) (pow3Nat numHi)) numW32 &&
    Nat.ble numW32 (Nat.mul (pow4Nat e.w32Ub) (pow3Nat numLo))
  let curvMaxOk :=
    Nat.ble (Nat.mul e.wMag numHi) (Nat.mul (Nat.mul 144 SHIFT80_2D) e.curvMaxUb)
  let curvDecOk :=
    Nat.ble (Nat.mul (Nat.mul 625 w4) (pow3Nat numHi))
            (Nat.mul (Nat.mul 2985984 SHIFT176_2D) (pow4Nat e.curvDecayUb))
  matchQ && posOk && r2Ok && rHiOk && w12Ok && w32Ok && curvMaxOk && curvDecOk

def checkAllRadii2D : Nat → List (Bool × Nat) → List RadiusEntry2D → Bool
  | _, [], [] => true
  | d, w :: ws, e :: es =>
    checkRadiusEntry2D (listGetDflt ⟨0,0,0,0⟩ x31DistTable d) w e &&
    checkAllRadii2D (Nat.add d 1) ws es
  | _, _, _ => false

def sumW12Ub2D : List RadiusEntry2D → Nat
  | [] => 0
  | e :: es => Nat.add e.w12Ub (sumW12Ub2D es)

def checkProfile2DTail (c0Minus1 : Nat) (rads : List RadiusEntry2D) : Bool :=
  Nat.ble (Nat.mul 3 (sumW12Ub2D rads)) (Nat.mul 134217728 c0Minus1) -- 2^27 = 134217728

/-- Upper bound at scale `B_HI = 2^48` on `J₀(x)` for `0 ≤ x ≤ 16` from `zLo ≤ B_HI * (x^2/4) ≤ zLo + 1`. -/
def evalJ0SmallHi (zLo : Nat) : SInt :=
  let zHi := Nat.add zLo 1
  let wLo := Nat.div (Nat.mul zLo zLo) B_HI
  let wHi := cdivNat (Nat.mul zHi zHi) B_HI
  let eHi := evalPosHornerHi 2 wHi 14 B_HI
  let oLo := evalPosHornerLo 3 wLo 14 B_HI
  let oddLo := Nat.div (Nat.mul zLo oLo) B_HI
  sDiffNat (Nat.add eHi REM30_J0) oddLo

@[inline] def sLeB (a b : SInt) : Bool :=
  match a.neg, b.neg with
  | true, false => true
  | false, true => Nat.beq a.mag 0 && Nat.beq b.mag 0
  | false, false => Nat.ble a.mag b.mag
  | true, true => Nat.ble b.mag a.mag

@[inline] def sMin2D (a b : SInt) : SInt := if sLeB a b then a else b
@[inline] def sMax2D (a b : SInt) : SInt := if sLeB a b then b else a

@[inline] def checkSqrt1024 (tNum1024 s24 : Nat) : Bool :=
  let target := Nat.mul SHIFT46_2D tNum1024
  let s1 := Nat.add s24 1
  Nat.ble (Nat.mul s24 s24) target &&
  Nat.ble (Nat.add target 1) (Nat.mul s1 s1)

def evalRadius2DLb (tNum1024 t2 s24 : Nat) (e : RadiusEntry2D) : Bool × SInt :=
  if Nat.ble (Nat.mul (Nat.add e.r2Lo64 1) t2) LIM_16_SQ_2D then
    let zLoA := Nat.div (Nat.mul e.r2Lo64 t2) SHIFT38_2D
    let zHiA := Nat.div (Nat.mul (Nat.add e.r2Lo64 1) t2) SHIFT38_2D
    if !(Nat.ble zHiA (Nat.add zLoA 1)) then (false, sZero)
    else if !e.wNeg then
      let j0Lb := sMin2D (evalJ0SmallLo zLoA) (evalJ0SmallLo zHiA)
      (true, sFloorDiv (sMulNat j0Lb e.wMag) B_HI)
    else
      let j0Ub := sMax2D (evalJ0SmallHi zLoA) (evalJ0SmallHi zHiA)
      (true, sFloorDiv (sMulNat (sNeg j0Ub) e.wMag) B_HI)
  else if Nat.ble LIM_16_SQ_2D (Nat.mul e.r2Lo64 t2) then
    let sc : SinCosVal4 :=
      if Nat.ble tNum1024 T_SPLIT_1024 then
        evalSinCosNat4 (Nat.div e.rHi 4) tNum1024
      else if Nat.beq (Nat.mod tNum1024 4) 0 && Nat.ble tNum1024 T_TAIL_1024 then
        evalSinCosNat4 e.rHi (Nat.div tNum1024 4)
      else ⟨false, sZero, sZero⟩
    let xLo40 := Nat.div (Nat.mul e.rHi tNum1024) 262144
    if !(Nat.ble MIN_XLO40 xLo40) || !sc.ok then (false, sZero)
    else
      let pq1 := evalHankelP1Q1 xLo40
      let a1 := sSub pq1.2 pq1.1
      let b1 := sAdd pq1.1 pq1.2
      let den32Lo := Nat.mul tNum1024 s24
      let den32Hi := Nat.mul tNum1024 (Nat.add s24 1)
      let omLb :=
        if !e.wNeg then
          let c1Lo := sAdd (sFloorDiv (sMul a1 sc.cosVal) B_LO) (sFloorDiv (sMul b1 sc.sinVal) B_LO)
          let h1Lo := sSub (sFloorDiv (sMulNat c1Lo HANKEL_AMP_HI) B_HI) (sOfNat PAD_H1_BLO)
          scaleDivLb e.w32Lo e.w32Ub 16384 den32Lo den32Hi h1Lo
        else
          let c1Hi := sAdd (sCeilDiv (sMul a1 sc.cosVal) B_LO) (sCeilDiv (sMul b1 sc.sinVal) B_LO)
          let h1Hi := sAdd (sCeilDiv (sMulNat c1Hi HANKEL_AMP_HI) B_HI) (sOfNat PAD_H1_BLO)
          scaleDivLb e.w32Lo e.w32Ub 16384 den32Lo den32Hi (sNeg h1Hi)
      let pq2 := evalHankelP2Q2 xLo40
      let a2 := sNeg (sAdd pq2.1 pq2.2)
      let b2 := sSub pq2.2 pq2.1
      let j2Lb :=
        if !e.wNeg then
          let c2Hi := sAdd (sCeilDiv (sMul a2 sc.cosVal) B_LO) (sCeilDiv (sMul b2 sc.sinVal) B_LO)
          let h2Hi := sAdd (sCeilDiv (sMulNat c2Hi HANKEL_AMP_HI) B_HI) (sOfNat PAD_H2_BLO)
          scaleDivLb e.w12Lo e.w12Ub 256 s24 (Nat.add s24 1) (sNeg h2Hi)
        else
          let c2Lo := sAdd (sFloorDiv (sMul a2 sc.cosVal) B_LO) (sFloorDiv (sMul b2 sc.sinVal) B_LO)
          let h2Lo := sSub (sFloorDiv (sMulNat c2Lo HANKEL_AMP_HI) B_HI) (sOfNat PAD_H2_BLO)
          scaleDivLb e.w12Lo e.w12Ub 256 s24 (Nat.add s24 1) h2Lo
      (true, sAdd omLb j2Lb)
  else (false, sZero)

def sumAtZero2D : List RadiusEntry2D → SInt → SInt
  | [], acc => acc
  | e :: es, acc => sumAtZero2D es (sAdd acc ⟨e.wNeg, e.wMag⟩)

def evalRadii2DLoop (tNum1024 t2 s24 : Nat) : List RadiusEntry2D → SInt → Bool × SInt
  | [], acc => (true, acc)
  | e :: es, acc =>
    let (ok, term) := evalRadius2DLb tNum1024 t2 s24 e
    if !ok then (false, sZero)
    else
      let acc' := sAdd acc term
      SInt.casesOn (motive := fun _ => Bool × SInt) acc' fun ng mg =>
        strictNat mg (false, sZero) fun mgS =>
          evalRadii2DLoop tNum1024 t2 s24 es ⟨ng, mgS⟩

def evalProfile2DEndpointLb (c0Minus1 : Nat) (rads : List RadiusEntry2D)
    (tNum1024 s24 : Nat) : Bool × SInt :=
  if Nat.beq tNum1024 0 then
    if Nat.beq s24 0 then (true, sumAtZero2D rads (sOfNat c0Minus1))
    else (false, sZero)
  else if !(Nat.ble 1 tNum1024 && Nat.ble tNum1024 T_TAIL_1024 &&
            Nat.ble 1 s24 && checkSqrt1024 tNum1024 s24) then
    (false, sZero)
  else
    evalRadii2DLoop tNum1024 (Nat.mul tNum1024 tNum1024) s24 rads (sOfNat c0Minus1)

def sumCurvMax2D : List RadiusEntry2D → Nat → Nat
  | [], acc => acc
  | e :: es, acc => sumCurvMax2D es (Nat.add acc e.curvMaxUb)

def evalCurv2DLoop (lo2 s24 : Nat) : List RadiusEntry2D → Nat → Nat
  | [], acc => acc
  | e :: es, acc =>
    let mx := e.curvMaxUb
    let term :=
      if Nat.ble LIM_4_SQ_2D (Nat.mul e.r2Lo64 lo2) then
        let dec := cdivNat (Nat.mul e.curvDecayUb 1024) s24
        if Nat.ble dec mx then dec else mx
      else mx
    strictNat (Nat.add acc term) 0 fun accS =>
      evalCurv2DLoop lo2 s24 es accS

def evalProfile2DCurvUb (rads : List RadiusEntry2D) (loNum1024 s24 : Nat) : Nat :=
  if Nat.beq loNum1024 0 || Nat.beq s24 0 then
    sumCurvMax2D rads 0
  else
    evalCurv2DLoop (Nat.mul loNum1024 loNum1024) s24 rads 0

def checkProfile2DLoop (c0Minus1 : Nat) (rads : List RadiusEntry2D)
    (curNum curS24 : Nat) (curLb : SInt) (endNum : Nat) : List (Nat × Nat) → Bool
  | [] => Nat.beq curNum endNum
  | (nextNum, nextS24) :: rest =>
    if !(Nat.ble (Nat.add curNum 1) nextNum && Nat.ble nextNum T_TAIL_1024) then false
    else
      let (okNext, nextLb) := evalProfile2DEndpointLb c0Minus1 rads nextNum nextS24
      if !okNext || curLb.neg || nextLb.neg then false
      else
        let curv := evalProfile2DCurvUb rads curNum curS24
        let w := Nat.sub nextNum curNum
        let err1 := Nat.add (cdivNat (Nat.mul curv (Nat.mul w w)) 8388608) 1
        if !(Nat.ble err1 curLb.mag && Nat.ble err1 nextLb.mag) then false
        else
          checkProfile2DLoop c0Minus1 rads nextNum nextS24 nextLb endNum rest

def checkProfile2DChain (c0Minus1 : Nat) (rads : List RadiusEntry2D)
    (startNum startS24 endNum : Nat) (steps : List (Nat × Nat)) : Bool :=
  if !(Nat.ble startNum endNum && Nat.ble endNum T_TAIL_1024) then false
  else
    let (ok0, startLb) := evalProfile2DEndpointLb c0Minus1 rads startNum startS24
    if !ok0 || startLb.neg then false
    else
      checkProfile2DLoop c0Minus1 rads startNum startS24 startLb endNum steps

end TruthMines.UnitDistanceDensity2D
