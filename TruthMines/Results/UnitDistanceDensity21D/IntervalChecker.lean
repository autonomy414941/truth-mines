module

public import TruthMines.Core.Verification.KernelFixedPoint

/-!
# Zero-Mathlib Pure-Kernel Interval Checker for `ℝ²¹` (`t ∈ [0, 60]`)

Pure `Nat` / `Bool` / `List` / `SInt` verifier (zero Mathlib imports) for fast `decide +kernel`
certification of the 21D 11-rung radial dual profile `H₂₁(t)` on `[0, 60]`:

1. **Origin & Near-Origin `[0, 2]` Bernstein Check (`checkOrigin21D`)**:
   Verifies `1 ≤ H₂₁(0)` together with nonnegativity of the cubic Bernstein lower-bound
   coefficients `(B₁, B₂, B₃)` of `64 * (W_DEN + L₁ t² + L₂ t⁴ - U₃ t⁶)` in `(t², 4 - t²)`,
   certifying `0 ≤ H₂₁(t)` across `[0, 2]`.
2. **Exact `2²⁰⁰`-Scale Nested-Ratio `(sin, cos)` Horner Evaluator (`evalSinCos200`)**:
   Evaluates `cos(m / 2²⁴)` (`d = 1`, 110-term Maclaurin series) and `sin(m / 2²⁴) = t₀ * Ω₃(t₀)`
   (`d = 3`, 110-term spherical Bessel series) on `t₀ = m / 2²⁴ ∈ [2, 60]` with exact input
   `w = 2¹⁰² * m⁴` and certified error `ERR_TRIG200 = 2 * 10³¹` (`< 2⁻¹⁰² * 2²⁰⁰`).
3. **Second-Order Midpoint Taylor Verifier on `F(t) = W_DEN * t¹⁹ * H₂₁(t)` (`checkSteps21D`)**:
   Constructs `F(t) = P₀(t) + A₀(t) sin t + B₀(t) cos t` and its first three derivatives
   `F', F'', F'''` symbolically from `CertParams21D`, evaluates homogeneous grid values exactly at
   scale `G²⁰ = (2²⁴)²⁰`, and certifies nonnegativity of the quadratic Taylor lower bound on every
   dyadic subinterval `[n_lo / 2²⁴, (n_lo + 2 * h_n) / 2²⁴]` covering `[2, 60]`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity21D

open TruthMines.Core.Verification.KernelFixedPoint

/-- Rational certificate weight denominator `10¹⁸`. -/
def W_DEN : Nat := 1000000000000000000

/-- Dyadic midpoint grid denominator `2²⁴ = 16777216`. -/
def T_GRID : Nat := 16777216

/-- High-precision Horner series fixed-point scale `2²⁰⁰`. -/
def B_SER200 : Nat := powNat 2 200

/-- Exact shift factor `2²⁰⁰ / (4 * (2²⁴)⁴) = 2¹⁰²` so `w = 2¹⁰² * m⁴ = B_SER200 * ((m / 2²⁴)² / 2)²`. -/
def SHIFT_W200 : Nat := powNat 2 102

/-- Exact odd-branch divisor `2 * (2²⁴)² = 2⁴⁹` for `d = 1` (`cos`). -/
def DIV_OD1 : Nat := powNat 2 49

/-- Exact odd-branch divisor `3 * 2 * (2²⁴)² = 3 * 2⁴⁹` for `d = 3` (`Ω₃`). -/
def DIV_OD3 : Nat := Nat.mul 3 (powNat 2 49)

/-- Certified `B_SER200`-scaled error bound `2 * 10³¹` on `evalSinCos200` across `[0, 60]`. -/
def ERR_TRIG200 : Nat := 20000000000000000000000000000000

/-- Number of nested-ratio pairs (`2 * 54 + 2 = 110` alternating Maclaurin terms). -/
def N_SER200 : Nat := 54

/-- Recursive nested-ratio denominator generator for the even branch of `sphericalOmegaSeries d`. -/
def omEvenDensFrom (d : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 =>
    Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 m) 1) (Nat.add (Nat.mul 2 m) 2))
      (Nat.add (Nat.mul 4 m) d)) (Nat.add (Nat.add (Nat.mul 4 m) 2) d) ::
      omEvenDensFrom d (Nat.add m 1) n

/-- Recursive nested-ratio denominator generator for the odd branch of `sphericalOmegaSeries d`. -/
def omOddDensFrom (d : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 =>
    Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 m) 2) (Nat.add (Nat.mul 2 m) 3))
      (Nat.add (Nat.add (Nat.mul 4 m) 2) d)) (Nat.add (Nat.add (Nat.mul 4 m) 4) d) ::
      omOddDensFrom d (Nat.add m 1) n

/-- Positive nested-ratio Horner evaluator at arbitrary fixed-point scale `bSer`. -/
def evalPosHornerAt (bSer w : Nat) : List Nat → Nat
  | [] => bSer
  | d :: ds =>
    Nat.add bSer (Nat.div (Nat.mul w (evalPosHornerAt bSer w ds)) (Nat.mul d bSer))

/-- `2²⁰⁰`-scaled `(sin(m / 2²⁴), cos(m / 2²⁴))` evaluator on `m / 2²⁴ ∈ [0, 60]`. -/
def evalSinCos200 (ev1 od1 ev3 od3 : List Nat) (m : Nat) : SInt × SInt :=
  let bSer := B_SER200
  let m2 := Nat.mul m m
  let w := Nat.mul (Nat.mul m2 m2) SHIFT_W200
  let cEv := evalPosHornerAt bSer w ev1
  let cOd := evalPosHornerAt bSer w od1
  let cosHat := sDiffNat cEv (Nat.div (Nat.mul m2 cOd) DIV_OD1)
  let sEv := evalPosHornerAt bSer w ev3
  let sOd := evalPosHornerAt bSer w od3
  let om3Hat := sDiffNat sEv (Nat.div (Nat.mul m2 sOd) DIV_OD3)
  let sinHat := sTdivNat (sMulNat om3Hat m) T_GRID
  (sinHat, cosHat)

/-- Rational dual certificate parameters in `ℝ²¹` over common denominator `W_DEN = 10¹⁸`. -/
structure CertParams21D where
  bBoundNum : Nat
  c21 : SInt
  c19 : SInt
  c17 : SInt
  c15 : SInt
  c13 : SInt
  c11 : SInt
  c9 : SInt
  c7 : SInt
  c5 : SInt
  c3 : SInt
  cCos : SInt

/-- Checks `H₂₁(0) ≥ 1` and cubic Bernstein nonnegativity across `t ∈ [0, 2]`. -/
def checkOrigin21D (p : CertParams21D) : Bool :=
  let sumAtZero :=
    sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd
      (sOfNat p.bBoundNum) p.c21) p.c19) p.c17) p.c15) p.c13) p.c11) p.c9) p.c7) p.c5) p.c3) p.cCos
  let l1 :=
    sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd
      (sFloorDiv (sNeg p.c21) 42)
      (sFloorDiv (sNeg p.c19) 38))
      (sFloorDiv (sNeg p.c17) 34))
      (sFloorDiv (sNeg p.c15) 30))
      (sFloorDiv (sNeg p.c13) 26))
      (sFloorDiv (sNeg p.c11) 22))
      (sFloorDiv (sNeg p.c9) 18))
      (sFloorDiv (sNeg p.c7) 14))
      (sFloorDiv (sNeg p.c5) 10))
      (sFloorDiv (sNeg p.c3) 6))
      (sFloorDiv (sNeg p.cCos) 2)
  let l2 :=
    sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd
      (sFloorDiv p.c21 3864)
      (sFloorDiv p.c19 3192))
      (sFloorDiv p.c17 2584))
      (sFloorDiv p.c15 2040))
      (sFloorDiv p.c13 1560))
      (sFloorDiv p.c11 1144))
      (sFloorDiv p.c9 792))
      (sFloorDiv p.c7 504))
      (sFloorDiv p.c5 280))
      (sFloorDiv p.c3 120))
      (sFloorDiv p.cCos 24)
  let u3 :=
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (cdivNat p.c21.mag 579600)
      (cdivNat p.c19.mag 440496))
      (cdivNat p.c17.mag 325584))
      (cdivNat p.c15.mag 232560))
      (cdivNat p.c13.mag 159120))
      (cdivNat p.c11.mag 102960))
      (cdivNat p.c9.mag 61776))
      (cdivNat p.c7.mag 33264))
      (cdivNat p.c5.mag 15120))
      (cdivNat p.c3.mag 5040))
      (cdivNat p.cCos.mag 720)
  let b1 := sAdd (sOfNat (Nat.mul 3 W_DEN)) (sMulNat l1 4)
  let b2 := sAdd (sAdd (sOfNat (Nat.mul 3 W_DEN)) (sMulNat l1 8)) (sMulNat l2 16)
  let b3 := sSub (sAdd (sAdd (sOfNat W_DEN) (sMulNat l1 4)) (sMulNat l2 16))
    (sOfNat (Nat.mul 64 u3))
  sGeNat sumAtZero W_DEN && sGeNat b1 0 && sGeNat b2 0 && sGeNat b3 0

/-- Linear combination `k * c` helper. -/
@[inline] def smulK (c : SInt) (k : Nat) : SInt := sMulNat c k

/-- Degree-`≤ 19` polynomial `P₀(t) = bBoundNum * t¹⁹` (length 20, ascending degree). -/
def mkP0 (p : CertParams21D) : List SInt :=
  [sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero,
   sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sOfNat p.bBoundNum]

/-- Degree-`≤ 19` sine multiplier polynomial `A₀(t)` in `W_DEN * t¹⁹ * H₂₁(t)` (length 20). -/
def mkA0 (p : CertParams21D) : List SInt :=
  let a0 := smulK p.c21 22561587455281875
  let a2 := sSub (smulK p.c19 69850115960625) (smulK p.c21 10617217626015000)
  let a4 := sAdd (sSub (smulK p.c21 619337694850875) (smulK p.c19 32596720781625))
    (smulK p.c17 273922023375)
  let a6 := sAdd (sSub (sSub (smulK p.c19 1791028614375) (smulK p.c21 9074544979500))
    (smulK p.c17 126425549250)) (smulK p.c15 1404728325)
  let a8 := sAdd (sSub (sAdd (sSub (smulK p.c21 29462808375) (smulK p.c19 21709437750))
    (smulK p.c17 6385128750)) (smulK p.c15 638512875)) (smulK p.c13 9823275)
  let a10 := sAdd (sSub (sAdd (sSub (smulK p.c19 34459425) (smulK p.c17 56756700))
    (smulK p.c15 28378350)) (smulK p.c13 4365900)) (smulK p.c11 99225)
  let a12 := sAdd (sSub (sSub (smulK p.c13 155925) (smulK p.c15 135135))
    (smulK p.c11 42525)) (smulK p.c9 1575)
  let a14 := sAdd (sSub (smulK p.c11 945) (smulK p.c9 630)) (smulK p.c7 45)
  let a16 := sSub (smulK p.c5 3) (smulK p.c7 15)
  let a18 := p.c3
  [a0, sZero, a2, sZero, a4, sZero, a6, sZero, a8, sZero,
   a10, sZero, a12, sZero, a14, sZero, a16, sZero, a18, sZero]

/-- Degree-`≤ 19` cosine multiplier polynomial `B₀(t)` in `W_DEN * t¹⁹ * H₂₁(t)` (length 20). -/
def mkB0 (p : CertParams21D) : List SInt :=
  let b1 := sNeg (smulK p.c21 22561587455281875)
  let b3 := sSub (smulK p.c21 3096688474254375) (smulK p.c19 69850115960625)
  let b5 := sSub (sSub (smulK p.c19 9313348794750) (smulK p.c21 88476813550125))
    (smulK p.c17 273922023375)
  let b7 := sSub (sAdd (sSub (smulK p.c21 648181784250) (smulK p.c19 238803815250))
    (smulK p.c17 35118208125)) (smulK p.c15 1404728325)
  let b9 := sSub (sAdd (sSub (sSub (smulK p.c19 1240539300) (smulK p.c21 654729075))
    (smulK p.c17 766215450)) (smulK p.c15 170270100)) (smulK p.c13 9823275)
  let b11 := sSub (sAdd (sSub (smulK p.c17 2027025) (smulK p.c15 2837835))
    (smulK p.c13 1091475)) (smulK p.c11 99225)
  let b13 := sSub (sSub (smulK p.c11 9450) (smulK p.c13 10395)) (smulK p.c9 1575)
  let b15 := sSub (smulK p.c9 105) (smulK p.c7 45)
  let b17 := sNeg (smulK p.c5 3)
  let b19 := p.cCos
  [sZero, b1, sZero, b3, sZero, b5, sZero, b7, sZero, b9,
   sZero, b11, sZero, b13, sZero, b15, sZero, b17, sZero, b19]

/-- Helper multiplying entries by `k, k + 1, …` for formal polynomial differentiation. -/
def polyDerivFrom : Nat → List SInt → List SInt
  | _, [] => []
  | k, c :: cs => sMulNat c k :: polyDerivFrom (Nat.add k 1) cs

/-- Formal derivative of a coefficient list preserving list length via trailing `0`. -/
def polyDerivKeepLen : List SInt → List SInt
  | [] => []
  | _ :: cs => List.append (polyDerivFrom 1 cs) [sZero]

/-- Componentwise addition of two `SInt` polynomial coefficient lists. -/
def polyAdd : List SInt → List SInt → List SInt
  | a :: as, b :: bs => sAdd a b :: polyAdd as bs
  | as, [] => as
  | [], bs => bs

/-- Componentwise subtraction of two `SInt` polynomial coefficient lists. -/
def polySub : List SInt → List SInt → List SInt
  | a :: as, b :: bs => sSub a b :: polySub as bs
  | as, [] => as
  | [], bs => bs.map sNeg

/-- Formal derivative `(P', A' - B, B' + A)` of `P(t) + A(t) sin t + B(t) cos t`. -/
def trigDerivKeepLen (P A B : List SInt) : List SInt × List SInt × List SInt :=
  (polyDerivKeepLen P, polySub (polyDerivKeepLen A) B, polyAdd (polyDerivKeepLen B) A)

/-- Exact homogeneous grid evaluation returning `(g^len, g^len * ∑_j c_j (m / g)^j)`. -/
def evalHomog (m g : Nat) : List SInt → Nat × SInt
  | [] => (1, sZero)
  | c :: cs =>
    let r := evalHomog m g cs
    (Nat.mul g r.1, sAdd (sMulNat c r.1) (sMulNat r.2 m))

/-- Exact homogeneous upper-bound evaluation returning `(g^len, g^len * ∑_j |c_j| (m / g)^j)`. -/
def evalHomogAbs (m g : Nat) : List SInt → Nat × Nat
  | [] => (1, 0)
  | c :: cs =>
    let r := evalHomogAbs m g cs
    (Nat.mul g r.1, Nat.add (Nat.mul c.mag r.1) (Nat.mul r.2 m))

/-- Bundle of precomputed polynomial triples for `F, F', F'', F'''` and Horner lists. -/
structure Precomp21D where
  ev1 : List Nat
  od1 : List Nat
  ev3 : List Nat
  od3 : List Nat
  g20 : Nat
  P0 : List SInt
  A0 : List SInt
  B0 : List SInt
  P1 : List SInt
  A1 : List SInt
  B1 : List SInt
  P2 : List SInt
  A2 : List SInt
  B2 : List SInt
  P3 : List SInt
  A3 : List SInt
  B3 : List SInt

/-- Precompute `F, F', F'', F'''` polynomials and Horner denominator lists once from `p`. -/
def mkPrecomp21D (p : CertParams21D) : Precomp21D :=
  let P0 := mkP0 p
  let A0 := mkA0 p
  let B0 := mkB0 p
  let d1 := trigDerivKeepLen P0 A0 B0
  let d2 := trigDerivKeepLen d1.1 d1.2.1 d1.2.2
  let d3 := trigDerivKeepLen d2.1 d2.2.1 d2.2.2
  { ev1 := omEvenDensFrom 1 0 N_SER200
    od1 := omOddDensFrom 1 0 N_SER200
    ev3 := omEvenDensFrom 3 0 N_SER200
    od3 := omOddDensFrom 3 0 N_SER200
    g20 := powNat T_GRID 20
    P0 := P0, A0 := A0, B0 := B0
    P1 := d1.1, A1 := d1.2.1, B1 := d1.2.2
    P2 := d2.1, A2 := d2.2.1, B2 := d2.2.2
    P3 := d3.1, A3 := d3.2.1, B3 := d3.2.2 }

/-- Certifies `0 ≤ F(t)` on `[nLo / 2²⁴, (nLo + 2 * hn) / 2²⁴] ⊆ [2, 60]` via 2nd-order Taylor. -/
def checkStepPrecomp21D (pc : Precomp21D) (nLo hn : Nat) : Bool :=
  let m := Nat.add nLo hn
  let mHi := Nat.add nLo (Nat.mul 2 hn)
  if !(Nat.ble 1 hn && Nat.ble (Nat.mul 2 T_GRID) nLo && Nat.ble mHi (Nat.mul 60 T_GRID)) then
    false
  else
    let sc := evalSinCos200 pc.ev1 pc.od1 pc.ev3 pc.od3 m
    let sinHat := sc.1
    let cosHat := sc.2
    let bSer := B_SER200
    let g := T_GRID
    let p0 := evalHomog m g pc.P0
    let a0 := evalHomog m g pc.A0
    let b0 := evalHomog m g pc.B0
    let p1 := evalHomog m g pc.P1
    let a1 := evalHomog m g pc.A1
    let b1 := evalHomog m g pc.B1
    let p2 := evalHomog m g pc.P2
    let a2 := evalHomog m g pc.A2
    let b2 := evalHomog m g pc.B2
    let p3 := evalHomogAbs mHi g pc.P3
    let a3 := evalHomogAbs mHi g pc.A3
    let b3 := evalHomogAbs mHi g pc.B3
    let scalesOk :=
      Nat.beq p0.1 pc.g20 && Nat.beq a0.1 pc.g20 && Nat.beq b0.1 pc.g20 &&
      Nat.beq p1.1 pc.g20 && Nat.beq a1.1 pc.g20 && Nat.beq b1.1 pc.g20 &&
      Nat.beq p2.1 pc.g20 && Nat.beq a2.1 pc.g20 && Nat.beq b2.1 pc.g20 &&
      Nat.beq p3.1 pc.g20 && Nat.beq a3.1 pc.g20 && Nat.beq b3.1 pc.g20
    if !scalesOk then false else
    let mid0 := sAdd (sAdd (sMulNat p0.2 bSer) (sMul a0.2 sinHat)) (sMul b0.2 cosHat)
    let rad0 := Nat.mul ERR_TRIG200 (Nat.add a0.2.mag b0.2.mag)
    let aLo := sSub mid0 (sOfNat rad0)
    let mid1 := sAdd (sAdd (sMulNat p1.2 bSer) (sMul a1.2 sinHat)) (sMul b1.2 cosHat)
    let rad1 := Nat.mul ERR_TRIG200 (Nat.add a1.2.mag b1.2.mag)
    let bHi := Nat.add mid1.mag rad1
    let mid2 := sAdd (sAdd (sMulNat p2.2 bSer) (sMul a2.2 sinHat)) (sMul b2.2 cosHat)
    let rad2 := Nat.mul ERR_TRIG200 (Nat.add a2.2.mag b2.2.mag)
    let f2Lo := sSub mid2 (sOfNat rad2)
    let m3Grid := Nat.add (Nat.add p3.2 a3.2) b3.2
    let g2 := Nat.mul g g
    let g3 := Nat.mul g2 g
    let A := sMulNat aLo (Nat.mul 6 g3)
    let B := Nat.mul (Nat.mul 6 g2) bHi
    let C := sSub (sMulNat f2Lo (Nat.mul 3 g)) (sOfNat (Nat.mul (Nat.mul bSer m3Grid) hn))
    let discOk :=
      sLt sZero C && sGeNat (sSub (sMul (sMulNat A 4) C) (sOfNat (Nat.mul B B))) 0
    let endVal := sAdd (sSub A (sOfNat (Nat.mul B hn))) (sMulNat C (Nat.mul hn hn))
    let endOk :=
      sGeNat A 0 && sGeNat endVal 0 && sLe (sMulNat C (Nat.mul 2 hn)) (sOfNat B)
    discOk || endOk

/-- Contiguous interval-chain runner from `curN` to `endN`. -/
def checkStepsLoop21D (pc : Precomp21D) (endN : Nat) : Nat → List (Nat × Nat) → Bool
  | curN, [] => Nat.ble endN curN
  | curN, step :: rest =>
    Nat.ble step.1 curN &&
    checkStepPrecomp21D pc step.1 step.2 &&
    checkStepsLoop21D pc endN (Nat.add step.1 (Nat.mul 2 step.2)) rest

/-- Top-level verifier checking `∀ d ∈ list, 1 ≤ d` on Horner lists and running the step chain. -/
def allPos21D : List Nat → Bool
  | [] => true
  | d :: ds => Nat.ble 1 d && allPos21D ds

def checkSteps21D (p : CertParams21D) (steps : List (Nat × Nat)) (startN endN : Nat) : Bool :=
  let pc := mkPrecomp21D p
  allPos21D pc.ev1 && allPos21D pc.od1 && allPos21D pc.ev3 && allPos21D pc.od3 &&
  checkStepsLoop21D pc endN startN steps

end TruthMines.Results.UnitDistanceDensity21D
