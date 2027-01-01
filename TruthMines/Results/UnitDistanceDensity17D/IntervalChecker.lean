module

public import TruthMines.Core.Verification.KernelFixedPoint

/-!
# Zero-Mathlib Pure-Kernel Interval Checker for `ℝ¹⁷` (`t ∈ [1, 40]`)

Pure `Nat` / `Bool` / `List` / `SInt` verifier (zero Mathlib imports) for fast `decide +kernel`
certification of the 17D 9-rung radial dual profile `H₁₇(t)` on `[0, 40]`:

1. **Origin & Near-Origin `[0, 1]` Check (`checkOrigin17D`)**:
   Verifies `1 ≤ H₁₇(0)` and `∑_{d} ⌈|c_d| / (2d)⌉ ≤ W_DEN`, certifying `0 ≤ H₁₇(t)` on `[0, 1]`.
2. **Exact `2¹³⁶`-Scale Nested-Ratio `(sin, cos)` Horner Evaluator (`evalSinCos136`)**:
   Evaluates `cos(m / 2²⁴)` (`d = 1`, 76-term Maclaurin series) and `sin(m / 2²⁴) = t₀ * Ω₃(t₀)`
   (`d = 3`, 76-term spherical Bessel series) on `t₀ = m / 2²⁴ ∈ [1, 40]` with exact input
   `w = 2³⁸ * m⁴` and certified error `ERR_TRIG = 5 * 10¹⁷` (`< 6 × 10⁻²⁴ * 2¹³⁶`).
3. **Second-Order Midpoint Taylor Verifier on `F(t) = W_DEN * t¹⁵ * H₁₇(t)` (`checkSteps17D`)**:
   Constructs `F(t) = P₀(t) + A₀(t) sin t + B₀(t) cos t` and its first three derivatives
   `F', F'', F'''` symbolically from `CertParams17D`, evaluates homogeneous grid values exactly at
   scale `G¹⁶ = (2²⁴)¹⁶`, and certifies nonnegativity of the quadratic Taylor lower bound on every
   dyadic subinterval `[n_lo / 2²⁴, (n_lo + 2 * h_n) / 2²⁴]` covering `[1, 40]`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity17D

open TruthMines.Core.Verification.KernelFixedPoint

/-- Rational certificate weight denominator `10¹⁶`. -/
def W_DEN : Nat := 10000000000000000

/-- Dyadic midpoint grid denominator `2²⁴ = 16777216`. -/
def T_GRID : Nat := 16777216

/-- High-precision Horner series fixed-point scale `2¹³⁶`. -/
def B_SER136 : Nat := powNat 2 136

/-- Exact shift factor `2¹³⁶ / (4 * (2²⁴)⁴) = 2³⁸` so `w = 2³⁸ * m⁴ = B_SER136 * ((m / 2²⁴)² / 2)²`. -/
def SHIFT_W136 : Nat := powNat 2 38

/-- Exact odd-branch divisor `2 * (2²⁴)² = 2⁴⁹` for `d = 1` (`cos`). -/
def DIV_OD1 : Nat := powNat 2 49

/-- Exact odd-branch divisor `3 * 2 * (2²⁴)² = 3 * 2⁴⁹` for `d = 3` (`Ω₃`). -/
def DIV_OD3 : Nat := Nat.mul 3 (powNat 2 49)

/-- Certified `B_SER136`-scaled error bound `5 * 10¹⁷` on `evalSinCos136` across `[1, 40]`. -/
def ERR_TRIG136 : Nat := 500000000000000000

/-- Number of nested-ratio pairs (`2 * 37 + 2 = 76` alternating Maclaurin terms). -/
def N_SER136 : Nat := 37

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

/-- `2¹³⁶`-scaled `(sin(m / 2²⁴), cos(m / 2²⁴))` evaluator on `m / 2²⁴ ∈ [0, 40]`. -/
def evalSinCos136 (ev1 od1 ev3 od3 : List Nat) (m : Nat) : SInt × SInt :=
  let bSer := B_SER136
  let m2 := Nat.mul m m
  let w := Nat.mul (Nat.mul m2 m2) SHIFT_W136
  let cEv := evalPosHornerAt bSer w ev1
  let cOd := evalPosHornerAt bSer w od1
  let cosHat := sDiffNat cEv (Nat.div (Nat.mul m2 cOd) DIV_OD1)
  let sEv := evalPosHornerAt bSer w ev3
  let sOd := evalPosHornerAt bSer w od3
  let om3Hat := sDiffNat sEv (Nat.div (Nat.mul m2 sOd) DIV_OD3)
  let sinHat := sTdivNat (sMulNat om3Hat m) T_GRID
  (sinHat, cosHat)

/-- Rational dual certificate parameters in `ℝ¹⁷` over common denominator `W_DEN = 10¹⁶`. -/
structure CertParams17D where
  bBoundNum : Nat
  c17 : SInt
  c15 : SInt
  c13 : SInt
  c11 : SInt
  c9 : SInt
  c7 : SInt
  c5 : SInt
  c3 : SInt
  cCos : SInt

/-- Checks `H₁₇(0) ≥ 1` and near-origin quadratic positivity on `[0, 1]`. -/
def checkOrigin17D (p : CertParams17D) : Bool :=
  let sumAtZero :=
    sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd (sAdd
      (sOfNat p.bBoundNum) p.c17) p.c15) p.c13) p.c11) p.c9) p.c7) p.c5) p.c3) p.cCos
  let qUb :=
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (cdivNat p.c17.mag 34)
      (cdivNat p.c15.mag 30))
      (cdivNat p.c13.mag 26))
      (cdivNat p.c11.mag 22))
      (cdivNat p.c9.mag 18))
      (cdivNat p.c7.mag 14))
      (cdivNat p.c5.mag 10))
      (cdivNat p.c3.mag 6))
      (cdivNat p.cCos.mag 2)
  sGeNat sumAtZero W_DEN && Nat.ble qUb W_DEN

/-- Linear combination `a₁ * x₁` helper. -/
@[inline] def smulK (c : SInt) (k : Nat) : SInt := sMulNat c k

/-- Degree-`≤ 15` polynomial `P₀(t) = bBoundNum * t¹⁵` (length 16, ascending degree). -/
def mkP0 (p : CertParams17D) : List SInt :=
  [sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero,
   sZero, sZero, sZero, sZero, sZero, sZero, sZero, sOfNat p.bBoundNum]

/-- Degree-`≤ 15` sine multiplier polynomial `A₀(t)` in `W_DEN * t¹⁵ * H₁₇(t)` (length 16). -/
def mkA0 (p : CertParams17D) : List SInt :=
  let a0 := smulK p.c17 273922023375
  let a2 := sSub (smulK p.c15 1404728325) (smulK p.c17 126425549250)
  let a4 := sAdd (sSub (smulK p.c17 6385128750) (smulK p.c15 638512875))
    (smulK p.c13 9823275)
  let a6 := sAdd (sSub (sSub (smulK p.c15 28378350) (smulK p.c17 56756700))
    (smulK p.c13 4365900)) (smulK p.c11 99225)
  let a8 := sAdd (sSub (sSub (smulK p.c13 155925) (smulK p.c15 135135))
    (smulK p.c11 42525)) (smulK p.c9 1575)
  let a10 := sAdd (sSub (smulK p.c11 945) (smulK p.c9 630)) (smulK p.c7 45)
  let a12 := sSub (smulK p.c5 3) (smulK p.c7 15)
  let a14 := p.c3
  [a0, sZero, a2, sZero, a4, sZero, a6, sZero,
   a8, sZero, a10, sZero, a12, sZero, a14, sZero]

/-- Degree-`≤ 15` cosine multiplier polynomial `B₀(t)` in `W_DEN * t¹⁵ * H₁₇(t)` (length 16). -/
def mkB0 (p : CertParams17D) : List SInt :=
  let b1 := sNeg (smulK p.c17 273922023375)
  let b3 := sSub (smulK p.c17 35118208125) (smulK p.c15 1404728325)
  let b5 := sSub (sSub (smulK p.c15 170270100) (smulK p.c17 766215450))
    (smulK p.c13 9823275)
  let b7 := sSub (sAdd (sSub (smulK p.c17 2027025) (smulK p.c15 2837835))
    (smulK p.c13 1091475)) (smulK p.c11 99225)
  let b9 := sSub (sSub (smulK p.c11 9450) (smulK p.c13 10395)) (smulK p.c9 1575)
  let b11 := sSub (smulK p.c9 105) (smulK p.c7 45)
  let b13 := sNeg (smulK p.c5 3)
  let b15 := p.cCos
  [sZero, b1, sZero, b3, sZero, b5, sZero, b7,
   sZero, b9, sZero, b11, sZero, b13, sZero, b15]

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
structure Precomp17D where
  ev1 : List Nat
  od1 : List Nat
  ev3 : List Nat
  od3 : List Nat
  g16 : Nat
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
def mkPrecomp17D (p : CertParams17D) : Precomp17D :=
  let P0 := mkP0 p
  let A0 := mkA0 p
  let B0 := mkB0 p
  let d1 := trigDerivKeepLen P0 A0 B0
  let d2 := trigDerivKeepLen d1.1 d1.2.1 d1.2.2
  let d3 := trigDerivKeepLen d2.1 d2.2.1 d2.2.2
  { ev1 := omEvenDensFrom 1 0 N_SER136
    od1 := omOddDensFrom 1 0 N_SER136
    ev3 := omEvenDensFrom 3 0 N_SER136
    od3 := omOddDensFrom 3 0 N_SER136
    g16 := powNat T_GRID 16
    P0 := P0, A0 := A0, B0 := B0
    P1 := d1.1, A1 := d1.2.1, B1 := d1.2.2
    P2 := d2.1, A2 := d2.2.1, B2 := d2.2.2
    P3 := d3.1, A3 := d3.2.1, B3 := d3.2.2 }

/-- Certifies `0 ≤ F(t)` on `[nLo / 2²⁴, (nLo + 2 * hn) / 2²⁴] ⊆ [1, 40]` via 2nd-order Taylor. -/
def checkStepPrecomp17D (pc : Precomp17D) (nLo hn : Nat) : Bool :=
  let m := Nat.add nLo hn
  let mHi := Nat.add nLo (Nat.mul 2 hn)
  if !(Nat.ble 1 hn && Nat.ble T_GRID nLo && Nat.ble mHi (Nat.mul 40 T_GRID)) then
    false
  else
    let sc := evalSinCos136 pc.ev1 pc.od1 pc.ev3 pc.od3 m
    let sinHat := sc.1
    let cosHat := sc.2
    let bSer := B_SER136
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
      Nat.beq p0.1 pc.g16 && Nat.beq a0.1 pc.g16 && Nat.beq b0.1 pc.g16 &&
      Nat.beq p1.1 pc.g16 && Nat.beq a1.1 pc.g16 && Nat.beq b1.1 pc.g16 &&
      Nat.beq p2.1 pc.g16 && Nat.beq a2.1 pc.g16 && Nat.beq b2.1 pc.g16 &&
      Nat.beq p3.1 pc.g16 && Nat.beq a3.1 pc.g16 && Nat.beq b3.1 pc.g16
    if !scalesOk then false else
    let mid0 := sAdd (sAdd (sMulNat p0.2 bSer) (sMul a0.2 sinHat)) (sMul b0.2 cosHat)
    let rad0 := Nat.mul ERR_TRIG136 (Nat.add a0.2.mag b0.2.mag)
    let aLo := sSub mid0 (sOfNat rad0)
    let mid1 := sAdd (sAdd (sMulNat p1.2 bSer) (sMul a1.2 sinHat)) (sMul b1.2 cosHat)
    let rad1 := Nat.mul ERR_TRIG136 (Nat.add a1.2.mag b1.2.mag)
    let bHi := Nat.add mid1.mag rad1
    let mid2 := sAdd (sAdd (sMulNat p2.2 bSer) (sMul a2.2 sinHat)) (sMul b2.2 cosHat)
    let rad2 := Nat.mul ERR_TRIG136 (Nat.add a2.2.mag b2.2.mag)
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
def checkStepsLoop17D (pc : Precomp17D) (endN : Nat) : Nat → List (Nat × Nat) → Bool
  | curN, [] => Nat.ble endN curN
  | curN, step :: rest =>
    Nat.ble step.1 curN &&
    checkStepPrecomp17D pc step.1 step.2 &&
    checkStepsLoop17D pc endN (Nat.add step.1 (Nat.mul 2 step.2)) rest

/-- Top-level verifier checking `∀ d ∈ list, 1 ≤ d` on Horner lists and running the step chain. -/
def allPos17D : List Nat → Bool
  | [] => true
  | d :: ds => Nat.ble 1 d && allPos17D ds

def checkSteps17D (p : CertParams17D) (steps : List (Nat × Nat)) (startN endN : Nat) : Bool :=
  let pc := mkPrecomp17D p
  allPos17D pc.ev1 && allPos17D pc.od1 && allPos17D pc.ev3 && allPos17D pc.od3 &&
  checkStepsLoop17D pc endN startN steps

end TruthMines.Results.UnitDistanceDensity17D
