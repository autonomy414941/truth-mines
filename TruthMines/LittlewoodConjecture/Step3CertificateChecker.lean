/-!
# Mathlib-Free Pure-Kernel Packed-Stream Certificate Verifier for the `5 / 13` Uniform Littlewood Bound

Defines pure Lean `Init` (`Nat`, `Bool`, `List`) data structures and structurally recursive
(`List.rec`, zero `Nat.brecOn`, zero `WellFounded.fix`) verifiers over packed `ChunkTree` streams
(whose leaves are 512-bit `Nat` payloads holding `16 × 32-bit` words) certifying
`(N + 1) · min_{1 ≤ q ≤ N} ‖q x‖ · ‖q y‖ ≤ 5 / 13` across all integer scales `N ≥ 5`:
- 1D rational interval trees on `y₀ ∈ [0, 1 / 2]` for finite scales `5 ≤ N ≤ 27`, and
- 3D rational box trees on `(θ, u₀, ε) ∈ [0, 1 / 2] × [0, 1 / 2] × [-1 / 2, 1 / 2]` for all
  scales `N ≥ 28` split into four sound sub-regimes:
  - `mode = 0` (`Regime 1a`): `2 q₁ ≤ N` and `10 N < 9 (q₁ + q₂)` (`29 (N + 1) ≤ 27 (q₁ + q₂)`),
  - `mode = 1` (`Regime 1b`): `2 q₁ ≤ N` and `9 (q₁ + q₂) ≤ 10 N`,
  - `mode = 2` (`Regime 2a`): `2 q₁ ≥ N + 1` and `10 N < 9 (q₁ + q₂)`,
  - `mode = 3` (`Regime 2b`): `2 q₁ ≥ N + 1` and `9 (q₁ + q₂) ≤ 10 N` (`θ ≥ 9 / 20`).
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

def scaleT : Nat := 7987200
def halfT  : Nat := 3993600
def thirdT : Nat := 2662400
def nineTwentiethsT : Nat := 3594240
def scaleU : Nat := 4194304
def halfU  : Nat := 2097152
def scaleE : Nat := 4194304
def halfE  : Nat := 2097152
def scaleY : Nat := 425984
def halfY  : Nat := 212992
def base32 : Nat := 4294967296

/-- Balanced binary tree of 512-bit (`16` × 32-bit word) packed chunks. -/
inductive ChunkTree where
  | leaf (packed16 : Nat) : ChunkTree
  | node (l r : ChunkTree) : ChunkTree

def words15 : List Unit :=
  [(), (), (), (), (), (), (), (), (), (), (), (), (), (), ()]

structure WordStream where
  cur : Nat
  rem : List Unit
  stack : List ChunkTree

def unconsChunk : ChunkTree → List ChunkTree → Nat × List ChunkTree
  | .leaf c, rest => (c, rest)
  | .node l r, rest => unconsChunk l (r :: rest)

def initStream (t : ChunkTree) : WordStream :=
  ⟨0, [], [t]⟩

def pop32 (ws : WordStream) : Nat × WordStream :=
  match ws.rem with
  | _ :: more =>
    (ws.cur % base32, ⟨ws.cur / base32, more, ws.stack⟩)
  | [] =>
    match ws.stack with
    | [] => (0, ⟨0, [], []⟩)
    | t :: rest =>
      let (c, stack') := unconsChunk t rest
      (c % base32, ⟨c / base32, words15, stack'⟩)

def fuel8  : List Unit := [(), (), (), (), (), (), (), ()]
def fuel16 : List Unit := fuel8 ++ fuel8
def fuel32 : List Unit := fuel16 ++ fuel16
def fuel48 : List Unit := fuel32 ++ fuel16

def maxNat (a b : Nat) : Nat := if Nat.ble a b then b else a
def minNat (a b : Nat) : Nat := if Nat.ble a b then a else b

def natAbsDiff (a b : Nat) : Nat :=
  if Nat.ble a b then b - a else a - b

/-- Checks whether `1 ≤ a, b ≤ 27` share any prime divisor `p ≤ 13`. -/
def hasCommonPrime27 (a b : Nat) : Bool :=
  (Nat.beq (a % 2) 0 && Nat.beq (b % 2) 0) ||
  (Nat.beq (a % 3) 0 && Nat.beq (b % 3) 0) ||
  (Nat.beq (a % 5) 0 && Nat.beq (b % 5) 0) ||
  (Nat.beq (a % 7) 0 && Nat.beq (b % 7) 0) ||
  (Nat.beq (a % 11) 0 && Nat.beq (b % 11) 0) ||
  (Nat.beq (a % 13) 0 && Nat.beq (b % 13) 0)

/-- Closed-form skip filter for finite-scale pairs handled directly by algebraic lemmas. -/
def skipFinitePair (N q1 q2 : Nat) : Bool :=
  (Nat.ble (2 * q1) N && Nat.ble (26 * (N + 1)) (25 * (q1 + q2))) ||
  (Nat.ble (N + 1) (2 * q1) && Nat.ble (13 * (N + 1)) (25 * q1)) ||
  (Nat.ble (13 * q1) N && Nat.ble (169 * (N + 1)) (170 * q2))

/-- Certifies a 1D leaf `[yL / scaleY, yR / scaleY]` for fixed `(N, q1, q2)`. -/
def check1DLeaf (N q1 q2 yL yR w : Nat) : Bool :=
  let tag := w % 4
  let aM := (w / 4) % 16
  let bM := (w / 64) % 16
  let aP := (w / 1024) % 16
  let bP := (w / 16384) % 16
  if !(Nat.ble (aM * q2 + 1) (bM * q1)) then false
  else
    let dM := bM * q1 - aM * q2
    if !(Nat.ble dM N) then false
    else if !(Nat.ble (bP * q1 + 1) (aP * q2)) then false
    else
      let dP := aP * q2 - bP * q1
      if !(Nat.ble dP N) then false
      else if !(Nat.ble (aM * bP + 1) (aP * bM)) then false
      else
        let delta := aP * bM - aM * bP
        if Nat.beq tag 0 then
          let mM := (w / 262144) % 128
          let mP := (w / 33554432) % 128
          let uM := maxNat (natAbsDiff (dM * yL) (scaleY * mM)) (natAbsDiff (dM * yR) (scaleY * mM))
          let uP := maxNat (natAbsDiff (dP * yL) (scaleY * mP)) (natAbsDiff (dP * yR) (scaleY * mP))
          Nat.ble (13 * (N + 1) * delta * uM * uP) (5 * scaleY * (dP * uP + dM * uM))
        else if Nat.beq tag 1 then
          let sM := (w / 262144) % 2
          let sP := (w / 524288) % 2
          let mM := (w / 1048576) % 64
          let mP := (w / 67108864) % 64
          let okM := if Nat.beq sM 0 then Nat.ble (scaleY * mM) (dM * yL) else Nat.ble (dM * yR) (scaleY * mM)
          let okP := if Nat.beq sP 0 then Nat.ble (scaleY * mP) (dP * yL) else Nat.ble (dP * yR) (scaleY * mP)
          if !(okM && okP) then false
          else
            let uML := if Nat.beq sM 0 then dM * yL - scaleY * mM else scaleY * mM - dM * yL
            let uMR := if Nat.beq sM 0 then dM * yR - scaleY * mM else scaleY * mM - dM * yR
            let uPL := if Nat.beq sP 0 then dP * yL - scaleY * mP else scaleY * mP - dP * yL
            let uPR := if Nat.beq sP 0 then dP * yR - scaleY * mP else scaleY * mP - dP * yR
            let rhs := 5 * scaleY * (dP + dM) * (dP + dM)
            Nat.ble (13 * (N + 1) * delta * (dP * uML + dM * uPL)) rhs &&
            Nat.ble (13 * (N + 1) * delta * (dP * uMR + dM * uPR)) rhs
        else false

def verify1DTree : List Unit → WordStream → Nat → Nat → Nat → Nat → Nat → Bool × WordStream
  | [], ws, _, _, _, _, _ => (false, ws)
  | _ :: fs, ws, N, q1, q2, yL, yR =>
    let (w, ws1) := pop32 ws
    let tag := w % 4
    if Nat.beq tag 3 then
      let ym := (yL + yR) / 2
      let (okL, ws2) := verify1DTree fs ws1 N q1 q2 yL ym
      if okL then verify1DTree fs ws2 N q1 q2 ym yR else (false, ws2)
    else if Nat.beq tag 2 then
      let ym := w / 4
      let (okL, ws2) := verify1DTree fs ws1 N q1 q2 yL ym
      if okL then verify1DTree fs ws2 N q1 q2 ym yR else (false, ws2)
    else
      (check1DLeaf N q1 q2 yL yR w, ws1)

/-- Structural ascending list `[start, start + 1, ..., start + count - 1]`. -/
def rangeAsc : Nat → Nat → List Nat
  | _, 0 => []
  | s, k + 1 => s :: rangeAsc (s + 1) k

def verifyQ2List (N q1 : Nat) : List Nat → WordStream → Bool × WordStream
  | [], ws => (true, ws)
  | q2 :: qs, ws =>
    if hasCommonPrime27 q1 q2 || skipFinitePair N q1 q2 then
      verifyQ2List N q1 qs ws
    else
      let (ok, ws1) := verify1DTree fuel32 ws N q1 q2 0 halfY
      if ok then verifyQ2List N q1 qs ws1 else (false, ws1)

def verifyQ1List (N : Nat) : List Nat → WordStream → Bool × WordStream
  | [], ws => (true, ws)
  | q1 :: qs, ws =>
    let q2Start := maxNat (q1 + 1) (N + 1 - q1)
    let q2List := if Nat.ble q2Start N then rangeAsc q2Start (N + 1 - q2Start) else []
    let (ok, ws1) := verifyQ2List N q1 q2List ws
    if ok then verifyQ1List N qs ws1 else (false, ws1)

def verifyNList : List Nat → WordStream → Bool × WordStream
  | [], ws => (true, ws)
  | N :: ns, ws =>
    let (ok, ws1) := verifyQ1List N (rangeAsc 1 (N - 1)) ws
    if ok then verifyNList ns ws1 else (false, ws1)

def verifyFiniteScales (tree : ChunkTree) : Bool :=
  (verifyNList (rangeAsc 5 23) (initStream tree)).1

/-- Shifted non-negative product interval `[pLo, pHi]` for `x * (e - halfE) + halfE * scaleT`
over `x ∈ [xLo, xHi] ⊆ [0, scaleT]` and `e ∈ [eL, eR] ⊆ [0, scaleE]`. -/
def prodRangeShifted (xLo xHi eL eR : Nat) : Nat × Nat :=
  let pLo :=
    if Nat.ble halfE eL then halfE * scaleT + xLo * (eL - halfE)
    else halfE * scaleT - xHi * (halfE - eL)
  let pHi :=
    if Nat.ble halfE eR then halfE * scaleT + xHi * (eR - halfE)
    else halfE * scaleT - xLo * (halfE - eR)
  (pLo, pHi)

/-- Certifies a 3D leaf `[tL, tR] × [uL, uR] × [eL, eR]` for `N ≥ 28` in `mode ∈ {0, 1, 2, 3}`. -/
def check3DLeaf (mode : Nat) (tL tR uL uR eL eR w : Nat) : Bool :=
  let aM := (w / 4) % 32
  let bM := (w / 128) % 32
  let aP := (w / 4096) % 32
  let bP := (w / 131072) % 32
  let mMSh := (w / 4194304) % 32
  let mPSh := (w / 134217728) % 32
  let kM := aM + bM
  let kP := aP + bP
  if !(Nat.ble 1 kM && Nat.ble kM 27 && Nat.ble 1 kP && Nat.ble kP 27) then false
  else if !(Nat.ble (aM * bP + 1) (aP * bM)) then false
  else if !(Nat.ble (scaleT * aM) (kM * tL) && Nat.ble (kP * tR) (scaleT * aP)) then false
  else
    let delta := aP * bM - aM * bP
    let xmL := kM * tL - scaleT * aM
    let xmR := kM * tR - scaleT * aM
    let xpL := scaleT * aP - kP * tL
    let xpR := scaleT * aP - kP * tR
    let reg2 := Nat.ble 2 mode
    let bigN := Nat.beq (mode % 2) 1
    let okM :=
      if !reg2 then
        (Nat.beq aM 0 && (Nat.beq bM 1 || Nat.beq bM 2)) ||
        Nat.ble (xmR + tR) scaleT || Nat.ble xmR (2 * tL) ||
        (bigN && Nat.ble (10 * xmR) (9 * scaleT))
      else
        (Nat.beq aM 0 && Nat.beq bM 1) || (Nat.beq aM 1 && Nat.beq bM 2) ||
        Nat.ble (xmR + tR) scaleT ||
        (bigN && Nat.ble (10 * xmR) (9 * scaleT))
    let okP :=
      if !reg2 then
        (Nat.beq aP 1 && (Nat.beq bP 0 || Nat.beq bP 1)) ||
        Nat.ble (xpL + tL) scaleT || Nat.ble xpL (2 * tL) ||
        (bigN && Nat.ble (10 * xpL) (9 * scaleT))
      else
        (Nat.beq aP 1 && (Nat.beq bP 0 || Nat.beq bP 1)) ||
        (Nat.beq aP 2 && Nat.beq bP 2) ||
        Nat.ble (xpL + tL) scaleT ||
        (bigN && Nat.ble (10 * xpL) (9 * scaleT))
    if !(okM && okP) then false
    else
      let (pLoM, pHiM) := prodRangeShifted xmL xmR eL eR
      let zLoM := scaleT * (kM * uL + 4 * scaleU) + pLoM
      let zHiM := scaleT * (kM * uR + 4 * scaleU) + pHiM
      let targetM := scaleT * (mMSh * scaleU + halfE)
      let uM := minNat halfU ((maxNat (natAbsDiff zLoM targetM) (natAbsDiff zHiM targetM) + scaleT - 1) / scaleT)
      let (pLoP, pHiP) := prodRangeShifted xpR xpL (scaleE - eR) (scaleE - eL)
      let zLoP := scaleT * (kP * uL + 4 * scaleU) + pLoP
      let zHiP := scaleT * (kP * uR + 4 * scaleU) + pHiP
      let targetP := scaleT * (mPSh * scaleU + halfE)
      let uP := minNat halfU ((maxNat (natAbsDiff zLoP targetP) (natAbsDiff zHiP targetP) + scaleT - 1) / scaleT)
      let rhsL := 5 * scaleU * (xmL * uM + xpL * uP)
      let rhsR := 5 * scaleU * (xmR * uM + xpR * uP)
      if Nat.beq mode 0 then
        let lhs := 13 * 27 * delta * uM * uP * scaleT
        Nat.ble lhs (29 * rhsL) && Nat.ble lhs (29 * rhsR)
      else if Nat.beq mode 1 then
        let lhs := 13 * delta * uM * uP * scaleT
        Nat.ble lhs rhsL && Nat.ble lhs rhsR
      else if Nat.beq mode 2 then
        let lhsA := 26 * tR * delta * uM * uP
        let lhsB := 13 * 27 * delta * uM * uP * scaleT
        (Nat.ble lhsA rhsL && Nat.ble lhsA rhsR) ||
        (Nat.ble lhsB (29 * rhsL) && Nat.ble lhsB (29 * rhsR))
      else
        let lhs := 26 * tR * delta * uM * uP
        Nat.ble lhs rhsL && Nat.ble lhs rhsR

def verify3DTree : List Unit → Nat → WordStream → Nat → Nat → Nat → Nat → Nat → Nat → Bool × WordStream
  | [], _, ws, _, _, _, _, _, _ => (false, ws)
  | _ :: fs, mode, ws, tL, tR, uL, uR, eL, eR =>
    let (w, ws1) := pop32 ws
    let tag := w % 4
    if Nat.beq tag 1 then
      let cm := w / 4
      let tm := if Nat.beq cm 0 then (tL + tR) / 2 else cm
      let (okL, ws2) := verify3DTree fs mode ws1 tL tm uL uR eL eR
      if okL then verify3DTree fs mode ws2 tm tR uL uR eL eR else (false, ws2)
    else if Nat.beq tag 2 then
      let um := (uL + uR) / 2
      let (okL, ws2) := verify3DTree fs mode ws1 tL tR uL um eL eR
      if okL then verify3DTree fs mode ws2 tL tR um uR eL eR else (false, ws2)
    else if Nat.beq tag 3 then
      let em := (eL + eR) / 2
      let (okL, ws2) := verify3DTree fs mode ws1 tL tR uL uR eL em
      if okL then verify3DTree fs mode ws2 tL tR uL uR em eR else (false, ws2)
    else
      (check3DLeaf mode tL tR uL uR eL eR w, ws1)

def verify3DBox (mode tL tR : Nat) (tree : ChunkTree) : Bool :=
  (verify3DTree fuel48 mode (initStream tree) tL tR 0 halfU 0 scaleE).1

def verify3DRoot (mode : Nat) (tree : ChunkTree) : Bool :=
  let tStart :=
    if Nat.beq mode 2 then thirdT
    else if Nat.beq mode 3 then nineTwentiethsT
    else 0
  verify3DBox mode tStart halfT tree

end TruthMines.LittlewoodConjecture
