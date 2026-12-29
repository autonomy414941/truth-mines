module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Int.Notation

/-!
# Lightweight Pure-Rational and Pure-Integer Certificate Types and Boolean Verifiers

This module isolates all pure `ℚ`, `ℤ`, and `Bool` certificate structures and decidable
checkers with minimal imports (~1 GB resident memory instead of ~3.7 GB for `MeasureTheory`),
allowing large branch-and-bound certificate modules to be reduced in the Lean 4 kernel well
within the 4,096 MB memory cap while sharing the exact definitions proved sound in
`StageBootstrap` and `FinalPolygonArea`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

abbrev ratAbs (q : ℚ) : ℚ := max q (-q)

/-! ## Definitions from `PlanarPolygonArea` -/

/-- A closed planar half-plane `nx * x + ny * y ≤ rhs` with rational coefficients. -/
structure RatHalfPlane where
  nx : ℚ
  ny : ℚ
  rhs : ℚ
  deriving DecidableEq, Repr

/-- Rational two-dimensional determinant on `ℚ × ℚ`. -/
def ratDet2 (u v : ℚ × ℚ) : ℚ :=
  u.1 * v.2 - u.2 * v.1

/-- Certificate witnessing that a rational half-plane polygon `polyOfHalfPlanes hs` is enclosed
by a counterclockwise star-fan of rational vertices around the origin with total area `< bound`. -/
structure StarPolygonCert where
  verts : Array (ℚ × ℚ)
  edgePlaneIdx : Array Nat
  ia : Nat
  ib : Nat
  ic : Nat
  wa : ℚ
  wb : ℚ
  wc : ℚ
  deriving Repr

/-- Decidable rational verifier for `StarPolygonCert`. -/
def verifyStarPolygon (hs : Array RatHalfPlane) (cert : StarPolygonCert) (areaBound : ℚ) : Bool :=
  let n := cert.verts.size
  (3 ≤ n) &&
  (cert.edgePlaneIdx.size == n) &&
  (cert.ia < n) && (cert.ib < n) && (cert.ic < n) &&
  (0 < cert.wa) && (0 < cert.wb) && (0 < cert.wc) &&
  (let va := cert.verts[cert.ia]?.getD (0, 0)
   let vb := cert.verts[cert.ib]?.getD (0, 0)
   let vc := cert.verts[cert.ic]?.getD (0, 0)
   (cert.wa * va.1 + cert.wb * vb.1 + cert.wc * vc.1 == 0) &&
   (cert.wa * va.2 + cert.wb * vb.2 + cert.wc * vc.2 == 0)) &&
  (List.range n).all (fun i =>
    let j := (i + 1) % n
    let vi := cert.verts[i]?.getD (0, 0)
    let vj := cert.verts[j]?.getD (0, 0)
    let k := cert.edgePlaneIdx[i]?.getD hs.size
    match hs[k]? with
    | none => false
    | some h =>
      (0 < ratDet2 vi vj) &&
      (0 < h.rhs) &&
      (h.nx * vi.1 + h.ny * vi.2 == h.rhs) &&
      (h.nx * vj.1 + h.ny * vj.2 == h.rhs)) &&
  (let twoArea := (List.range n).foldl
      (fun acc i =>
        let vi := cert.verts[i]?.getD (0, 0)
        let vj := cert.verts[(i + 1) % n]?.getD (0, 0)
        acc + ratDet2 vi vj) 0
   twoArea < 2 * areaBound)

/-! ## Definitions from `SegmentBounds` -/

/-- Fixed integer grid scale `S = 10^10`. -/
def gridS : ℤ := 10000000000

/-- Floor division `⌊a / b⌋` matching Python's `a // b` for both `b > 0` and `b < 0`,
and ceiling division `⌈a / b⌉` for `b > 0`. -/
def floorDiv (a b : ℤ) : ℤ := if 0 ≤ b then a / b else (-a) / (-b)

def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

/-- Specification of one rounded contact segment `m` parameterized by variable `varId : Fin 5`. -/
structure SegSpec where
  varId : Fin 5
  x : ℤ
  y : ℤ
  dx : ℤ
  dy : ℤ
  deriving DecidableEq, Repr

/-- Integer box `[(lo_j, hi_j)]` for the 5 scalar parameters `σ : Fin 5 → ℝ`. -/
abbrev Box5 : Type := Fin 5 → ℤ × ℤ

/-- A single witnessed linear inequality source on `σ`:
- `pairDiam m k ux uy N`: diameter `≤ 1` between contact `m` and contact `k` in direction `(ux, uy)`
  with `0 ≤ N` and `ux^2 + uy^2 ≤ N^2`.
- `basePlane idx m`: `idx`-th base plane applied to contact `m`.
- `activePlane idx m`: `idx`-th active branch plane applied to contact `m`. -/
inductive RuleWitness where
  | pairDiam (m k : Fin 8) (ux uy N : ℤ)
  | basePlane (idx : Nat) (m : Fin 8)
  | activePlane (idx : Nat) (m : Fin 8)
  deriving DecidableEq, Repr

/-- Derive `(i, j, e, f, c)` for `e * σ_i + f * σ_j ≤ c` from a `RuleWitness`, returning `none` if
any side condition fails. -/
def evalRuleWitness (segs : Fin 8 → SegSpec)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (rw : RuleWitness) : Option (Fin 5 × Fin 5 × ℤ × ℤ × ℤ) :=
  match rw with
  | .pairDiam m k ux uy N =>
    if (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) then
      let sm := segs m
      let sk := segs k
      let e := ux * sm.dx + uy * sm.dy
      let f := -ux * sk.dx - uy * sk.dy
      let c := (gridS * N - ux * (sm.x - sk.x) - uy * (sm.y - sk.y) +
                4 * (Int.natAbs ux + Int.natAbs uy)) * gridS
      some (sm.varId, sk.varId, e, f, c)
    else none
  | .basePlane idx m =>
    match basePlanes[idx]? with
    | none => none
    | some (ux, uy, h) =>
      let sm := segs m
      let e := ux * sm.dx + uy * sm.dy
      let c := (h - sm.x * ux - sm.y * uy + 2 * (Int.natAbs ux + Int.natAbs uy)) * gridS
      some (sm.varId, sm.varId, e, 0, c)
  | .activePlane idx m =>
    match activePlanes[idx]? with
    | none => none
    | some (ux, uy, h) =>
      let sm := segs m
      let e := ux * sm.dx + uy * sm.dy
      let c := (h - sm.x * ux - sm.y * uy + 2 * (Int.natAbs ux + Int.natAbs uy)) * gridS
      some (sm.varId, sm.varId, e, 0, c)

-- abs_int_cast unused

/-- Apply one contraction rule `(i, j, e, f, c)` to box `b : Box5`, returning `some b'` or `none`
when the box is proved empty (`lo > hi`). -/
def applyOneRule (b : Box5) (r : Fin 5 × Fin 5 × ℤ × ℤ × ℤ) : Option Box5 :=
  let (i, j, e, f, c) := r
  let A := c - f * (if 0 ≤ f then (b j).1 else (b j).2)
  let b1 : Option Box5 :=
    if 0 < e then
      let nhi := min (b i).2 (ceilDiv A e)
      if (b i).1 > nhi then none else some (Function.update b i ((b i).1, nhi))
    else if e < 0 then
      let nlo := max (b i).1 (floorDiv A e)
      if nlo > (b i).2 then none else some (Function.update b i (nlo, (b i).2))
    else
      if A < 0 then none else some b
  match b1 with
  | none => none
  | some b' =>
    let B := c - e * (if 0 ≤ e then (b' i).1 else (b' i).2)
    if 0 < f then
      let nhi := min (b' j).2 (ceilDiv B f)
      if (b' j).1 > nhi then none else some (Function.update b' j ((b' j).1, nhi))
    else if f < 0 then
      let nlo := max (b' j).1 (floorDiv B f)
      if nlo > (b' j).2 then none else some (Function.update b' j (nlo, (b' j).2))
    else
      if B < 0 then none else some b'

/-- Contract box `b` along a list of witnessed rules; an invalid rule witness acts as a no-op so
returning `none` rigorously certifies infeasibility. -/
def contractWithSteps (segs : Fin 8 → SegSpec)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (b : Box5) (steps : List RuleWitness) : Option Box5 :=
  match steps with
  | [] => some b
  | rw :: rest =>
    match evalRuleWitness segs basePlanes activePlanes rw with
    | none => contractWithSteps segs basePlanes activePlanes b rest
    | some r =>
      match applyOneRule b r with
      | none => none
      | some b' => contractWithSteps segs basePlanes activePlanes b' rest

/-- Upper bound on `ux * (S * w_m 0) + uy * (S * w_m 1)` over parameter interval `[lo, hi]`. -/
def projSeg (sm : SegSpec) (iv : ℤ × ℤ) (ux uy : ℤ) : ℤ :=
  let p0 := sm.x + floorDiv (sm.dx * iv.1) gridS
  let p1 := sm.y + floorDiv (sm.dy * iv.1) gridS
  let q0 := sm.x + floorDiv (sm.dx * iv.2) gridS
  let q1 := sm.y + floorDiv (sm.dy * iv.2) gridS
  max (p0 * ux + p1 * uy) (q0 * ux + q1 * uy) + 3 * (Int.natAbs ux + Int.natAbs uy)

/-- Witnessed source for a valid scaled integer half-plane on `K`. -/
inductive PlaneSource where
  | disk (m : Fin 8) (ux uy N : ℤ)
  | base (idx : Nat)
  | active (idx : Nat)
  deriving DecidableEq, Repr

def evalPlaneSource (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (src : PlaneSource) : Option (ℤ × ℤ × ℤ) :=
  match src with
  | .disk m ux uy N =>
    if (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) then
      some (ux, uy, N * gridS + projSeg (segs m) (b (segs m).varId) ux uy)
    else none
  | .base idx => basePlanes[idx]?
  | .active idx => activePlanes[idx]?

/-- Witness for an upper bound on `S * supportFun K n` along a rounded unit query `(vx, vy)`. -/
inductive SupportWitness where
  | directDisk (m : Fin 8)
  | polarCone (srcA srcB : PlaneSource)
  deriving DecidableEq, Repr

def evalSupportUpper (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (vx vy : ℤ) (wit : SupportWitness) : Option ℤ :=
  match wit with
  | .directDisk m =>
    some (gridS + 6 + ceilDiv (projSeg (segs m) (b (segs m).varId) vx vy) gridS)
  | .polarCone srcA srcB =>
    match evalPlaneSource segs b basePlanes activePlanes srcA,
          evalPlaneSource segs b basePlanes activePlanes srcB with
    | some (ax, ay, ha), some (bx, by_, hb) =>
      let d := ax * by_ - ay * bx
      let la := vx * by_ - vy * bx
      let lb := ax * vy - ay * vx
      if (0 < d) && (0 ≤ la) && (0 ≤ lb) then
        some (ceilDiv (la * ha + lb * hb) (d * gridS) + 6)
      else none
    | _, _ => none

/-! ## Definitions from `TreeVerifier` -/

/-- Recursive branch-and-bound certificate tree parameterized by leaf certificate type `α`. -/
inductive CertNode (α : Type) where
  | empty (steps : List RuleWitness)
  | leaf (steps : List RuleWitness) (cert : α)
  | splitVar (steps : List RuleWitness) (varIdx : Fin 5) (left right : CertNode α)
  | splitPlane (steps : List RuleWitness) (ux uy N M : ℤ) (left right : CertNode α)
  deriving Repr

/-- Decidable verifier for `CertNode α` given a leaf verifier `leafOk`. -/
def verifyCertNode {α : Type}
    (segs : Fin 8 → SegSpec)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafOk : Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (b : Box5) (activePlanes : Array (ℤ × ℤ × ℤ))
    (node : CertNode α) : Bool :=
  match node with
  | .empty steps =>
    match contractWithSteps segs basePlanes activePlanes b steps with
    | none => true
    | some _ => false
  | .leaf steps cert =>
    match contractWithSteps segs basePlanes activePlanes b steps with
    | none => true
    | some b' => leafOk b' activePlanes cert
  | .splitVar steps j left right =>
    match contractWithSteps segs basePlanes activePlanes b steps with
    | none => true
    | some b' =>
      let a := (b' j).1
      let hi := (b' j).2
      let mid := floorDiv (a + hi) 2
      (a < mid) && (mid < hi) &&
      verifyCertNode segs basePlanes leafOk (Function.update b' j (a, mid)) activePlanes left &&
      verifyCertNode segs basePlanes leafOk (Function.update b' j (mid, hi)) activePlanes right
  | .splitPlane steps ux uy N M left right =>
    match contractWithSteps segs basePlanes activePlanes b steps with
    | none => true
    | some b' =>
      let limit := gridS * N
      (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) && (0 < M) && (M < limit) &&
      verifyCertNode segs basePlanes leafOk b' (activePlanes.push (ux, uy, M)) left &&
      verifyCertNode segs basePlanes leafOk b' (activePlanes.push (-ux, -uy, limit - M)) right

/-- Standard initial box `[0, S]^5`. -/
def initBox5 : Box5 := fun _ => (0, gridS)

/-! ## Definitions from `PlacementVerifier` -/

/-- The 12 hexagonal symmetry modes `(j, flipNeg)` matching Python's `MODES` ordering. -/
def modeSpec (mode : Fin 12) : Fin 6 × Bool :=
  match mode.val with
  | 0  => (1, false)
  | 1  => (3, true)
  | 2  => (0, true)
  | 3  => (3, false)
  | 4  => (1, true)
  | 5  => (4, false)
  | 6  => (4, true)
  | 7  => (2, false)
  | 8  => (2, true)
  | 9  => (0, false)
  | 10 => (5, false)
  | _  => (5, true)

/-- Fine sub-grid factor `10^9` relating `gridS = 10^10` to `scale19 = 10^19`. -/
def subGrid : ℤ := 1000000000

/-- High-precision integer scale `10^19 = subGrid * gridS`. -/
def scale19 : ℤ := 10000000000000000000

/-- Certified lower integer bound on `10^19 * √3`. -/
def s3Lo19 : ℤ := 17320508075688772935

/-- Certified upper integer bound on `10^19 * √3`. -/
def s3Hi19 : ℤ := 17320508075688772936

/-- Integer approximation of `2 * 10^19 * cos(j * 60°)` within `± 1`. -/
def cos2_19 (j : Fin 6) : ℤ :=
  match j.val with
  | 0 => 2 * scale19
  | 1 => scale19
  | 2 => -scale19
  | 3 => -2 * scale19
  | 4 => -scale19
  | _ => scale19

/-- Integer approximation of `2 * 10^19 * sin(j * 60°)` within `± 1`. -/
def sin2_19 (j : Fin 6) : ℤ :=
  match j.val with
  | 0 => 0
  | 1 => s3Lo19
  | 2 => s3Lo19
  | 3 => 0
  | 4 => -s3Lo19
  | _ => -s3Lo19

/-- Pure-integer `gridS`-scaled rounded vector approximating
`rotTurnDir (-(tick / 32768)) (baseModeDir j flipNeg q)` within `± 2`. -/
def rotBaseModeVec (qx19 qy19 : ℤ) (tick : ℤ) (j : Fin 6) (flipNeg : Bool) : ℤ × ℤ :=
  let qy' := if flipNeg then -qy19 else qy19
  let c2 := cos2_19 j
  let s2 := sin2_19 j
  let bx := c2 * qx19 - s2 * qy'
  let by_ := s2 * qx19 + c2 * qy'
  let T : ℤ := 32768
  let D : ℤ := T * T + tick * tick
  let Ct : ℤ := T * T - tick * tick
  let St : ℤ := 2 * T * tick
  let denom : ℤ := 2 * subGrid * scale19 * D
  (floorDiv (Ct * bx - St * by_) denom, floorDiv (St * bx + Ct * by_) denom)

/-- Six support-function witnesses at `rotTurnDir (-τ) (hexNorm m)` for `m = 0..5`. -/
structure HexWits where
  w0 : SupportWitness
  w1 : SupportWitness
  w2 : SupportWitness
  w3 : SupportWitness
  w4 : SupportWitness
  w5 : SupportWitness
  deriving DecidableEq, Repr

/-- Six `(lo, hi)` integer interval enclosures of `gridS * fHex K τ m` for `m = 0..5`. -/
structure HexRow where
  r0 : ℤ × ℤ
  r1 : ℤ × ℤ
  r2 : ℤ × ℤ
  r3 : ℤ × ℤ
  r4 : ℤ × ℤ
  r5 : ℤ × ℤ
  deriving DecidableEq, Repr

def HexWits.get (hw : HexWits) (m : Fin 6) : SupportWitness :=
  match m.val with
  | 0 => hw.w0
  | 1 => hw.w1
  | 2 => hw.w2
  | 3 => hw.w3
  | 4 => hw.w4
  | _ => hw.w5

def HexRow.get (hr : HexRow) (m : Fin 6) : ℤ × ℤ :=
  match m.val with
  | 0 => hr.r0
  | 1 => hr.r1
  | 2 => hr.r2
  | 3 => hr.r3
  | 4 => hr.r4
  | _ => hr.r5

/-- Half of `gridS = 10^10`, i.e., `gridS * (1 / 2) = 5 * 10^9`. -/
def halfGridS : ℤ := 5000000000

/-- Evaluate all six hexagon support-offset intervals at rotation `tick`. -/
def evalHexRow (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (tick : ℤ) (hw : HexWits) : Option HexRow :=
  let v0 := rotBaseModeVec scale19 0 tick 0 false
  let v1 := rotBaseModeVec scale19 0 tick 1 false
  let v2 := rotBaseModeVec scale19 0 tick 2 false
  let v3 := rotBaseModeVec scale19 0 tick 3 false
  let v4 := rotBaseModeVec scale19 0 tick 4 false
  let v5 := rotBaseModeVec scale19 0 tick 5 false
  match evalSupportUpper segs b basePlanes activePlanes v0.1 v0.2 hw.w0,
        evalSupportUpper segs b basePlanes activePlanes v1.1 v1.2 hw.w1,
        evalSupportUpper segs b basePlanes activePlanes v2.1 v2.2 hw.w2,
        evalSupportUpper segs b basePlanes activePlanes v3.1 v3.2 hw.w3,
        evalSupportUpper segs b basePlanes activePlanes v4.1 v4.2 hw.w4,
        evalSupportUpper segs b basePlanes activePlanes v5.1 v5.2 hw.w5 with
  | some u0, some u1, some u2, some u3, some u4, some u5 =>
    some {
      r0 := (halfGridS - u3, u0 - halfGridS)
      r1 := (halfGridS - u4, u1 - halfGridS)
      r2 := (halfGridS - u5, u2 - halfGridS)
      r3 := (halfGridS - u0, u3 - halfGridS)
      r4 := (halfGridS - u1, u4 - halfGridS)
      r5 := (halfGridS - u2, u5 - halfGridS)
    }
  | _, _, _, _, _, _ => none

def mismLo (hr : HexRow) : ℤ := hr.r0.1 + hr.r2.1 + hr.r4.1

def mismHi (hr : HexRow) : ℤ := hr.r0.2 + hr.r2.2 + hr.r4.2

/-- Pre-certified integer query parameters for a single `(side, choice)` pair. -/
structure QuerySpec where
  qx19 : ℤ
  qy19 : ℤ
  c0Lo : ℤ
  c0Hi : ℤ
  c1Lo : ℤ
  c1Hi : ℤ
  c2Lo : ℤ
  c2Hi : ℤ
  offLo : ℤ
  deriving DecidableEq, Repr

/-- Four `QuerySpec` choices (`choice = 0..3`) for a single target half-plane `h`. -/
structure SideChoices where
  ch0 : QuerySpec
  ch1 : QuerySpec
  ch2 : QuerySpec
  ch3 : QuerySpec
  deriving DecidableEq, Repr

def SideChoices.get (sc : SideChoices) (c : Fin 4) : QuerySpec :=
  match c.val with
  | 0 => sc.ch0
  | 1 => sc.ch1
  | 2 => sc.ch2
  | _ => sc.ch3

/-- Witness data for one target side on a placed rotation-bracket cell `[x, y]`. -/
structure SideCodeCert where
  choice : Fin 4
  shiftId : Fin 4
  witX : SupportWitness
  witY : SupportWitness
  deriving DecidableEq, Repr

/-- Certifies a single sub-cell `[x, y]` of a rotation bracket `[a, b]`. -/
inductive CellKind where
  | noRoot
  | placed (mode : Fin 12) (sideCerts : List SideCodeCert)
  deriving DecidableEq, Repr

/-- Sub-cell `[prevTick, tickRight]` together with hexagon support witnesses at `tickRight`. -/
structure BracketCell where
  tickRight : ℤ
  rightHexWits : HexWits
  kind : CellKind
  deriving DecidableEq, Repr

/-- Leaf placement certificate: either a fixed dihedral mode at `tick = 0`, or a multi-cell
Intermediate-Value-Theorem rotation bracket `[tickStart, ...]`. -/
inductive PlacementCert where
  | fixed (mode : Fin 12) (sideWits : List SupportWitness)
  | bracket (tickStart : ℤ) (startPos : Bool) (startHexWits : HexWits) (cells : List BracketCell)
  deriving DecidableEq, Repr

def max4Int (a b c d : ℤ) : ℤ := max (max a b) (max c d)

def selectShift (qs : QuerySpec) (shiftId : Fin 4) : ℤ :=
  match shiftId.val with
  | 0 => 0
  | 1 => -qs.c0Lo
  | 2 => -qs.c1Lo
  | _ => -qs.c2Lo

def evalShiftedExcess (qs : QuerySpec) (shift : ℤ)
    (f0 f1 f2 : ℤ × ℤ) (uVal : ℤ) : ℤ :=
  let t0 := ceilDiv (max4Int ((qs.c0Lo + shift) * f0.1) ((qs.c0Lo + shift) * f0.2)
                             ((qs.c0Hi + shift) * f0.1) ((qs.c0Hi + shift) * f0.2)) gridS
  let t1 := ceilDiv (max4Int ((qs.c1Lo + shift) * f1.1) ((qs.c1Lo + shift) * f1.2)
                             ((qs.c1Hi + shift) * f1.1) ((qs.c1Hi + shift) * f1.2)) gridS
  let t2 := ceilDiv (max4Int ((qs.c2Lo + shift) * f2.1) ((qs.c2Lo + shift) * f2.2)
                             ((qs.c2Hi + shift) * f2.1) ((qs.c2Hi + shift) * f2.2)) gridS
  uVal - qs.offLo + t0 + t1 + t2

def verifyFixedSides (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (j : Fin 6) (flipNeg : Bool) :
    List SideChoices → List SupportWitness → Bool
  | [], [] => true
  | sc :: scs, wit :: wits =>
    let qs := sc.ch0
    let v := rotBaseModeVec qs.qx19 qs.qy19 0 j flipNeg
    match evalSupportUpper segs b basePlanes activePlanes v.1 v.2 wit with
    | none => false
    | some uVal => (uVal ≤ qs.offLo) && verifyFixedSides segs b basePlanes activePlanes j flipNeg scs wits
  | _, _ => false

def verifyCellSides (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (x y tol : ℤ) (j : Fin 6) (flipNeg : Bool)
    (fx0 fx1 fx2 fy0 fy1 fy2 : ℤ × ℤ) :
    List SideChoices → List SideCodeCert → Bool
  | [], [] => true
  | sc :: scs, scc :: sccs =>
    let qs := sc.get scc.choice
    let shift := selectShift qs scc.shiftId
    if (shift < -7000000000) || (shift > 7000000000) then false
    else
      let vx := rotBaseModeVec qs.qx19 qs.qy19 x j flipNeg
      let vy := rotBaseModeVec qs.qx19 qs.qy19 y j flipNeg
      match evalSupportUpper segs b basePlanes activePlanes vx.1 vx.2 scc.witX,
            evalSupportUpper segs b basePlanes activePlanes vy.1 vy.2 scc.witY with
      | some ux, some uy =>
        let ex := evalShiftedExcess qs shift fx0 fx1 fx2 ux
        let ey := evalShiftedExcess qs shift fy0 fy1 fy2 uy
        (ex < -2 * tol) && (ey < -2 * tol) &&
        verifyCellSides segs b basePlanes activePlanes x y tol j flipNeg fx0 fx1 fx2 fy0 fy1 fy2 scs sccs
      | _, _ => false
  | _, _ => false

def verifyBracketCells (segs : Fin 8 → SegSpec) (sideTable : List SideChoices) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (startPos : Bool) (x : ℤ) (hrX : HexRow) :
    List BracketCell → Bool
  | [] => false
  | [cell] =>
    let y := cell.tickRight
    if decide (y ≤ x) then false
    else
      match evalHexRow segs b basePlanes activePlanes y cell.rightHexWits with
      | none => false
      | some hrY =>
        let endSignOk : Bool := if startPos then decide (mismHi hrY < 0) else decide (mismLo hrY > 0)
        if !endSignOk then false
        else
          let tol := ceilDiv (gridS * (y - x) * (y - x)) (32768 * 32768)
          match cell.kind with
          | .noRoot => (min (mismLo hrX) (mismLo hrY) > tol) || (max (mismHi hrX) (mismHi hrY) < -tol)
          | .placed mode sccs =>
            let (j, flipNeg) := modeSpec mode
            let j2 := if flipNeg then j - 2 else j + 2
            let j4 := if flipNeg then j - 4 else j + 4
            verifyCellSides segs b basePlanes activePlanes x y tol j flipNeg
              (hrX.get j) (hrX.get j2) (hrX.get j4)
              (hrY.get j) (hrY.get j2) (hrY.get j4) sideTable sccs
  | cell :: next :: rest =>
    let y := cell.tickRight
    if decide (y ≤ x) then false
    else
      match evalHexRow segs b basePlanes activePlanes y cell.rightHexWits with
      | none => false
      | some hrY =>
        let tol := ceilDiv (gridS * (y - x) * (y - x)) (32768 * 32768)
        let cellOk :=
          match cell.kind with
          | .noRoot => (min (mismLo hrX) (mismLo hrY) > tol) || (max (mismHi hrX) (mismHi hrY) < -tol)
          | .placed mode sccs =>
            let (j, flipNeg) := modeSpec mode
            let j2 := if flipNeg then j - 2 else j + 2
            let j4 := if flipNeg then j - 4 else j + 4
            verifyCellSides segs b basePlanes activePlanes x y tol j flipNeg
              (hrX.get j) (hrX.get j2) (hrX.get j4)
              (hrY.get j) (hrY.get j2) (hrY.get j4) sideTable sccs
        cellOk && verifyBracketCells segs sideTable b basePlanes activePlanes startPos y hrY (next :: rest)

/-- Master leaf placement verifier for `CertNode PlacementCert`. -/
def verifyPlacementLeaf (segs : Fin 8 → SegSpec) (sideTable : List SideChoices)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (b : Box5) (activePlanes : Array (ℤ × ℤ × ℤ)) (cert : PlacementCert) : Bool :=
  match cert with
  | .fixed mode sideWits =>
    let (j, flipNeg) := modeSpec mode
    verifyFixedSides segs b basePlanes activePlanes j flipNeg sideTable sideWits
  | .bracket tickStart startPos startHexWits cells =>
    match evalHexRow segs b basePlanes activePlanes tickStart startHexWits with
    | none => false
    | some hrStart =>
      let startSignOk : Bool := if startPos then decide (mismLo hrStart > 0) else decide (mismHi hrStart < 0)
      startSignOk && verifyBracketCells segs sideTable b basePlanes activePlanes startPos tickStart hrStart cells

/-! ## Definitions from `QuerySpecVerifier` -/

def ivAdd (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)

def ivSub (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 - b.2, a.2 - b.1)

def ivScale (c : ℚ) (a : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

def ivDivPos (a : ℚ × ℚ) (dLo dHi : ℚ) : ℚ × ℚ :=
  let lo := if 0 ≤ a.1 then a.1 / dHi else a.1 / dLo
  let hi := if 0 ≤ a.2 then a.2 / dLo else a.2 / dHi
  (lo, hi)

def ivSq (a : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ a.1 then (a.1 * a.1, a.2 * a.2)
  else if a.2 ≤ 0 then (a.2 * a.2, a.1 * a.1)
  else (0, max (a.1 * a.1) (a.2 * a.2))

def s3LoQ : ℚ := (s3Lo19 : ℚ) / (scale19 : ℚ)

def s3HiQ : ℚ := (s3Hi19 : ℚ) / (scale19 : ℚ)

def s3MulIv (a : ℚ × ℚ) : ℚ × ℚ :=
  let lo := if 0 ≤ a.1 then s3LoQ * a.1 else s3HiQ * a.1
  let hi := if 0 ≤ a.2 then s3HiQ * a.2 else s3LoQ * a.2
  (lo, hi)

def hexNormIv (m : Fin 6) : (ℚ × ℚ) × (ℚ × ℚ) :=
  match m.val with
  | 0 => ((1, 1), (0, 0))
  | 1 => ((1 / 2, 1 / 2), (s3LoQ / 2, s3HiQ / 2))
  | 2 => ((-1 / 2, -1 / 2), (s3LoQ / 2, s3HiQ / 2))
  | 3 => ((-1, -1), (0, 0))
  | 4 => ((-1 / 2, -1 / 2), (-s3HiQ / 2, -s3LoQ / 2))
  | _ => ((1 / 2, 1 / 2), (-s3HiQ / 2, -s3LoQ / 2))

/-- Rational norm-bracket witness certifying one `(side, choice)` `QuerySpec`. -/
structure QueryWitness where
  factor : ℤ
  mHex : Fin 6
  lhLo : ℚ
  lhHi : ℚ
  lrLo : ℚ
  lrHi : ℚ
  deriving DecidableEq, Repr

/-- Four `QueryWitness` certificates (`choice = 0..3`) for a single target half-plane `h`. -/
structure SideChoicesWitness where
  w0 : QueryWitness
  w1 : QueryWitness
  w2 : QueryWitness
  w3 : QueryWitness
  deriving DecidableEq, Repr

def SideChoicesWitness.get (sw : SideChoicesWitness) (c : Fin 4) : QueryWitness :=
  match c.val with
  | 0 => sw.w0
  | 1 => sw.w1
  | 2 => sw.w2
  | _ => sw.w3

def verifyQuerySpecRow (h : RatHalfPlane) (qw : QueryWitness) (qs : QuerySpec) : Bool :=
  let nsq : ℚ := h.nx * h.nx + h.ny * h.ny
  if !((1 ≤ qw.factor) && (0 < qw.lhLo) && (qw.lhLo ≤ qw.lhHi) &&
       (0 < qw.lrLo) && (qw.lrLo ≤ qw.lrHi) &&
       (qw.lhLo * qw.lhLo ≤ nsq) && (nsq ≤ qw.lhHi * qw.lhHi)) then
    false
  else
    let nh0 := ivDivPos (h.nx, h.nx) qw.lhLo qw.lhHi
    let nh1 := ivDivPos (h.ny, h.ny) qw.lhLo qw.lhHi
    let hx := hexNormIv qw.mHex
    let r0 := ivSub (ivScale (qw.factor : ℚ) nh0) (ivScale ((qw.factor - 1 : ℤ) : ℚ) hx.1)
    let r1 := ivSub (ivScale (qw.factor : ℚ) nh1) (ivScale ((qw.factor - 1 : ℤ) : ℚ) hx.2)
    let rsq := ivAdd (ivSq r0) (ivSq r1)
    if !((qw.lrLo * qw.lrLo ≤ rsq.1) && (rsq.2 ≤ qw.lrHi * qw.lrHi)) then
      false
    else
      let q0 := ivDivPos r0 qw.lrLo qw.lrHi
      let q1 := ivDivPos r1 qw.lrLo qw.lrHi
      let s19Q : ℚ := (scale19 : ℚ)
      let gSQ : ℚ := (gridS : ℚ)
      let c0Iv := ivScale (-2 / 3) q0
      let c1Iv := ivAdd (ivScale (1 / 3) q0) (ivScale (-1 / 3) (s3MulIv q1))
      let c2Iv := ivAdd (ivScale (1 / 3) q0) (ivScale (1 / 3) (s3MulIv q1))
      let bh := ivDivPos (h.rhs, h.rhs) qw.lhLo qw.lhHi
      let fSub : ℚ := ((qw.factor - 1 : ℤ) : ℚ) / 2
      let numBeta := ivSub (ivScale (qw.factor : ℚ) bh) (fSub, fSub)
      let betaIv := ivDivPos numBeta qw.lrLo qw.lrHi
      ((qs.qx19 - 12 : ℚ) ≤ s19Q * q0.1) && (s19Q * q0.2 ≤ (qs.qx19 + 12 : ℚ)) &&
      ((qs.qy19 - 12 : ℚ) ≤ s19Q * q1.1) && (s19Q * q1.2 ≤ (qs.qy19 + 12 : ℚ)) &&
      ((qs.c0Lo : ℚ) ≤ gSQ * c0Iv.1) && (gSQ * c0Iv.2 ≤ (qs.c0Hi : ℚ)) &&
      ((qs.c1Lo : ℚ) ≤ gSQ * c1Iv.1) && (gSQ * c1Iv.2 ≤ (qs.c1Hi : ℚ)) &&
      ((qs.c2Lo : ℚ) ≤ gSQ * c2Iv.1) && (gSQ * c2Iv.2 ≤ (qs.c2Hi : ℚ)) &&
      ((qs.offLo : ℚ) ≤ gSQ * betaIv.1)

def verifySideChoicesRow (h : RatHalfPlane) (sw : SideChoicesWitness) (sc : SideChoices) : Bool :=
  verifyQuerySpecRow h sw.w0 sc.ch0 &&
  verifyQuerySpecRow h sw.w1 sc.ch1 &&
  verifyQuerySpecRow h sw.w2 sc.ch2 &&
  verifyQuerySpecRow h sw.w3 sc.ch3

def verifySideChoicesTable : List RatHalfPlane → List SideChoicesWitness → List SideChoices → Bool
  | [], [], [] => true
  | h :: hs, sw :: sws, sc :: scs =>
    verifySideChoicesRow h sw sc && verifySideChoicesTable hs sws scs
  | _, _, _ => false

/-! ## Definitions from `GibbsBaseline` -/

/-- Exact rational slant half-angle parameter `k = 137 / 10000`. -/
def kSlantQ : ℚ := 137 / 10000

def slantCosQ (negK : Bool) : ℚ :=
  let k : ℚ := if negK then -kSlantQ else kSlantQ
  (1 - k * k) / (1 + k * k)

def slantSinQ (negK : Bool) : ℚ :=
  let k : ℚ := if negK then -kSlantQ else kSlantQ
  (2 * k) / (1 + k * k)

/-- Symbolic planar direction expression evaluated in `ℚ(√3)`. -/
inductive VecExpr where
  | hex (m : Fin 6) (neg : Bool)
  | slash (negK : Bool) (m : Fin 6) (neg : Bool)
  | rat (nx ny : ℚ)
  | rhoRat (nx ny : ℚ)
  deriving DecidableEq, Repr

def ivNeg (a : ℚ × ℚ) : ℚ × ℚ := (-a.2, -a.1)

def vecExprIv : VecExpr → (ℚ × ℚ) × (ℚ × ℚ)
  | .hex m neg =>
    let hv := hexNormIv m
    if neg then (ivNeg hv.1, ivNeg hv.2) else hv
  | .slash negK m neg =>
    let hv := hexNormIv m
    let sc := slantCosQ negK
    let ss := slantSinQ negK
    let xIv := ivAdd (ivScale ss hv.1) (ivScale sc hv.2)
    let yIv := ivSub (ivScale ss hv.2) (ivScale sc hv.1)
    if neg then (ivNeg xIv, ivNeg yIv) else (xIv, yIv)
  | .rat nx ny => ((nx, nx), (ny, ny))
  | .rhoRat nx ny =>
    let xIv := ivAdd ((-1 / 2) * nx, (-1 / 2) * nx) (s3MulIv (ny / 2, ny / 2))
    let yIv := ivAdd (s3MulIv (nx / 2, nx / 2)) ((1 / 2) * ny, (1 / 2) * ny)
    (xIv, yIv)

def ratAbsMaxDiff (a b : ℚ × ℚ) : ℚ :=
  max (ratAbs (a.1 - b.2)) (ratAbs (a.2 - b.1))

def sumWeightedVecIv : List (VecExpr × ℚ) → List ℚ → Option ((ℚ × ℚ) × (ℚ × ℚ) × ℚ)
  | [], [] => some ((0, 0), (0, 0), 0)
  | (ve, ci) :: cs, lam :: lams =>
    if lam < 0 then none
    else
      match sumWeightedVecIv cs lams with
      | none => none
      | some (sx, sy, srhs) =>
        let viv := vecExprIv ve
        some (ivAdd (ivScale lam viv.1) sx, ivAdd (ivScale lam viv.2) sy, lam * ci + srhs)
  | _, _ => none

/-- Decidable Dual-Farkas verifier:
- If `diskNormHi = none`, certifies `⟪w, evalVecExpr target⟫ ≤ targetRhs` (or `<` when `strict`).
- If `diskNormHi = some nHi`, certifies `‖evalVecExpr target‖ ≤ nHi` and hence
  `∀ p ∈ K, ⟪p, evalVecExpr target⟫ ≤ targetRhs` (or `<` when `strict`) from `w ∈ K` and `diam(K) ≤ 1`. -/
def verifyFarkasBound (cs : List (VecExpr × ℚ)) (lams : List ℚ)
    (target : VecExpr) (targetRhs : ℚ) (diskNormHi : Option ℚ) (strict : Bool) : Bool :=
  match sumWeightedVecIv cs lams with
  | none => false
  | some (sx, sy, srhs) =>
    let tiv := vecExprIv target
    let err := ratAbsMaxDiff tiv.1 sx + ratAbsMaxDiff tiv.2 sy
    match diskNormHi with
    | none =>
      if strict then decide (srhs + err < targetRhs) else decide (srhs + err ≤ targetRhs)
    | some nHi =>
      let tsq := ivAdd (ivSq tiv.1) (ivSq tiv.2)
      let normOk := (0 ≤ nHi) && (tsq.2 ≤ nHi * nHi)
      normOk && (if strict then decide (nHi + srhs + err < targetRhs) else decide (nHi + srhs + err ≤ targetRhs))

/-- Decidable convex chain crossing checker certifying that any convex set `K` containing `0`,
contained in `[-1, 1]^2 ∩ polyOfHalfPlanes commonPlanes`, and failing `newPlanes` intersects one of
the consecutive segments of `chainVerts`. -/
def verifyChainCrossing (commonPlanes newPlanes : List RatHalfPlane)
    (chainVerts : List (ℚ × ℚ))
    (leftWits rightWits : List (Nat × ℚ × ℚ)) : Bool :=
  match chainVerts, chainVerts.getLast? with
  | a0 :: vTail, some bLast =>
    if !(vTail.length == newPlanes.length && leftWits.length == newPlanes.length &&
         rightWits.length == newPlanes.length) then false
    else
      let pairs := List.zip (a0 :: vTail) vTail
      let pairsOk := (List.zip pairs newPlanes).all fun ((u, v), h) =>
        (0 < ratDet2 u v) && (0 < h.rhs)
      let allVertsOk := newPlanes.all fun h =>
        chainVerts.all fun v => h.nx * v.1 + h.ny * v.2 ≤ h.rhs
      let leftOk := (List.zip newPlanes leftWits).all fun (hk, (cIdx, α, β)) =>
        match commonPlanes[cIdx]? with
        | none => false
        | some hc =>
          verifyFarkasBound [(.rat (-hk.nx) (-hk.ny), -hk.rhs), (.rat hc.nx hc.ny, hc.rhs)]
            [α, β] (.rat a0.2 (-a0.1)) 0 none false
      let rightOk := (List.zip newPlanes rightWits).all fun (hk, (cIdx, α, β)) =>
        match commonPlanes[cIdx]? with
        | none => false
        | some hc =>
          verifyFarkasBound [(.rat (-hk.nx) (-hk.ny), -hk.rhs), (.rat hc.nx hc.ny, hc.rhs)]
            [α, β] (.rat (-bLast.2) bLast.1) 0 none false
      pairsOk && allVertsOk && leftOk && rightOk
  | _, _ => false

/-- Recursive branch-and-bound verifier identical to `verifyCertNode`, except `applyOneRule b (3, 0, 1, -1, 0)`
is applied before `contractWithSteps` when `useSym = true`. -/
def verifyCertNodeOptSym {α : Type}
    (useSym : Bool)
    (segs : Fin 8 → SegSpec)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafOk : Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (b : Box5) (activePlanes : Array (ℤ × ℤ × ℤ))
    (node : CertNode α) : Bool :=
  let bPre : Option Box5 := if useSym then applyOneRule b (3, 0, 1, -1, 0) else some b
  let contractOpt : List RuleWitness → Option Box5 := fun steps =>
    match bPre with
    | none => none
    | some b1 =>
      match contractWithSteps segs basePlanes activePlanes b1 steps with
      | none => none
      | some b2 => if useSym then applyOneRule b2 (3, 0, 1, -1, 0) else some b2
  match node with
  | .empty steps =>
    match contractOpt steps with
    | none => true
    | some _ => false
  | .leaf steps cert =>
    match contractOpt steps with
    | none => true
    | some b' => leafOk b' activePlanes cert
  | .splitVar steps j left right =>
    match contractOpt steps with
    | none => true
    | some b' =>
      let a := (b' j).1
      let hi := (b' j).2
      let mid := floorDiv (a + hi) 2
      (a < mid) && (mid < hi) &&
      verifyCertNodeOptSym useSym segs basePlanes leafOk (Function.update b' j (a, mid)) activePlanes left &&
      verifyCertNodeOptSym useSym segs basePlanes leafOk (Function.update b' j (mid, hi)) activePlanes right
  | .splitPlane steps ux uy N M left right =>
    match contractOpt steps with
    | none => true
    | some b' =>
      let limit := gridS * N
      (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) && (0 < M) && (M < limit) &&
      verifyCertNodeOptSym useSym segs basePlanes leafOk b' (activePlanes.push (ux, uy, M)) left &&
      verifyCertNodeOptSym useSym segs basePlanes leafOk b' (activePlanes.push (-ux, -uy, limit - M)) right

/-! ## Definitions from `StageBootstrap` -/

/-- Extract a sparse sublist of `(VecExpr × ℚ)` constraints and weights from an indexed pool. -/
def selectPool (pool : List (VecExpr × ℚ)) : List (Nat × ℚ) → Option (List (VecExpr × ℚ) × List ℚ)
  | [] => some ([], [])
  | (idx, lam) :: rest =>
    match pool[idx]?, selectPool pool rest with
    | some c, some (cs, lams) => some (c :: cs, lam :: lams)
    | _, _ => none

def verifySparseFarkas (pool : List (VecExpr × ℚ)) (wl : List (Nat × ℚ))
    (target : VecExpr) (targetRhs : ℚ) (diskNormHi : Option ℚ) (strict : Bool) : Bool :=
  match selectPool pool wl with
  | none => false
  | some (cs, lams) => verifyFarkasBound cs lams target targetRhs diskNormHi strict

def ratPlanesToPool (planes : List RatHalfPlane) : List (VecExpr × ℚ) :=
  planes.map fun h => (.rat h.nx h.ny, h.rhs)

def verifyPolySubset (src : List RatHalfPlane) : List RatHalfPlane → List (List (Nat × ℚ)) → Bool
  | [], [] => true
  | h :: hs, wl :: wls =>
    verifySparseFarkas (ratPlanesToPool src) wl (.rat h.nx h.ny) h.rhs none false &&
    verifyPolySubset src hs wls
  | _, _ => false

def verifyBasePlanes (unPlanes rhoPlanes : List RatHalfPlane) :
    List (ℤ × ℤ × ℤ) → List (Bool × Nat × ℚ) → Bool
  | [], [] => true
  | (ux, uy, hInt) :: ps, (isRho, idx, lam) :: ws =>
    let target := VecExpr.rat ((gridS * ux : ℤ) : ℚ) ((gridS * uy : ℤ) : ℚ)
    let headOk : Bool :=
      if isRho then
        match rhoPlanes[idx]? with
        | none => false
        | some hp => verifyFarkasBound [(.rhoRat hp.nx hp.ny, hp.rhs)] [lam] target (hInt : ℚ) none false
      else
        match unPlanes[idx]? with
        | none => false
        | some hp => verifyFarkasBound [(.rat hp.nx hp.ny, hp.rhs)] [lam] target (hInt : ℚ) none false
    headOk && verifyBasePlanes unPlanes rhoPlanes ps ws
  | _, _ => false

/-- Base pool of 8 inequalities holding on every point of `K` when `hexNorm m = 1/2` and `h_sl5, h_sl1` hold. -/
def baseCorePool (h_sl5 h_sl1 : RatHalfPlane) : List (VecExpr × ℚ) :=
  [(.hex 0 false, 1 / 2), (.hex 1 false, 1 / 2), (.hex 2 false, 1 / 2),
   (.hex 3 false, 1 / 2), (.hex 4 false, 1 / 2), (.hex 5 false, 1 / 2),
   (.rat h_sl5.nx h_sl5.ny, h_sl5.rhs), (.rat h_sl1.nx h_sl1.ny, h_sl1.rhs)]

def anchorExtraConstraint (h_sl5 h_sl1 : RatHalfPlane) (n5Lo n1Lo : ℚ) (aid : Fin 8) : VecExpr × ℚ :=
  if hlt : aid.val < 6 then
    (.hex ⟨aid.val, hlt⟩ true, -1 / 2)
  else if aid.val == 6 then
    (.rat h_sl5.nx h_sl5.ny, h_sl5.rhs - n5Lo)
  else
    (.rat h_sl1.nx h_sl1.ny, h_sl1.rhs - n1Lo)

/-- Witness for one plane in `autoPlanes`: either a direct point bound (`anchor = none`) or a unit-disk
bound from anchor `aid : Fin 8` (`anchor = some (aid, nHi)`). -/
structure AutoPlaneWit where
  anchor : Option (Fin 8 × ℚ)
  wl : List (Nat × ℚ)
  deriving DecidableEq, Repr

def verifyAutoWave (basePool : List (VecExpr × ℚ))
    (h_sl5 h_sl1 : RatHalfPlane) (n5Lo n1Lo : ℚ) :
    List RatHalfPlane → List AutoPlaneWit → Bool
  | [], [] => true
  | h :: hs, w :: ws =>
    let okHead : Bool :=
      match w.anchor with
      | none => verifySparseFarkas basePool w.wl (.rat h.nx h.ny) h.rhs none false
      | some (aid, nHi) =>
        let pool := anchorExtraConstraint h_sl5 h_sl1 n5Lo n1Lo aid :: basePool
        verifySparseFarkas pool w.wl (.rat h.nx h.ny) h.rhs (some nHi) false
    okHead && verifyAutoWave basePool h_sl5 h_sl1 n5Lo n1Lo hs ws
  | _, _ => false

def verifyAutoPlanes (h_sl5 h_sl1 : RatHalfPlane) (n5Lo n1Lo : ℚ)
    (wave1 wave2 : List RatHalfPlane) (wits1 wits2 : List AutoPlaneWit) : Bool :=
  (0 < n5Lo) && (n5Lo * n5Lo ≤ h_sl5.nx * h_sl5.nx + h_sl5.ny * h_sl5.ny) &&
  (0 < n1Lo) && (n1Lo * n1Lo ≤ h_sl1.nx * h_sl1.nx + h_sl1.ny * h_sl1.ny) &&
  verifyAutoWave (baseCorePool h_sl5 h_sl1) h_sl5 h_sl1 n5Lo n1Lo wave1 wits1 &&
  verifyAutoWave (baseCorePool h_sl5 h_sl1 ++ ratPlanesToPool wave1) h_sl5 h_sl1 n5Lo n1Lo wave2 wits2

/-- Certificate bundle for Gibbs Proposition 10 (`SlantedOctagon` -> `InStageCover [h_ut, h_sl5, h_sl1]`). -/
structure Prop10Cert where
  sl5FromSlash : ℚ
  sl1FromSlash : ℚ
  lem5Wl : List (Nat × ℚ)
  caseAFwdWl : List (Nat × ℚ)
  caseABwdWl : List (Nat × ℚ)
  u1 : ℚ × ℚ
  c1 : ℚ
  n1Hi : ℚ
  step1Wl : List (Nat × ℚ)
  u2 : ℚ × ℚ
  c2 : ℚ
  n2Hi : ℚ
  step2Wl : List (Nat × ℚ)
  lem4Wl : List (Nat × ℚ)
  c2Prime : ℚ
  n2PrimeHi : ℚ
  step4aWl : List (Nat × ℚ)
  c1Prime : ℚ
  n1PrimeHi : ℚ
  step4bWl : List (Nat × ℚ)
  step4cWl : List (Nat × ℚ)
  deriving DecidableEq, Repr

def octSlashPool (autoPlanes : List RatHalfPlane) : List (VecExpr × ℚ) :=
  [(.hex 0 false, 1 / 2), (.hex 1 false, 1 / 2), (.hex 2 false, 1 / 2),
   (.hex 3 false, 1 / 2), (.hex 4 false, 1 / 2), (.hex 5 false, 1 / 2),
   (.slash false 5 false, 1 / 2), (.slash false 1 false, 1 / 2)] ++
  ratPlanesToPool autoPlanes

def verifyProp10 (h_ut h_sl5 h_sl1 : RatHalfPlane) (autoPlanes : List RatHalfPlane)
    (c : Prop10Cert) : Bool :=
  let octP := octSlashPool autoPlanes
  let qP := (.rat (-h_ut.nx) (-h_ut.ny), -h_ut.rhs) :: octP
  let w0P := (.hex 0 true, -1 / 2) :: (.rat c.u1.1 c.u1.2, c.c1) :: octP
  let wFP := (.slash false 1 false, -1 / 2) :: (.rat c.u2.1 c.u2.2, c.c2) :: octP
  let w0PrimeP := (.hex 0 true, -1 / 2) :: (.rat (-c.u2.1) (-c.u2.2), c.c2Prime) :: octP
  verifyFarkasBound [(.slash false 5 false, 1 / 2)] [c.sl5FromSlash] (.rat h_sl5.nx h_sl5.ny) h_sl5.rhs none false &&
  verifyFarkasBound [(.slash false 1 false, 1 / 2)] [c.sl1FromSlash] (.rat h_sl1.nx h_sl1.ny) h_sl1.rhs none false &&
  verifySparseFarkas qP c.lem5Wl (.slash true 2 false) (-1 / 2) none false &&
  verifySparseFarkas qP c.caseAFwdWl (.rhoRat 0 1) (-1 / 2) none false &&
  verifySparseFarkas ((.rhoRat 0 (-1), 1 / 2) :: octP) c.caseABwdWl (.rat h_ut.nx h_ut.ny) h_ut.rhs none false &&
  verifySparseFarkas qP c.step1Wl (.rat c.u1.1 c.u1.2) c.c1 (some c.n1Hi) false &&
  verifySparseFarkas w0P c.step2Wl (.rat c.u2.1 c.u2.2) c.c2 (some c.n2Hi) false &&
  verifySparseFarkas wFP c.lem4Wl (.slash true 1 false) (-1 / 2) none false &&
  verifySparseFarkas wFP c.step4aWl (.rhoRat c.u2.1 c.u2.2) c.c2Prime (some c.n2PrimeHi) false &&
  verifySparseFarkas w0PrimeP c.step4bWl (.rat (-c.u1.1) (-c.u1.2)) c.c1Prime (some c.n1PrimeHi) false &&
  verifySparseFarkas ((.rat (-c.u1.1) (-c.u1.2), c.c1Prime) :: octP) c.step4cWl (.rat h_ut.nx h_ut.ny) h_ut.rhs none false

def exactPtPool (pt : ℚ × ℚ) : List (VecExpr × ℚ) :=
  [(.rat 1 0, pt.1), (.rat (-1) 0, -pt.1), (.rat 0 1, pt.2), (.rat 0 (-1), -pt.2)]

structure FirstFailureSegWit where
  sl5U : List ℚ
  sl5V : List ℚ
  nUtHi : ℚ
  utU : List ℚ
  utV : List ℚ
  uSep : ℚ × ℚ
  cSep : ℚ
  nSepHi : ℚ
  sepU : List ℚ
  sepV : List ℚ
  w3Wl : List (Nat × ℚ)
  deriving DecidableEq, Repr

def verifyFirstFailureSeg (h_ut : RatHalfPlane) (u v : ℚ × ℚ) (w : FirstFailureSegWit) : Bool :=
  (ratAbs u.1 ≤ 1) && (ratAbs u.2 ≤ 1) && (ratAbs v.1 ≤ 1) && (ratAbs v.2 ≤ 1) &&
  (0 ≤ w.nUtHi) && (h_ut.nx * h_ut.nx + h_ut.ny * h_ut.ny ≤ w.nUtHi * w.nUtHi) &&
  (0 ≤ w.nSepHi) && (w.uSep.1 * w.uSep.1 + w.uSep.2 * w.uSep.2 ≤ w.nSepHi * w.nSepHi) &&
  verifyFarkasBound (exactPtPool u) w.sl5U (.slash true 0 false) (-1 / 2) none false &&
  verifyFarkasBound (exactPtPool v) w.sl5V (.slash true 0 false) (-1 / 2) none false &&
  verifyFarkasBound (exactPtPool u) w.utU (.rhoRat h_ut.nx h_ut.ny) (h_ut.rhs - w.nUtHi) none false &&
  verifyFarkasBound (exactPtPool v) w.utV (.rhoRat h_ut.nx h_ut.ny) (h_ut.rhs - w.nUtHi) none false &&
  verifyFarkasBound (exactPtPool u) w.sepU (.rhoRat w.uSep.1 w.uSep.2) (w.cSep - w.nSepHi) none false &&
  verifyFarkasBound (exactPtPool v) w.sepV (.rhoRat w.uSep.1 w.uSep.2) (w.cSep - w.nSepHi) none false &&
  verifySparseFarkas
    [(.hex 3 true, -1 / 2), (.rat w.uSep.1 w.uSep.2, w.cSep),
     (.hex 0 false, 1 / 2), (.hex 1 false, 1 / 2), (.hex 2 false, 1 / 2),
     (.hex 3 false, 1 / 2), (.hex 4 false, 1 / 2), (.hex 5 false, 1 / 2)]
    w.w3Wl (.slash false 1 false) (-1 / 2) none false

def verifyFirstFailureChain (h_ut h_sl5 h_sl1 : RatHalfPlane)
    (sl5FromSlash sl1FromSlash : ℚ)
    (chainVerts : List (ℚ × ℚ)) (wits : List FirstFailureSegWit) : Bool :=
  verifyFarkasBound [(.slash false 5 false, 1 / 2)] [sl5FromSlash] (.rat h_sl5.nx h_sl5.ny) h_sl5.rhs none false &&
  verifyFarkasBound [(.slash false 1 false, 1 / 2)] [sl1FromSlash] (.rat h_sl1.nx h_sl1.ny) h_sl1.rhs none false &&
  ((List.zip chainVerts chainVerts.tail).length == wits.length) &&
  (List.zip (List.zip chainVerts chainVerts.tail) wits).all fun ((u, v), w) => verifyFirstFailureSeg h_ut u v w

def invS3Iv : ℚ × ℚ :=
  ivDivPos (1, 1) ((s3Lo19 : ℚ) / (scale19 : ℚ)) ((s3Hi19 : ℚ) / (scale19 : ℚ))

def ptIvAdd (a b : (ℚ × ℚ) × (ℚ × ℚ)) : (ℚ × ℚ) × (ℚ × ℚ) :=
  (ivAdd a.1 b.1, ivAdd a.2 b.2)

def expectedVarId (m : Fin 8) : Fin 5 :=
  match m with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 1

def segEndpointIvs (ymA ymB qiA qiB : ℚ × ℚ) (m : Fin 8) :
    ((ℚ × ℚ) × (ℚ × ℚ)) × ((ℚ × ℚ) × (ℚ × ℚ)) :=
  let v0Iv := ((-1 / 2, -1 / 2), ivScale (1 / 2) invS3Iv)
  let v1Iv := ((-1 / 2, -1 / 2), ivScale (-1 / 2) invS3Iv)
  let v2Iv := ((0, 0), ivScale (-1) invS3Iv)
  let v3Iv := ((1 / 2, 1 / 2), ivScale (-1 / 2) invS3Iv)
  match m with
  | ⟨0, _⟩ => (((qiA.1, qiA.1), (qiA.2, qiA.2)), ((qiB.1, qiB.1), (qiB.2, qiB.2)))
  | ⟨1, _⟩ => (v2Iv, v3Iv)
  | ⟨2, _⟩ => (v1Iv, v0Iv)
  | ⟨3, _⟩ => (vecExprIv (.rhoRat ymA.1 ymA.2), vecExprIv (.rhoRat ymB.1 ymB.2))
  | ⟨4, _⟩ => (v1Iv, v2Iv)
  | ⟨5, _⟩ => (ptIvAdd v1Iv (hexNormIv 0), ptIvAdd v0Iv (hexNormIv 0))
  | ⟨6, _⟩ => (ptIvAdd v1Iv (hexNormIv 1), ptIvAdd v2Iv (hexNormIv 1))
  | ⟨7, _⟩ => (ptIvAdd v2Iv (hexNormIv 2), ptIvAdd v3Iv (hexNormIv 2))

def verifyOneSegSpec (ymA ymB qiA qiB : ℚ × ℚ) (m : Fin 8) (s : SegSpec) : Bool :=
  let (aIv, bIv) := segEndpointIvs ymA ymB qiA qiB m
  (s.varId == expectedVarId m) &&
  (ratAbsMaxDiff (ivScale (gridS : ℚ) aIv.1) (s.x, s.x) ≤ 2) &&
  (ratAbsMaxDiff (ivScale (gridS : ℚ) aIv.2) (s.y, s.y) ≤ 2) &&
  (ratAbsMaxDiff (ivScale (gridS : ℚ) bIv.1) (((s.x + s.dx : ℤ) : ℚ), ((s.x + s.dx : ℤ) : ℚ)) ≤ 2) &&
  (ratAbsMaxDiff (ivScale (gridS : ℚ) bIv.2) (((s.y + s.dy : ℤ) : ℚ), ((s.y + s.dy : ℤ) : ℚ)) ≤ 2)

def verifySegSpecs (ymA ymB qiA qiB : ℚ × ℚ) (segs : Fin 8 → SegSpec) : Bool :=
  (List.finRange 8).all fun m => verifyOneSegSpec ymA ymB qiA qiB m (segs m)

structure PairJobCert (α : Type) where
  segs : Fin 8 → SegSpec
  tree : CertNode α

def verifyOnePairJob {α : Type}
    (ym qi : (ℚ × ℚ) × (ℚ × ℚ)) (useSym : Bool)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (job : PairJobCert α) : Bool :=
  verifySegSpecs ym.1 ym.2 qi.1 qi.2 job.segs &&
  verifyCertNodeOptSym useSym job.segs basePlanes (leafBuilder job.segs) initBox5 #[] job.tree

def verifyRowJobs {α : Type}
    (ym : (ℚ × ℚ) × (ℚ × ℚ)) (useSymFirst : Bool)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool) :
    List ((ℚ × ℚ) × (ℚ × ℚ)) → List (PairJobCert α) → Bool
  | [], [] => true
  | qi :: qis, job :: jobs =>
    verifyOnePairJob ym qi useSymFirst basePlanes leafBuilder job &&
    verifyRowJobs ym false basePlanes leafBuilder qis jobs
  | _, _ => false

def verifyRectGrid {α : Type}
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (qiSegs : List ((ℚ × ℚ) × (ℚ × ℚ))) :
    List ((ℚ × ℚ) × (ℚ × ℚ)) → List (List (PairJobCert α)) → Bool
  | [], [] => true
  | ym :: yms, row :: rows =>
    verifyRowJobs ym false basePlanes leafBuilder qiSegs row &&
    verifyRectGrid basePlanes leafBuilder qiSegs yms rows
  | _, _ => false

def verifyUpperTriGrid {α : Type}
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafBuilder : (Fin 8 → SegSpec) → Box5 → Array (ℤ × ℤ × ℤ) → α → Bool) :
    List ((ℚ × ℚ) × (ℚ × ℚ)) → List (List (PairJobCert α)) → Bool
  | [], [] => true
  | s :: ss, row :: rows =>
    verifyRowJobs s true basePlanes leafBuilder (s :: ss) row &&
    verifyUpperTriGrid basePlanes leafBuilder ss rows
  | _, _ => false

structure Stage0Cert where
  chain0 : List (ℚ × ℚ)
  crossL0 : List (Nat × ℚ × ℚ)
  crossR0 : List (Nat × ℚ × ℚ)
  sl5S : ℚ
  sl1S : ℚ
  ffWits0 : List FirstFailureSegWit
  rows : List (List (PairJobCert Unit))

def verifyStage0 (h_ut h_sl5 h_sl1 : RatHalfPlane) (autoPlanes fan0 : List RatHalfPlane)
    (cert : Stage0Cert) : Bool :=
  let p0 := autoPlanes ++ [h_ut, h_sl5, h_sl1]
  verifyChainCrossing p0 fan0 cert.chain0 cert.crossL0 cert.crossR0 &&
  verifyFirstFailureChain h_ut h_sl5 h_sl1 cert.sl5S cert.sl1S cert.chain0 cert.ffWits0 &&
  verifyUpperTriGrid #[] (fun _ _ _ _ => false) (List.zip cert.chain0 cert.chain0.tail) cert.rows

structure NestedStageCert where
  cutPlanes : List RatHalfPlane
  kFailVerts : List (ℚ × ℚ)
  kCrossL : List (Nat × ℚ × ℚ)
  kCrossR : List (Nat × ℚ × ℚ)
  sl5S : ℚ
  sl1S : ℚ
  ffWits : List FirstFailureSegWit
  prevFullVerts : List (ℚ × ℚ)
  pCrossL : List (Nat × ℚ × ℚ)
  pCrossR : List (Nat × ℚ × ℚ)
  sideWits : List SideChoicesWitness
  sideTable : List SideChoices
  baseIntB0 : Array (ℤ × ℤ × ℤ)
  baseWitsB0 : List (Bool × Nat × ℚ)
  baseIntB1 : Array (ℤ × ℤ × ℤ)
  baseWitsB1 : List (Bool × Nat × ℚ)
  rowsB0 : List (List (PairJobCert PlacementCert))
  rowsB1 : List (List (PairJobCert PlacementCert))

def verifyNestedStage (h_ut h_sl5 h_sl1 : RatHalfPlane)
    (autoPlanes prevFan curFan : List RatHalfPlane) (cert : NestedStageCert) : Bool :=
  let p0 := autoPlanes ++ [h_ut, h_sl5, h_sl1]
  let pPrev := p0 ++ prevFan
  let stageTarget := [h_ut, h_sl5, h_sl1] ++ curFan
  curFan.all (fun h => decide (h ∈ prevFan) || decide (h ∈ cert.cutPlanes)) &&
  verifySideChoicesTable stageTarget cert.sideWits cert.sideTable &&
  verifyChainCrossing pPrev cert.cutPlanes cert.kFailVerts cert.kCrossL cert.kCrossR &&
  verifyFirstFailureChain h_ut h_sl5 h_sl1 cert.sl5S cert.sl1S cert.kFailVerts cert.ffWits &&
  verifyChainCrossing p0 prevFan cert.prevFullVerts cert.pCrossL cert.pCrossR &&
  verifyBasePlanes p0 pPrev cert.baseIntB0.toList cert.baseWitsB0 &&
  verifyBasePlanes pPrev pPrev cert.baseIntB1.toList cert.baseWitsB1 &&
  verifyRectGrid cert.baseIntB0
    (fun segs b act c => verifyPlacementLeaf segs cert.sideTable cert.baseIntB0 b act c)
    (List.zip cert.prevFullVerts cert.prevFullVerts.tail)
    (List.zip cert.kFailVerts cert.kFailVerts.tail)
    cert.rowsB0 &&
  verifyUpperTriGrid cert.baseIntB1
    (fun segs b act c => verifyPlacementLeaf segs cert.sideTable cert.baseIntB1 b act c)
    (List.zip cert.kFailVerts cert.kFailVerts.tail)
    cert.rowsB1

structure TelescopedB0Layer where
  newPlanes : List RatHalfPlane
  failVerts : List (ℚ × ℚ)
  crossL : List (Nat × ℚ × ℚ)
  crossR : List (Nat × ℚ × ℚ)
  baseInt : Array (ℤ × ℤ × ℤ)
  baseWits : List (Bool × Nat × ℚ)
  rows : List (List (PairJobCert PlacementCert))

def collectB0Planes : List RatHalfPlane → List TelescopedB0Layer → List RatHalfPlane
  | pCur, [] => pCur
  | pCur, L :: Ls => collectB0Planes (pCur ++ L.newPlanes) Ls

def verifyTelescopedB0
    (pPrev : List RatHalfPlane)
    (kFailSegs : List ((ℚ × ℚ) × (ℚ × ℚ)))
    (sideTable : List SideChoices) :
    List RatHalfPlane → List TelescopedB0Layer → Bool
  | _, [] => true
  | pCur, L :: Ls =>
    verifyChainCrossing pCur L.newPlanes L.failVerts L.crossL L.crossR &&
    verifyBasePlanes pCur pPrev L.baseInt.toList L.baseWits &&
    verifyRectGrid L.baseInt
      (fun segs b act c => verifyPlacementLeaf segs sideTable L.baseInt b act c)
      (List.zip L.failVerts L.failVerts.tail)
      kFailSegs
      L.rows &&
    verifyTelescopedB0 pPrev kFailSegs sideTable (pCur ++ L.newPlanes) Ls

structure TelescopedStageCert where
  cutPlanes : List RatHalfPlane
  subsetWits : List (List (Nat × ℚ))
  kFailVerts : List (ℚ × ℚ)
  kCrossL : List (Nat × ℚ × ℚ)
  kCrossR : List (Nat × ℚ × ℚ)
  sl5S : ℚ
  sl1S : ℚ
  ffWits : List FirstFailureSegWit
  sideWits : List SideChoicesWitness
  sideTable : List SideChoices
  b0Layers : List TelescopedB0Layer
  baseIntB1 : Array (ℤ × ℤ × ℤ)
  baseWitsB1 : List (Bool × Nat × ℚ)
  rowsB1 : List (List (PairJobCert PlacementCert))

def verifyTelescopedStage (h_ut h_sl5 h_sl1 : RatHalfPlane)
    (autoPlanes curFan : List RatHalfPlane) (cert : TelescopedStageCert) : Bool :=
  let p0 := autoPlanes ++ [h_ut, h_sl5, h_sl1]
  let pPrev := collectB0Planes p0 cert.b0Layers
  let pNext := pPrev ++ cert.cutPlanes
  let stageTarget := [h_ut, h_sl5, h_sl1] ++ curFan
  let kFailSegs := List.zip cert.kFailVerts cert.kFailVerts.tail
  verifyPolySubset (p0 ++ curFan) pNext cert.subsetWits &&
  verifySideChoicesTable stageTarget cert.sideWits cert.sideTable &&
  verifyChainCrossing pPrev cert.cutPlanes cert.kFailVerts cert.kCrossL cert.kCrossR &&
  verifyFirstFailureChain h_ut h_sl5 h_sl1 cert.sl5S cert.sl1S cert.kFailVerts cert.ffWits &&
  verifyTelescopedB0 pPrev kFailSegs cert.sideTable p0 cert.b0Layers &&
  verifyBasePlanes pPrev pPrev cert.baseIntB1.toList cert.baseWitsB1 &&
  verifyUpperTriGrid cert.baseIntB1
    (fun segs b act c => verifyPlacementLeaf segs cert.sideTable cert.baseIntB1 b act c)
    kFailSegs
    cert.rowsB1

/-! ## Definitions from `FinalPolygonArea` -/

def checkLoopEdges (vFirst : ℚ × ℚ) : List (ℚ × ℚ) → List RatHalfPlane → Option ℚ
  | [vLast], [h] =>
    let d := ratDet2 vLast vFirst
    if (0 < d) && (0 < h.rhs) &&
       (h.nx * vLast.1 + h.ny * vLast.2 == h.rhs) &&
       (h.nx * vFirst.1 + h.ny * vFirst.2 == h.rhs) then
      some d
    else none
  | vi :: vj :: vs, h :: hs =>
    let d := ratDet2 vi vj
    if (0 < d) && (0 < h.rhs) &&
       (h.nx * vi.1 + h.ny * vi.2 == h.rhs) &&
       (h.nx * vj.1 + h.ny * vj.2 == h.rhs) then
      match checkLoopEdges vFirst (vj :: vs) hs with
      | none => none
      | some restArea => some (d + restArea)
    else none
  | _, _ => none

def verifyLoopStar (hs : List RatHalfPlane) (verts : List (ℚ × ℚ))
    (ia ib ic : Nat) (wa wb wc areaBound : ℚ) : Bool :=
  match verts, verts[ia]?, verts[ib]?, verts[ic]? with
  | v0 :: _ :: _ :: _, some va, some vb, some vc =>
    (0 < wa) && (0 < wb) && (0 < wc) &&
    (wa * va.1 + wb * vb.1 + wc * vc.1 == 0) &&
    (wa * va.2 + wb * vb.2 + wc * vc.2 == 0) &&
    match checkLoopEdges v0 verts hs with
    | none => false
    | some twoArea => twoArea < 2 * areaBound
  | _, _, _, _ => false

end TruthMines.LebesgueUniversalCovering
