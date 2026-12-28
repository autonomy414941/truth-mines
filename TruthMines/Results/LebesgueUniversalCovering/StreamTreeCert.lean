module

/-!
# Pure-`Init` Biased-`Nat` Streaming Hex Certificate Verifier (`StreamTreeCert`)

Zero-import (`Init`-only) certificate AST, byte-aligned 256-bit hex-word decoder (`BCur`,
`decodePlaneDict`, `decodeJNode`), and branchless biased-`Nat` kernel evaluator (`verifyStreamTree`)
for multi-stage universal-covering branch-and-bound trees.

All non-underflow and range preconditions required by the soundness bridge (`StreamTreeBridge.lean`)
are enforced by explicit boolean guards (`checkCtxBoundsJ`, `checkEndPtsNat`, `checkTickJ`,
`checkConePlanesJ`, `checkN2tNat`) outside the inner side-evaluation hot loop.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering.StreamCert
noncomputable section

def B14 : Nat := nat_lit 100000000000000
def B14_2 : Nat := nat_lit 200000000000000
def B28 : Nat := nat_lit 10000000000000000000000000000
def B32 : Nat := nat_lit 100000000000000000000000000000000
def B40 : Nat := nat_lit 10000000000000000000000000000000000000000
def S10 : Nat := nat_lit 10000000000
def S10m1 : Nat := nat_lit 9999999999
def FAIL_U : Nat := nat_lit 100000000000000000000

def uz0 : Int := .ofNat (nat_lit 0)
def uz1 : Int := .ofNat (nat_lit 1)
def uzn1 : Int := .negSucc (nat_lit 0)
def uz2 : Int := .ofNat (nat_lit 2)
def uz2T : Int := .ofNat (nat_lit 65536)
def uzT2 : Int := .ofNat (nat_lit 1073741824)
def uzTickHi : Int := .ofNat (nat_lit 65536)
def uzTickLo : Int := .negSucc (nat_lit 65535)
def uzB11Hi : Int := .ofNat (nat_lit 100000000000)
def uzB11Lo : Int := .negSucc (nat_lit 99999999999)
def uzB13Hi : Int := .ofNat (nat_lit 10000000000000)
def uzB13Lo : Int := .negSucc (nat_lit 9999999999999)
def uzB20Hi : Int := .ofNat (nat_lit 100000000000000000000)
def uzB20Lo : Int := .negSucc (nat_lit 99999999999999999999)
def uzB22Hi : Int := .ofNat (nat_lit 10000000000000000000000)
def uzShiftHi : Int := .ofNat (nat_lit 7000000000)
def uzShiftLo : Int := .negSucc (nat_lit 6999999999)
def uzhS : Int := .ofNat (nat_lit 5000000000)
def uzS : Int := .ofNat (nat_lit 10000000000)
def uz19 : Int := .ofNat (nat_lit 10000000000000000000)
def uz2_19 : Int := .ofNat (nat_lit 20000000000000000000)
def uzn19 : Int := .negSucc (nat_lit 9999999999999999999)
def uzn2_19 : Int := .negSucc (nat_lit 19999999999999999999)
def uzs3 : Int := .ofNat (nat_lit 17320508075688772935)
def uzns3 : Int := .negSucc (nat_lit 17320508075688772934)
def uzDenBase : Int := .ofNat (nat_lit 20000000000000000000000000000)

def uhexBx0_u : Nat := nat_lit 10200000000000000000000000000000000000000
def uhexBy0_u : Nat := nat_lit 10000000000000000000000000000000000000000
def uhexBx1_u : Nat := nat_lit 10100000000000000000000000000000000000000
def uhexBy1_u : Nat := nat_lit 10173205080756887729350000000000000000000
def uhexBx2_u : Nat := nat_lit 9900000000000000000000000000000000000000
def uhexBy2_u : Nat := nat_lit 10173205080756887729350000000000000000000
def uhexBx3_u : Nat := nat_lit 9800000000000000000000000000000000000000
def uhexBy3_u : Nat := nat_lit 10000000000000000000000000000000000000000
def uhexBx4_u : Nat := nat_lit 9900000000000000000000000000000000000000
def uhexBy4_u : Nat := nat_lit 9826794919243112270650000000000000000000
def uhexBx5_u : Nat := nat_lit 10100000000000000000000000000000000000000
def uhexBy5_u : Nat := nat_lit 9826794919243112270650000000000000000000

/-! ## Zero-`Nat.rec` Integer & Biased-`Nat` Primitives -/

def intToBiased (x : Int) (bias : Nat) : Nat :=
  Int.rec (fun m => Nat.add bias m) (fun k => Nat.sub bias (Nat.add k (nat_lit 1))) x

def biasedToInt (u : Nat) (bias : Nat) : Int :=
  Bool.rec (.negSucc (Nat.sub (Nat.sub bias u) (nat_lit 1))) (.ofNat (Nat.sub u bias)) (Nat.ble bias u)

def strictNatJ {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn (Nat.add n (nat_lit 1)) (f (nat_lit 0)) f

def strictIntJ {α : Type} (x : Int) (f : Int → α) : α :=
  Int.rec
    (fun n => strictNatJ n (fun n' => f (.ofNat n')))
    (fun n => strictNatJ n (fun n' => f (.negSucc n')))
    x

def negOfNatJ (x : Nat) : Int :=
  Bool.rec (.negSucc (Nat.sub x (nat_lit 1))) uz0 (Nat.beq x (nat_lit 0))

def subNNJ (m n : Nat) : Int :=
  Bool.rec (.negSucc (Nat.sub (Nat.sub n m) (nat_lit 1))) (.ofNat (Nat.sub m n)) (Nat.ble n m)

def inegJ (a : Int) : Int :=
  Int.rec (fun m => negOfNatJ m) (fun k => .ofNat (Nat.add k (nat_lit 1))) a

def iaddJ (a b : Int) : Int :=
  Int.rec
    (fun m => Int.rec (fun n => .ofNat (Nat.add m n)) (fun n => subNNJ m (Nat.add n (nat_lit 1))) b)
    (fun m => Int.rec (fun n => subNNJ n (Nat.add m (nat_lit 1))) (fun n => .negSucc (Nat.add (Nat.add m n) (nat_lit 1))) b)
    a

def isubJ (a b : Int) : Int := iaddJ a (inegJ b)

def imulJ (a b : Int) : Int :=
  Int.rec
    (fun m => Int.rec (fun n => .ofNat (Nat.mul m n)) (fun n => negOfNatJ (Nat.mul m (Nat.add n (nat_lit 1)))) b)
    (fun m => Int.rec (fun n => negOfNatJ (Nat.mul (Nat.add m (nat_lit 1)) n)) (fun n => .ofNat (Nat.mul (Nat.add m (nat_lit 1)) (Nat.add n (nat_lit 1)))) b)
    a

def ileJ (a b : Int) : Bool :=
  Int.rec
    (fun m => Int.rec (fun n => Nat.ble m n) (fun _ => false) b)
    (fun m => Int.rec (fun _ => true) (fun n => Nat.ble n m) b)
    a

def iltJ (a b : Int) : Bool :=
  Int.rec
    (fun m => Int.rec (fun n => Nat.ble (Nat.add m (nat_lit 1)) n) (fun _ => false) b)
    (fun m => Int.rec (fun _ => true) (fun n => Nat.ble (Nat.add n (nat_lit 1)) m) b)
    a

def iedivPosJ (a : Int) (d : Nat) : Int :=
  Bool.rec (Int.rec (fun m => .ofNat (Nat.div m d)) (fun m => .negSucc (Nat.div m d)) a) uz0 (Nat.beq d (nat_lit 0))

def fdivUJ (a b : Int) : Int :=
  Int.rec (fun d => iedivPosJ a d) (fun k => iedivPosJ (inegJ a) (Nat.add k (nat_lit 1))) b

def edivUJ (a b : Int) : Int :=
  Int.rec
    (fun d => iedivPosJ a d)
    (fun k =>
      let d := Nat.add k (nat_lit 1)
      Int.rec (fun m => negOfNatJ (Nat.div m d)) (fun m => .ofNat (Nat.add (Nat.div m d) (nat_lit 1))) a)
    b

def cdivUJ (a b : Int) : Int := inegJ (edivUJ (inegJ a) b)

def fdivPosZJ (a b : Int) : Int :=
  Int.rec
    (fun d => iedivPosJ a d)
    (fun k => iedivPosJ (inegJ a) (Nat.add k (nat_lit 1)))
    b

def cdivPosZJ (a b : Int) : Int :=
  Int.rec
    (fun d =>
      Bool.rec
        (Int.rec
          (fun m => Bool.rec (.ofNat (Nat.add (Nat.div (Nat.sub m (nat_lit 1)) d) (nat_lit 1))) uz0 (Nat.beq m (nat_lit 0)))
          (fun k => negOfNatJ (Nat.div (Nat.add k (nat_lit 1)) d))
          a)
        uz0 (Nat.beq d (nat_lit 0)))
    (fun k => cdivUJ a (.negSucc k))
    b

def cdivSJ (a : Int) : Int :=
  Int.rec
    (fun m => Bool.rec (.ofNat (Nat.add (Nat.div (Nat.sub m (nat_lit 1)) (nat_lit 10000000000)) (nat_lit 1))) uz0 (Nat.beq m (nat_lit 0)))
    (fun k => negOfNatJ (Nat.div (Nat.add k (nat_lit 1)) (nat_lit 10000000000)))
    a

def imaxJ (a b : Int) : Int := Bool.rec a b (ileJ a b)
def iminJ (a b : Int) : Int := Bool.rec b a (ileJ a b)
def natAbsJ (a : Int) : Nat := Int.rec (fun n => n) (fun n => Nat.add n (nat_lit 1)) a

def bandJ (a b : Bool) : Bool := Bool.rec false b a
def borJ (a b : Bool) : Bool := Bool.rec b true a
def ieqJ (a b : Int) : Bool := bandJ (ileJ a b) (ileJ b a)

/-! ## `Deck4`, `PTreeJ`, `Pool16`, `Pool32`, and `BasePool128` -/

structure Deck4 (α : Type) where
  d0 : α
  d1 : α
  d2 : α
  d3 : α

def deck4Get {α : Type} (d : Deck4 α) (i : Nat) : α :=
  Bool.rec
    (Bool.rec d.d3 d.d2 (Nat.beq i (nat_lit 2)))
    (Bool.rec d.d1 d.d0 (Nat.beq i (nat_lit 0)))
    (Nat.ble i (nat_lit 1))

def deck4Set {α : Type} (d : Deck4 α) (i : Nat) (x : α) : Deck4 α :=
  Bool.rec
    (Bool.rec ⟨d.d0, d.d1, d.d2, x⟩ ⟨d.d0, d.d1, x, d.d3⟩ (Nat.beq i (nat_lit 2)))
    (Bool.rec ⟨d.d0, x, d.d2, d.d3⟩ ⟨x, d.d1, d.d2, d.d3⟩ (Nat.beq i (nat_lit 0)))
    (Nat.ble i (nat_lit 1))

inductive PTreeJ (α : Type) where
  | empty : PTreeJ α
  | node : Option α → PTreeJ α → PTreeJ α → PTreeJ α

def ptreeFindStep {α : Type} (_ : Nat) (ih : PTreeJ α → Nat → Option α) (t : PTreeJ α) (n : Nat) : Option α :=
  PTreeJ.casesOn t none fun v l r =>
    Bool.rec
      (Bool.rec (ih r (Nat.div n (nat_lit 2))) (ih l (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1))) (Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)))
      v (Nat.beq n (nat_lit 0))

def ptreeFindJ {α : Type} (t : PTreeJ α) (n : Nat) : Option α :=
  Nat.rec (fun _ _ => none) ptreeFindStep (nat_lit 12) t n

def ptreeFind14J {α : Type} (t : PTreeJ α) (n : Nat) : Option α :=
  Nat.rec (fun _ _ => none) ptreeFindStep (nat_lit 14) t n

def ptreeInsStep {α : Type} (v : α) (_ : Nat) (ih : PTreeJ α → Nat → PTreeJ α) (t : PTreeJ α) (n : Nat) : PTreeJ α :=
  PTreeJ.casesOn t
    (Bool.rec
      (Bool.rec (.node none .empty (ih .empty (Nat.div n (nat_lit 2))))
                (.node none (ih .empty (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1))) .empty)
                (Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)))
      (.node (some v) .empty .empty) (Nat.beq n (nat_lit 0)))
    (fun cur l r =>
      Bool.rec
        (Bool.rec (.node cur l (ih r (Nat.div n (nat_lit 2))))
                  (.node cur (ih l (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1))) r)
                  (Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)))
        (.node (some v) l r) (Nat.beq n (nat_lit 0)))

def ptreeInsJ {α : Type} (t : PTreeJ α) (n : Nat) (v : α) : PTreeJ α :=
  Nat.rec (fun t' _ => t') (ptreeInsStep v) (nat_lit 12) t n

def ptreeIns14J {α : Type} (t : PTreeJ α) (n : Nat) (v : α) : PTreeJ α :=
  Nat.rec (fun t' _ => t') (ptreeInsStep v) (nat_lit 14) t n

def deck4None {α : Type} : Deck4 (Option α) := ⟨none, none, none, none⟩

def block16Empty {α : Type} : Deck4 (Deck4 (Option α)) :=
  ⟨deck4None, deck4None, deck4None, deck4None⟩

def block16Get {α : Type} (b : Deck4 (Deck4 (Option α))) (i : Nat) : Option α :=
  deck4Get (deck4Get b (Nat.div i (nat_lit 4))) (Nat.mod i (nat_lit 4))

def block16Set {α : Type} (b : Deck4 (Deck4 (Option α))) (i : Nat) (x : α) : Deck4 (Deck4 (Option α)) :=
  let r := Nat.div i (nat_lit 4)
  let c := Nat.mod i (nat_lit 4)
  deck4Set b r (deck4Set (deck4Get b r) c (some x))

structure Pool16 (α : Type) where
  rows : Deck4 (Deck4 (Option α))
  more : PTreeJ α

def pool16Empty {α : Type} : Pool16 α := ⟨block16Empty, .empty⟩

def pool16Get {α : Type} (p : Pool16 α) (i : Nat) : Option α :=
  Bool.rec
    (ptreeFindJ p.more (Nat.sub i (nat_lit 16)))
    (block16Get p.rows i)
    (Nat.ble i (nat_lit 15))

structure Pool32 (α : Type) where
  lo : Deck4 (Deck4 (Option α))
  hi : Deck4 (Deck4 (Option α))
  more : PTreeJ α

def pool32Empty {α : Type} : Pool32 α := ⟨block16Empty, block16Empty, .empty⟩

def pool32Get {α : Type} (p : Pool32 α) (i : Nat) : Option α :=
  Bool.rec
    (ptreeFindJ p.more (Nat.sub i (nat_lit 32)))
    (Bool.rec (block16Get p.hi (Nat.sub i (nat_lit 16))) (block16Get p.lo i) (Nat.ble i (nat_lit 15)))
    (Nat.ble i (nat_lit 31))

def pool32Set {α : Type} (p : Pool32 α) (i : Nat) (x : α) : Pool32 α :=
  Bool.rec
    ⟨p.lo, p.hi, ptreeInsJ p.more (Nat.sub i (nat_lit 32)) x⟩
    (Bool.rec
      ⟨p.lo, block16Set p.hi (Nat.sub i (nat_lit 16)) x, p.more⟩
      ⟨block16Set p.lo i x, p.hi, p.more⟩
      (Nat.ble i (nat_lit 15)))
    (Nat.ble i (nat_lit 31))

structure PlaneJ where
  ux : Int
  uy : Int
  h : Int

def mkActPool32 (pls : List PlaneJ) : Pool32 PlaneJ :=
  (List.rec (motive := fun _ => Nat → Pool32 PlaneJ → Pool32 PlaneJ)
    (fun _ acc => acc)
    (fun pl _ ih idx acc => ih (Nat.add idx (nat_lit 1)) (pool32Set acc idx pl))
    pls) (nat_lit 0) pool32Empty

structure BasePool128 where
  lo4 : Deck4 (Pool16 PlaneJ)
  hi4 : Deck4 (Pool16 PlaneJ)
  more : PTreeJ PlaneJ

def basePoolGet (bp : BasePool128) (i : Nat) : Option PlaneJ :=
  Bool.rec
    (ptreeFindJ bp.more i)
    (let blk := Nat.div i (nat_lit 16)
     let rem := Nat.mod i (nat_lit 16)
     Bool.rec
       (pool16Get (deck4Get bp.hi4 (Nat.sub blk (nat_lit 4))) rem)
       (pool16Get (deck4Get bp.lo4 blk) rem)
       (Nat.ble blk (nat_lit 3)))
    (Nat.ble i (nat_lit 127))

/-! ## Boxes, Segments, Cones, Rotation Frames, and Side Decks -/

structure PairZ where
  lo : Int
  hi : Int

structure BoxJ where
  b0 : PairZ
  b1 : PairZ
  b2 : PairZ
  b3 : PairZ
  b4 : PairZ

def boxGetJ (b : BoxJ) (i : Nat) : PairZ :=
  Bool.rec
    (Bool.rec b.b4 (Bool.rec b.b3 b.b2 (Nat.beq i (nat_lit 2))) (Nat.ble i (nat_lit 3)))
    (Bool.rec b.b1 b.b0 (Nat.beq i (nat_lit 0)))
    (Nat.ble i (nat_lit 1))

def boxSetJ (b : BoxJ) (i : Nat) (lo hi : Int) : BoxJ :=
  strictIntJ lo fun lo' =>
  strictIntJ hi fun hi' =>
    let p : PairZ := ⟨lo', hi'⟩
    Bool.rec
      (Bool.rec ⟨b.b0, b.b1, b.b2, b.b3, p⟩
        (Bool.rec ⟨b.b0, b.b1, b.b2, p, b.b4⟩ ⟨b.b0, b.b1, p, b.b3, b.b4⟩ (Nat.beq i (nat_lit 2)))
        (Nat.ble i (nat_lit 3)))
      (Bool.rec ⟨b.b0, p, b.b2, b.b3, b.b4⟩ ⟨p, b.b1, b.b2, b.b3, b.b4⟩ (Nat.beq i (nat_lit 0)))
      (Nat.ble i (nat_lit 1))

structure SegSpecJ where
  v : Nat
  x : Int
  y : Int
  dx : Int
  dy : Int

structure SegsJ where
  lo4 : Deck4 SegSpecJ
  hi4 : Deck4 SegSpecJ

def segsGetJ (s : SegsJ) (i : Nat) : SegSpecJ :=
  Bool.rec (deck4Get s.hi4 (Nat.sub i (nat_lit 4))) (deck4Get s.lo4 i) (Nat.ble i (nat_lit 3))

structure SegEPNat where
  p0 : Int
  p1 : Int
  q0 : Int
  q1 : Int
  p0u : Nat
  p1u : Nat
  offP : Nat
  q0u : Nat
  q1u : Nat
  offQ : Nat

structure EndPtsNat where
  lo4 : Deck4 SegEPNat
  hi4 : Deck4 SegEPNat

def epsGetNat (e : EndPtsNat) (i : Nat) : SegEPNat :=
  Bool.rec (deck4Get e.hi4 (Nat.sub i (nat_lit 4))) (deck4Get e.lo4 i) (Nat.ble i (nat_lit 3))

def mkSegEPNat (sm : SegSpecJ) (iv : PairZ) : SegEPNat :=
  let B28_2 := Nat.add B28 (Nat.mul (nat_lit 2) (Nat.mul B14 B14))
  strictIntJ (iaddJ sm.x (fdivPosZJ (imulJ sm.dx iv.lo) uzS)) fun p0 =>
  strictIntJ (iaddJ sm.y (fdivPosZJ (imulJ sm.dy iv.lo) uzS)) fun p1 =>
  strictIntJ (iaddJ sm.x (fdivPosZJ (imulJ sm.dx iv.hi) uzS)) fun q0 =>
  strictIntJ (iaddJ sm.y (fdivPosZJ (imulJ sm.dy iv.hi) uzS)) fun q1 =>
  let p0u := intToBiased p0 B14
  let p1u := intToBiased p1 B14
  let offP := Nat.sub B28_2 (Nat.mul B14 (Nat.add p0u p1u))
  let q0u := intToBiased q0 B14
  let q1u := intToBiased q1 B14
  let offQ := Nat.sub B28_2 (Nat.mul B14 (Nat.add q0u q1u))
  ⟨p0, p1, q0, q1, p0u, p1u, offP, q0u, q1u, offQ⟩

def mkEndPtsNat (s : SegsJ) (b : BoxJ) : EndPtsNat :=
  let s0 := s.lo4.d0; let s1 := s.lo4.d1; let s2 := s.lo4.d2; let s3 := s.lo4.d3
  let s4 := s.hi4.d0; let s5 := s.hi4.d1; let s6 := s.hi4.d2; let s7 := s.hi4.d3
  ⟨⟨mkSegEPNat s0 (boxGetJ b s0.v), mkSegEPNat s1 (boxGetJ b s1.v), mkSegEPNat s2 (boxGetJ b s2.v), mkSegEPNat s3 (boxGetJ b s3.v)⟩,
   ⟨mkSegEPNat s4 (boxGetJ b s4.v), mkSegEPNat s5 (boxGetJ b s5.v), mkSegEPNat s6 (boxGetJ b s6.v), mkSegEPNat s7 (boxGetJ b s7.v)⟩⟩

def checkInB11 (z : Int) : Bool := bandJ (ileJ uzB11Lo z) (ileJ z uzB11Hi)

def checkSegEPNat (ep : SegEPNat) : Bool :=
  bandJ (bandJ (checkInB11 ep.p0) (checkInB11 ep.p1)) (bandJ (checkInB11 ep.q0) (checkInB11 ep.q1))

def checkEndPtsNat (e : EndPtsNat) : Bool :=
  bandJ
    (bandJ (bandJ (checkSegEPNat e.lo4.d0) (checkSegEPNat e.lo4.d1))
           (bandJ (checkSegEPNat e.lo4.d2) (checkSegEPNat e.lo4.d3)))
    (bandJ (bandJ (checkSegEPNat e.hi4.d0) (checkSegEPNat e.hi4.d1))
           (bandJ (checkSegEPNat e.hi4.d2) (checkSegEPNat e.hi4.d3)))

structure ConeValNat where
  axu : Nat
  ayu : Nat
  haNat : Nat
  bxu : Nat
  byu : Nat
  hbNat : Nat
  dzS : Nat
  offA : Nat
  offB : Nat
  dzCeil : Nat

def mkConeValNat (pa pb : PlaneJ) (dzSNat : Nat) : ConeValNat :=
  let axu := intToBiased pa.ux B14
  let ayu := intToBiased pa.uy B14
  let haNat := natAbsJ pa.h
  let bxu := intToBiased pb.ux B14
  let byu := intToBiased pb.uy B14
  let hbNat := natAbsJ pb.h
  let offA := Nat.sub (Nat.add B28 (Nat.mul B14 bxu)) (Nat.mul B14 byu)
  let offB := Nat.sub (Nat.add B28 (Nat.mul B14 ayu)) (Nat.mul B14 axu)
  let dzCeil := Nat.sub (Nat.mul (Nat.add B14 (nat_lit 7)) dzSNat) (nat_lit 1)
  ⟨axu, ayu, haNat, bxu, byu, hbNat, dzSNat, offA, offB, dzCeil⟩

def checkConePlaneJ (p : PlaneJ) : Bool :=
  bandJ (bandJ (checkInB11 p.ux) (checkInB11 p.uy)) (bandJ (ileJ uz0 p.h) (ileJ p.h uzB22Hi))

def checkTickJ (tick : Int) : Bool :=
  bandJ (ileJ uzTickLo tick) (ileJ tick uzTickHi)

def checkN2tNat (n2tu : Nat) : Bool :=
  bandJ (Nat.ble (nat_lit 1) n2tu) (Nat.ble n2tu B14_2)

structure RotTickNat where
  ct : Int
  st : Int
  den : Nat
  ctu : Nat
  stu : Nat
  nstu : Nat
  addBase : Nat
  subX : Nat
  subY : Nat

def mkRotTickNat (tick : Int) : RotTickNat :=
  let t2 := imulJ tick tick
  let ct := isubJ uzT2 t2
  let st := imulJ uz2T tick
  let den := natAbsJ (imulJ uzDenBase (iaddJ uzT2 t2))
  let ctu := intToBiased ct B32
  let stu := intToBiased st B32
  let nstu := intToBiased (inegJ st) B32
  let addBase := Nat.add (Nat.mul B14 den) (Nat.mul (nat_lit 2) (Nat.mul B32 B40))
  let subX := Nat.mul B40 (Nat.add ctu nstu)
  let subY := Nat.mul B40 (Nat.add stu ctu)
  ⟨ct, st, den, ctu, stu, nstu, addBase, subX, subY⟩

structure RotFrameNat where
  mcu : Nat
  msu : Nat
  mcsu : Nat
  mssu : Nat
  den : Nat
  addBase : Nat
  subX : Nat
  subY : Nat

def mkRotFrameNat (rt : RotTickNat) (c2 s2 : Int) (flipNeg : Bool) : RotFrameNat :=
  let mc := isubJ (imulJ rt.ct c2) (imulJ rt.st s2)
  let ms := iaddJ (imulJ rt.st c2) (imulJ rt.ct s2)
  let mcs := Bool.rec mc (inegJ mc) flipNeg
  let mss := Bool.rec (inegJ ms) ms flipNeg
  let mcu := intToBiased mc B32
  let msu := intToBiased ms B32
  let mcsu := intToBiased mcs B32
  let mssu := intToBiased mss B32
  let subX := Nat.mul B40 (Nat.add mcu mssu)
  let subY := Nat.mul B40 (Nat.add msu mcsu)
  ⟨mcu, msu, mcsu, mssu, rt.den, rt.addBase, subX, subY⟩

@[inline] def evalSegSupNat (ep : SegEPNat) (rxu ryu : Nat) : Nat :=
  let sumR := Nat.mul B14 (Nat.add rxu ryu)
  let d1u := Nat.sub (Nat.add ep.offP (Nat.add (Nat.mul ep.p0u rxu) (Nat.mul ep.p1u ryu))) sumR
  let d2u := Nat.sub (Nat.add ep.offQ (Nat.add (Nat.mul ep.q0u rxu) (Nat.mul ep.q1u ryu))) sumR
  let maxDu := Nat.add d1u (Nat.sub d2u d1u)
  let absX := Nat.add (Nat.sub rxu B14) (Nat.sub B14 rxu)
  let absY := Nat.add (Nat.sub ryu B14) (Nat.sub B14 ryu)
  let projU := Nat.add maxDu (Nat.mul (nat_lit 3) (Nat.add absX absY))
  Nat.sub (Nat.div (Nat.add projU S10m1) S10) (nat_lit 999899989999999994)

@[inline] def evalConeSupNat (cv : ConeValNat) (rxu ryu : Nat) : Nat :=
  let rxB := Nat.mul rxu B14
  let ryB := Nat.mul ryu B14
  let lau := Nat.sub (Nat.add cv.offA (Nat.add (Nat.mul rxu cv.byu) ryB)) (Nat.add rxB (Nat.mul ryu cv.bxu))
  let lbu := Nat.sub (Nat.add cv.offB (Nat.add (Nat.mul cv.axu ryu) rxB)) (Nat.add ryB (Nat.mul cv.ayu rxu))
  let miss := Nat.add (Nat.sub B28 lau) (Nat.sub B28 lbu)
  let la := Nat.sub lau B28
  let lb := Nat.sub lbu B28
  Nat.add (Nat.mul FAIL_U miss)
    (Nat.div (Nat.add cv.dzCeil (Nat.add (Nat.mul la cv.haNat) (Nat.mul lb cv.hbNat))) cv.dzS)

inductive SupTargetNat where
  | none : SupTargetNat
  | seg : SegEPNat → SupTargetNat
  | cone : ConeValNat → SupTargetNat

def resolveTargetNat (eps : EndPtsNat) (cp : Pool32 ConeValNat) (wId : Nat) : SupTargetNat :=
  Bool.rec
    (Option.casesOn (pool32Get cp (Nat.sub wId (nat_lit 8))) .none (fun cv => .cone cv))
    (.seg (epsGetNat eps wId))
    (Nat.ble wId (nat_lit 7))

@[inline] def evalRotTargetNat (rf : RotFrameNat) (tgt : SupTargetNat) (qxu qyu qsum32 : Nat) : Nat :=
  let rxu := Nat.div (Nat.sub (Nat.add rf.addBase (Nat.add (Nat.mul rf.mcu qxu) (Nat.mul rf.mssu qyu))) (Nat.add rf.subX qsum32)) rf.den
  let ryu := Nat.div (Nat.sub (Nat.add rf.addBase (Nat.add (Nat.mul rf.msu qxu) (Nat.mul rf.mcsu qyu))) (Nat.add rf.subY qsum32)) rf.den
  SupTargetNat.casesOn tgt
    FAIL_U
    (fun ep => evalSegSupNat ep rxu ryu)
    (fun cv => evalConeSupNat cv rxu ryu)

structure HexRowJ where
  a0 : Int
  b0 : Int
  a1 : Int
  b1 : Int
  a2 : Int
  b2 : Int
  a3 : Int
  b3 : Int
  a4 : Int
  b4 : Int
  a5 : Int
  b5 : Int

def mismLoJ (hr : HexRowJ) : Int := iaddJ (iaddJ hr.a0 hr.a2) hr.a4
def mismHiJ (hr : HexRowJ) : Int := iaddJ (iaddJ hr.b0 hr.b2) hr.b4

def evalHexSupNat (eps : EndPtsNat) (cp : Pool32 ConeValNat) (rt : RotTickNat)
    (bxu byu : Nat) (wId : Nat) : Nat :=
  let qsum32 := Nat.mul B32 (Nat.add bxu byu)
  let rxu := Nat.div (Nat.sub (Nat.add rt.addBase (Nat.add (Nat.mul rt.ctu bxu) (Nat.mul rt.nstu byu))) (Nat.add rt.subX qsum32)) rt.den
  let ryu := Nat.div (Nat.sub (Nat.add rt.addBase (Nat.add (Nat.mul rt.stu bxu) (Nat.mul rt.ctu byu))) (Nat.add rt.subY qsum32)) rt.den
  SupTargetNat.casesOn (resolveTargetNat eps cp wId)
    FAIL_U
    (fun ep => evalSegSupNat ep rxu ryu)
    (fun cv => evalConeSupNat cv rxu ryu)

def evalHexRowOptNat (eps : EndPtsNat) (cp : Pool32 ConeValNat) (rt : RotTickNat)
    (w0 w1 w2 w3 w4 w5 : Nat) : Option HexRowJ :=
  let u0u := evalHexSupNat eps cp rt uhexBx0_u uhexBy0_u w0
  let u1u := evalHexSupNat eps cp rt uhexBx1_u uhexBy1_u w1
  let u2u := evalHexSupNat eps cp rt uhexBx2_u uhexBy2_u w2
  let u3u := evalHexSupNat eps cp rt uhexBx3_u uhexBy3_u w3
  let u4u := evalHexSupNat eps cp rt uhexBx4_u uhexBy4_u w4
  let u5u := evalHexSupNat eps cp rt uhexBx5_u uhexBy5_u w5
  let m01 := Nat.add u0u (Nat.sub u1u u0u)
  let m23 := Nat.add u2u (Nat.sub u3u u2u)
  let m45 := Nat.add u4u (Nat.sub u5u u4u)
  let m03 := Nat.add m01 (Nat.sub m23 m01)
  let maxU := Nat.add m03 (Nat.sub m45 m03)
  Bool.rec
    (let u0 := biasedToInt u0u B14; let u1 := biasedToInt u1u B14
     let u2 := biasedToInt u2u B14; let u3 := biasedToInt u3u B14
     let u4 := biasedToInt u4u B14; let u5 := biasedToInt u5u B14
     some ⟨isubJ uzhS u3, isubJ u0 uzhS,
           isubJ uzhS u4, isubJ u1 uzhS,
           isubJ uzhS u5, isubJ u2 uzhS,
           isubJ uzhS u0, isubJ u3 uzhS,
           isubJ uzhS u1, isubJ u4 uzhS,
           isubJ uzhS u2, isubJ u5 uzhS⟩)
    none (Nat.ble FAIL_U maxU)

structure QuerySpecNat where
  qx19 : Int
  qy19 : Int
  qxu : Nat
  qyu : Nat
  qsum32 : Nat
  offLou : Nat
  pureSigns : Bool
  c0Neg : Nat
  c0Pos : Nat
  c1Neg : Nat
  c1Pos : Nat
  c2Neg : Nat
  c2Pos : Nat
  c0Lo : Int
  c0Hi : Int
  c1Lo : Int
  c1Hi : Int
  c2Lo : Int
  c2Hi : Int
  offLo : Int

inductive SideDeckNat where
  | nil : SideDeckNat
  | cons : QuerySpecNat → QuerySpecNat → QuerySpecNat → QuerySpecNat → SideDeckNat → SideDeckNat

def checkPurePair (lo hi : Int) (negNat posNat : Nat) : Bool :=
  borJ
    (bandJ (ileJ uz0 lo) (bandJ (Nat.beq negNat (nat_lit 0)) (Nat.beq posNat (natAbsJ hi))))
    (bandJ (ileJ hi uz0) (bandJ (Nat.beq negNat (natAbsJ lo)) (Nat.beq posNat (nat_lit 0))))

def checkQuerySpecNat (q : QuerySpecNat) : Bool :=
  let okQ := bandJ
    (bandJ (bandJ (ileJ uzB20Lo q.qx19) (ileJ q.qx19 uzB20Hi))
           (bandJ (ileJ uzB20Lo q.qy19) (ileJ q.qy19 uzB20Hi)))
    (bandJ (bandJ (Nat.beq q.qxu (intToBiased q.qx19 B40)) (Nat.beq q.qyu (intToBiased q.qy19 B40)))
           (Nat.beq q.qsum32 (Nat.mul B32 (Nat.add q.qxu q.qyu))))
  let okOff := bandJ
    (bandJ (ileJ uzB13Lo q.offLo) (ileJ q.offLo uzB13Hi))
    (Nat.beq q.offLou (intToBiased q.offLo B14))
  let okOrd := bandJ (ileJ q.c0Lo q.c0Hi) (bandJ (ileJ q.c1Lo q.c1Hi) (ileJ q.c2Lo q.c2Hi))
  let okPure := Bool.rec true
    (bandJ (checkPurePair q.c0Lo q.c0Hi q.c0Neg q.c0Pos)
      (bandJ (checkPurePair q.c1Lo q.c1Hi q.c1Neg q.c1Pos)
             (checkPurePair q.c2Lo q.c2Hi q.c2Neg q.c2Pos)))
    q.pureSigns
  bandJ (bandJ okQ okOff) (bandJ okOrd okPure)

def checkSideDeckNat (sd : SideDeckNat) : Bool :=
  SideDeckNat.rec
    true
    (fun q0 q1 q2 q3 _ ih =>
      bandJ (bandJ (checkQuerySpecNat q0) (checkQuerySpecNat q1))
            (bandJ (bandJ (checkQuerySpecNat q2) (checkQuerySpecNat q3)) ih))
    sd

def checkSegsJ (s : SegsJ) : Bool :=
  bandJ
    (bandJ (bandJ (Nat.ble s.lo4.d0.v (nat_lit 4)) (Nat.ble s.lo4.d1.v (nat_lit 4)))
           (bandJ (Nat.ble s.lo4.d2.v (nat_lit 4)) (Nat.ble s.lo4.d3.v (nat_lit 4))))
    (bandJ (bandJ (Nat.ble s.hi4.d0.v (nat_lit 4)) (Nat.ble s.hi4.d1.v (nat_lit 4)))
           (bandJ (Nat.ble s.hi4.d2.v (nat_lit 4)) (Nat.ble s.hi4.d3.v (nat_lit 4))))

def sidePickNat (ch : Nat) (q0 q1 q2 q3 : QuerySpecNat) : QuerySpecNat :=
  Bool.rec
    (Bool.rec q3 q2 (Nat.beq ch (nat_lit 2)))
    (Bool.rec q1 q0 (Nat.beq ch (nat_lit 0)))
    (Nat.ble ch (nat_lit 1))

def selectShiftNat (i : Nat) (q : QuerySpecNat) : Int :=
  Bool.rec
    (Bool.rec (inegJ q.c2Lo) (inegJ q.c1Lo) (Nat.beq i (nat_lit 2)))
    (Bool.rec (inegJ q.c0Lo) uz0 (Nat.beq i (nat_lit 0)))
    (Nat.ble i (nat_lit 1))

def maxProdGeneralJ (a b lo hi : Int) : Int :=
  Bool.rec
    (Bool.rec
      (Bool.rec (imaxJ (imulJ a hi) (imulJ b lo)) (Bool.rec (imulJ b hi) (imulJ a hi) (ileJ hi uz0)) (ileJ b uz0))
      (Bool.rec (imulJ a lo) (imulJ b lo) (ileJ uz0 lo)) (ileJ uz0 a))
    (Bool.rec
      (Bool.rec (imaxJ (imulJ a lo) (imulJ b hi)) (Bool.rec (imulJ b lo) (imulJ a lo) (ileJ lo uz0)) (ileJ b uz0))
      (Bool.rec (imulJ a hi) (imulJ b hi) (ileJ uz0 hi)) (ileJ uz0 a))
    (ileJ lo hi)

structure ExcessEnvNat where
  straddle : Bool
  f0Neg : Nat
  f0Pos : Nat
  f1Neg : Nat
  f1Pos : Nat
  f2Neg : Nat
  f2Pos : Nat
  f0a : Int
  f0b : Int
  f1a : Int
  f1b : Int
  f2a : Int
  f2b : Int

def mkExcessEnvNat (f0a f0b f1a f1b f2a f2b : Int) : ExcessEnvNat :=
  let s := Bool.rec false
    (Bool.rec false
      (Bool.rec false
        (Bool.rec false
          (Bool.rec false (ileJ uz0 f2b) (ileJ f2a uz0))
          (ileJ uz0 f1b))
        (ileJ f1a uz0))
      (ileJ uz0 f0b))
    (ileJ f0a uz0)
  ⟨s, natAbsJ f0a, natAbsJ f0b, natAbsJ f1a, natAbsJ f1b, natAbsJ f2a, natAbsJ f2b, f0a, f0b, f1a, f1b, f2a, f2b⟩

def evalExcessFallbackNat (ee : ExcessEnvNat) (q : QuerySpecNat) (u_u : Nat) : Nat :=
  Bool.rec
    (let uVal := biasedToInt u_u B14
     let exZ := iaddJ (iaddJ (iaddJ (isubJ uVal q.offLo)
       (cdivSJ (maxProdGeneralJ q.c0Lo q.c0Hi ee.f0a ee.f0b)))
       (cdivSJ (maxProdGeneralJ q.c1Lo q.c1Hi ee.f1a ee.f1b)))
       (cdivSJ (maxProdGeneralJ q.c2Lo q.c2Hi ee.f2a ee.f2b))
     intToBiased exZ B14_2)
    FAIL_U (Nat.ble FAIL_U u_u)

@[inline] def evalExcessStraddleFast (ee : ExcessEnvNat) (q : QuerySpecNat) (u_u : Nat) : Nat :=
  let p0 := Nat.add (Nat.mul q.c0Neg ee.f0Neg) (Nat.mul q.c0Pos ee.f0Pos)
  let p1 := Nat.add (Nat.mul q.c1Neg ee.f1Neg) (Nat.mul q.c1Pos ee.f1Pos)
  let p2 := Nat.add (Nat.mul q.c2Neg ee.f2Neg) (Nat.mul q.c2Pos ee.f2Pos)
  Nat.sub
    (Nat.add (Nat.add u_u B14_2)
      (Nat.add (Nat.div (Nat.add p0 S10m1) S10)
        (Nat.add (Nat.div (Nat.add p1 S10m1) S10) (Nat.div (Nat.add p2 S10m1) S10))))
    q.offLou

def evalExcessZeroNat (ee : ExcessEnvNat) (q : QuerySpecNat) (u_u : Nat) : Nat :=
  Bool.rec
    (evalExcessFallbackNat ee q u_u)
    (evalExcessStraddleFast ee q u_u)
    (Bool.rec false q.pureSigns ee.straddle)

def evalExcessShiftNat (ee : ExcessEnvNat) (shift : Int) (q : QuerySpecNat) (u_u : Nat) : Nat :=
  Bool.rec
    (let uVal := biasedToInt u_u B14
     let a0 := iaddJ q.c0Lo shift; let b0 := iaddJ q.c0Hi shift
     let a1 := iaddJ q.c1Lo shift; let b1 := iaddJ q.c1Hi shift
     let a2 := iaddJ q.c2Lo shift; let b2 := iaddJ q.c2Hi shift
     let exZ := iaddJ (iaddJ (iaddJ (isubJ uVal q.offLo)
       (cdivSJ (maxProdGeneralJ a0 b0 ee.f0a ee.f0b)))
       (cdivSJ (maxProdGeneralJ a1 b1 ee.f1a ee.f1b)))
       (cdivSJ (maxProdGeneralJ a2 b2 ee.f2a ee.f2b))
     intToBiased exZ B14_2)
    FAIL_U (Nat.ble FAIL_U u_u)

inductive PrevListNat where
  | nil : PrevListNat
  | cons : Nat → Nat → Nat → PrevListNat → PrevListNat

def prevTailNat (p : PrevListNat) : PrevListNat :=
  PrevListNat.casesOn p .nil (fun _ _ _ tl => tl)

def stepFZBoolNat (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat)
    (ex ey : ExcessEnvNat) (q0 : QuerySpecNat) : Bool :=
  let exX := evalExcessZeroNat ex q0 (evalRotTargetNat rfX tx q0.qxu q0.qyu q0.qsum32)
  let exY := evalExcessZeroNat ey q0 (evalRotTargetNat rfY ty q0.qxu q0.qyu q0.qsum32)
  Nat.ble (Nat.add (Nat.add exX (Nat.sub exY exX)) (nat_lit 1)) n2tu

def stepFLBoolNat (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat)
    (ex ey : ExcessEnvNat) (ch sh : Nat) (q0 q1 q2 q3 : QuerySpecNat) : Bool :=
  let q := sidePickNat ch q0 q1 q2 q3
  Bool.rec
    (let shift := selectShiftNat sh q
     Bool.rec
       (let exX := evalExcessShiftNat ex shift q (evalRotTargetNat rfX tx q.qxu q.qyu q.qsum32)
        let exY := evalExcessShiftNat ey shift q (evalRotTargetNat rfY ty q.qxu q.qyu q.qsum32)
        Nat.ble (Nat.add (Nat.add exX (Nat.sub exY exX)) (nat_lit 1)) n2tu)
       false (Bool.rec (iltJ uzShiftHi shift) true (iltJ shift uzShiftLo)))
    (let exX := evalExcessZeroNat ex q (evalRotTargetNat rfX tx q.qxu q.qyu q.qsum32)
     let exY := evalExcessZeroNat ey q (evalRotTargetNat rfY ty q.qxu q.qyu q.qsum32)
     Nat.ble (Nat.add (Nat.add exX (Nat.sub exY exX)) (nat_lit 1)) n2tu)
    (Nat.beq sh (nat_lit 0))

def stepSYBoolNat (rfY : RotFrameNat) (ty : SupTargetNat) (n2tu : Nat)
    (ey : ExcessEnvNat) (q0 q1 q2 q3 : QuerySpecNat) (pch psh peyu : Nat) : Bool :=
  Bool.rec false
    (let q := sidePickNat pch q0 q1 q2 q3
     let uy := evalRotTargetNat rfY ty q.qxu q.qyu q.qsum32
     Bool.rec
       (Nat.ble (Nat.add (evalExcessShiftNat ey (selectShiftNat psh q) q uy) (nat_lit 1)) n2tu)
       (Nat.ble (Nat.add (evalExcessZeroNat ey q uy) (nat_lit 1)) n2tu)
       (Nat.beq psh (nat_lit 0)))
    (Nat.ble (Nat.add peyu (nat_lit 1)) n2tu)

def stepFZPsNat (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat)
    (ex ey : ExcessEnvNat) (q0 : QuerySpecNat) : Nat :=
  Bool.rec (nat_lit 0)
    (let eyu := evalExcessZeroNat ey q0 (evalRotTargetNat rfY ty q0.qxu q0.qyu q0.qsum32)
     Bool.rec (nat_lit 0) eyu (Nat.ble (Nat.add eyu (nat_lit 1)) n2tu))
    (Nat.ble (Nat.add (evalExcessZeroNat ex q0 (evalRotTargetNat rfX tx q0.qxu q0.qyu q0.qsum32)) (nat_lit 1)) n2tu)

def stepFLPsNat (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat)
    (ex ey : ExcessEnvNat) (ch sh : Nat) (q0 q1 q2 q3 : QuerySpecNat) : Nat :=
  let q := sidePickNat ch q0 q1 q2 q3
  Bool.rec
    (let shift := selectShiftNat sh q
     Bool.rec
       (Bool.rec (nat_lit 0)
         (let eyu := evalExcessShiftNat ey shift q (evalRotTargetNat rfY ty q.qxu q.qyu q.qsum32)
          Bool.rec (nat_lit 0) eyu (Nat.ble (Nat.add eyu (nat_lit 1)) n2tu))
         (Nat.ble (Nat.add (evalExcessShiftNat ex shift q (evalRotTargetNat rfX tx q.qxu q.qyu q.qsum32)) (nat_lit 1)) n2tu))
       (nat_lit 0) (Bool.rec (iltJ uzShiftHi shift) true (iltJ shift uzShiftLo)))
    (Bool.rec (nat_lit 0)
      (let eyu := evalExcessZeroNat ey q (evalRotTargetNat rfY ty q.qxu q.qyu q.qsum32)
       Bool.rec (nat_lit 0) eyu (Nat.ble (Nat.add eyu (nat_lit 1)) n2tu))
      (Nat.ble (Nat.add (evalExcessZeroNat ex q (evalRotTargetNat rfX tx q.qxu q.qyu q.qsum32)) (nat_lit 1)) n2tu))
    (Nat.beq sh (nat_lit 0))

def stepSYPsNat (rfY : RotFrameNat) (ty : SupTargetNat) (n2tu : Nat)
    (ey : ExcessEnvNat) (q0 q1 q2 q3 : QuerySpecNat) (pch psh peyu : Nat) : Nat :=
  Bool.rec (nat_lit 0)
    (let q := sidePickNat pch q0 q1 q2 q3
     let uy := evalRotTargetNat rfY ty q.qxu q.qyu q.qsum32
     let eyu := Bool.rec (evalExcessShiftNat ey (selectShiftNat psh q) q uy) (evalExcessZeroNat ey q uy) (Nat.beq psh (nat_lit 0))
     Bool.rec (nat_lit 0) eyu (Nat.ble (Nat.add eyu (nat_lit 1)) n2tu))
    (Nat.ble (Nat.add peyu (nat_lit 1)) n2tu)

def fzLoopBNoPvStep (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (_ : Nat) (ihC : SideDeckNat → Bool) (s' : SideDeckNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 _ _ _ sTl =>
    Bool.rec false (ihC sTl) (stepFZBoolNat rfX rfY tx ty n2tu ex ey q0)

def fzLoopBStep (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Bool) (s' : SideDeckNat) (p' : PrevListNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 _ _ _ sTl =>
    Bool.rec false (ihC sTl (prevTailNat p')) (stepFZBoolNat rfX rfY tx ty n2tu ex ey q0)

def flLoopBNoPvStep (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat) (ex ey : ExcessEnvNat) (ch sh : Nat)
    (_ : Nat) (ihC : SideDeckNat → Bool) (s' : SideDeckNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 q1 q2 q3 sTl =>
    Bool.rec false (ihC sTl) (stepFLBoolNat rfX rfY tx ty n2tu ex ey ch sh q0 q1 q2 q3)

def flLoopBStep (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat) (ex ey : ExcessEnvNat) (ch sh : Nat)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Bool) (s' : SideDeckNat) (p' : PrevListNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 q1 q2 q3 sTl =>
    Bool.rec false (ihC sTl (prevTailNat p')) (stepFLBoolNat rfX rfY tx ty n2tu ex ey ch sh q0 q1 q2 q3)

def syLoopBStep (rfY : RotFrameNat) (ty : SupTargetNat) (n2tu : Nat) (ey : ExcessEnvNat)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Bool) (s' : SideDeckNat) (p' : PrevListNat) : Bool :=
  SideDeckNat.casesOn s' false fun q0 q1 q2 q3 sTl =>
  PrevListNat.casesOn p' false fun pch psh peyu pTl =>
    Bool.rec false (ihC sTl pTl) (stepSYBoolNat rfY ty n2tu ey q0 q1 q2 q3 pch psh peyu)

def fzLoopPStep (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Option PrevListNat) (s' : SideDeckNat) (p' : PrevListNat) : Option PrevListNat :=
  SideDeckNat.casesOn s' none fun q0 _ _ _ sTl =>
    let eyu := stepFZPsNat rfX rfY tx ty n2tu ex ey q0
    Bool.rec
      (Option.casesOn (ihC sTl (prevTailNat p')) none fun rest => some (.cons (nat_lit 0) (nat_lit 0) eyu rest))
      none (Nat.beq eyu (nat_lit 0))

def flLoopPStep (rfX rfY : RotFrameNat) (tx ty : SupTargetNat) (n2tu : Nat) (ex ey : ExcessEnvNat) (ch sh : Nat)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Option PrevListNat) (s' : SideDeckNat) (p' : PrevListNat) : Option PrevListNat :=
  SideDeckNat.casesOn s' none fun q0 q1 q2 q3 sTl =>
    let eyu := stepFLPsNat rfX rfY tx ty n2tu ex ey ch sh q0 q1 q2 q3
    Bool.rec
      (Option.casesOn (ihC sTl (prevTailNat p')) none fun rest => some (.cons ch sh eyu rest))
      none (Nat.beq eyu (nat_lit 0))

def syLoopPStep (rfY : RotFrameNat) (ty : SupTargetNat) (n2tu : Nat) (ey : ExcessEnvNat)
    (_ : Nat) (ihC : SideDeckNat → PrevListNat → Option PrevListNat) (s' : SideDeckNat) (p' : PrevListNat) : Option PrevListNat :=
  SideDeckNat.casesOn s' none fun q0 q1 q2 q3 sTl =>
  PrevListNat.casesOn p' none fun pch psh peyu pTl =>
    let eyu := stepSYPsNat rfY ty n2tu ey q0 q1 q2 q3 pch psh peyu
    Bool.rec
      (Option.casesOn (ihC sTl pTl) none fun rest => some (.cons pch psh eyu rest))
      none (Nat.beq eyu (nat_lit 0))

/-! ## Certificate AST (`JNode`) & Pure-`Init` Evaluators -/

inductive JSide where
  | nil : JSide
  | fz1 : Nat → Nat → JSide → JSide
  | fl1 : Nat → Nat → Nat → Nat → JSide → JSide
  | sy1 : Nat → JSide → JSide
  | fz : Nat → Nat → Nat → JSide → JSide
  | fl : Nat → Nat → Nat → Nat → Nat → JSide → JSide
  | sy : Nat → Nat → JSide → JSide

inductive JCell where
  | lastNr : Int → Nat → Nat → Nat → Nat → Nat → Nat → JCell
  | lastPl : Int → Nat → Nat → Nat → Nat → Nat → Nat → Nat → JSide → JCell
  | nr : Int → Nat → Nat → Nat → Nat → Nat → Nat → JCell → JCell
  | plB : Int → Nat → Nat → Nat → Nat → Nat → Nat → Nat → JSide → JCell → JCell
  | plP : Int → Nat → Nat → Nat → Nat → Nat → Nat → Nat → JSide → JCell → JCell

inductive JRule where
  | nil : JRule
  | bs : Nat → Nat → JRule → JRule
  | ac : Nat → Nat → JRule → JRule
  | dm : Nat → Nat → Int → Int → Int → JRule → JRule

inductive JSrc where
  | nil : JSrc
  | bs : Nat → JSrc → JSrc
  | ac : Nat → JSrc → JSrc
  | dk : Nat → Int → Int → Int → JSrc → JSrc

inductive JCone where
  | nil : JCone
  | mk : Nat → Nat → JCone → JCone

inductive JWit where
  | nil : JWit
  | mk : Nat → JWit → JWit

inductive JLeaf where
  | fx : JSrc → JCone → Nat → JWit → JLeaf
  | br : JSrc → JCone → Int → Bool → Nat → Nat → Nat → Nat → Nat → Nat → JCell → JLeaf

inductive JNode where
  | em : JRule → JNode
  | lf : JRule → JLeaf → JNode
  | sv : JRule → Nat → JNode → JNode → JNode
  | sp : JRule → Int → Int → Int → Int → JNode → JNode → JNode

def verifyJSideBoolNoPv (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) : Bool :=
  JSide.rec
    (fun sd => SideDeckNat.casesOn sd true (fun _ _ _ _ _ => false))
    (fun wx wy _ ih sd =>
      SideDeckNat.casesOn sd false fun q0 _ _ _ sdTl =>
        let tx := resolveTargetNat eps cp wx
        let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
        Bool.rec false (ih sdTl) (stepFZBoolNat rfX rfY tx ty n2tu ex ey q0))
    (fun ch sh wx wy _ ih sd =>
      SideDeckNat.casesOn sd false fun q0 q1 q2 q3 sdTl =>
        let tx := resolveTargetNat eps cp wx
        let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
        Bool.rec false (ih sdTl) (stepFLBoolNat rfX rfY tx ty n2tu ex ey ch sh q0 q1 q2 q3))
    (fun _ _ _ _ => false)
    (fun cnt wx wy _ ih sd =>
      let tx := resolveTargetNat eps cp wx
      let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
      Nat.rec ih (fzLoopBNoPvStep rfX rfY tx ty n2tu ex ey) cnt sd)
    (fun cnt ch sh wx wy _ ih sd =>
      let tx := resolveTargetNat eps cp wx
      let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
      Nat.rec ih (flLoopBNoPvStep rfX rfY tx ty n2tu ex ey ch sh) cnt sd)
    (fun _ _ _ _ _ => false)
    sides sdInit

def verifyJSideBoolNat (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) (pvInit : PrevListNat) : Bool :=
  JSide.rec
    (fun sd _ => SideDeckNat.casesOn sd true (fun _ _ _ _ _ => false))
    (fun wx wy _ ih sd pv =>
      SideDeckNat.casesOn sd false fun q0 _ _ _ sdTl =>
        let tx := resolveTargetNat eps cp wx
        let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
        Bool.rec false (ih sdTl (prevTailNat pv)) (stepFZBoolNat rfX rfY tx ty n2tu ex ey q0))
    (fun ch sh wx wy _ ih sd pv =>
      SideDeckNat.casesOn sd false fun q0 q1 q2 q3 sdTl =>
        let tx := resolveTargetNat eps cp wx
        let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
        Bool.rec false (ih sdTl (prevTailNat pv)) (stepFLBoolNat rfX rfY tx ty n2tu ex ey ch sh q0 q1 q2 q3))
    (fun wy _ ih sd pv =>
      SideDeckNat.casesOn sd false fun q0 q1 q2 q3 sdTl =>
      PrevListNat.casesOn pv false fun pch psh peyu pvTl =>
        let ty := resolveTargetNat eps cp wy
        Bool.rec false (ih sdTl pvTl) (stepSYBoolNat rfY ty n2tu ey q0 q1 q2 q3 pch psh peyu))
    (fun cnt wx wy _ ih sd pv =>
      let tx := resolveTargetNat eps cp wx
      let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
      Nat.rec ih (fzLoopBStep rfX rfY tx ty n2tu ex ey) cnt sd pv)
    (fun cnt ch sh wx wy _ ih sd pv =>
      let tx := resolveTargetNat eps cp wx
      let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
      Nat.rec ih (flLoopBStep rfX rfY tx ty n2tu ex ey ch sh) cnt sd pv)
    (fun cnt wy _ ih sd pv =>
      let ty := resolveTargetNat eps cp wy
      Nat.rec ih (syLoopBStep rfY ty n2tu ey) cnt sd pv)
    sides sdInit pvInit

def verifyJSidePsNat (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (rfX rfY : RotFrameNat) (n2tu : Nat) (ex ey : ExcessEnvNat)
    (sides : JSide) (sdInit : SideDeckNat) (pvInit : PrevListNat) : Option PrevListNat :=
  JSide.rec
    (fun sd _ => SideDeckNat.casesOn sd (some .nil) (fun _ _ _ _ _ => none))
    (fun wx wy _ ih sd pv =>
      SideDeckNat.casesOn sd none fun q0 _ _ _ sdTl =>
        let tx := resolveTargetNat eps cp wx
        let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
        let eyu := stepFZPsNat rfX rfY tx ty n2tu ex ey q0
        Bool.rec
          (Option.casesOn (ih sdTl (prevTailNat pv)) none fun rest => some (.cons (nat_lit 0) (nat_lit 0) eyu rest))
          none (Nat.beq eyu (nat_lit 0)))
    (fun ch sh wx wy _ ih sd pv =>
      SideDeckNat.casesOn sd none fun q0 q1 q2 q3 sdTl =>
        let tx := resolveTargetNat eps cp wx
        let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
        let eyu := stepFLPsNat rfX rfY tx ty n2tu ex ey ch sh q0 q1 q2 q3
        Bool.rec
          (Option.casesOn (ih sdTl (prevTailNat pv)) none fun rest => some (.cons ch sh eyu rest))
          none (Nat.beq eyu (nat_lit 0)))
    (fun wy _ ih sd pv =>
      SideDeckNat.casesOn sd none fun q0 q1 q2 q3 sdTl =>
      PrevListNat.casesOn pv none fun pch psh peyu pvTl =>
        let ty := resolveTargetNat eps cp wy
        let eyu := stepSYPsNat rfY ty n2tu ey q0 q1 q2 q3 pch psh peyu
        Bool.rec
          (Option.casesOn (ih sdTl pvTl) none fun rest => some (.cons pch psh eyu rest))
          none (Nat.beq eyu (nat_lit 0)))
    (fun cnt wx wy _ ih sd pv =>
      let tx := resolveTargetNat eps cp wx
      let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
      Nat.rec ih (fzLoopPStep rfX rfY tx ty n2tu ex ey) cnt sd pv)
    (fun cnt ch sh wx wy _ ih sd pv =>
      let tx := resolveTargetNat eps cp wx
      let ty := Bool.rec (resolveTargetNat eps cp wy) tx (Nat.beq wx wy)
      Nat.rec ih (flLoopPStep rfX rfY tx ty n2tu ex ey ch sh) cnt sd pv)
    (fun cnt wy _ ih sd pv =>
      let ty := resolveTargetNat eps cp wy
      Nat.rec ih (syLoopPStep rfY ty n2tu ey) cnt sd pv)
    sides sdInit pvInit

structure ModeInfo where
  c2 : Int
  s2 : Int
  fn : Bool
  ex : ExcessEnvNat
  ey : ExcessEnvNat

def mkModeInfo (mode : Nat) (x y : HexRowJ) : ModeInfo :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Bool.rec
          ⟨uz19, uzns3, true, mkExcessEnvNat x.a5 x.b5 x.a3 x.b3 x.a1 x.b1, mkExcessEnvNat y.a5 y.b5 y.a3 y.b3 y.a1 y.b1⟩
          ⟨uz19, uzns3, false, mkExcessEnvNat x.a5 x.b5 x.a1 x.b1 x.a3 x.b3, mkExcessEnvNat y.a5 y.b5 y.a1 y.b1 y.a3 y.b3⟩
          (Nat.beq mode (nat_lit 10)))
        ⟨uz2_19, uz0, false, mkExcessEnvNat x.a0 x.b0 x.a2 x.b2 x.a4 x.b4, mkExcessEnvNat y.a0 y.b0 y.a2 y.b2 y.a4 y.b4⟩
        (Nat.beq mode (nat_lit 9)))
      (Bool.rec
        (Bool.rec
          ⟨uzn19, uzs3, true, mkExcessEnvNat x.a2 x.b2 x.a0 x.b0 x.a4 x.b4, mkExcessEnvNat y.a2 y.b2 y.a0 y.b0 y.a4 y.b4⟩
          ⟨uzn19, uzs3, false, mkExcessEnvNat x.a2 x.b2 x.a4 x.b4 x.a0 x.b0, mkExcessEnvNat y.a2 y.b2 y.a4 y.b4 y.a0 y.b0⟩
          (Nat.beq mode (nat_lit 7)))
        ⟨uzn19, uzns3, true, mkExcessEnvNat x.a4 x.b4 x.a2 x.b2 x.a0 x.b0, mkExcessEnvNat y.a4 y.b4 y.a2 y.b2 y.a0 y.b0⟩
        (Nat.beq mode (nat_lit 6)))
      (Nat.ble mode (nat_lit 8)))
    (Bool.rec
      (Bool.rec
        (Bool.rec
          ⟨uzn19, uzns3, false, mkExcessEnvNat x.a4 x.b4 x.a0 x.b0 x.a2 x.b2, mkExcessEnvNat y.a4 y.b4 y.a0 y.b0 y.a2 y.b2⟩
          ⟨uz19, uzs3, true, mkExcessEnvNat x.a1 x.b1 x.a5 x.b5 x.a3 x.b3, mkExcessEnvNat y.a1 y.b1 y.a5 y.b5 y.a3 y.b3⟩
          (Nat.beq mode (nat_lit 4)))
        ⟨uzn2_19, uz0, false, mkExcessEnvNat x.a3 x.b3 x.a5 x.b5 x.a1 x.b1, mkExcessEnvNat y.a3 y.b3 y.a5 y.b5 y.a1 y.b1⟩
        (Nat.beq mode (nat_lit 3)))
      (Bool.rec
        (Bool.rec
          ⟨uz2_19, uz0, true, mkExcessEnvNat x.a0 x.b0 x.a4 x.b4 x.a2 x.b2, mkExcessEnvNat y.a0 y.b0 y.a4 y.b4 y.a2 y.b2⟩
          ⟨uzn2_19, uz0, true, mkExcessEnvNat x.a3 x.b3 x.a1 x.b1 x.a5 x.b5, mkExcessEnvNat y.a3 y.b3 y.a1 y.b1 y.a5 y.b5⟩
          (Nat.beq mode (nat_lit 1)))
        ⟨uz19, uzs3, false, mkExcessEnvNat x.a1 x.b1 x.a3 x.b3 x.a5 x.b5, mkExcessEnvNat y.a1 y.b1 y.a3 y.b3 y.a5 y.b5⟩
        (Nat.beq mode (nat_lit 0)))
      (Nat.ble mode (nat_lit 2)))
    (Nat.ble mode (nat_lit 5))

structure PrevCellNat where
  mode : Nat
  rf : RotFrameNat
  ps : PrevListNat

def evalCellBoolNat (eps : EndPtsNat) (cp : Pool32 ConeValNat) (sd : SideDeckNat)
    (rtX : RotTickNat) (rfY : RotFrameNat) (n2tu : Nat) (mi : ModeInfo)
    (mode : Nat) (sides : JSide) (prev : Option PrevCellNat) : Bool :=
  Option.casesOn prev
    (verifyJSideBoolNoPv eps cp (mkRotFrameNat rtX mi.c2 mi.s2 mi.fn) rfY n2tu mi.ex mi.ey sides sd)
    (fun pc =>
      Bool.rec
        (verifyJSideBoolNoPv eps cp (mkRotFrameNat rtX mi.c2 mi.s2 mi.fn) rfY n2tu mi.ex mi.ey sides sd)
        (verifyJSideBoolNat eps cp pc.rf rfY n2tu mi.ex mi.ey sides sd pc.ps)
        (Nat.beq pc.mode mode))

def evalCellPsNat (eps : EndPtsNat) (cp : Pool32 ConeValNat) (sd : SideDeckNat)
    (rtX : RotTickNat) (rfY : RotFrameNat) (n2tu : Nat) (mi : ModeInfo)
    (mode : Nat) (sides : JSide) (prev : Option PrevCellNat) : Option PrevListNat :=
  Option.casesOn prev
    (verifyJSidePsNat eps cp (mkRotFrameNat rtX mi.c2 mi.s2 mi.fn) rfY n2tu mi.ex mi.ey sides sd .nil)
    (fun pc =>
      Bool.rec
        (verifyJSidePsNat eps cp (mkRotFrameNat rtX mi.c2 mi.s2 mi.fn) rfY n2tu mi.ex mi.ey sides sd .nil)
        (verifyJSidePsNat eps cp pc.rf rfY n2tu mi.ex mi.ey sides sd pc.ps)
        (Nat.beq pc.mode mode))

def cellLastNrStep (eps : EndPtsNat) (cp : Pool32 ConeValNat) (startPos : Bool)
    (y : Int) (w0 w1 w2 w3 w4 w5 : Nat) (x : Int) (_ : RotTickNat) (hrX : HexRowJ) (_ : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (let dx := isubJ y x
       let rtY := mkRotTickNat y
       Option.casesOn (evalHexRowOptNat eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
         Bool.rec false
           (let tol := cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2
            Bool.rec (iltJ (imaxJ (mismHiJ hrX) (mismHiJ hrY)) (inegJ tol)) true
              (iltJ tol (iminJ (mismLoJ hrX) (mismLoJ hrY))))
           (Bool.rec (iltJ uz0 (mismLoJ hrY)) (iltJ (mismHiJ hrY) uz0) startPos))
      (checkTickJ y))
    false (ileJ y x)

def cellLastPlStep (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat) (startPos : Bool)
    (y : Int) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : JSide)
    (x : Int) (rtX : RotTickNat) (hrX : HexRowJ) (prev : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (let dx := isubJ y x
       let rtY := mkRotTickNat y
       Option.casesOn (evalHexRowOptNat eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
         Bool.rec false
           (let mi := mkModeInfo mode hrX hrY
            let rfY := mkRotFrameNat rtY mi.c2 mi.s2 mi.fn
            let n2tu := intToBiased (inegJ (imulJ uz2 (cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2))) B14_2
            Bool.rec false
              (evalCellBoolNat eps cp sd rtX rfY n2tu mi mode sides prev)
              (checkN2tNat n2tu))
           (Bool.rec (iltJ uz0 (mismLoJ hrY)) (iltJ (mismHiJ hrY) uz0) startPos))
      (bandJ (checkTickJ y) (Nat.ble mode (nat_lit 11))))
    false (ileJ y x)

def cellNrStep (eps : EndPtsNat) (cp : Pool32 ConeValNat)
    (y : Int) (w0 w1 w2 w3 w4 w5 : Nat) (_ : JCell)
    (ih : Int → RotTickNat → HexRowJ → Option PrevCellNat → Bool)
    (x : Int) (_ : RotTickNat) (hrX : HexRowJ) (_ : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (let dx := isubJ y x
       let rtY := mkRotTickNat y
       Option.casesOn (evalHexRowOptNat eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
         let tol := cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2
         Bool.rec false (ih y rtY hrY none)
           (Bool.rec (iltJ (imaxJ (mismHiJ hrX) (mismHiJ hrY)) (inegJ tol)) true
             (iltJ tol (iminJ (mismLoJ hrX) (mismLoJ hrY)))))
      (checkTickJ y))
    false (ileJ y x)

def jcellNextUsesPrev (mode : Nat) (c : JCell) : Bool :=
  JCell.casesOn c
    (fun _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ m2 _ => Nat.beq mode m2)
    (fun _ _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ m2 _ _ => Nat.beq mode m2)
    (fun _ _ _ _ _ _ _ m2 _ _ => Nat.beq mode m2)

def cellPlBStep (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat)
    (y : Int) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : JSide) (rest : JCell)
    (ih : Int → RotTickNat → HexRowJ → Option PrevCellNat → Bool)
    (x : Int) (rtX : RotTickNat) (hrX : HexRowJ) (prev : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (let dx := isubJ y x
       let rtY := mkRotTickNat y
       Option.casesOn (evalHexRowOptNat eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
         let mi := mkModeInfo mode hrX hrY
         let rfY := mkRotFrameNat rtY mi.c2 mi.s2 mi.fn
         let n2tu := intToBiased (inegJ (imulJ uz2 (cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2))) B14_2
         Bool.rec false
           (Bool.rec false (ih y rtY hrY none)
             (evalCellBoolNat eps cp sd rtX rfY n2tu mi mode sides prev))
           (checkN2tNat n2tu))
      (bandJ (checkTickJ y) (bandJ (Nat.ble mode (nat_lit 11)) (Bool.rec true false (jcellNextUsesPrev mode rest)))))
    false (ileJ y x)

def cellPlPStep (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat)
    (y : Int) (w0 w1 w2 w3 w4 w5 mode : Nat) (sides : JSide) (rest : JCell)
    (ih : Int → RotTickNat → HexRowJ → Option PrevCellNat → Bool)
    (x : Int) (rtX : RotTickNat) (hrX : HexRowJ) (prev : Option PrevCellNat) : Bool :=
  Bool.rec
    (Bool.rec false
      (let dx := isubJ y x
       let rtY := mkRotTickNat y
       Option.casesOn (evalHexRowOptNat eps cp rtY w0 w1 w2 w3 w4 w5) false fun hrY =>
         let mi := mkModeInfo mode hrX hrY
         let rfY := mkRotFrameNat rtY mi.c2 mi.s2 mi.fn
         let n2tu := intToBiased (inegJ (imulJ uz2 (cdivPosZJ (imulJ uzS (imulJ dx dx)) uzT2))) B14_2
         Bool.rec false
           (Option.casesOn (evalCellPsNat eps cp sd rtX rfY n2tu mi mode sides prev)
             false (fun psOut => ih y rtY hrY (some ⟨mode, rfY, psOut⟩)))
           (checkN2tNat n2tu))
      (bandJ (checkTickJ y) (bandJ (Nat.ble mode (nat_lit 11)) (jcellNextUsesPrev mode rest))))
    false (ileJ y x)

def verifyJCellNat (eps : EndPtsNat) (sd : SideDeckNat) (cp : Pool32 ConeValNat) (startPos : Bool)
    (cells : JCell) (xInit : Int) (rtXInit : RotTickNat) (hrXInit : HexRowJ) : Bool :=
  JCell.rec
    (cellLastNrStep eps cp startPos)
    (cellLastPlStep eps sd cp startPos)
    (cellNrStep eps cp)
    (cellPlBStep eps sd cp)
    (cellPlPStep eps sd cp)
    cells xInit rtXInit hrXInit none

def projEPSigned (ep : SegEPNat) (ux uy : Int) : Int :=
  let d1 := iaddJ (imulJ ep.p0 ux) (imulJ ep.p1 uy)
  let d2 := iaddJ (imulJ ep.q0 ux) (imulJ ep.q1 uy)
  iaddJ (imaxJ d1 d2) (.ofNat (Nat.mul (nat_lit 3) (Nat.add (natAbsJ ux) (natAbsJ uy))))

def buildJSrcNat (eps : EndPtsNat) (bp : BasePool128) (act : Pool32 PlaneJ)
    (srcs : JSrc) : Option (Pool32 PlaneJ) :=
  JSrc.rec
    (fun _ acc => some acc)
    (fun bIdx _ ih idx acc =>
      Bool.rec
        (Option.casesOn (basePoolGet bp bIdx) none fun pl =>
          ih (Nat.add idx (nat_lit 1)) (pool32Set acc idx pl))
        none (Nat.ble (nat_lit 4095) idx))
    (fun aIdx _ ih idx acc =>
      Bool.rec
        (Option.casesOn (pool32Get act aIdx) none fun pl =>
          ih (Nat.add idx (nat_lit 1)) (pool32Set acc idx pl))
        none (Nat.ble (nat_lit 4095) idx))
    (fun m ux uy N _ ih idx acc =>
      Bool.rec
        (let okNorm := Bool.rec false (ileJ (iaddJ (imulJ ux ux) (imulJ uy uy)) (imulJ N N)) (ileJ uz0 N)
         Bool.rec none
           (let h := iaddJ (imulJ N uzS) (projEPSigned (epsGetNat eps m) ux uy)
            ih (Nat.add idx (nat_lit 1)) (pool32Set acc idx ⟨ux, uy, h⟩))
           okNorm)
        none (Nat.ble (nat_lit 4095) idx))
    srcs (nat_lit 0) pool32Empty

def buildJConeNat (sp : Pool32 PlaneJ) (cones : JCone) : Option (Pool32 ConeValNat) :=
  JCone.rec
    (fun _ acc => some acc)
    (fun ia ib _ ih idx acc =>
      Bool.rec
        (Option.casesOn (pool32Get sp ia) none fun pa =>
         Option.casesOn (pool32Get sp ib) none fun pb =>
           let d := isubJ (imulJ pa.ux pb.uy) (imulJ pa.uy pb.ux)
           let okC := bandJ (iltJ uz0 d) (bandJ (checkConePlaneJ pa) (checkConePlaneJ pb))
           Bool.rec none
             (let dzSNat := Nat.mul (natAbsJ d) S10
              ih (Nat.add idx (nat_lit 1)) (pool32Set acc idx (mkConeValNat pa pb dzSNat)))
             okC)
        none (Nat.ble (nat_lit 4095) idx))
    cones (nat_lit 0) pool32Empty

def withModeSpecJ {α : Type} (mode : Nat) (k : Int → Int → Bool → α) : α :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Bool.rec (k uz19 uzns3 true) (k uz19 uzns3 false) (Nat.beq mode (nat_lit 10)))
        (k uz2_19 uz0 false) (Nat.beq mode (nat_lit 9)))
      (Bool.rec
        (Bool.rec (k uzn19 uzs3 true) (k uzn19 uzs3 false) (Nat.beq mode (nat_lit 7)))
        (k uzn19 uzns3 true) (Nat.beq mode (nat_lit 6)))
      (Nat.ble mode (nat_lit 8)))
    (Bool.rec
      (Bool.rec
        (Bool.rec (k uzn19 uzns3 false) (k uz19 uzs3 true) (Nat.beq mode (nat_lit 4)))
        (k uzn2_19 uz0 false) (Nat.beq mode (nat_lit 3)))
      (Bool.rec
        (Bool.rec (k uz2_19 uz0 true) (k uzn2_19 uz0 true) (Nat.beq mode (nat_lit 1)))
        (k uz19 uzs3 false) (Nat.beq mode (nat_lit 0)))
      (Nat.ble mode (nat_lit 2)))
    (Nat.ble mode (nat_lit 5))

def verifyJWitNat (eps : EndPtsNat) (cp : Pool32 ConeValNat) (rf0 : RotFrameNat)
    (wits : JWit) (sdInit : SideDeckNat) : Bool :=
  JWit.rec
    (fun sd => SideDeckNat.casesOn sd true (fun _ _ _ _ _ => false))
    (fun wId _ ih sd =>
      SideDeckNat.casesOn sd false fun q0 _ _ _ sdTl =>
        Bool.rec false (ih sdTl) (Nat.ble (evalRotTargetNat rf0 (resolveTargetNat eps cp wId) q0.qxu q0.qyu q0.qsum32) q0.offLou))
    wits sdInit

def verifyJLeafNat (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128) (act : Pool32 PlaneJ)
    (b : BoxJ) (lf : JLeaf) : Bool :=
  let eps := mkEndPtsNat segs b
  Bool.rec false
    (JLeaf.casesOn lf
      (fun srcs cones mode wits =>
        Bool.rec false
          (Option.casesOn (buildJSrcNat eps bp act srcs) false fun sp =>
           Option.casesOn (buildJConeNat sp cones) false fun cp =>
           withModeSpecJ mode fun c2 s2 fn =>
             verifyJWitNat eps cp (mkRotFrameNat (mkRotTickNat uz0) c2 s2 fn) wits sd)
          (Nat.ble mode (nat_lit 11)))
      (fun srcs cones ts spFlag w0 w1 w2 w3 w4 w5 cells =>
        Bool.rec false
          (Option.casesOn (buildJSrcNat eps bp act srcs) false fun sp =>
           Option.casesOn (buildJConeNat sp cones) false fun cp =>
           let rtS := mkRotTickNat ts
           Option.casesOn (evalHexRowOptNat eps cp rtS w0 w1 w2 w3 w4 w5) false fun hrS =>
             Bool.rec false
               (verifyJCellNat eps sd cp spFlag cells ts rtS hrS)
               (Bool.rec (iltJ (mismHiJ hrS) uz0) (iltJ uz0 (mismLoJ hrS)) spFlag))
          (checkTickJ ts)))
    (checkEndPtsNat eps)

def applyAxisJ (b : BoxJ) (i : Nat) (e A : Int) : Option BoxJ :=
  let bi := boxGetJ b i
  Bool.rec
    (Bool.rec
      (Bool.rec none (some b) (ileJ uz0 A))
      (let nlo := imaxJ bi.lo (fdivUJ A e)
       Bool.rec none (some (boxSetJ b i nlo bi.hi)) (ileJ nlo bi.hi))
      (iltJ e uz0))
    (let nhi := iminJ bi.hi (cdivUJ A e)
     Bool.rec none (some (boxSetJ b i bi.lo nhi)) (ileJ bi.lo nhi))
    (iltJ uz0 e)

def applyRuleJ (b : BoxJ) (i j : Nat) (e f c : Int) : Option BoxJ :=
  let bj := boxGetJ b j
  let A := isubJ c (imulJ f (Bool.rec bj.hi bj.lo (ileJ uz0 f)))
  Option.casesOn (applyAxisJ b i e A) none fun b1 =>
    let bi' := boxGetJ b1 i
    let B := isubJ c (imulJ e (Bool.rec bi'.hi bi'.lo (ileJ uz0 e)))
    applyAxisJ b1 j f B

def applySymRuleJ (b : BoxJ) : Option BoxJ :=
  applyRuleJ b (nat_lit 3) (nat_lit 0) uz1 uzn1 uz0

def contractJRule (segs : SegsJ) (bp : BasePool128) (act : Pool32 PlaneJ)
    (rules : JRule) (obInit : Option BoxJ) : Option BoxJ :=
  JRule.rec
    (fun ob => ob)
    (fun idx m _ ih ob =>
      Option.casesOn ob none fun b =>
      Option.casesOn (basePoolGet bp idx) (ih (some b)) fun pl =>
        let sm := segsGetJ segs m
        let e := iaddJ (imulJ pl.ux sm.dx) (imulJ pl.uy sm.dy)
        let absSum := .ofNat (Nat.mul (nat_lit 2) (Nat.add (natAbsJ pl.ux) (natAbsJ pl.uy)))
        let c := imulJ (iaddJ (isubJ (isubJ pl.h (imulJ sm.x pl.ux)) (imulJ sm.y pl.uy)) absSum) uzS
        ih (applyRuleJ b sm.v sm.v e uz0 c))
    (fun idx m _ ih ob =>
      Option.casesOn ob none fun b =>
      Option.casesOn (pool32Get act idx) (ih (some b)) fun pl =>
        let sm := segsGetJ segs m
        let e := iaddJ (imulJ pl.ux sm.dx) (imulJ pl.uy sm.dy)
        let absSum := .ofNat (Nat.mul (nat_lit 2) (Nat.add (natAbsJ pl.ux) (natAbsJ pl.uy)))
        let c := imulJ (iaddJ (isubJ (isubJ pl.h (imulJ sm.x pl.ux)) (imulJ sm.y pl.uy)) absSum) uzS
        ih (applyRuleJ b sm.v sm.v e uz0 c))
    (fun m k ux uy N _ ih ob =>
      Option.casesOn ob none fun b =>
        let okNorm := Bool.rec false (ileJ (iaddJ (imulJ ux ux) (imulJ uy uy)) (imulJ N N)) (ileJ uz0 N)
        Bool.rec (ih (some b))
          (let sm := segsGetJ segs m
           let sk := segsGetJ segs k
           let e := iaddJ (imulJ ux sm.dx) (imulJ uy sm.dy)
           let f := isubJ (inegJ (imulJ ux sk.dx)) (imulJ uy sk.dy)
           let abs4 := .ofNat (Nat.mul (nat_lit 4) (Nat.add (natAbsJ ux) (natAbsJ uy)))
           let c := imulJ (iaddJ (isubJ (isubJ (imulJ uzS N) (imulJ ux (isubJ sm.x sk.x)))
                         (imulJ uy (isubJ sm.y sk.y))) abs4) uzS
           ih (applyRuleJ b sm.v sk.v e f c))
          okNorm)
    rules obInit

def evalContractJ (useSym : Bool) (segs : SegsJ) (bp : BasePool128) (act : Pool32 PlaneJ)
    (b : BoxJ) (rules : JRule) : Option BoxJ :=
  let ob0 := Bool.rec (some b) (applySymRuleJ b) useSym
  Option.casesOn (contractJRule segs bp act rules ob0) none fun b2 =>
    Bool.rec (some b2) (applySymRuleJ b2) useSym

def nodeEmStep (useSym : Bool) (segs : SegsJ) (bp : BasePool128)
    (rules : JRule) (b : BoxJ) (act : Pool32 PlaneJ) (_ : Nat) : Bool :=
  Option.casesOn (evalContractJ useSym segs bp act b rules) true (fun _ => false)

def nodeLfStep (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (rules : JRule) (lf : JLeaf) (b : BoxJ) (act : Pool32 PlaneJ) (_ : Nat) : Bool :=
  Option.casesOn (evalContractJ useSym segs bp act b rules) false fun b' =>
    verifyJLeafNat segs sd bp act b' lf

def nodeSvStep (useSym : Bool) (segs : SegsJ) (bp : BasePool128)
    (rules : JRule) (j : Nat) (_ _ : JNode)
    (ihL ihR : BoxJ → Pool32 PlaneJ → Nat → Bool)
    (b : BoxJ) (act : Pool32 PlaneJ) (actLen : Nat) : Bool :=
  Option.casesOn (evalContractJ useSym segs bp act b rules) false fun b' =>
    let iv := boxGetJ b' j
    let mid := fdivPosZJ (iaddJ iv.lo iv.hi) uz2
    Bool.rec false
      (Bool.rec false
        (ihR (boxSetJ b' j mid iv.hi) act actLen)
        (ihL (boxSetJ b' j iv.lo mid) act actLen))
      (Bool.rec false (iltJ mid iv.hi) (iltJ iv.lo mid))

def nodeSpStep (useSym : Bool) (segs : SegsJ) (bp : BasePool128)
    (rules : JRule) (ux uy N M : Int) (_ _ : JNode)
    (ihL ihR : BoxJ → Pool32 PlaneJ → Nat → Bool)
    (b : BoxJ) (act : Pool32 PlaneJ) (actLen : Nat) : Bool :=
  Option.casesOn (evalContractJ useSym segs bp act b rules) false fun b' =>
    let lim := imulJ uzS N
    let okPl := Bool.rec false
      (Bool.rec false
        (Bool.rec false
          (Bool.rec false (iltJ M lim) (iltJ uz0 M))
          (ileJ (iaddJ (imulJ ux ux) (imulJ uy uy)) (imulJ N N)))
        (ileJ uz0 N))
      (Nat.ble actLen (nat_lit 4000))
    Bool.rec false
      (let nextLen := Nat.add actLen (nat_lit 1)
       Bool.rec false
         (ihR b' (pool32Set act actLen ⟨inegJ ux, inegJ uy, isubJ lim M⟩) nextLen)
         (ihL b' (pool32Set act actLen ⟨ux, uy, M⟩) nextLen))
      okPl

def verifyJNode (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (node : JNode) (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat) : Bool :=
  JNode.rec
    (nodeEmStep useSym segs bp)
    (nodeLfStep useSym segs sd bp)
    (nodeSvStep useSym segs bp)
    (nodeSpStep useSym segs bp)
    node bInit actInit actLenInit

/-! ## Byte-Aligned 256-Bit Hex-Word Cursor (`BCur`), `decodePlaneDict`, and RPN `decodeJNode` -/

structure BCur where
  rem : Nat
  w : Nat
  ws : List Nat

def initBCur (ws : List Nat) : BCur :=
  List.casesOn ws ⟨nat_lit 0, nat_lit 0, []⟩ fun w tl => ⟨nat_lit 32, w, tl⟩

@[inline] def ensureCur (c : BCur) (k : Nat) : BCur :=
  Bool.rec
    (List.casesOn c.ws ⟨nat_lit 0, nat_lit 0, []⟩ fun w' tl => ⟨nat_lit 32, w', tl⟩)
    c
    (Nat.ble k c.rem)

structure U8Res where
  v : Nat
  c : BCur

structure IntRes where
  v : Int
  c : BCur

@[inline] def rU8 (c : BCur) : U8Res :=
  let c1 := ensureCur c (nat_lit 1)
  ⟨Nat.mod c1.w (nat_lit 256), ⟨Nat.sub c1.rem (nat_lit 1), Nat.div c1.w (nat_lit 256), c1.ws⟩⟩

@[inline] def rU16 (c : BCur) : U8Res :=
  let c1 := ensureCur c (nat_lit 2)
  ⟨Nat.mod c1.w (nat_lit 65536), ⟨Nat.sub c1.rem (nat_lit 2), Nat.div c1.w (nat_lit 65536), c1.ws⟩⟩

@[inline] def rI16 (c : BCur) : IntRes :=
  let r := rU16 c
  ⟨biasedToInt r.v (nat_lit 32768), r.c⟩

@[inline] def rI40 (c : BCur) : IntRes :=
  let c1 := ensureCur c (nat_lit 5)
  let u := Nat.mod c1.w (nat_lit 1099511627776)
  ⟨biasedToInt u (nat_lit 549755813888),
   ⟨Nat.sub c1.rem (nat_lit 5), Nat.div c1.w (nat_lit 1099511627776), c1.ws⟩⟩

@[inline] def rI72 (c : BCur) : IntRes :=
  let c1 := ensureCur c (nat_lit 9)
  let u := Nat.mod c1.w (nat_lit 4722366482869645213696)
  ⟨biasedToInt u (nat_lit 2361183241434822606848),
   ⟨Nat.sub c1.rem (nat_lit 9), Nat.div c1.w (nat_lit 4722366482869645213696), c1.ws⟩⟩

def dictLookupPlane (dict : PTreeJ PlaneJ) (idx : Nat) : PlaneJ :=
  Option.casesOn (ptreeFind14J dict idx) ⟨uz0, uz0, uz0⟩ (fun p => p)

def strictBCurJ {α : Type} (c : BCur) (k : BCur → α) : α :=
  strictNatJ c.rem fun rem' =>
    strictNatJ c.w fun w' =>
      List.casesOn c.ws (k ⟨rem', w', []⟩) (fun hd tl => k ⟨rem', w', hd :: tl⟩)

def strictPlaneJ {α : Type} (p : PlaneJ) (k : PlaneJ → α) : α :=
  strictIntJ p.ux fun ux' =>
    strictIntJ p.uy fun uy' =>
      strictIntJ p.h fun h' => k ⟨ux', uy', h'⟩

def ptreeInsStrictStep {α : Type} (v : α) (_ : Nat) (ih : PTreeJ α → Nat → PTreeJ α) (t : PTreeJ α) (n : Nat) : PTreeJ α :=
  PTreeJ.casesOn t
    (Bool.rec
      (Bool.rec
        (PTreeJ.casesOn (ih .empty (Nat.div n (nat_lit 2)))
          (.node none .empty .empty) (fun cv cl cr => .node none .empty (.node cv cl cr)))
        (PTreeJ.casesOn (ih .empty (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1)))
          (.node none .empty .empty) (fun cv cl cr => .node none (.node cv cl cr) .empty))
        (Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)))
      (.node (some v) .empty .empty) (Nat.beq n (nat_lit 0)))
    (fun cur l r =>
      Bool.rec
        (Bool.rec
          (PTreeJ.casesOn (ih r (Nat.div n (nat_lit 2)))
            (.node cur l .empty) (fun cv cl cr => .node cur l (.node cv cl cr)))
          (PTreeJ.casesOn (ih l (Nat.sub (Nat.div n (nat_lit 2)) (nat_lit 1)))
            (.node cur .empty r) (fun cv cl cr => .node cur (.node cv cl cr) r))
          (Nat.beq (Nat.mod n (nat_lit 2)) (nat_lit 0)))
        (.node (some v) l r) (Nat.beq n (nat_lit 0)))

def ptreeIns14StrictJ {α : Type} (t : PTreeJ α) (n : Nat) (v : α) : PTreeJ α :=
  Nat.rec (fun t' _ => t') (ptreeInsStrictStep v) (nat_lit 14) t n

structure DictAcc where
  idx : Nat
  t : PTreeJ PlaneJ
  c : BCur

def decodeDictStep (_ : Nat) (ih : DictAcc → DictAcc) (st : DictAcc) : DictAcc :=
  let rx := rI40 st.c
  let ry := rI40 rx.c
  let rN := rI40 ry.c
  strictNatJ (Nat.add st.idx (nat_lit 1)) fun idx' =>
    strictPlaneJ ⟨rx.v, ry.v, rN.v⟩ fun pl' =>
      strictBCurJ rN.c fun c' =>
        PTreeJ.casesOn (ptreeIns14StrictJ st.t st.idx pl')
          (ih ⟨idx', .empty, c'⟩)
          (fun cv cl cr => ih ⟨idx', .node cv cl cr, c'⟩)

def decodePlaneDict (ws : List Nat) : PTreeJ PlaneJ :=
  let c0 := initBCur ws
  let rCnt := rU16 c0
  strictBCurJ rCnt.c fun c1 =>
    (Nat.rec (motive := fun _ => DictAcc → DictAcc) (fun st => st) decodeDictStep rCnt.v ⟨nat_lit 0, .empty, c1⟩).t

structure RuleRes where
  v : JRule
  c : BCur

def decodeRuleStep (dict : PTreeJ PlaneJ) (_ : Nat) (ih : RuleRes → RuleRes) (st : RuleRes) : RuleRes :=
  let rt := rU8 st.c
  let t := rt.v
  Bool.rec
    (Bool.rec
      (let m := Nat.sub t (nat_lit 72)
       let ri := rU8 rt.c
       ih ⟨.ac ri.v m st.v, ri.c⟩)
      (let m := Nat.sub t (nat_lit 64)
       let ri := rU8 rt.c
       ih ⟨.bs ri.v m st.v, ri.c⟩)
      (Nat.ble t (nat_lit 71)))
    (let m := Nat.div t (nat_lit 8)
     let k := Nat.mod t (nat_lit 8)
     let rd := rU16 rt.c
     let pl := dictLookupPlane dict rd.v
     ih ⟨.dm m k pl.ux pl.uy pl.h st.v, rd.c⟩)
    (Nat.ble t (nat_lit 63))

def decodeJRule (dict : PTreeJ PlaneJ) (c : BCur) : RuleRes :=
  let rLen := rU8 c
  Nat.rec (fun st => st) (decodeRuleStep dict) rLen.v ⟨.nil, rLen.c⟩

structure SrcRes where
  v : JSrc
  c : BCur

def decodeSrcStep (dict : PTreeJ PlaneJ) (_ : Nat) (ih : SrcRes → SrcRes) (st : SrcRes) : SrcRes :=
  let rt := rU8 st.c
  let t := rt.v
  Bool.rec
    (Bool.rec
      (let m := Nat.sub t (nat_lit 160)
       let rd := rU16 rt.c
       let pl := dictLookupPlane dict rd.v
       ih ⟨.dk m pl.ux pl.uy pl.h st.v, rd.c⟩)
      (ih ⟨.ac (Nat.sub t (nat_lit 128)) st.v, rt.c⟩)
      (Nat.ble t (nat_lit 159)))
    (ih ⟨.bs t st.v, rt.c⟩)
    (Nat.ble t (nat_lit 127))

def decodeJSrc (dict : PTreeJ PlaneJ) (c : BCur) : SrcRes :=
  let rLen := rU8 c
  Nat.rec (fun st => st) (decodeSrcStep dict) rLen.v ⟨.nil, rLen.c⟩

structure ConeRes where
  v : JCone
  c : BCur

def decodeConeStep (_ : Nat) (ih : ConeRes → ConeRes) (st : ConeRes) : ConeRes :=
  let ra := rU8 st.c
  let rb := rU8 ra.c
  ih ⟨.mk ra.v rb.v st.v, rb.c⟩

def decodeJCone (c : BCur) : ConeRes :=
  let rLen := rU8 c
  Nat.rec (fun st => st) decodeConeStep rLen.v ⟨.nil, rLen.c⟩

structure WitRes where
  v : JWit
  c : BCur

def decodeWitStep (_ : Nat) (ih : WitRes → WitRes) (st : WitRes) : WitRes :=
  let rw := rU8 st.c
  ih ⟨.mk rw.v st.v, rw.c⟩

def decodeJWit (c : BCur) : WitRes :=
  let rLen := rU8 c
  Nat.rec (fun st => st) decodeWitStep rLen.v ⟨.nil, rLen.c⟩

structure SideRes where
  v : JSide
  c : BCur

def decodeSideStep (_ : Nat) (ih : SideRes → SideRes) (st : SideRes) : SideRes :=
  let rt := rU8 st.c
  let t := rt.v
  Bool.rec
    (Bool.rec
      (let cs := Nat.sub t (nat_lit 192)
       let ch := Nat.div cs (nat_lit 4)
       let sh := Nat.mod cs (nat_lit 4)
       let rwx := rU8 rt.c
       let rwy := rU8 rwx.c
       let rcnt := rU8 rwy.c
       ih ⟨.fl rcnt.v ch sh rwx.v rwy.v st.v, rcnt.c⟩)
      (let cs := Nat.sub t (nat_lit 128)
       let ch := Nat.div cs (nat_lit 4)
       let sh := Nat.mod cs (nat_lit 4)
       let rwx := rU8 rt.c
       let rwy := rU8 rwx.c
       ih ⟨.fl1 ch sh rwx.v rwy.v st.v, rwy.c⟩)
      (Nat.ble t (nat_lit 191)))
    (Bool.rec
      (Bool.rec
        (let wx := Nat.sub t (nat_lit 96)
         let rwy := rU8 rt.c
         let rcnt := rU8 rwy.c
         ih ⟨.fz rcnt.v wx rwy.v st.v, rcnt.c⟩)
        (let wx := Nat.sub t (nat_lit 64)
         let rwy := rU8 rt.c
         ih ⟨.fz1 wx rwy.v st.v, rwy.c⟩)
        (Nat.ble t (nat_lit 95)))
      (Bool.rec
        (let wy := Nat.sub t (nat_lit 32)
         let rcnt := rU8 rt.c
         ih ⟨.sy rcnt.v wy st.v, rcnt.c⟩)
        (ih ⟨.sy1 t st.v, rt.c⟩)
        (Nat.ble t (nat_lit 31)))
      (Nat.ble t (nat_lit 63)))
    (Nat.ble t (nat_lit 127))

def decodeJSide (c : BCur) : SideRes :=
  let rLen := rU8 c
  Nat.rec (fun st => st) decodeSideStep rLen.v ⟨.nil, rLen.c⟩

structure CellRes where
  v : JCell
  c : BCur

def decodeLastCell (c : BCur) : CellRes :=
  let rt := rU8 c
  let ry := rI16 rt.c
  let rw0 := rU8 ry.c; let rw1 := rU8 rw0.c; let rw2 := rU8 rw1.c
  let rw3 := rU8 rw2.c; let rw4 := rU8 rw3.c; let rw5 := rU8 rw4.c
  Bool.rec
    (let mode := Nat.sub rt.v (nat_lit 1)
     let rs := decodeJSide rw5.c
     strictIntJ ry.v fun y' =>
       strictNatJ mode fun m' =>
         strictBCurJ rs.c fun c' =>
           ⟨.lastPl y' rw0.v rw1.v rw2.v rw3.v rw4.v rw5.v m' rs.v, c'⟩)
    (strictIntJ ry.v fun y' =>
       strictBCurJ rw5.c fun c' =>
         ⟨.lastNr y' rw0.v rw1.v rw2.v rw3.v rw4.v rw5.v, c'⟩)
    (Nat.beq rt.v (nat_lit 0))

def decodeCellStep (_ : Nat) (ih : CellRes → CellRes) (st : CellRes) : CellRes :=
  let rt := rU8 st.c
  let ry := rI16 rt.c
  let rw0 := rU8 ry.c; let rw1 := rU8 rw0.c; let rw2 := rU8 rw1.c
  let rw3 := rU8 rw2.c; let rw4 := rU8 rw3.c; let rw5 := rU8 rw4.c
  Bool.rec
    (let rs := decodeJSide rw5.c
     strictIntJ ry.v fun y' =>
       strictBCurJ rs.c fun c' =>
         Bool.rec
           (strictNatJ (Nat.sub rt.v (nat_lit 17)) fun mode =>
              ih ⟨.plP y' rw0.v rw1.v rw2.v rw3.v rw4.v rw5.v mode rs.v st.v, c'⟩)
           (strictNatJ (Nat.sub rt.v (nat_lit 1)) fun mode =>
              ih ⟨.plB y' rw0.v rw1.v rw2.v rw3.v rw4.v rw5.v mode rs.v st.v, c'⟩)
           (Nat.ble rt.v (nat_lit 16)))
    (strictIntJ ry.v fun y' =>
       strictBCurJ rw5.c fun c' =>
         ih ⟨.nr y' rw0.v rw1.v rw2.v rw3.v rw4.v rw5.v st.v, c'⟩)
    (Nat.beq rt.v (nat_lit 0))

def decodeJCell (c : BCur) : CellRes :=
  let rCnt := rU16 c
  let rLast := decodeLastCell rCnt.c
  Nat.rec (fun st => st) decodeCellStep (Nat.sub rCnt.v (nat_lit 1)) rLast

structure LeafRes where
  v : JLeaf
  c : BCur

def decodeJLeaf (dict : PTreeJ PlaneJ) (c : BCur) : LeafRes :=
  let rKind := rU8 c
  let rSrc := decodeJSrc dict rKind.c
  let rCone := decodeJCone rSrc.c
  Bool.rec
    (let rts := rI16 rCone.c
     let rw0 := rU8 rts.c; let rw1 := rU8 rw0.c; let rw2 := rU8 rw1.c
     let rw3 := rU8 rw2.c; let rw4 := rU8 rw3.c; let rw5 := rU8 rw4.c
     let rCell := decodeJCell rw5.c
     let spFlag := Nat.beq rKind.v (nat_lit 2)
     strictIntJ rts.v fun ts' =>
       strictBCurJ rCell.c fun c' =>
         ⟨.br rSrc.v rCone.v ts' spFlag rw0.v rw1.v rw2.v rw3.v rw4.v rw5.v rCell.v, c'⟩)
    (let rm := rU8 rCone.c
     let rw := decodeJWit rm.c
     strictNatJ rm.v fun m' =>
       strictBCurJ rw.c fun c' =>
         ⟨.fx rSrc.v rCone.v m' rw.v, c'⟩)
    (Nat.beq rKind.v (nat_lit 0))

structure NodeStk where
  stk : List JNode
  c : BCur

def pop2PushStrict {α : Type} (stk : List JNode) (mk : JNode → JNode → JNode) (k : List JNode → α) : α :=
  List.casesOn stk (k [mk (.em .nil) (.em .nil)]) fun r tl1 =>
    List.casesOn tl1 (k [mk (.em .nil) r]) fun l tl2 =>
      k (mk l r :: tl2)

def decodeNodeStep (dict : PTreeJ PlaneJ) (_ : Nat) (ih : NodeStk → NodeStk) (st : NodeStk) : NodeStk :=
  let rt := rU8 st.c
  let t := rt.v
  let rr := decodeJRule dict rt.c
  Bool.rec
    (Bool.rec
      (let rux := rI40 rr.c
       let ruy := rI40 rux.c
       let rN := rI40 ruy.c
       let rM := rI72 rN.c
       strictIntJ rux.v fun ux' =>
         strictIntJ ruy.v fun uy' =>
           strictIntJ rN.v fun N' =>
             strictIntJ rM.v fun M' =>
               strictBCurJ rM.c fun c' =>
                 pop2PushStrict st.stk (.sp rr.v ux' uy' N' M') fun stk' =>
                   ih ⟨stk', c'⟩)
      (strictNatJ (Nat.sub t (nat_lit 2)) fun j =>
         strictBCurJ rr.c fun c' =>
           pop2PushStrict st.stk (.sv rr.v j) fun stk' =>
             ih ⟨stk', c'⟩)
      (Nat.ble t (nat_lit 6)))
    (Bool.rec
      (let rlf := decodeJLeaf dict rr.c
       strictBCurJ rlf.c fun c' =>
         JLeaf.casesOn rlf.v
           (fun s cn m w => ih ⟨.lf rr.v (.fx s cn m w) :: st.stk, c'⟩)
           (fun s cn ts sp w0 w1 w2 w3 w4 w5 cl =>
             ih ⟨.lf rr.v (.br s cn ts sp w0 w1 w2 w3 w4 w5 cl) :: st.stk, c'⟩))
      (strictBCurJ rr.c fun c' =>
         ih ⟨.em rr.v :: st.stk, c'⟩)
      (Nat.beq t (nat_lit 0)))
    (Nat.ble t (nat_lit 1))

def decodeJNode (dict : PTreeJ PlaneJ) (ws : List Nat) : JNode :=
  let c0 := initBCur ws
  let rCnt := rU16 c0
  strictBCurJ rCnt.c fun c1 =>
    let res : NodeStk := Nat.rec (motive := fun _ => NodeStk → NodeStk) (fun st => st) (decodeNodeStep dict) rCnt.v ⟨[], c1⟩
    List.casesOn res.stk (.em .nil) (fun hd _ => hd)

/-! ## Top-Level Streaming Entry Point -/

theorem bandJ_left {a b : Bool} (h : bandJ a b = true) : a = true :=
  Bool.casesOn a (fun h0 => Bool.noConfusion h0) (fun _ => rfl) h

theorem bandJ_right {a b : Bool} (h : bandJ a b = true) : b = true :=
  Bool.casesOn a (fun h0 => Bool.noConfusion h0) (fun h1 => h1) h

def verifyStreamTree (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (dict : PTreeJ PlaneJ) (ws : List Nat) : Bool :=
  bandJ
    (bandJ (checkSegsJ segs) (checkSideDeckNat sd))
    (verifyJNode useSym segs sd bp (decodeJNode dict ws) bInit actInit actLenInit)

def verifyStreamJNode (useSym : Bool) (segs : SegsJ) (sd : SideDeckNat) (bp : BasePool128)
    (bInit : BoxJ) (actInit : Pool32 PlaneJ) (actLenInit : Nat)
    (nd : JNode) : Bool :=
  bandJ
    (bandJ (checkSegsJ segs) (checkSideDeckNat sd))
    (verifyJNode useSym segs sd bp nd bInit actInit actLenInit)

end
end TruthMines.LebesgueUniversalCovering.StreamCert
