module

set_option autoImplicit false

/-!
# Pure Proof-Term-Free Kernel Verifier for the `𝕋^6` Korkine–Zolotarev Ellipsoid DAG

This module contains the pure `Nat`/`Int` data structures and proof-term-free `Bool` verifiers
executed via `by decide +kernel` across the `d = 6 → 5 → 4 → 3 → 2` Korkine–Zolotarev / Babai
ellipsoid DAG for `2`-dimensional subtori of `𝕋^6` below loneliness `1 / 5`.

Keeping this module dependency-free (importing only Lean 4 `Init`) allows all DAG certificate
shards (`SixTorusDAGNodes` and `SixTorusCert{D1,D2,D3}_*`) to elaborate and kernel-check with a
minimal memory footprint (`< 1.2 GiB` RSS per worker), while `SixTorusKZEngine.lean` proves full
mathematical soundness in `Prop`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

/-- Biased `Nat` origin `51,200,000 = 5 × 1024 × 10,000` (divisible by both `5` and `1024`). -/
def ZB : Nat := 51200000
def ZB2 : Nat := 102400000

/-- Large biased `Nat` origin `10^12` for intermediate `adj * b_j` inner products. -/
def MB : Nat := 1000000000000
def MB2 : Nat := 2000000000000

/-- Zero-overhead call-by-value `Nat` reducer for Lean's C++ kernel `whnf`: evaluates `n` to a
`1`-node `NatLit` before entering `k`, while `forceNat n k = k n` holds definitionally (`rfl`). -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match Nat.add n 1 with
  | 0 => k 0
  | v + 1 => k v

@[simp] theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := rfl

def inZBSmall (x : Nat) : Bool :=
  Nat.ble (Nat.sub ZB 2048) x && Nat.ble x (Nat.add ZB 2048)

def inZBShift (x : Nat) : Bool :=
  Nat.ble (Nat.sub ZB 25000000) x && Nat.ble x (Nat.add ZB 25000000)

/-- Proof-term-free `Int` equality and sign predicates. -/
def intEq : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

def intNonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def intPos : Int → Bool
  | .ofNat (_ + 1) => true
  | _ => false

def intModNat (x : Int) (m : Nat) : Nat :=
  match x with
  | .ofNat a => Nat.mod a m
  | .negSucc a =>
    let r := Nat.mod (Nat.add a 1) m
    if Nat.beq r 0 then 0 else Nat.sub m r

def intFdivPos (x : Int) (m : Nat) : Int :=
  match x with
  | .ofNat a => .ofNat (Nat.div a m)
  | .negSucc a => .negSucc (Nat.div a m)

def intToZB (x : Int) : Option Nat :=
  match x with
  | .ofNat a =>
    if Nat.ble a 2048 then some (Nat.add ZB a) else none
  | .negSucc a =>
    let mag := Nat.add a 1
    if Nat.ble mag 2048 then some (Nat.sub ZB mag) else none

def intToMB (x : Int) : Option Nat :=
  match x with
  | .ofNat a =>
    if Nat.ble a 10000000 then some (Nat.add MB a) else none
  | .negSucc a =>
    let mag := Nat.add a 1
    if Nat.ble mag 10000000 then some (Nat.sub MB mag) else none

/-- Exact fuel-bounded Euclidean `Nat.gcd` returning `none` if fuel ever expires. -/
def gcdFuel : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, a, b =>
    if Nat.beq b 0 then some a
    else forceNat (Nat.mod a b) fun r => gcdFuel fuel b r

def gcd2Opt (a : Nat) : Option Nat → Option Nat
  | none => none
  | some b =>
    if Nat.beq a 0 then some b
    else if Nat.beq b 0 then some a
    else gcdFuel 32 a b

def gcd3Opt (a0 a1 a2 : Nat) : Option Nat :=
  gcd2Opt a0 (gcd2Opt a1 (some a2))

def gcd4Opt (a0 a1 a2 a3 : Nat) : Option Nat :=
  gcd2Opt a0 (gcd2Opt a1 (gcd2Opt a2 (some a3)))

def gcd5Opt (a0 a1 a2 a3 a4 : Nat) : Option Nat :=
  gcd2Opt a0 (gcd2Opt a1 (gcd2Opt a2 (gcd2Opt a3 (some a4))))

def gcd6Opt (a0 a1 a2 a3 a4 a5 : Nat) : Option Nat :=
  gcd2Opt a0 (gcd2Opt a1 (gcd2Opt a2 (gcd2Opt a3 (gcd2Opt a4 (some a5)))))

inductive BTree (α : Type) where
  | empty : BTree α
  | leaf : α → BTree α
  | branch : BTree α → BTree α → BTree α

def BTree.getD {α : Type} : BTree α → Nat → α → α
  | .empty, _, dflt => dflt
  | .leaf x, _, _ => x
  | .branch l r, idx, dflt =>
    forceNat (Nat.div idx 2) fun q =>
    if Nat.beq (Nat.mod idx 2) 0 then l.getD q dflt else r.getD q dflt

def isqrtStep (n r bit : Nat) : Nat :=
  if Nat.ble n 0 then 0
  else
    let c := Nat.add r bit
    if Nat.ble (Nat.mul c c) n then c else r

def isqrt16Raw (n : Nat) : Nat :=
  forceNat (isqrtStep n 0 32768) fun r =>
  forceNat (isqrtStep n r 16384) fun r =>
  forceNat (isqrtStep n r 8192) fun r =>
  forceNat (isqrtStep n r 4096) fun r =>
  forceNat (isqrtStep n r 2048) fun r =>
  forceNat (isqrtStep n r 1024) fun r =>
  forceNat (isqrtStep n r 512) fun r =>
  forceNat (isqrtStep n r 256) fun r =>
  forceNat (isqrtStep n r 128) fun r =>
  forceNat (isqrtStep n r 64) fun r =>
  forceNat (isqrtStep n r 32) fun r =>
  forceNat (isqrtStep n r 16) fun r =>
  forceNat (isqrtStep n r 8) fun r =>
  forceNat (isqrtStep n r 4) fun r =>
  forceNat (isqrtStep n r 2) fun r =>
  isqrtStep n r 1

def isqrtChecked (n : Nat) : Option Nat :=
  forceNat (isqrt16Raw n) fun r =>
  let r1 := Nat.add r 1
  if Nat.ble (Nat.mul r r) n && Nat.ble (Nat.add n 1) (Nat.mul r1 r1) then some r else none

def biasAbs (xb : Nat) : Nat :=
  if Nat.ble ZB xb then Nat.sub xb ZB else Nat.sub ZB xb

def biasMulAdd (acc lb cb : Nat) : Nat :=
  let la := if Nat.ble ZB lb then Nat.sub lb ZB else Nat.sub ZB lb
  let ca := if Nat.ble ZB cb then Nat.sub cb ZB else Nat.sub ZB cb
  let p := Nat.mul la ca
  let pos := (Nat.ble ZB lb && Nat.ble ZB cb) || (!Nat.ble ZB lb && !Nat.ble ZB cb)
  if pos then Nat.add acc p else Nat.sub acc p

def biasDot3 (a0 a1 a2 b0 b1 b2 : Nat) : Nat :=
  forceNat (biasMulAdd ZB a0 b0) fun s0 =>
  forceNat (biasMulAdd s0 a1 b1) fun s1 =>
  biasMulAdd s1 a2 b2

def biasDot4 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : Nat :=
  forceNat (biasMulAdd ZB a0 b0) fun s0 =>
  forceNat (biasMulAdd s0 a1 b1) fun s1 =>
  forceNat (biasMulAdd s1 a2 b2) fun s2 =>
  biasMulAdd s2 a3 b3

def biasDot5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) : Nat :=
  forceNat (biasMulAdd ZB a0 b0) fun s0 =>
  forceNat (biasMulAdd s0 a1 b1) fun s1 =>
  forceNat (biasMulAdd s1 a2 b2) fun s2 =>
  forceNat (biasMulAdd s2 a3 b3) fun s3 =>
  biasMulAdd s3 a4 b4

def mbMulAddZB (acc vm cb : Nat) : Nat :=
  let va := if Nat.ble MB vm then Nat.sub vm MB else Nat.sub MB vm
  let ca := if Nat.ble ZB cb then Nat.sub cb ZB else Nat.sub ZB cb
  let p := Nat.mul va ca
  let pos := (Nat.ble MB vm && Nat.ble ZB cb) || (!Nat.ble MB vm && !Nat.ble ZB cb)
  if pos then Nat.add acc p else Nat.sub acc p

def mbAbs (xm : Nat) : Nat :=
  if Nat.ble MB xm then Nat.sub xm MB else Nat.sub MB xm

def biasFdiv (num_b lii : Nat) : Nat :=
  Nat.div (Nat.add num_b (Nat.mul (Nat.sub lii 1) ZB)) lii

/-! ### Fixed-Dimension Integer Vector & Matrix Types -/

structure Vec3 where (a0 a1 a2 : Int)
structure Vec4 where (a0 a1 a2 a3 : Int)
structure Vec5 where (a0 a1 a2 a3 a4 : Int)
structure Vec6 where (a0 a1 a2 a3 a4 a5 : Int)

def vec3Eq (u v : Vec3) : Bool := intEq u.a0 v.a0 && intEq u.a1 v.a1 && intEq u.a2 v.a2
def vec4Eq (u v : Vec4) : Bool :=
  intEq u.a0 v.a0 && intEq u.a1 v.a1 && intEq u.a2 v.a2 && intEq u.a3 v.a3
def vec5Eq (u v : Vec5) : Bool :=
  intEq u.a0 v.a0 && intEq u.a1 v.a1 && intEq u.a2 v.a2 && intEq u.a3 v.a3 && intEq u.a4 v.a4
def vec6Eq (u v : Vec6) : Bool :=
  intEq u.a0 v.a0 && intEq u.a1 v.a1 && intEq u.a2 v.a2 &&
  intEq u.a3 v.a3 && intEq u.a4 v.a4 && intEq u.a5 v.a5

def Vec3.get (v : Vec3) (i : Nat) : Int :=
  if Nat.beq i 0 then v.a0 else if Nat.beq i 1 then v.a1 else v.a2
def Vec4.get (v : Vec4) (i : Nat) : Int :=
  if Nat.beq i 0 then v.a0 else if Nat.beq i 1 then v.a1 else if Nat.beq i 2 then v.a2 else v.a3
def Vec5.get (v : Vec5) (i : Nat) : Int :=
  if Nat.beq i 0 then v.a0 else if Nat.beq i 1 then v.a1 else if Nat.beq i 2 then v.a2
  else if Nat.beq i 3 then v.a3 else v.a4
def Vec6.get (v : Vec6) (i : Nat) : Int :=
  if Nat.beq i 0 then v.a0 else if Nat.beq i 1 then v.a1 else if Nat.beq i 2 then v.a2
  else if Nat.beq i 3 then v.a3 else if Nat.beq i 4 then v.a4 else v.a5

structure Mat3x3 where (r0 r1 r2 : Vec3)
structure Mat4x4 where (r0 r1 r2 r3 : Vec4)
structure Mat5x5 where (r0 r1 r2 r3 r4 : Vec5)

structure Mat3x6 where (r0 r1 r2 : Vec6)
structure Mat4x6 where (r0 r1 r2 r3 : Vec6)
structure Mat5x6 where (r0 r1 r2 r3 r4 : Vec6)
structure Mat6x5 where (r0 r1 r2 r3 r4 r5 : Vec5)

def mat3Eq (A B : Mat3x3) : Bool := vec3Eq A.r0 B.r0 && vec3Eq A.r1 B.r1 && vec3Eq A.r2 B.r2
def mat4Eq (A B : Mat4x4) : Bool :=
  vec4Eq A.r0 B.r0 && vec4Eq A.r1 B.r1 && vec4Eq A.r2 B.r2 && vec4Eq A.r3 B.r3
def mat5Eq (A B : Mat5x5) : Bool :=
  vec5Eq A.r0 B.r0 && vec5Eq A.r1 B.r1 && vec5Eq A.r2 B.r2 && vec5Eq A.r3 B.r3 && vec5Eq A.r4 B.r4

def Mat3x3.row (m : Mat3x3) (i : Nat) : Vec3 :=
  if Nat.beq i 0 then m.r0 else if Nat.beq i 1 then m.r1 else m.r2
def Mat4x4.row (m : Mat4x4) (i : Nat) : Vec4 :=
  if Nat.beq i 0 then m.r0 else if Nat.beq i 1 then m.r1 else if Nat.beq i 2 then m.r2 else m.r3
def Mat5x5.row (m : Mat5x5) (i : Nat) : Vec5 :=
  if Nat.beq i 0 then m.r0 else if Nat.beq i 1 then m.r1 else if Nat.beq i 2 then m.r2
  else if Nat.beq i 3 then m.r3 else m.r4

def Mat3x6.row (m : Mat3x6) (i : Nat) : Vec6 :=
  if Nat.beq i 0 then m.r0 else if Nat.beq i 1 then m.r1 else m.r2
def Mat4x6.row (m : Mat4x6) (i : Nat) : Vec6 :=
  if Nat.beq i 0 then m.r0 else if Nat.beq i 1 then m.r1 else if Nat.beq i 2 then m.r2 else m.r3
def Mat5x6.row (m : Mat5x6) (i : Nat) : Vec6 :=
  if Nat.beq i 0 then m.r0 else if Nat.beq i 1 then m.r1 else if Nat.beq i 2 then m.r2
  else if Nat.beq i 3 then m.r3 else m.r4
def Mat6x5.row (m : Mat6x5) (i : Nat) : Vec5 :=
  if Nat.beq i 0 then m.r0 else if Nat.beq i 1 then m.r1 else if Nat.beq i 2 then m.r2
  else if Nat.beq i 3 then m.r3 else if Nat.beq i 4 then m.r4 else m.r5

def dot6 (u v : Vec6) : Int :=
  u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3 + u.a4 * v.a4 + u.a5 * v.a5
def dot5 (u v : Vec5) : Int :=
  u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3 + u.a4 * v.a4
def dot4 (u v : Vec4) : Int :=
  u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3
def dot3 (u v : Vec3) : Int :=
  u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2

def gram5 (B : Mat5x6) : Mat5x5 :=
  let r (u : Vec6) : Vec5 :=
    ⟨dot6 u B.r0, dot6 u B.r1, dot6 u B.r2, dot6 u B.r3, dot6 u B.r4⟩
  ⟨r B.r0, r B.r1, r B.r2, r B.r3, r B.r4⟩

def gram4 (B : Mat4x6) : Mat4x4 :=
  let r (u : Vec6) : Vec4 := ⟨dot6 u B.r0, dot6 u B.r1, dot6 u B.r2, dot6 u B.r3⟩
  ⟨r B.r0, r B.r1, r B.r2, r B.r3⟩

def gram3 (B : Mat3x6) : Mat3x3 :=
  let r (u : Vec6) : Vec3 := ⟨dot6 u B.r0, dot6 u B.r1, dot6 u B.r2⟩
  ⟨r B.r0, r B.r1, r B.r2⟩

def det3 (M : Mat3x3) : Int :=
  M.r0.a0 * (M.r1.a1 * M.r2.a2 - M.r1.a2 * M.r2.a1) -
  M.r0.a1 * (M.r1.a0 * M.r2.a2 - M.r1.a2 * M.r2.a0) +
  M.r0.a2 * (M.r1.a0 * M.r2.a1 - M.r1.a1 * M.r2.a0)

def adj3 (M : Mat3x3) : Mat3x3 :=
  let c00 :=  (M.r1.a1 * M.r2.a2 - M.r1.a2 * M.r2.a1)
  let c01 := -(M.r1.a0 * M.r2.a2 - M.r1.a2 * M.r2.a0)
  let c02 :=  (M.r1.a0 * M.r2.a1 - M.r1.a1 * M.r2.a0)
  let c10 := -(M.r0.a1 * M.r2.a2 - M.r0.a2 * M.r2.a1)
  let c11 :=  (M.r0.a0 * M.r2.a2 - M.r0.a2 * M.r2.a0)
  let c12 := -(M.r0.a0 * M.r2.a1 - M.r0.a1 * M.r2.a0)
  let c20 :=  (M.r0.a1 * M.r1.a2 - M.r0.a2 * M.r1.a1)
  let c21 := -(M.r0.a0 * M.r1.a2 - M.r0.a2 * M.r1.a0)
  let c22 :=  (M.r0.a0 * M.r1.a1 - M.r0.a1 * M.r1.a0)
  ⟨⟨c00, c10, c20⟩, ⟨c01, c11, c21⟩, ⟨c02, c12, c22⟩⟩

def scale3 (s : Int) (M : Mat3x3) : Mat3x3 :=
  ⟨⟨s * M.r0.a0, s * M.r0.a1, s * M.r0.a2⟩,
   ⟨s * M.r1.a0, s * M.r1.a1, s * M.r1.a2⟩,
   ⟨s * M.r2.a0, s * M.r2.a1, s * M.r2.a2⟩⟩

def invSmall3 (M : Mat3x3) : Mat3x3 := scale3 (det3 M) (adj3 M)

def mul3x3 (A B : Mat3x3) : Mat3x3 :=
  let col (c : Nat) : Vec3 := ⟨B.r0.get c, B.r1.get c, B.r2.get c⟩
  let b0 := col 0; let b1 := col 1; let b2 := col 2
  ⟨⟨dot3 A.r0 b0, dot3 A.r0 b1, dot3 A.r0 b2⟩,
   ⟨dot3 A.r1 b0, dot3 A.r1 b1, dot3 A.r1 b2⟩,
   ⟨dot3 A.r2 b0, dot3 A.r2 b1, dot3 A.r2 b2⟩⟩

def minor4 (M : Mat4x4) (rSkip cSkip : Nat) : Int :=
  let r0 := if Nat.beq rSkip 0 then M.r1 else M.r0
  let r1 := if Nat.ble rSkip 1 then M.r2 else M.r1
  let r2 := if Nat.ble rSkip 2 then M.r3 else M.r2
  let pick (v : Vec4) : Vec3 :=
    let x0 := if Nat.beq cSkip 0 then v.a1 else v.a0
    let x1 := if Nat.ble cSkip 1 then v.a2 else v.a1
    let x2 := if Nat.ble cSkip 2 then v.a3 else v.a2
    ⟨x0, x1, x2⟩
  det3 ⟨pick r0, pick r1, pick r2⟩

def cof4 (M : Mat4x4) (r c : Nat) : Int :=
  let m := minor4 M r c
  if Nat.beq (Nat.mod (Nat.add r c) 2) 0 then m else -m

def det4 (M : Mat4x4) : Int :=
  M.r0.a0 * cof4 M 0 0 + M.r0.a1 * cof4 M 0 1 + M.r0.a2 * cof4 M 0 2 + M.r0.a3 * cof4 M 0 3

def adj4 (M : Mat4x4) : Mat4x4 :=
  ⟨⟨cof4 M 0 0, cof4 M 1 0, cof4 M 2 0, cof4 M 3 0⟩,
   ⟨cof4 M 0 1, cof4 M 1 1, cof4 M 2 1, cof4 M 3 1⟩,
   ⟨cof4 M 0 2, cof4 M 1 2, cof4 M 2 2, cof4 M 3 2⟩,
   ⟨cof4 M 0 3, cof4 M 1 3, cof4 M 2 3, cof4 M 3 3⟩⟩

def scale4 (s : Int) (M : Mat4x4) : Mat4x4 :=
  ⟨⟨s * M.r0.a0, s * M.r0.a1, s * M.r0.a2, s * M.r0.a3⟩,
   ⟨s * M.r1.a0, s * M.r1.a1, s * M.r1.a2, s * M.r1.a3⟩,
   ⟨s * M.r2.a0, s * M.r2.a1, s * M.r2.a2, s * M.r2.a3⟩,
   ⟨s * M.r3.a0, s * M.r3.a1, s * M.r3.a2, s * M.r3.a3⟩⟩

def invSmall4 (M : Mat4x4) : Mat4x4 := scale4 (det4 M) (adj4 M)

def mul4x4 (A B : Mat4x4) : Mat4x4 :=
  let col (c : Nat) : Vec4 := ⟨B.r0.get c, B.r1.get c, B.r2.get c, B.r3.get c⟩
  let b0 := col 0; let b1 := col 1; let b2 := col 2; let b3 := col 3
  ⟨⟨dot4 A.r0 b0, dot4 A.r0 b1, dot4 A.r0 b2, dot4 A.r0 b3⟩,
   ⟨dot4 A.r1 b0, dot4 A.r1 b1, dot4 A.r1 b2, dot4 A.r1 b3⟩,
   ⟨dot4 A.r2 b0, dot4 A.r2 b1, dot4 A.r2 b2, dot4 A.r2 b3⟩,
   ⟨dot4 A.r3 b0, dot4 A.r3 b1, dot4 A.r3 b2, dot4 A.r3 b3⟩⟩

def minor5Row0 (M : Mat5x5) (cSkip : Nat) : Int :=
  let pick (v : Vec5) : Vec4 :=
    let x0 := if Nat.beq cSkip 0 then v.a1 else v.a0
    let x1 := if Nat.ble cSkip 1 then v.a2 else v.a1
    let x2 := if Nat.ble cSkip 2 then v.a3 else v.a2
    let x3 := if Nat.ble cSkip 3 then v.a4 else v.a3
    ⟨x0, x1, x2, x3⟩
  det4 ⟨pick M.r1, pick M.r2, pick M.r3, pick M.r4⟩

def det5 (M : Mat5x5) : Int :=
  M.r0.a0 * minor5Row0 M 0 - M.r0.a1 * minor5Row0 M 1 +
  M.r0.a2 * minor5Row0 M 2 - M.r0.a3 * minor5Row0 M 3 + M.r0.a4 * minor5Row0 M 4

def mul5x5 (A B : Mat5x5) : Mat5x5 :=
  let col (c : Nat) : Vec5 := ⟨B.r0.get c, B.r1.get c, B.r2.get c, B.r3.get c, B.r4.get c⟩
  let b0 := col 0; let b1 := col 1; let b2 := col 2; let b3 := col 3; let b4 := col 4
  ⟨⟨dot5 A.r0 b0, dot5 A.r0 b1, dot5 A.r0 b2, dot5 A.r0 b3, dot5 A.r0 b4⟩,
   ⟨dot5 A.r1 b0, dot5 A.r1 b1, dot5 A.r1 b2, dot5 A.r1 b3, dot5 A.r1 b4⟩,
   ⟨dot5 A.r2 b0, dot5 A.r2 b1, dot5 A.r2 b2, dot5 A.r2 b3, dot5 A.r2 b4⟩,
   ⟨dot5 A.r3 b0, dot5 A.r3 b1, dot5 A.r3 b2, dot5 A.r3 b3, dot5 A.r3 b4⟩,
   ⟨dot5 A.r4 b0, dot5 A.r4 b1, dot5 A.r4 b2, dot5 A.r4 b3, dot5 A.r4 b4⟩⟩

def scaleId5 (d : Int) : Mat5x5 :=
  ⟨⟨d, 0, 0, 0, 0⟩, ⟨0, d, 0, 0, 0⟩, ⟨0, 0, d, 0, 0⟩, ⟨0, 0, 0, d, 0⟩, ⟨0, 0, 0, 0, d⟩⟩
def scaleId4 (d : Int) : Mat4x4 :=
  ⟨⟨d, 0, 0, 0⟩, ⟨0, d, 0, 0⟩, ⟨0, 0, d, 0⟩, ⟨0, 0, 0, d⟩⟩
def scaleId3 (d : Int) : Mat3x3 :=
  ⟨⟨d, 0, 0⟩, ⟨0, d, 0⟩, ⟨0, 0, d⟩⟩

def isSym5 (A : Mat5x5) : Bool :=
  ([0, 1, 2, 3, 4] : List Nat).all fun i =>
    ([0, 1, 2, 3, 4] : List Nat).all fun j => intEq ((A.row i).get j) ((A.row j).get i)
def isSym4 (A : Mat4x4) : Bool :=
  ([0, 1, 2, 3] : List Nat).all fun i =>
    ([0, 1, 2, 3] : List Nat).all fun j => intEq ((A.row i).get j) ((A.row j).get i)
def isSym3 (A : Mat3x3) : Bool :=
  ([0, 1, 2] : List Nat).all fun i =>
    ([0, 1, 2] : List Nat).all fun j => intEq ((A.row i).get j) ((A.row j).get i)

def checkGramInv5 (G adj : Mat5x5) (dG : Nat) : Bool :=
  Nat.ble 1 dG && intEq (det5 G) (dG : Int) &&
  mat5Eq (mul5x5 G adj) (scaleId5 (dG : Int)) &&
  mat5Eq (mul5x5 adj G) (scaleId5 (dG : Int)) && isSym5 adj

def checkGramInv4 (G adj : Mat4x4) (dG : Nat) : Bool :=
  Nat.ble 1 dG && intEq (det4 G) (dG : Int) &&
  mat4Eq (mul4x4 G adj) (scaleId4 (dG : Int)) &&
  mat4Eq (mul4x4 adj G) (scaleId4 (dG : Int)) && isSym4 adj

def checkGramInv3 (G adj : Mat3x3) (dG : Nat) : Bool :=
  Nat.ble 1 dG && intEq (det3 G) (dG : Int) &&
  mat3Eq (mul3x3 G adj) (scaleId3 (dG : Int)) &&
  mat3Eq (mul3x3 adj G) (scaleId3 (dG : Int)) && isSym3 adj

def quadAdj4 (Mw : Mat4x4) (adj : Mat4x4) : Mat4x4 :=
  let MwT : Mat4x4 :=
    ⟨⟨Mw.r0.a0, Mw.r1.a0, Mw.r2.a0, Mw.r3.a0⟩,
     ⟨Mw.r0.a1, Mw.r1.a1, Mw.r2.a1, Mw.r3.a1⟩,
     ⟨Mw.r0.a2, Mw.r1.a2, Mw.r2.a2, Mw.r3.a2⟩,
     ⟨Mw.r0.a3, Mw.r1.a3, Mw.r2.a3, Mw.r3.a3⟩⟩
  mul4x4 MwT (mul4x4 adj Mw)

def quadAdj3 (Mw : Mat3x3) (adj : Mat3x3) : Mat3x3 :=
  let MwT : Mat3x3 :=
    ⟨⟨Mw.r0.a0, Mw.r1.a0, Mw.r2.a0⟩,
     ⟨Mw.r0.a1, Mw.r1.a1, Mw.r2.a1⟩,
     ⟨Mw.r0.a2, Mw.r1.a2, Mw.r2.a2⟩⟩
  mul3x3 MwT (mul3x3 adj Mw)

/-! ### Biased `Nat` Column/Row Containers & Minimal Target Nodes -/

structure Vec6ZB where (a0 a1 a2 a3 a4 a5 : Nat)
structure Mat4x6ZB where (r0 r1 r2 r3 : Vec6ZB)
structure Mat3x6ZB where (r0 r1 r2 : Vec6ZB)

def vec6ToZB (v : Vec6) : Option Vec6ZB :=
  match intToZB v.a0, intToZB v.a1, intToZB v.a2, intToZB v.a3, intToZB v.a4, intToZB v.a5 with
  | some x0, some x1, some x2, some x3, some x4, some x5 => some ⟨x0, x1, x2, x3, x4, x5⟩
  | _, _, _, _, _, _ => none

def g2Row0ZB : Vec6ZB := ⟨Nat.add ZB 1, ZB, Nat.add ZB 1, Nat.add ZB 2, Nat.add ZB 3, Nat.add ZB 3⟩
def g2Row1ZB : Vec6ZB := ⟨ZB, Nat.add ZB 1, Nat.add ZB 1, Nat.add ZB 1, Nat.add ZB 1, Nat.add ZB 2⟩

structure Col5Nat where (r0 r1 r2 r3 r4 : Nat)
structure Mat5x6Cols where (c0 c1 c2 c3 c4 c5 : Col5Nat)
def Mat5x6Cols.col (M : Mat5x6Cols) (j : Nat) : Col5Nat :=
  if Nat.beq j 0 then M.c0 else if Nat.beq j 1 then M.c1 else if Nat.beq j 2 then M.c2
  else if Nat.beq j 3 then M.c3 else if Nat.beq j 4 then M.c4 else M.c5

def forceCol5 {α : Type} (c : Col5Nat) (k : Col5Nat → α) : α :=
  forceNat c.r0 fun r0 => forceNat c.r1 fun r1 => forceNat c.r2 fun r2 =>
  forceNat c.r3 fun r3 => forceNat c.r4 fun r4 => k ⟨r0, r1, r2, r3, r4⟩

structure Col4Nat where (r0 r1 r2 r3 : Nat)
structure Mat4x6Cols where (c0 c1 c2 c3 c4 c5 : Col4Nat)
def Mat4x6Cols.col (M : Mat4x6Cols) (j : Nat) : Col4Nat :=
  if Nat.beq j 0 then M.c0 else if Nat.beq j 1 then M.c1 else if Nat.beq j 2 then M.c2
  else if Nat.beq j 3 then M.c3 else if Nat.beq j 4 then M.c4 else M.c5

def forceCol4 {α : Type} (c : Col4Nat) (k : Col4Nat → α) : α :=
  forceNat c.r0 fun r0 => forceNat c.r1 fun r1 =>
  forceNat c.r2 fun r2 => forceNat c.r3 fun r3 => k ⟨r0, r1, r2, r3⟩

def forceMat4x6Cols {α : Type} (M : Mat4x6Cols) (k : Mat4x6Cols → α) : α :=
  forceCol4 M.c0 fun c0 => forceCol4 M.c1 fun c1 => forceCol4 M.c2 fun c2 =>
  forceCol4 M.c3 fun c3 => forceCol4 M.c4 fun c4 => forceCol4 M.c5 fun c5 =>
  k ⟨c0, c1, c2, c3, c4, c5⟩

structure Col3Nat where (r0 r1 r2 : Nat)
structure Mat3x6Cols where (c0 c1 c2 c3 c4 c5 : Col3Nat)
def Mat3x6Cols.col (M : Mat3x6Cols) (j : Nat) : Col3Nat :=
  if Nat.beq j 0 then M.c0 else if Nat.beq j 1 then M.c1 else if Nat.beq j 2 then M.c2
  else if Nat.beq j 3 then M.c3 else if Nat.beq j 4 then M.c4 else M.c5

def forceCol3 {α : Type} (c : Col3Nat) (k : Col3Nat → α) : α :=
  forceNat c.r0 fun r0 => forceNat c.r1 fun r1 => forceNat c.r2 fun r2 => k ⟨r0, r1, r2⟩

def forceMat3x6Cols {α : Type} (M : Mat3x6Cols) (k : Mat3x6Cols → α) : α :=
  forceCol3 M.c0 fun c0 => forceCol3 M.c1 fun c1 => forceCol3 M.c2 fun c2 =>
  forceCol3 M.c3 fun c3 => forceCol3 M.c4 fun c4 => forceCol3 M.c5 fun c5 =>
  k ⟨c0, c1, c2, c3, c4, c5⟩

structure Col2Nat where (r0 r1 : Nat)
structure Mat2x6Cols where (c0 c1 c2 c3 c4 c5 : Col2Nat)

def forceCol2 {α : Type} (c : Col2Nat) (k : Col2Nat → α) : α :=
  forceNat c.r0 fun r0 => forceNat c.r1 fun r1 => k ⟨r0, r1⟩

def forceMat2x6Cols {α : Type} (M : Mat2x6Cols) (k : Mat2x6Cols → α) : α :=
  forceCol2 M.c0 fun c0 => forceCol2 M.c1 fun c1 => forceCol2 M.c2 fun c2 =>
  forceCol2 M.c3 fun c3 => forceCol2 M.c4 fun c4 => forceCol2 M.c5 fun c5 =>
  k ⟨c0, c1, c2, c3, c4, c5⟩

structure Mat4x4ZB where (r0 r1 r2 r3 : Col4Nat)
structure Mat3x3ZB where (r0 r1 r2 : Col3Nat)

def mat4ToZB (M : Mat4x4) : Option Mat4x4ZB :=
  let conv (v : Vec4) : Option Col4Nat :=
    match intToZB v.a0, intToZB v.a1, intToZB v.a2, intToZB v.a3 with
    | some x0, some x1, some x2, some x3 => some ⟨x0, x1, x2, x3⟩
    | _, _, _, _ => none
  match conv M.r0, conv M.r1, conv M.r2, conv M.r3 with
  | some r0, some r1, some r2, some r3 => some ⟨r0, r1, r2, r3⟩
  | _, _, _, _ => none

def mat3ToZB (M : Mat3x3) : Option Mat3x3ZB :=
  let conv (v : Vec3) : Option Col3Nat :=
    match intToZB v.a0, intToZB v.a1, intToZB v.a2 with
    | some x0, some x1, some x2 => some ⟨x0, x1, x2⟩
    | _, _, _ => none
  match conv M.r0, conv M.r1, conv M.r2 with
  | some r0, some r1, some r2 => some ⟨r0, r1, r2⟩
  | _, _, _ => none

/-! ### Permutations, `ℙ^1(𝔽_5)` Weights, Quotient Projections `π_c`, & `𝔽_5` Sublattices -/

def permWeight6 (k : Nat) : Nat :=
  if Nat.beq k 0 then 1 else if Nat.beq k 1 then 7 else if Nat.beq k 2 then 49
  else if Nat.beq k 3 then 343 else if Nat.beq k 4 then 2401 else if Nat.beq k 5 then 16807 else 0

def validPerm6 (p0 p1 p2 p3 p4 p5 : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (permWeight6 p0) (permWeight6 p1)) (permWeight6 p2))
    (permWeight6 p3)) (permWeight6 p4)) (permWeight6 p5)) 19608

def p1Weight5 (x y : Nat) : Nat :=
  if Nat.beq x 0 then (if Nat.beq y 0 then 0 else 1)
  else
    let inv := if Nat.beq x 1 then 1 else if Nat.beq x 2 then 3 else if Nat.beq x 3 then 2 else 4
    let sl := Nat.mod (Nat.mul y inv) 5
    if Nat.beq sl 0 then 7 else if Nat.beq sl 1 then 49 else if Nat.beq sl 2 then 343
    else if Nat.beq sl 3 then 2401 else 16807

def invMod5 (x : Nat) : Nat :=
  if Nat.beq x 1 then 1 else if Nat.beq x 2 then 3 else if Nat.beq x 3 then 2 else 4

def projCol5to4 (b : Col5Nat) (p invCp cm0 cm1 cm2 cm3 cm4 : Nat) : Col4Nat :=
  match b with
  | ⟨br0, br1, br2, br3, br4⟩ =>
    let bp := if Nat.beq p 0 then br0 else if Nat.beq p 1 then br1 else if Nat.beq p 2 then br2 else if Nat.beq p 3 then br3 else br4
    forceNat (Nat.mod (Nat.mul bp invCp) 5) fun lam =>
    let d0 := Nat.mod (Nat.sub (Nat.add br0 25) (Nat.mul lam cm0)) 5
    let d1 := Nat.mod (Nat.sub (Nat.add br1 25) (Nat.mul lam cm1)) 5
    let d2 := Nat.mod (Nat.sub (Nat.add br2 25) (Nat.mul lam cm2)) 5
    let d3 := Nat.mod (Nat.sub (Nat.add br3 25) (Nat.mul lam cm3)) 5
    let d4 := Nat.mod (Nat.sub (Nat.add br4 25) (Nat.mul lam cm4)) 5
    if Nat.beq p 0 then ⟨d1, d2, d3, d4⟩
    else if Nat.beq p 1 then ⟨d0, d2, d3, d4⟩
    else if Nat.beq p 2 then ⟨d0, d1, d3, d4⟩
    else if Nat.beq p 3 then ⟨d0, d1, d2, d4⟩
    else ⟨d0, d1, d2, d3⟩

def piC5Mat (bm5 : Mat5x6Cols) (cm0 cm1 cm2 cm3 cm4 : Nat) : Option Mat4x6Cols :=
  match bm5 with
  | ⟨b0, b1, b2, b3, b4, b5⟩ =>
    let p :=
      if !Nat.beq cm0 0 then 0 else if !Nat.beq cm1 0 then 1 else if !Nat.beq cm2 0 then 2
      else if !Nat.beq cm3 0 then 3 else if !Nat.beq cm4 0 then 4 else 5
    if Nat.beq p 5 then none
    else
      let cp := if Nat.beq p 0 then cm0 else if Nat.beq p 1 then cm1 else if Nat.beq p 2 then cm2 else if Nat.beq p 3 then cm3 else cm4
      forceNat (invMod5 cp) fun inv =>
      forceMat4x6Cols ⟨projCol5to4 b0 p inv cm0 cm1 cm2 cm3 cm4,
                       projCol5to4 b1 p inv cm0 cm1 cm2 cm3 cm4,
                       projCol5to4 b2 p inv cm0 cm1 cm2 cm3 cm4,
                       projCol5to4 b3 p inv cm0 cm1 cm2 cm3 cm4,
                       projCol5to4 b4 p inv cm0 cm1 cm2 cm3 cm4,
                       projCol5to4 b5 p inv cm0 cm1 cm2 cm3 cm4⟩ some

def projCol4to3 (b : Col4Nat) (p invCp cm0 cm1 cm2 cm3 : Nat) : Col3Nat :=
  match b with
  | ⟨br0, br1, br2, br3⟩ =>
    let bp := if Nat.beq p 0 then br0 else if Nat.beq p 1 then br1 else if Nat.beq p 2 then br2 else br3
    forceNat (Nat.mod (Nat.mul bp invCp) 5) fun lam =>
    let d0 := Nat.mod (Nat.sub (Nat.add br0 25) (Nat.mul lam cm0)) 5
    let d1 := Nat.mod (Nat.sub (Nat.add br1 25) (Nat.mul lam cm1)) 5
    let d2 := Nat.mod (Nat.sub (Nat.add br2 25) (Nat.mul lam cm2)) 5
    let d3 := Nat.mod (Nat.sub (Nat.add br3 25) (Nat.mul lam cm3)) 5
    if Nat.beq p 0 then ⟨d1, d2, d3⟩
    else if Nat.beq p 1 then ⟨d0, d2, d3⟩
    else if Nat.beq p 2 then ⟨d0, d1, d3⟩
    else ⟨d0, d1, d2⟩

def piC4Mat (bm5 : Mat4x6Cols) (cm0 cm1 cm2 cm3 : Nat) : Option Mat3x6Cols :=
  match bm5 with
  | ⟨b0, b1, b2, b3, b4, b5⟩ =>
    let p :=
      if !Nat.beq cm0 0 then 0 else if !Nat.beq cm1 0 then 1
      else if !Nat.beq cm2 0 then 2 else if !Nat.beq cm3 0 then 3 else 4
    if Nat.beq p 4 then none
    else
      let cp := if Nat.beq p 0 then cm0 else if Nat.beq p 1 then cm1 else if Nat.beq p 2 then cm2 else cm3
      forceNat (invMod5 cp) fun inv =>
      forceMat3x6Cols ⟨projCol4to3 b0 p inv cm0 cm1 cm2 cm3,
                       projCol4to3 b1 p inv cm0 cm1 cm2 cm3,
                       projCol4to3 b2 p inv cm0 cm1 cm2 cm3,
                       projCol4to3 b3 p inv cm0 cm1 cm2 cm3,
                       projCol4to3 b4 p inv cm0 cm1 cm2 cm3,
                       projCol4to3 b5 p inv cm0 cm1 cm2 cm3⟩ some

def projCol3to2 (b : Col3Nat) (p invCp cm0 cm1 cm2 : Nat) : Col2Nat :=
  match b with
  | ⟨br0, br1, br2⟩ =>
    let bp := if Nat.beq p 0 then br0 else if Nat.beq p 1 then br1 else br2
    forceNat (Nat.mod (Nat.mul bp invCp) 5) fun lam =>
    let d0 := Nat.mod (Nat.sub (Nat.add br0 25) (Nat.mul lam cm0)) 5
    let d1 := Nat.mod (Nat.sub (Nat.add br1 25) (Nat.mul lam cm1)) 5
    let d2 := Nat.mod (Nat.sub (Nat.add br2 25) (Nat.mul lam cm2)) 5
    if Nat.beq p 0 then ⟨d1, d2⟩
    else if Nat.beq p 1 then ⟨d0, d2⟩
    else ⟨d0, d1⟩

def piC3Mat (bm5 : Mat3x6Cols) (cm0 cm1 cm2 : Nat) : Option Mat2x6Cols :=
  match bm5 with
  | ⟨b0, b1, b2, b3, b4, b5⟩ =>
    let p := if !Nat.beq cm0 0 then 0 else if !Nat.beq cm1 0 then 1 else if !Nat.beq cm2 0 then 2 else 3
    if Nat.beq p 3 then none
    else
      let cp := if Nat.beq p 0 then cm0 else if Nat.beq p 1 then cm1 else cm2
      forceNat (invMod5 cp) fun inv =>
      forceMat2x6Cols ⟨projCol3to2 b0 p inv cm0 cm1 cm2,
                       projCol3to2 b1 p inv cm0 cm1 cm2,
                       projCol3to2 b2 p inv cm0 cm1 cm2,
                       projCol3to2 b3 p inv cm0 cm1 cm2,
                       projCol3to2 b4 p inv cm0 cm1 cm2,
                       projCol3to2 b5 p inv cm0 cm1 cm2⟩ some

def col4Nz (u : Col4Nat) : Bool :=
  match u with
  | ⟨r0, r1, r2, r3⟩ => !(Nat.beq r0 0 && Nat.beq r1 0 && Nat.beq r2 0 && Nat.beq r3 0)

def col4NonPropC (u v : Col4Nat) (mu : Nat) : Bool :=
  match u, v with
  | ⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩ =>
    !(Nat.beq u0 (Nat.mod (Nat.mul mu v0) 5) && Nat.beq u1 (Nat.mod (Nat.mul mu v1) 5) &&
      Nat.beq u2 (Nat.mod (Nat.mul mu v2) 5) && Nat.beq u3 (Nat.mod (Nat.mul mu v3) 5))

def col4NonProp (u v : Col4Nat) : Bool :=
  col4NonPropC u v 1 && col4NonPropC u v 2 && col4NonPropC u v 3 && col4NonPropC u v 4

def isAdmMod5_4x6 (M : Mat4x6Cols) : Bool :=
  match M with
  | ⟨c0, c1, c2, c3, c4, c5⟩ =>
    col4Nz c0 && col4Nz c1 && col4Nz c2 && col4Nz c3 && col4Nz c4 && col4Nz c5 &&
    col4NonProp c0 c1 && col4NonProp c0 c2 && col4NonProp c0 c3 && col4NonProp c0 c4 && col4NonProp c0 c5 &&
    col4NonProp c1 c2 && col4NonProp c1 c3 && col4NonProp c1 c4 && col4NonProp c1 c5 &&
    col4NonProp c2 c3 && col4NonProp c2 c4 && col4NonProp c2 c5 &&
    col4NonProp c3 c4 && col4NonProp c3 c5 && col4NonProp c4 c5

def col3Nz (u : Col3Nat) : Bool :=
  match u with
  | ⟨r0, r1, r2⟩ => !(Nat.beq r0 0 && Nat.beq r1 0 && Nat.beq r2 0)

def col3NonPropC (u v : Col3Nat) (mu : Nat) : Bool :=
  match u, v with
  | ⟨u0, u1, u2⟩, ⟨v0, v1, v2⟩ =>
    !(Nat.beq u0 (Nat.mod (Nat.mul mu v0) 5) &&
      Nat.beq u1 (Nat.mod (Nat.mul mu v1) 5) &&
      Nat.beq u2 (Nat.mod (Nat.mul mu v2) 5))

def col3NonProp (u v : Col3Nat) : Bool :=
  col3NonPropC u v 1 && col3NonPropC u v 2 && col3NonPropC u v 3 && col3NonPropC u v 4

def isAdmMod5_3x6 (M : Mat3x6Cols) : Bool :=
  match M with
  | ⟨c0, c1, c2, c3, c4, c5⟩ =>
    col3Nz c0 && col3Nz c1 && col3Nz c2 && col3Nz c3 && col3Nz c4 && col3Nz c5 &&
    col3NonProp c0 c1 && col3NonProp c0 c2 && col3NonProp c0 c3 && col3NonProp c0 c4 && col3NonProp c0 c5 &&
    col3NonProp c1 c2 && col3NonProp c1 c3 && col3NonProp c1 c4 && col3NonProp c1 c5 &&
    col3NonProp c2 c3 && col3NonProp c2 c4 && col3NonProp c2 c5 &&
    col3NonProp c3 c4 && col3NonProp c3 c5 && col3NonProp c4 c5

def isAdmMod5_2x6 (M : Mat2x6Cols) : Bool :=
  match M with
  | ⟨c0, c1, c2, c3, c4, c5⟩ =>
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (p1Weight5 c0.r0 c0.r1) (p1Weight5 c1.r0 c1.r1))
      (p1Weight5 c2.r0 c2.r1)) (p1Weight5 c3.r0 c3.r1))
      (p1Weight5 c4.r0 c4.r1)) (p1Weight5 c5.r0 c5.r1)) 19608

def all5 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4

def q4ColW (c : Col4Nat) (a00 a01 a02 a03 a10 a11 a12 a13 : Nat) : Nat :=
  match c with
  | ⟨r0, r1, r2, r3⟩ =>
    p1Weight5 (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.mul a00 r0) (Nat.mul a01 r1)) (Nat.mul a02 r2)) (Nat.mul a03 r3)) 5)
              (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.mul a10 r0) (Nat.mul a11 r1)) (Nat.mul a12 r2)) (Nat.mul a13 r3)) 5)

def q4AdmMod5 (M : Mat4x6Cols) (a00 a01 a02 a03 a10 a11 a12 a13 : Nat) : Bool :=
  match M with
  | ⟨c0, c1, c2, c3, c4, c5⟩ =>
    forceNat (q4ColW c0 a00 a01 a02 a03 a10 a11 a12 a13) fun w0 =>
    if Nat.beq w0 0 then false
    else
      forceNat (q4ColW c1 a00 a01 a02 a03 a10 a11 a12 a13) fun w1 =>
      if Nat.beq w1 0 || Nat.beq w1 w0 then false
      else
        let w2 := q4ColW c2 a00 a01 a02 a03 a10 a11 a12 a13
        let w3 := q4ColW c3 a00 a01 a02 a03 a10 a11 a12 a13
        let w4 := q4ColW c4 a00 a01 a02 a03 a10 a11 a12 a13
        let w5 := q4ColW c5 a00 a01 a02 a03 a10 a11 a12 a13
        Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add w0 w1) w2) w3) w4) w5) 19608

def noValidQ4Mod5 (M : Mat4x6Cols) : Bool :=
  all5 (fun x0 => all5 (fun x1 => all5 (fun y0 => all5 (fun y1 => !q4AdmMod5 M 1 0 x0 x1 0 1 y0 y1)))) &&
  all5 (fun x0 => all5 (fun x1 => all5 (fun y1 => !q4AdmMod5 M 1 x0 0 x1 0 0 1 y1))) &&
  all5 (fun x0 => all5 (fun x1 => !q4AdmMod5 M 1 x0 x1 0 0 0 0 1)) &&
  all5 (fun x1 => all5 (fun y1 => !q4AdmMod5 M 0 1 0 x1 0 0 1 y1)) &&
  all5 (fun x1 => !q4AdmMod5 M 0 1 x1 0 0 0 0 1) &&
  !q4AdmMod5 M 0 0 1 0 0 0 0 1

structure Rref2x4 where
  (a00 a01 a02 a03 a10 a11 a12 a13 : Nat)

def allRref2x4 : List Rref2x4 :=
  let vals := [0, 1, 2, 3, 4]
  let p01 := vals.flatMap fun x0 => vals.flatMap fun x1 =>
    vals.flatMap fun y0 => vals.map fun y1 => Rref2x4.mk 1 0 x0 x1 0 1 y0 y1
  let p02 := vals.flatMap fun x0 => vals.flatMap fun x1 =>
    vals.map fun y1 => Rref2x4.mk 1 x0 0 x1 0 0 1 y1
  let p03 := vals.flatMap fun x0 => vals.map fun x1 => Rref2x4.mk 1 x0 x1 0 0 0 0 1
  let p12 := vals.flatMap fun x1 => vals.map fun y1 => Rref2x4.mk 0 1 0 x1 0 0 1 y1
  let p13 := vals.map fun x1 => Rref2x4.mk 0 1 x1 0 0 0 0 1
  let p23 := [Rref2x4.mk 0 0 1 0 0 0 0 1]
  p01 ++ p02 ++ p03 ++ p12 ++ p13 ++ p23

def allP3Lines : List (Nat × Nat × Nat × Nat) :=
  let vals := [0, 1, 2, 3, 4]
  let l0 := vals.flatMap fun b => vals.flatMap fun c => vals.map fun d => (1, b, c, d)
  let l1 := vals.flatMap fun c => vals.map fun d => (0, 1, c, d)
  let l2 := vals.map fun d => (0, 0, 1, d)
  let l3 := [(0, 0, 0, 1)]
  l0 ++ l1 ++ l2 ++ l3

def mat4x6Mod5Of (B : Mat4x6) : Mat4x6Cols :=
  let col (j : Nat) : Col4Nat :=
    ⟨intModNat (B.r0.get j) 5, intModNat (B.r1.get j) 5,
     intModNat (B.r2.get j) 5, intModNat (B.r3.get j) 5⟩
  ⟨col 0, col 1, col 2, col 3, col 4, col 5⟩

def validD2Lines (B : Mat4x6) : List (Nat × Nat × Nat × Nat) :=
  let M := mat4x6Mod5Of B
  let qs := allRref2x4.filter fun q =>
    q4AdmMod5 M q.a00 q.a01 q.a02 q.a03 q.a10 q.a11 q.a12 q.a13
  if qs.isEmpty then []
  else
    allP3Lines.filter fun (w0, w1, w2, w3) =>
      qs.any fun q =>
        Nat.beq (Nat.mod (q.a00 * w0 + q.a01 * w1 + q.a02 * w2 + q.a03 * w3) 5) 0 &&
        Nat.beq (Nat.mod (q.a10 * w0 + q.a11 * w1 + q.a12 * w2 + q.a13 * w3) 5) 0

def allP2Lines : List (Nat × Nat × Nat) :=
  let vals := [0, 1, 2, 3, 4]
  let l0 := vals.flatMap fun b => vals.map fun c => (1, b, c)
  let l1 := vals.map fun c => (0, 1, c)
  let l2 := [(0, 0, 1)]
  l0 ++ l1 ++ l2

def validD3Lines (B : Mat3x6) : List (Nat × Nat × Nat) :=
  let col (j : Nat) : Nat × Nat × Nat :=
    (intModNat (B.r0.get j) 5, intModNat (B.r1.get j) 5, intModNat (B.r2.get j) 5)
  let c0 := col 0; let c1 := col 1; let c2 := col 2
  let c3 := col 3; let c4 := col 4; let c5 := col 5
  let detNz (ci cj : Nat × Nat × Nat) (a b c : Nat) : Bool :=
    let d := 125 + ci.1 * (25 + cj.2.1 * c - cj.2.2 * b)
                 + (5 - ci.2.1) * (25 + cj.1 * c - cj.2.2 * a)
                 + ci.2.2 * (25 + cj.1 * b - cj.2.1 * a)
    !Nat.beq (Nat.mod d 5) 0
  allP2Lines.filter fun (a, b, c) =>
    detNz c0 c1 a b c && detNz c0 c2 a b c && detNz c0 c3 a b c && detNz c0 c4 a b c && detNz c0 c5 a b c &&
    detNz c1 c2 a b c && detNz c1 c3 a b c && detNz c1 c4 a b c && detNz c1 c5 a b c &&
    detNz c2 c3 a b c && detNz c2 c4 a b c && detNz c2 c5 a b c &&
    detNz c3 c4 a b c && detNz c3 c5 a b c && detNz c4 c5 a b c

def lineBasis4 (w : Nat × Nat × Nat × Nat) : Mat4x4 :=
  let (w0, w1, w2, w3) := w
  if Nat.beq w0 1 then
    ⟨⟨1, 0, 0, 0⟩, ⟨(w1 : Int), 5, 0, 0⟩, ⟨(w2 : Int), 0, 5, 0⟩, ⟨(w3 : Int), 0, 0, 5⟩⟩
  else if Nat.beq w1 1 then
    ⟨⟨0, 5, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨(w2 : Int), 0, 5, 0⟩, ⟨(w3 : Int), 0, 0, 5⟩⟩
  else if Nat.beq w2 1 then
    ⟨⟨0, 5, 0, 0⟩, ⟨0, 0, 5, 0⟩, ⟨1, 0, 0, 0⟩, ⟨(w3 : Int), 0, 0, 5⟩⟩
  else
    ⟨⟨0, 5, 0, 0⟩, ⟨0, 0, 5, 0⟩, ⟨0, 0, 0, 5⟩, ⟨1, 0, 0, 0⟩⟩

def divLineBasis4 (w : Nat × Nat × Nat × Nat) (Mw : Mat4x4) : Mat4x4 :=
  let (w0, w1, w2, w3) := w
  let sub (u0 r : Vec4) (wr : Int) : Vec4 :=
    ⟨intFdivPos (r.a0 - u0.a0 * wr) 5, intFdivPos (r.a1 - u0.a1 * wr) 5,
     intFdivPos (r.a2 - u0.a2 * wr) 5, intFdivPos (r.a3 - u0.a3 * wr) 5⟩
  if Nat.beq w0 1 then
    ⟨Mw.r0, sub Mw.r0 Mw.r1 (w1 : Int), sub Mw.r0 Mw.r2 (w2 : Int), sub Mw.r0 Mw.r3 (w3 : Int)⟩
  else if Nat.beq w1 1 then
    ⟨Mw.r1, sub Mw.r1 Mw.r0 0, sub Mw.r1 Mw.r2 (w2 : Int), sub Mw.r1 Mw.r3 (w3 : Int)⟩
  else if Nat.beq w2 1 then
    ⟨Mw.r2, sub Mw.r2 Mw.r0 0, sub Mw.r2 Mw.r1 0, sub Mw.r2 Mw.r3 (w3 : Int)⟩
  else
    ⟨Mw.r3, sub Mw.r3 Mw.r0 0, sub Mw.r3 Mw.r1 0, sub Mw.r3 Mw.r2 0⟩

def checkSublat4 (w : Nat × Nat × Nat × Nat) (Mw : Mat4x4) : Bool :=
  mat4Eq (mul4x4 Mw (invSmall4 (divLineBasis4 w Mw))) (lineBasis4 w)

def lineBasis3 (w : Nat × Nat × Nat) : Mat3x3 :=
  let (w0, w1, w2) := w
  if Nat.beq w0 1 then ⟨⟨1, 0, 0⟩, ⟨(w1 : Int), 5, 0⟩, ⟨(w2 : Int), 0, 5⟩⟩
  else if Nat.beq w1 1 then ⟨⟨0, 5, 0⟩, ⟨1, 0, 0⟩, ⟨(w2 : Int), 0, 5⟩⟩
  else ⟨⟨0, 5, 0⟩, ⟨0, 0, 5⟩, ⟨1, 0, 0⟩⟩

def divLineBasis3 (w : Nat × Nat × Nat) (Mw : Mat3x3) : Mat3x3 :=
  let (w0, w1, w2) := w
  let sub (u0 r : Vec3) (wr : Int) : Vec3 :=
    ⟨intFdivPos (r.a0 - u0.a0 * wr) 5, intFdivPos (r.a1 - u0.a1 * wr) 5,
     intFdivPos (r.a2 - u0.a2 * wr) 5⟩
  if Nat.beq w0 1 then ⟨Mw.r0, sub Mw.r0 Mw.r1 (w1 : Int), sub Mw.r0 Mw.r2 (w2 : Int)⟩
  else if Nat.beq w1 1 then ⟨Mw.r1, sub Mw.r1 Mw.r0 0, sub Mw.r1 Mw.r2 (w2 : Int)⟩
  else ⟨Mw.r2, sub Mw.r2 Mw.r0 0, sub Mw.r2 Mw.r1 0⟩

def checkSublat3 (w : Nat × Nat × Nat) (Mw : Mat3x3) : Bool :=
  mat3Eq (mul3x3 Mw (invSmall3 (divLineBasis3 w Mw))) (lineBasis3 w)

/-! ### Exact Sum-of-Squares (SOS) Certificates, Balls, & Node Structures -/

structure SOS5 where
  (S al0 al1 al2 al3 al4 : Nat)
  L : Mat5x5

def SOS5.alpha (s : SOS5) (k : Nat) : Nat :=
  if Nat.beq k 0 then s.al0 else if Nat.beq k 1 then s.al1 else if Nat.beq k 2 then s.al2
  else if Nat.beq k 3 then s.al3 else s.al4

def checkSOS5 (adj : Mat5x5) (s : SOS5) : Bool :=
  Nat.ble 1 s.S && Nat.ble 1 s.al0 && Nat.ble 1 s.al1 && Nat.ble 1 s.al2 &&
  Nat.ble 1 s.al3 && Nat.ble 1 s.al4 &&
  intPos s.L.r0.a0 && intPos s.L.r1.a1 && intPos s.L.r2.a2 &&
  intPos s.L.r3.a3 && intPos s.L.r4.a4 &&
  intEq s.L.r1.a0 0 && intEq s.L.r2.a0 0 && intEq s.L.r2.a1 0 &&
  intEq s.L.r3.a0 0 && intEq s.L.r3.a1 0 && intEq s.L.r3.a2 0 &&
  intEq s.L.r4.a0 0 && intEq s.L.r4.a1 0 && intEq s.L.r4.a2 0 && intEq s.L.r4.a3 0 &&
  ([0, 1, 2, 3, 4] : List Nat).all fun r =>
    ([0, 1, 2, 3, 4] : List Nat).all fun c =>
      let sum := ([0, 1, 2, 3, 4] : List Nat).foldl (fun acc k =>
        acc + (s.alpha k : Int) * (s.L.row k).get r * (s.L.row k).get c) (0 : Int)
      intEq sum ((s.S : Int) * (adj.row r).get c)

structure NatSOS5 where
  (S a0 a1 a2 a3 a4 : Nat)
  (l00 l01 l02 l03 l04 : Nat)
  (l11 l12 l13 l14 : Nat)
  (l22 l23 l24 : Nat)
  (l33 l34 : Nat)
  (l44 : Nat)

def toNatSOS5 (s : SOS5) : Option NatSOS5 :=
  match intToZB s.L.r0.a1, intToZB s.L.r0.a2, intToZB s.L.r0.a3, intToZB s.L.r0.a4,
        intToZB s.L.r1.a2, intToZB s.L.r1.a3, intToZB s.L.r1.a4,
        intToZB s.L.r2.a3, intToZB s.L.r2.a4, intToZB s.L.r3.a4 with
  | some l01, some l02, some l03, some l04,
    some l12, some l13, some l14,
    some l23, some l24, some l34 =>
    if !(Nat.ble 1 s.L.r0.a0.natAbs && Nat.ble s.L.r0.a0.natAbs 2048 &&
         Nat.ble 1 s.L.r1.a1.natAbs && Nat.ble s.L.r1.a1.natAbs 2048 &&
         Nat.ble 1 s.L.r2.a2.natAbs && Nat.ble s.L.r2.a2.natAbs 2048 &&
         Nat.ble 1 s.L.r3.a3.natAbs && Nat.ble s.L.r3.a3.natAbs 2048 &&
         Nat.ble 1 s.L.r4.a4.natAbs && Nat.ble s.L.r4.a4.natAbs 2048) then none
    else some ⟨s.S, s.al0, s.al1, s.al2, s.al3, s.al4,
          s.L.r0.a0.natAbs, l01, l02, l03, l04,
          s.L.r1.a1.natAbs, l12, l13, l14,
          s.L.r2.a2.natAbs, l23, l24,
          s.L.r3.a3.natAbs, l34,
          s.L.r4.a4.natAbs⟩
  | _, _, _, _, _, _, _, _, _, _ => none

structure SOS4 where
  (S al0 al1 al2 al3 : Nat)
  L : Mat4x4

def SOS4.alpha (s : SOS4) (k : Nat) : Nat :=
  if Nat.beq k 0 then s.al0 else if Nat.beq k 1 then s.al1 else if Nat.beq k 2 then s.al2 else s.al3

def checkSOS4 (adj : Mat4x4) (s : SOS4) : Bool :=
  Nat.ble 1 s.S && Nat.ble 1 s.al0 && Nat.ble 1 s.al1 && Nat.ble 1 s.al2 && Nat.ble 1 s.al3 &&
  intPos s.L.r0.a0 && intPos s.L.r1.a1 && intPos s.L.r2.a2 && intPos s.L.r3.a3 &&
  intEq s.L.r1.a0 0 && intEq s.L.r2.a0 0 && intEq s.L.r2.a1 0 &&
  intEq s.L.r3.a0 0 && intEq s.L.r3.a1 0 && intEq s.L.r3.a2 0 &&
  ([0, 1, 2, 3] : List Nat).all fun r =>
    ([0, 1, 2, 3] : List Nat).all fun c =>
      let sum := ([0, 1, 2, 3] : List Nat).foldl (fun acc k =>
        acc + (s.alpha k : Int) * (s.L.row k).get r * (s.L.row k).get c) (0 : Int)
      intEq sum ((s.S : Int) * (adj.row r).get c)

structure NatSOS4 where
  (S a0 a1 a2 a3 : Nat)
  (l00 l01 l02 l03 : Nat)
  (l11 l12 l13 : Nat)
  (l22 l23 : Nat)
  (l33 : Nat)

def toNatSOS4 (s : SOS4) : Option NatSOS4 :=
  match intToZB s.L.r0.a1, intToZB s.L.r0.a2, intToZB s.L.r0.a3,
        intToZB s.L.r1.a2, intToZB s.L.r1.a3, intToZB s.L.r2.a3 with
  | some l01, some l02, some l03, some l12, some l13, some l23 =>
    if !(Nat.ble 1 s.L.r0.a0.natAbs && Nat.ble s.L.r0.a0.natAbs 2048 &&
         Nat.ble 1 s.L.r1.a1.natAbs && Nat.ble s.L.r1.a1.natAbs 2048 &&
         Nat.ble 1 s.L.r2.a2.natAbs && Nat.ble s.L.r2.a2.natAbs 2048 &&
         Nat.ble 1 s.L.r3.a3.natAbs && Nat.ble s.L.r3.a3.natAbs 2048) then none
    else some ⟨s.S, s.al0, s.al1, s.al2, s.al3,
          s.L.r0.a0.natAbs, l01, l02, l03,
          s.L.r1.a1.natAbs, l12, l13,
          s.L.r2.a2.natAbs, l23,
          s.L.r3.a3.natAbs⟩
  | _, _, _, _, _, _ => none

structure SOS3 where
  (S al0 al1 al2 : Nat)
  L : Mat3x3

def SOS3.alpha (s : SOS3) (k : Nat) : Nat :=
  if Nat.beq k 0 then s.al0 else if Nat.beq k 1 then s.al1 else s.al2

def checkSOS3 (adj : Mat3x3) (s : SOS3) : Bool :=
  Nat.ble 1 s.S && Nat.ble 1 s.al0 && Nat.ble 1 s.al1 && Nat.ble 1 s.al2 &&
  intPos s.L.r0.a0 && intPos s.L.r1.a1 && intPos s.L.r2.a2 &&
  intEq s.L.r1.a0 0 && intEq s.L.r2.a0 0 && intEq s.L.r2.a1 0 &&
  ([0, 1, 2] : List Nat).all fun r =>
    ([0, 1, 2] : List Nat).all fun c =>
      let sum := ([0, 1, 2] : List Nat).foldl (fun acc k =>
        acc + (s.alpha k : Int) * (s.L.row k).get r * (s.L.row k).get c) (0 : Int)
      intEq sum ((s.S : Int) * (adj.row r).get c)

structure NatSOS3 where
  (S a0 a1 a2 : Nat)
  (l00 l01 l02 : Nat)
  (l11 l12 : Nat)
  (l22 : Nat)

def toNatSOS3 (s : SOS3) : Option NatSOS3 :=
  match intToZB s.L.r0.a1, intToZB s.L.r0.a2, intToZB s.L.r1.a2 with
  | some l01, some l02, some l12 =>
    if !(Nat.ble 1 s.L.r0.a0.natAbs && Nat.ble s.L.r0.a0.natAbs 2048 &&
         Nat.ble 1 s.L.r1.a1.natAbs && Nat.ble s.L.r1.a1.natAbs 2048 &&
         Nat.ble 1 s.L.r2.a2.natAbs && Nat.ble s.L.r2.a2.natAbs 2048) then none
    else some ⟨s.S, s.al0, s.al1, s.al2,
          s.L.r0.a0.natAbs, l01, l02,
          s.L.r1.a1.natAbs, l12,
          s.L.r2.a2.natAbs⟩
  | _, _, _ => none

structure Ball5 where (th0 th1 th2 th3 th4 rnum rden : Nat)
structure Ball4 where (th0 th1 th2 th3 rnum rden : Nat)
structure Ball3 where (th0 th1 th2 rnum rden : Nat)

structure FastBall5 where (th0 th1 th2 th3 th4 A B C : Nat)
structure FastBall4 where (th0 th1 th2 th3 A B C : Nat)
structure FastBall3 where (th0 th1 th2 A B C : Nat)

def checkBall5 (B : Mat5x6) (dG : Nat) (adj : Mat5x5) (b : Ball5) : Bool :=
  Nat.ble 1 b.rnum && Nat.ble 1 b.rden &&
  Nat.ble b.th0 1023 && Nat.ble b.th1 1023 && Nat.ble b.th2 1023 &&
  Nat.ble b.th3 1023 && Nat.ble b.th4 1023 &&
  ([0, 1, 2, 3, 4, 5] : List Nat).all fun j =>
    let bj : Vec5 := ⟨B.r0.get j, B.r1.get j, B.r2.get j, B.r3.get j, B.r4.get j⟩
    let xQ : Int :=
      bj.a0 * (b.th0 : Int) + bj.a1 * (b.th1 : Int) + bj.a2 * (b.th2 : Int) +
      bj.a3 * (b.th3 : Int) + bj.a4 * (b.th4 : Int)
    let rem := intModNat xQ 1024
    let dQ := if Nat.ble rem (1024 - rem) then rem else 1024 - rem
    if Nat.ble (5 * dQ) 1024 then false
    else
      let m5Q := 5 * dQ - 1024
      let w2 : Int :=
        dot5 bj ⟨dot5 adj.r0 bj, dot5 adj.r1 bj, dot5 adj.r2 bj, dot5 adj.r3 bj, dot5 adj.r4 bj⟩
      intNonneg w2 &&
      Nat.ble (b.rnum * (25 * 1048576 * w2.natAbs)) (m5Q * m5Q * dG * b.rden)

def checkBall4 (B : Mat4x6) (dG : Nat) (adj : Mat4x4) (b : Ball4) : Bool :=
  Nat.ble 1 b.rnum && Nat.ble 1 b.rden &&
  Nat.ble b.th0 1023 && Nat.ble b.th1 1023 && Nat.ble b.th2 1023 && Nat.ble b.th3 1023 &&
  ([0, 1, 2, 3, 4, 5] : List Nat).all fun j =>
    let bj : Vec4 := ⟨B.r0.get j, B.r1.get j, B.r2.get j, B.r3.get j⟩
    let xQ : Int :=
      bj.a0 * (b.th0 : Int) + bj.a1 * (b.th1 : Int) + bj.a2 * (b.th2 : Int) + bj.a3 * (b.th3 : Int)
    let rem := intModNat xQ 1024
    let dQ := if Nat.ble rem (1024 - rem) then rem else 1024 - rem
    if Nat.ble (5 * dQ) 1024 then false
    else
      let m5Q := 5 * dQ - 1024
      let w2 : Int := dot4 bj ⟨dot4 adj.r0 bj, dot4 adj.r1 bj, dot4 adj.r2 bj, dot4 adj.r3 bj⟩
      intNonneg w2 &&
      Nat.ble (b.rnum * (25 * 1048576 * w2.natAbs)) (m5Q * m5Q * dG * b.rden)

def checkBall3 (B : Mat3x6) (dG : Nat) (adj : Mat3x3) (b : Ball3) : Bool :=
  Nat.ble 1 b.rnum && Nat.ble 1 b.rden &&
  Nat.ble b.th0 1023 && Nat.ble b.th1 1023 && Nat.ble b.th2 1023 &&
  ([0, 1, 2, 3, 4, 5] : List Nat).all fun j =>
    let bj : Vec3 := ⟨B.r0.get j, B.r1.get j, B.r2.get j⟩
    let xQ : Int := bj.a0 * (b.th0 : Int) + bj.a1 * (b.th1 : Int) + bj.a2 * (b.th2 : Int)
    let rem := intModNat xQ 1024
    let dQ := if Nat.ble rem (1024 - rem) then rem else 1024 - rem
    if Nat.ble (5 * dQ) 1024 then false
    else
      let m5Q := 5 * dQ - 1024
      let w2 : Int := dot3 bj ⟨dot3 adj.r0 bj, dot3 adj.r1 bj, dot3 adj.r2 bj⟩
      intNonneg w2 &&
      Nat.ble (b.rnum * (25 * 1048576 * w2.natAbs)) (m5Q * m5Q * dG * b.rden)

structure NodeD1 where
  h1 : Vec6
  B : Mat5x6
  W1 : Mat6x5
  s1 : Vec6
  dG : Nat
  adj : Mat5x5

structure NodeD2 where
  B : Mat4x6
  minMNum : Nat
  minMDen : Nat
  dG : Nat
  adj : Mat4x4

structure NodeD3 where
  B : Mat3x6
  minMNum : Nat
  minMDen : Nat
  dG : Nat
  adj : Mat3x3

structure NodeD2Min where
  B : Mat4x6ZB
  minMNum : Nat
  minMDen : Nat
  dG : Nat

structure NodeD3Min where
  B : Mat3x6ZB
  minMNum : Nat
  minMDen : Nat
  dG : Nat

def dfltD2Min : NodeD2Min :=
  ⟨⟨⟨ZB,ZB,ZB,ZB,ZB,ZB⟩,⟨ZB,ZB,ZB,ZB,ZB,ZB⟩,⟨ZB,ZB,ZB,ZB,ZB,ZB⟩,⟨ZB,ZB,ZB,ZB,ZB,ZB⟩⟩, 1, 0, 0⟩

def dfltD3Min : NodeD3Min :=
  ⟨⟨⟨ZB,ZB,ZB,ZB,ZB,ZB⟩,⟨ZB,ZB,ZB,ZB,ZB,ZB⟩,⟨ZB,ZB,ZB,ZB,ZB,ZB⟩⟩, 1, 0, 0⟩

def checkNodeD2MinMatch (nd : NodeD2) (m : NodeD2Min) : Bool :=
  Nat.beq nd.minMNum m.minMNum && Nat.beq nd.minMDen m.minMDen && Nat.beq nd.dG m.dG &&
  match vec6ToZB nd.B.r0, vec6ToZB nd.B.r1, vec6ToZB nd.B.r2, vec6ToZB nd.B.r3 with
  | some r0, some r1, some r2, some r3 =>
    let eq6 (a b : Vec6ZB) : Bool :=
      Nat.beq a.a0 b.a0 && Nat.beq a.a1 b.a1 && Nat.beq a.a2 b.a2 &&
      Nat.beq a.a3 b.a3 && Nat.beq a.a4 b.a4 && Nat.beq a.a5 b.a5
    eq6 r0 m.B.r0 && eq6 r1 m.B.r1 && eq6 r2 m.B.r2 && eq6 r3 m.B.r3
  | _, _, _, _ => false

def checkNodeD3MinMatch (nd : NodeD3) (m : NodeD3Min) : Bool :=
  Nat.beq nd.minMNum m.minMNum && Nat.beq nd.minMDen m.minMDen && Nat.beq nd.dG m.dG &&
  match vec6ToZB nd.B.r0, vec6ToZB nd.B.r1, vec6ToZB nd.B.r2 with
  | some r0, some r1, some r2 =>
    let eq6 (a b : Vec6ZB) : Bool :=
      Nat.beq a.a0 b.a0 && Nat.beq a.a1 b.a1 && Nat.beq a.a2 b.a2 &&
      Nat.beq a.a3 b.a3 && Nat.beq a.a4 b.a4 && Nat.beq a.a5 b.a5
    eq6 r0 m.B.r0 && eq6 r1 m.B.r1 && eq6 r2 m.B.r2
  | _, _, _ => false

/-! ### Shared Pure-`Nat` Ellipsoid Bounds & Step Result -/

inductive StepL where
  | fail : StepL
  | ok : List Nat → StepL

/-- Guarded pure-`Nat` SOS interval `[lo_b, lo_b + cnt)` ensuring `inZBSmall` (`|c_i| ≤ 32,768`) on
every enumerated coordinate and `inZBShift` (`|shift| ≤ 25,000,000`) on `sh_b`, failing closed
(`none`) if any range guard is violated. -/
def sosBoundsOpt (rad lii sh_b : Nat) (hz : Bool) : Option (Nat × Nat) :=
  if !(Nat.ble 1 lii && Nat.ble rad 100000 && inZBShift sh_b) then none
  else
    forceNat (biasFdiv (Nat.sub (Nat.add rad ZB2) sh_b) lii) fun hi_b =>
    forceNat (Nat.sub ZB2 (biasFdiv (Nat.add rad sh_b) lii)) fun lo0_b =>
    forceNat (if hz && !Nat.ble ZB lo0_b then ZB else lo0_b) fun lo_b =>
    if !Nat.ble lo_b hi_b then some (0, lo_b)
    else if !(inZBSmall lo_b && inZBSmall hi_b) then none
    else forceNat (Nat.add (Nat.sub hi_b lo_b) 1) fun cnt => some (cnt, lo_b)

/-! ### Depth `1 → 2` (`d = 5 → 4`) Pure-`Nat` `U'`-Only Verifier & Slicing -/

structure CtxD1 where
  (dG minQ maxQ rem0 : Nat)
  (bm5 bmQ bzb vjMB : Mat5x6Cols)
  (wj0 wj1 wj2 wj3 wj4 wj5 : Nat)
  (ns : NatSOS5)
  (fbs : List FastBall5)

def buildMat5x6Cols (B : Mat5x6) (adj : Mat5x5) :
    Option (Mat5x6Cols × Mat5x6Cols × Mat5x6Cols × Mat5x6Cols × (Nat × Nat × Nat × Nat × Nat × Nat)) :=
  let colI (j : Nat) : Vec5 :=
    ⟨B.r0.get j, B.r1.get j, B.r2.get j, B.r3.get j, B.r4.get j⟩
  let mkM (m : Nat) (j : Nat) : Col5Nat :=
    let b := colI j
    ⟨intModNat b.a0 m, intModNat b.a1 m, intModNat b.a2 m, intModNat b.a3 m, intModNat b.a4 m⟩
  let mkZB (j : Nat) : Option Col5Nat :=
    let b := colI j
    match intToZB b.a0, intToZB b.a1, intToZB b.a2, intToZB b.a3, intToZB b.a4 with
    | some x0, some x1, some x2, some x3, some x4 => some ⟨x0, x1, x2, x3, x4⟩
    | _, _, _, _, _ => none
  let vjI (j : Nat) : Vec5 :=
    let b := colI j
    ⟨dot5 adj.r0 b, dot5 adj.r1 b, dot5 adj.r2 b, dot5 adj.r3 b, dot5 adj.r4 b⟩
  let mkVj (j : Nat) : Option Col5Nat :=
    let v := vjI j
    match intToMB v.a0, intToMB v.a1, intToMB v.a2, intToMB v.a3, intToMB v.a4 with
    | some x0, some x1, some x2, some x3, some x4 => some ⟨x0, x1, x2, x3, x4⟩
    | _, _, _, _, _ => none
  let wjI (j : Nat) : Int := dot5 (colI j) (vjI j)
  if !(intNonneg (wjI 0) && intNonneg (wjI 1) && intNonneg (wjI 2) &&
       intNonneg (wjI 3) && intNonneg (wjI 4) && intNonneg (wjI 5)) then none
  else
    match mkZB 0, mkZB 1, mkZB 2, mkZB 3, mkZB 4, mkZB 5,
          mkVj 0, mkVj 1, mkVj 2, mkVj 3, mkVj 4, mkVj 5 with
    | some bz0, some bz1, some bz2, some bz3, some bz4, some bz5,
      some vj0, some vj1, some vj2, some vj3, some vj4, some vj5 =>
      some (⟨mkM 5 0, mkM 5 1, mkM 5 2, mkM 5 3, mkM 5 4, mkM 5 5⟩,
            ⟨mkM 1024 0, mkM 1024 1, mkM 1024 2, mkM 1024 3, mkM 1024 4, mkM 1024 5⟩,
            ⟨bz0, bz1, bz2, bz3, bz4, bz5⟩,
            ⟨vj0, vj1, vj2, vj3, vj4, vj5⟩,
            ((wjI 0).natAbs, (wjI 1).natAbs, (wjI 2).natAbs,
             (wjI 3).natAbs, (wjI 4).natAbs, (wjI 5).natAbs))
    | _, _, _, _, _, _, _, _, _, _, _, _ => none

def buildCtxD1 (nd : NodeD1) (balls : List Ball5) (sos : SOS5) : Option CtxD1 :=
  match balls, toNatSOS5 sos, buildMat5x6Cols nd.B nd.adj with
  | b0 :: _, some ns, some (bm5, bmQ, bzb, vjMB, (w0, w1, w2, w3, w4, w5)) =>
    let m1 : Nat :=
      nd.h1.a0.natAbs * nd.h1.a0.natAbs + nd.h1.a1.natAbs * nd.h1.a1.natAbs +
      nd.h1.a2.natAbs * nd.h1.a2.natAbs + nd.h1.a3.natAbs * nd.h1.a3.natAbs +
      nd.h1.a4.natAbs * nd.h1.a4.natAbs + nd.h1.a5.natAbs * nd.h1.a5.natAbs
    let numHi := nd.dG * 37 * b0.rden
    let denHi := 36 * b0.rnum
    if !Nat.ble 1 numHi || !Nat.ble 1 denHi then none
    else
      let maxQ := Nat.div (Nat.sub numHi 1) denHi
      let minQ := Nat.div (Nat.add (3 * nd.dG * m1) 3) 4
      let rem0 := ns.S * maxQ
      let fbs := balls.map fun b =>
        FastBall5.mk b.th0 b.th1 b.th2 b.th3 b.th4
          (1048576 * (9 * b.rnum)) (9 * nd.dG * b.rden) (1048576 * (7 * nd.dG * b.rden))
      some ⟨nd.dG, minQ, maxQ, rem0, bm5, bmQ, bzb, vjMB, w0, w1, w2, w3, w4, w5, ns, fbs⟩
  | _, _, _ => none

def checkCtxD1Eq (a b : CtxD1) : Bool :=
  let eqC5 (u v : Col5Nat) : Bool :=
    Nat.beq u.r0 v.r0 && Nat.beq u.r1 v.r1 && Nat.beq u.r2 v.r2 && Nat.beq u.r3 v.r3 && Nat.beq u.r4 v.r4
  let eqM5 (u v : Mat5x6Cols) : Bool :=
    eqC5 u.c0 v.c0 && eqC5 u.c1 v.c1 && eqC5 u.c2 v.c2 && eqC5 u.c3 v.c3 && eqC5 u.c4 v.c4 && eqC5 u.c5 v.c5
  let eqNS (u v : NatSOS5) : Bool :=
    Nat.beq u.S v.S && Nat.beq u.a0 v.a0 && Nat.beq u.a1 v.a1 && Nat.beq u.a2 v.a2 &&
    Nat.beq u.a3 v.a3 && Nat.beq u.a4 v.a4 &&
    Nat.beq u.l00 v.l00 && Nat.beq u.l01 v.l01 && Nat.beq u.l02 v.l02 && Nat.beq u.l03 v.l03 && Nat.beq u.l04 v.l04 &&
    Nat.beq u.l11 v.l11 && Nat.beq u.l12 v.l12 && Nat.beq u.l13 v.l13 && Nat.beq u.l14 v.l14 &&
    Nat.beq u.l22 v.l22 && Nat.beq u.l23 v.l23 && Nat.beq u.l24 v.l24 &&
    Nat.beq u.l33 v.l33 && Nat.beq u.l34 v.l34 && Nat.beq u.l44 v.l44
  let rec eqFBs : List FastBall5 → List FastBall5 → Bool
    | [], [] => true
    | x :: xs, y :: ys =>
      Nat.beq x.th0 y.th0 && Nat.beq x.th1 y.th1 && Nat.beq x.th2 y.th2 &&
      Nat.beq x.th3 y.th3 && Nat.beq x.th4 y.th4 &&
      Nat.beq x.A y.A && Nat.beq x.B y.B && Nat.beq x.C y.C && eqFBs xs ys
    | _, _ => false
  Nat.beq a.dG b.dG && Nat.beq a.minQ b.minQ && Nat.beq a.maxQ b.maxQ && Nat.beq a.rem0 b.rem0 &&
  eqM5 a.bm5 b.bm5 && eqM5 a.bmQ b.bmQ && eqM5 a.bzb b.bzb && eqM5 a.vjMB b.vjMB &&
  Nat.beq a.wj0 b.wj0 && Nat.beq a.wj1 b.wj1 && Nat.beq a.wj2 b.wj2 &&
  Nat.beq a.wj3 b.wj3 && Nat.beq a.wj4 b.wj4 && Nat.beq a.wj5 b.wj5 &&
  eqNS a.ns b.ns && eqFBs a.fbs b.fbs

def checkLiftedBall5Col (bm vj : Col5Nat) (wj c0 c1 c2 c3 c4 qNat t0 t1 t2 t3 t4 : Nat) : Bool :=
  match bm, vj with
  | ⟨b0, b1, b2, b3, b4⟩, ⟨v0, v1, v2, v3, v4⟩ =>
    forceNat (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul b0 t0) (Nat.mul b1 t1)) (Nat.mul b2 t2)) (Nat.mul b3 t3)) (Nat.mul b4 t4)) 1024) fun rem =>
    forceNat (if Nat.ble rem (Nat.sub 1024 rem) then rem else Nat.sub 1024 rem) fun dQ =>
    if Nat.ble (Nat.mul 5 dQ) 1024 then false
    else
      forceNat (Nat.sub (Nat.mul 5 dQ) 1024) fun m5Q =>
      forceNat (mbMulAddZB MB v0 c0) fun s0 =>
      forceNat (mbMulAddZB s0 v1 c1) fun s1 =>
      forceNat (mbMulAddZB s1 v2 c2) fun s2 =>
      forceNat (mbMulAddZB s2 v3 c3) fun s3 =>
      forceNat (mbAbs (mbMulAddZB s3 v4 c4)) fun cVjAbs =>
      forceNat (Nat.mul cVjAbs cVjAbs) fun cVj2 =>
      forceNat (Nat.mul qNat wj) fun qWj =>
      Nat.ble cVj2 qWj &&
      Nat.ble (Nat.mul 183500800 (Nat.sub qWj cVj2))
              (Nat.mul (Nat.mul 9 (Nat.mul qNat qNat)) (Nat.mul m5Q m5Q))

def checkLiftedBall5 (bmQ vjMB : Mat5x6Cols) (wj0 wj1 wj2 wj3 wj4 wj5 : Nat)
    (c0 c1 c2 c3 c4 qNat pay : Nat) : Bool :=
  forceNat (Nat.mod pay 1024) fun t0 =>
  forceNat (Nat.div pay 1024) fun p1 =>
  forceNat (Nat.mod p1 1024) fun t1 =>
  forceNat (Nat.div p1 1024) fun p2 =>
  forceNat (Nat.mod p2 1024) fun t2 =>
  forceNat (Nat.div p2 1024) fun p3 =>
  forceNat (Nat.mod p3 1024) fun t3 =>
  forceNat (Nat.mod (Nat.div p3 1024) 1024) fun t4 =>
  let cdot := Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mod c0 1024) t0) (Nat.mul (Nat.mod c1 1024) t1))
    (Nat.mul (Nat.mod c2 1024) t2)) (Nat.mul (Nat.mod c3 1024) t3))
    (Nat.mul (Nat.mod c4 1024) t4)) 1024
  match bmQ, vjMB with
  | ⟨bq0, bq1, bq2, bq3, bq4, bq5⟩, ⟨v0, v1, v2, v3, v4, v5⟩ =>
    Nat.beq cdot 0 &&
    checkLiftedBall5Col bq0 v0 wj0 c0 c1 c2 c3 c4 qNat t0 t1 t2 t3 t4 &&
    checkLiftedBall5Col bq1 v1 wj1 c0 c1 c2 c3 c4 qNat t0 t1 t2 t3 t4 &&
    checkLiftedBall5Col bq2 v2 wj2 c0 c1 c2 c3 c4 qNat t0 t1 t2 t3 t4 &&
    checkLiftedBall5Col bq3 v3 wj3 c0 c1 c2 c3 c4 qNat t0 t1 t2 t3 t4 &&
    checkLiftedBall5Col bq4 v4 wj4 c0 c1 c2 c3 c4 qNat t0 t1 t2 t3 t4 &&
    checkLiftedBall5Col bq5 v5 wj5 c0 c1 c2 c3 c4 qNat t0 t1 t2 t3 t4

def negCol5ZB (eBit : Nat) (c : Col5Nat) : Col5Nat :=
  match c with
  | ⟨r0, r1, r2, r3, r4⟩ =>
    if Nat.beq eBit 1 then ⟨r0, r1, r2, r3, r4⟩
    else ⟨Nat.sub ZB2 r0, Nat.sub ZB2 r1, Nat.sub ZB2 r2, Nat.sub ZB2 r3, Nat.sub ZB2 r4⟩

def negCol5MB (eBit : Nat) (c : Col5Nat) : Col5Nat :=
  match c with
  | ⟨r0, r1, r2, r3, r4⟩ =>
    if Nat.beq eBit 1 then ⟨r0, r1, r2, r3, r4⟩
    else ⟨Nat.sub MB2 r0, Nat.sub MB2 r1, Nat.sub MB2 r2, Nat.sub MB2 r3, Nat.sub MB2 r4⟩

def calcUentry6 (base dG t0 t1 t2 t3 t4 t5 m0 m1 m2 m3 m4 m5 : Nat) : Nat :=
  forceNat (mbMulAddZB base m0 t0) fun s0 =>
  forceNat (mbMulAddZB s0 m1 t1) fun s1 =>
  forceNat (mbMulAddZB s1 m2 t2) fun s2 =>
  forceNat (mbMulAddZB s2 m3 t3) fun s3 =>
  forceNat (mbMulAddZB s3 m4 t4) fun s4 =>
  Nat.div (mbMulAddZB s4 m5 t5) dG

def checkRowU5 (base dG c0 c1 c2 c3 c4 : Nat)
    (p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 : Col5Nat) (tr : Vec6ZB) : Bool :=
  match tr, p0, p1, p2, p3, p4, p5, m0, m1, m2, m3, m4, m5 with
  | ⟨t0, t1, t2, t3, t4, t5⟩,
    ⟨p00,p01,p02,p03,p04⟩, ⟨p10,p11,p12,p13,p14⟩, ⟨p20,p21,p22,p23,p24⟩,
    ⟨p30,p31,p32,p33,p34⟩, ⟨p40,p41,p42,p43,p44⟩, ⟨p50,p51,p52,p53,p54⟩,
    ⟨m00,m01,m02,m03,m04⟩, ⟨m10,m11,m12,m13,m14⟩, ⟨m20,m21,m22,m23,m24⟩,
    ⟨m30,m31,m32,m33,m34⟩, ⟨m40,m41,m42,m43,m44⟩, ⟨m50,m51,m52,m53,m54⟩ =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m00 m10 m20 m30 m40 m50) fun u0 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m01 m11 m21 m31 m41 m51) fun u1 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m02 m12 m22 m32 m42 m52) fun u2 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m03 m13 m23 m33 m43 m53) fun u3 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m04 m14 m24 m34 m44 m54) fun u4 =>
    inZBSmall u0 && inZBSmall u1 && inZBSmall u2 && inZBSmall u3 && inZBSmall u4 &&
    Nat.beq (biasDot5 u0 u1 u2 u3 u4 c0 c1 c2 c3 c4) ZB &&
    Nat.beq (biasDot5 u0 u1 u2 u3 u4 p00 p01 p02 p03 p04) t0 &&
    Nat.beq (biasDot5 u0 u1 u2 u3 u4 p10 p11 p12 p13 p14) t1 &&
    Nat.beq (biasDot5 u0 u1 u2 u3 u4 p20 p21 p22 p23 p24) t2 &&
    Nat.beq (biasDot5 u0 u1 u2 u3 u4 p30 p31 p32 p33 p34) t3 &&
    Nat.beq (biasDot5 u0 u1 u2 u3 u4 p40 p41 p42 p43 p44) t4 &&
    Nat.beq (biasDot5 u0 u1 u2 u3 u4 p50 p51 p52 p53 p54) t5

def checkActiveEdge12 (d2Tree : BTree NodeD2Min) (dG : Nat) (bzb vjMB : Mat5x6Cols)
    (c0 c1 c2 c3 c4 qEdge pay : Nat) : Bool :=
  forceNat (Nat.mod pay 4096) fun tidx =>
  forceNat (Nat.div pay 4096) fun p1 =>
  forceNat (Nat.mod p1 262144) fun sigEnc =>
  forceNat (Nat.div p1 262144) fun epsEnc =>
  match d2Tree.getD tidx dfltD2Min with
  | ⟨⟨tr0, tr1, tr2, tr3⟩, tMinMNum, tMinMDen, tDG⟩ =>
    forceNat (Nat.mod sigEnc 8) fun j0 =>
    forceNat (Nat.mod (Nat.div sigEnc 8) 8) fun j1 =>
    forceNat (Nat.mod (Nat.div sigEnc 64) 8) fun j2 =>
    forceNat (Nat.mod (Nat.div sigEnc 512) 8) fun j3 =>
    forceNat (Nat.mod (Nat.div sigEnc 4096) 8) fun j4 =>
    forceNat (Nat.mod (Nat.div sigEnc 32768) 8) fun j5 =>
    if !(Nat.ble 1 tMinMDen && Nat.beq tDG qEdge &&
         Nat.ble (Nat.mul tMinMNum dG) (Nat.mul qEdge tMinMDen) &&
         validPerm6 j0 j1 j2 j3 j4 j5) then false
    else
      forceNat (Nat.mod epsEnc 2) fun e0 =>
      forceNat (Nat.mod (Nat.div epsEnc 2) 2) fun e1 =>
      forceNat (Nat.mod (Nat.div epsEnc 4) 2) fun e2 =>
      forceNat (Nat.mod (Nat.div epsEnc 8) 2) fun e3 =>
      forceNat (Nat.mod (Nat.div epsEnc 16) 2) fun e4 =>
      forceNat (Nat.mod (Nat.div epsEnc 32) 2) fun e5 =>
      forceCol5 (negCol5ZB e0 (bzb.col j0)) fun p0 =>
      forceCol5 (negCol5ZB e1 (bzb.col j1)) fun p1 =>
      forceCol5 (negCol5ZB e2 (bzb.col j2)) fun p2 =>
      forceCol5 (negCol5ZB e3 (bzb.col j3)) fun p3 =>
      forceCol5 (negCol5ZB e4 (bzb.col j4)) fun p4 =>
      forceCol5 (negCol5ZB e5 (bzb.col j5)) fun p5 =>
      forceCol5 (negCol5MB e0 (vjMB.col j0)) fun m0 =>
      forceCol5 (negCol5MB e1 (vjMB.col j1)) fun m1 =>
      forceCol5 (negCol5MB e2 (vjMB.col j2)) fun m2 =>
      forceCol5 (negCol5MB e3 (vjMB.col j3)) fun m3 =>
      forceCol5 (negCol5MB e4 (vjMB.col j4)) fun m4 =>
      forceCol5 (negCol5MB e5 (vjMB.col j5)) fun m5 =>
      forceNat (Nat.mul ZB dG) fun base =>
      checkRowU5 base dG c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr0 &&
      checkRowU5 base dG c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr1 &&
      checkRowU5 base dG c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr2 &&
      checkRowU5 base dG c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr3

def killedByBalls5 (c0m c1m c2m c3m c4m qNat : Nat) : List FastBall5 → Bool
  | [] => false
  | ⟨th0, th1, th2, th3, th4, fA, fB, fC⟩ :: bs =>
    forceNat (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul c0m th0) (Nat.mul c1m th1)) (Nat.mul c2m th2))
      (Nat.mul c3m th3)) (Nat.mul c4m th4)) 1024) fun dot =>
    let dQ := if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot
    if Nat.ble (Nat.add (Nat.mul fB (Nat.mul dQ dQ)) fC) (Nat.mul qNat fA) then true
    else killedByBalls5 c0m c1m c2m c3m c4m qNat bs

def sos5Loop0 (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (sh0 c1 c2 c3 c4 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c0, es =>
    match ctx with
    | ⟨dG, minQ, maxQ, rem0, bm5, bmQ, bzb, vjMB, wj0, wj1, wj2, wj3, wj4, wj5, ns, fbs⟩ =>
      let lv_b := Nat.sub (Nat.add (Nat.mul ns.l00 c0) sh0) (Nat.mul ZB ns.l00)
      let lva := biasAbs lv_b
      forceNat (Nat.mul ns.a0 (Nat.mul lva lva)) fun term =>
      let res : StepL :=
        if Nat.ble term rem then
          if hz && Nat.beq c0 ZB then .ok es
          else
            match gcd5Opt (biasAbs c0) (biasAbs c1) (biasAbs c2) (biasAbs c3) (biasAbs c4) with
            | none => .fail
            | some g =>
              if !Nat.beq g 1 then .ok es
              else
                let numQ := Nat.sub rem0 (Nat.sub rem term)
                if !Nat.beq (Nat.mod numQ ns.S) 0 then .fail
                else
                  forceNat (Nat.div numQ ns.S) fun qNat =>
                  if !(Nat.ble minQ qNat && Nat.ble qNat maxQ) then .ok es
                  else if killedByBalls5 (Nat.mod c0 1024) (Nat.mod c1 1024) (Nat.mod c2 1024) (Nat.mod c3 1024) (Nat.mod c4 1024) qNat fbs then .ok es
                  else
                    match piC5Mat bm5 (Nat.mod c0 5) (Nat.mod c1 5) (Nat.mod c2 5) (Nat.mod c3 5) (Nat.mod c4 5) with
                    | none => .fail
                    | some m4 =>
                      if !isAdmMod5_4x6 m4 then .ok es
                      else
                        match es with
                        | [] => .fail
                        | e :: rest =>
                          let tag := Nat.mod e 4
                          forceNat (Nat.div e 4) fun pay =>
                          let ok :=
                            if Nat.beq tag 0 then noValidQ4Mod5 m4
                            else if Nat.beq tag 1 then checkLiftedBall5 bmQ vjMB wj0 wj1 wj2 wj3 wj4 wj5 c0 c1 c2 c3 c4 qNat pay
                            else if Nat.beq tag 2 then checkActiveEdge12 d2Tree dG bzb vjMB c0 c1 c2 c3 c4 qNat pay
                            else false
                          if ok then .ok rest else .fail
        else .ok es
      match res with
      | .fail => .fail
      | .ok es' =>
        forceNat (Nat.add c0 1) fun c0' =>
        sos5Loop0 d2Tree ctx sh0 c1 c2 c3 c4 rem hz cnt c0' es'

def sos5Loop1 (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (sh1 c2 c3 c4 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c1, es =>
    let ns := ctx.ns
    let lv_b := Nat.sub (Nat.add (Nat.mul ns.l11 c1) sh1) (Nat.mul ZB ns.l11)
    let lva := biasAbs lv_b
    forceNat (Nat.mul ns.a1 (Nat.mul lva lva)) fun term =>
    let res : StepL :=
      if Nat.ble term rem then
        forceNat (Nat.sub rem term) fun rem' =>
        let hz' := hz && Nat.beq c1 ZB
        match isqrtChecked (Nat.div rem' ns.a0) with
        | none => .fail
        | some rad0 =>
          forceNat (biasMulAdd ZB ns.l01 c1) fun s1 =>
          forceNat (biasMulAdd s1 ns.l02 c2) fun s2 =>
          forceNat (biasMulAdd s2 ns.l03 c3) fun s3 =>
          forceNat (biasMulAdd s3 ns.l04 c4) fun sh0 =>
          match sosBoundsOpt rad0 ns.l00 sh0 hz' with
          | none => .fail
          | some (cnt0, lo0) => sos5Loop0 d2Tree ctx sh0 c1 c2 c3 c4 rem' hz' cnt0 lo0 es
      else .ok es
    match res with
    | .fail => .fail
    | .ok es' =>
      forceNat (Nat.add c1 1) fun c1' =>
      sos5Loop1 d2Tree ctx sh1 c2 c3 c4 rem hz cnt c1' es'

def sos5Loop2 (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (sh2 c3 c4 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c2, es =>
    let ns := ctx.ns
    let lv_b := Nat.sub (Nat.add (Nat.mul ns.l22 c2) sh2) (Nat.mul ZB ns.l22)
    let lva := biasAbs lv_b
    forceNat (Nat.mul ns.a2 (Nat.mul lva lva)) fun term =>
    let res : StepL :=
      if Nat.ble term rem then
        forceNat (Nat.sub rem term) fun rem' =>
        let hz' := hz && Nat.beq c2 ZB
        match isqrtChecked (Nat.div rem' ns.a1) with
        | none => .fail
        | some rad1 =>
          forceNat (biasMulAdd ZB ns.l12 c2) fun s1 =>
          forceNat (biasMulAdd s1 ns.l13 c3) fun s2 =>
          forceNat (biasMulAdd s2 ns.l14 c4) fun sh1 =>
          match sosBoundsOpt rad1 ns.l11 sh1 hz' with
          | none => .fail
          | some (cnt1, lo1) => sos5Loop1 d2Tree ctx sh1 c2 c3 c4 rem' hz' cnt1 lo1 es
      else .ok es
    match res with
    | .fail => .fail
    | .ok es' =>
      forceNat (Nat.add c2 1) fun c2' =>
      sos5Loop2 d2Tree ctx sh2 c3 c4 rem hz cnt c2' es'

def sos5Loop3 (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (sh3 c4 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c3, es =>
    let ns := ctx.ns
    let lv_b := Nat.sub (Nat.add (Nat.mul ns.l33 c3) sh3) (Nat.mul ZB ns.l33)
    let lva := biasAbs lv_b
    forceNat (Nat.mul ns.a3 (Nat.mul lva lva)) fun term =>
    let res : StepL :=
      if Nat.ble term rem then
        forceNat (Nat.sub rem term) fun rem' =>
        let hz' := hz && Nat.beq c3 ZB
        match isqrtChecked (Nat.div rem' ns.a2) with
        | none => .fail
        | some rad2 =>
          forceNat (biasMulAdd ZB ns.l23 c3) fun s1 =>
          forceNat (biasMulAdd s1 ns.l24 c4) fun sh2 =>
          match sosBoundsOpt rad2 ns.l22 sh2 hz' with
          | none => .fail
          | some (cnt2, lo2) => sos5Loop2 d2Tree ctx sh2 c3 c4 rem' hz' cnt2 lo2 es
      else .ok es
    match res with
    | .fail => .fail
    | .ok es' =>
      forceNat (Nat.add c3 1) fun c3' =>
      sos5Loop3 d2Tree ctx sh3 c4 rem hz cnt c3' es'

/-- Work-item descriptor for `D1` slicing: either a contiguous range of `c3` values at fixed `c4`
or a contiguous range of `c2` values at fixed `(c4, c3)`. -/
inductive D1Work where
  | c3Range (c4 sh3 rem3 : Nat) (hz4 : Bool) (lo3 cnt3 : Nat)
  | c2Range (c4 c3 sh2 rem2 : Nat) (hz3 : Bool) (lo2 cnt2 : Nat)

def runD1WorkList (d2Tree : BTree NodeD2Min) (ctx : CtxD1) : List D1Work → List Nat → StepL
  | [], es => .ok es
  | .c3Range c4 sh3 rem3 hz4 lo3 cnt3 :: ws, es =>
    if !(inZBSmall c4 && inZBShift sh3 && inZBSmall lo3 && inZBSmall (Nat.add lo3 cnt3)) then .fail
    else
      match sos5Loop3 d2Tree ctx sh3 c4 rem3 hz4 cnt3 lo3 es with
      | .fail => .fail
      | .ok es' => runD1WorkList d2Tree ctx ws es'
  | .c2Range c4 c3 sh2 rem2 hz3 lo2 cnt2 :: ws, es =>
    if !(inZBSmall c4 && inZBSmall c3 && inZBShift sh2 && inZBSmall lo2 && inZBSmall (Nat.add lo2 cnt2)) then .fail
    else
      match sos5Loop2 d2Tree ctx sh2 c3 c4 rem2 hz3 cnt2 lo2 es with
      | .fail => .fail
      | .ok es' => runD1WorkList d2Tree ctx ws es'

def checkD1WorkSlice (d2Tree : BTree NodeD2Min) (ctx : CtxD1)
    (ws : List D1Work) (es : List Nat) : Bool :=
  match runD1WorkList d2Tree ctx ws es with
  | .ok [] => true
  | _ => false

def coversD1C2 (c4 c3 sh2 rem2 : Nat) (hz3 : Bool) :
    Nat → Nat → Nat → List D1Work → Option (List D1Work)
  | _, 0, _, ws => some ws
  | 0, _ + 1, _, _ => none
  | fuel + 1, remCnt2 + 1, cur2, .c2Range c4' c3' sh2' rem2' hz3' lo2' k2 :: ws =>
    if Nat.beq c4' c4 && Nat.beq c3' c3 && Nat.beq sh2' sh2 && Nat.beq rem2' rem2 &&
       Bool.beq hz3' hz3 && Nat.beq lo2' cur2 && Nat.ble 1 k2 && Nat.ble k2 (remCnt2 + 1) then
      coversD1C2 c4 c3 sh2 rem2 hz3 fuel (Nat.sub (remCnt2 + 1) k2) (Nat.add cur2 k2) ws
    else none
  | _ + 1, _ + 1, _, _ => none

def coversD1C3 (ns : NatSOS5) (c4 sh3 rem3 : Nat) (hz4 : Bool) :
    Nat → Nat → Nat → List D1Work → Option (List D1Work)
  | _, 0, _, ws => some ws
  | 0, _ + 1, _, _ => none
  | fuel + 1, remCnt3 + 1, cur3, ws =>
    match ws with
    | .c3Range c4' sh3' rem3' hz4' lo3' k3 :: rest =>
      if Nat.beq c4' c4 && Nat.beq sh3' sh3 && Nat.beq rem3' rem3 &&
         Bool.beq hz4' hz4 && Nat.beq lo3' cur3 && Nat.ble 1 k3 && Nat.ble k3 (remCnt3 + 1) then
        coversD1C3 ns c4 sh3 rem3 hz4 fuel (Nat.sub (remCnt3 + 1) k3) (Nat.add cur3 k3) rest
      else none
    | _ =>
      let lv_b := Nat.sub (Nat.add (Nat.mul ns.l33 cur3) sh3) (Nat.mul ZB ns.l33)
      let lva := biasAbs lv_b
      let term := Nat.mul ns.a3 (Nat.mul lva lva)
      if Nat.ble term rem3 then
        let rem2 := Nat.sub rem3 term
        let hz3 := hz4 && Nat.beq cur3 ZB
        match isqrtChecked (Nat.div rem2 ns.a2) with
        | none => none
        | some rad2 =>
          let sh2 := biasMulAdd (biasMulAdd ZB ns.l23 cur3) ns.l24 c4
          match sosBoundsOpt rad2 ns.l22 sh2 hz3 with
          | none => none
          | some (cnt2, lo2) =>
            match coversD1C2 c4 cur3 sh2 rem2 hz3 cnt2 cnt2 lo2 ws with
            | none => none
            | some ws' => coversD1C3 ns c4 sh3 rem3 hz4 fuel remCnt3 (Nat.add cur3 1) ws'
      else
        coversD1C3 ns c4 sh3 rem3 hz4 fuel remCnt3 (Nat.add cur3 1) ws

def coversD1C4 (ctx : CtxD1) : Nat → Nat → List D1Work → Option (List D1Work)
  | 0, _, ws => some ws
  | remCnt4 + 1, c4, ws =>
    if !inZBSmall c4 then none
    else
      let ns := ctx.ns
      let lva := Nat.mul (biasAbs c4) ns.l44
      let term := Nat.mul ns.a4 (Nat.mul lva lva)
      if Nat.ble term ctx.rem0 then
        let rem3 := Nat.sub ctx.rem0 term
        let hz4 := Nat.beq c4 ZB
        match isqrtChecked (Nat.div rem3 ns.a3) with
        | none => none
        | some rad3 =>
          let sh3 := biasMulAdd ZB ns.l34 c4
          match sosBoundsOpt rad3 ns.l33 sh3 hz4 with
          | none => none
          | some (cnt3, lo3) =>
            match coversD1C3 ns c4 sh3 rem3 hz4 cnt3 cnt3 lo3 ws with
            | none => none
            | some ws' => coversD1C4 ctx remCnt4 (Nat.add c4 1) ws'
      else
        coversD1C4 ctx remCnt4 (Nat.add c4 1) ws

def checkD1NodeMeta (nd : NodeD1) (balls : List Ball5) (sos : SOS5) (ctx : CtxD1)
    (allWork : List D1Work) : Bool :=
  let G1 := gram5 nd.B
  checkGramInv5 G1 nd.adj nd.dG &&
  checkSOS5 nd.adj sos &&
  balls.all (checkBall5 nd.B nd.dG nd.adj) &&
  match buildCtxD1 nd balls sos with
  | none => false
  | some built =>
    checkCtxD1Eq built ctx &&
    if Nat.ble (Nat.add ctx.maxQ 1) ctx.minQ then allWork.isEmpty
    else
      Nat.ble 1 ctx.ns.l44 &&
      match isqrtChecked (Nat.div ctx.rem0 ctx.ns.a4) with
      | none => false
      | some rad4 =>
        let cnt4 := Nat.add (Nat.div rad4 ctx.ns.l44) 1
        match coversD1C4 ctx cnt4 ZB allWork with
        | some [] => true
        | _ => false

/-! ### Depth `2 → 3` (`d = 4 → 3`) Pure-`Nat` `U'`-Only Verifier & Slicing -/

structure CtxD2 where
  (dG minQ maxQ : Nat)
  (bm5 bmQ bzb vjMB : Mat4x6Cols)
  (wj0 wj1 wj2 wj3 wj4 wj5 : Nat)
  (balls : List Ball4)

def buildMat4x6Cols (B : Mat4x6) (adj : Mat4x4) :
    Option (Mat4x6Cols × Mat4x6Cols × Mat4x6Cols × Mat4x6Cols × (Nat × Nat × Nat × Nat × Nat × Nat)) :=
  let colI (j : Nat) : Vec4 := ⟨B.r0.get j, B.r1.get j, B.r2.get j, B.r3.get j⟩
  let mkM (m : Nat) (j : Nat) : Col4Nat :=
    let b := colI j
    ⟨intModNat b.a0 m, intModNat b.a1 m, intModNat b.a2 m, intModNat b.a3 m⟩
  let mkZB (j : Nat) : Option Col4Nat :=
    let b := colI j
    match intToZB b.a0, intToZB b.a1, intToZB b.a2, intToZB b.a3 with
    | some x0, some x1, some x2, some x3 => some ⟨x0, x1, x2, x3⟩
    | _, _, _, _ => none
  let vjI (j : Nat) : Vec4 :=
    let b := colI j
    ⟨dot4 adj.r0 b, dot4 adj.r1 b, dot4 adj.r2 b, dot4 adj.r3 b⟩
  let mkVj (j : Nat) : Option Col4Nat :=
    let v := vjI j
    match intToMB v.a0, intToMB v.a1, intToMB v.a2, intToMB v.a3 with
    | some x0, some x1, some x2, some x3 => some ⟨x0, x1, x2, x3⟩
    | _, _, _, _ => none
  let wjI (j : Nat) : Int := dot4 (colI j) (vjI j)
  if !(intNonneg (wjI 0) && intNonneg (wjI 1) && intNonneg (wjI 2) &&
       intNonneg (wjI 3) && intNonneg (wjI 4) && intNonneg (wjI 5)) then none
  else
    match mkZB 0, mkZB 1, mkZB 2, mkZB 3, mkZB 4, mkZB 5,
          mkVj 0, mkVj 1, mkVj 2, mkVj 3, mkVj 4, mkVj 5 with
    | some bz0, some bz1, some bz2, some bz3, some bz4, some bz5,
      some vj0, some vj1, some vj2, some vj3, some vj4, some vj5 =>
      some (⟨mkM 5 0, mkM 5 1, mkM 5 2, mkM 5 3, mkM 5 4, mkM 5 5⟩,
            ⟨mkM 1024 0, mkM 1024 1, mkM 1024 2, mkM 1024 3, mkM 1024 4, mkM 1024 5⟩,
            ⟨bz0, bz1, bz2, bz3, bz4, bz5⟩,
            ⟨vj0, vj1, vj2, vj3, vj4, vj5⟩,
            ((wjI 0).natAbs, (wjI 1).natAbs, (wjI 2).natAbs,
             (wjI 3).natAbs, (wjI 4).natAbs, (wjI 5).natAbs))
    | _, _, _, _, _, _, _, _, _, _, _, _ => none

def buildCtxD2 (nd : NodeD2) (balls : List Ball4) : Option CtxD2 :=
  if !Nat.ble 1 nd.minMDen then none
  else
    match balls, buildMat4x6Cols nd.B nd.adj with
    | b0 :: _, some (bm5, bmQ, bzb, vjMB, (w0, w1, w2, w3, w4, w5)) =>
      let numHi := nd.dG * 7 * b0.rden
      let denHi := 12 * b0.rnum
      if !Nat.ble 1 numHi || !Nat.ble 1 denHi then none
      else
        let maxQ := Nat.div (Nat.sub numHi 1) denHi
        let numLo := 3 * nd.dG * nd.minMNum
        let denLo := 4 * nd.minMDen
        let minQ := Nat.div (Nat.add numLo (Nat.sub denLo 1)) denLo
        some ⟨nd.dG, minQ, maxQ, bm5, bmQ, bzb, vjMB, w0, w1, w2, w3, w4, w5, balls⟩
    | _, _ => none

def checkCtxD2Eq (a b : CtxD2) : Bool :=
  let eqC4 (u v : Col4Nat) : Bool :=
    Nat.beq u.r0 v.r0 && Nat.beq u.r1 v.r1 && Nat.beq u.r2 v.r2 && Nat.beq u.r3 v.r3
  let eqM4 (u v : Mat4x6Cols) : Bool :=
    eqC4 u.c0 v.c0 && eqC4 u.c1 v.c1 && eqC4 u.c2 v.c2 && eqC4 u.c3 v.c3 && eqC4 u.c4 v.c4 && eqC4 u.c5 v.c5
  let rec eqBs : List Ball4 → List Ball4 → Bool
    | [], [] => true
    | x :: xs, y :: ys =>
      Nat.beq x.th0 y.th0 && Nat.beq x.th1 y.th1 && Nat.beq x.th2 y.th2 &&
      Nat.beq x.th3 y.th3 && Nat.beq x.rnum y.rnum && Nat.beq x.rden y.rden && eqBs xs ys
    | _, _ => false
  Nat.beq a.dG b.dG && Nat.beq a.minQ b.minQ && Nat.beq a.maxQ b.maxQ &&
  eqM4 a.bm5 b.bm5 && eqM4 a.bmQ b.bmQ && eqM4 a.bzb b.bzb && eqM4 a.vjMB b.vjMB &&
  Nat.beq a.wj0 b.wj0 && Nat.beq a.wj1 b.wj1 && Nat.beq a.wj2 b.wj2 &&
  Nat.beq a.wj3 b.wj3 && Nat.beq a.wj4 b.wj4 && Nat.beq a.wj5 b.wj5 &&
  eqBs a.balls b.balls

def checkLiftedBall4Col (bm vj : Col4Nat) (wj c0 c1 c2 c3 qNat t0 t1 t2 t3 : Nat) : Bool :=
  match bm, vj with
  | ⟨b0, b1, b2, b3⟩, ⟨v0, v1, v2, v3⟩ =>
    forceNat (Nat.mod (Nat.add (Nat.add (Nat.add
      (Nat.mul b0 t0) (Nat.mul b1 t1)) (Nat.mul b2 t2)) (Nat.mul b3 t3)) 1024) fun rem =>
    forceNat (if Nat.ble rem (Nat.sub 1024 rem) then rem else Nat.sub 1024 rem) fun dQ =>
    if Nat.ble (Nat.mul 5 dQ) 1024 then false
    else
      forceNat (Nat.sub (Nat.mul 5 dQ) 1024) fun m5Q =>
      forceNat (mbMulAddZB MB v0 c0) fun s0 =>
      forceNat (mbMulAddZB s0 v1 c1) fun s1 =>
      forceNat (mbMulAddZB s1 v2 c2) fun s2 =>
      forceNat (mbAbs (mbMulAddZB s2 v3 c3)) fun cVjAbs =>
      forceNat (Nat.mul cVjAbs cVjAbs) fun cVj2 =>
      forceNat (Nat.mul qNat wj) fun qWj =>
      Nat.ble cVj2 qWj &&
      Nat.ble (Nat.mul 26214400 (Nat.sub qWj cVj2))
              (Nat.mul (Nat.mul 3 (Nat.mul qNat qNat)) (Nat.mul m5Q m5Q))

def checkLiftedBall4 (bmQ vjMB : Mat4x6Cols) (wj0 wj1 wj2 wj3 wj4 wj5 : Nat)
    (c0 c1 c2 c3 qNat pay : Nat) : Bool :=
  forceNat (Nat.mod pay 1024) fun t0 =>
  forceNat (Nat.div pay 1024) fun p1 =>
  forceNat (Nat.mod p1 1024) fun t1 =>
  forceNat (Nat.div p1 1024) fun p2 =>
  forceNat (Nat.mod p2 1024) fun t2 =>
  forceNat (Nat.mod (Nat.div p2 1024) 1024) fun t3 =>
  let cdot := Nat.mod (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mod c0 1024) t0) (Nat.mul (Nat.mod c1 1024) t1))
    (Nat.mul (Nat.mod c2 1024) t2)) (Nat.mul (Nat.mod c3 1024) t3)) 1024
  match bmQ, vjMB with
  | ⟨bq0, bq1, bq2, bq3, bq4, bq5⟩, ⟨v0, v1, v2, v3, v4, v5⟩ =>
    Nat.beq cdot 0 &&
    checkLiftedBall4Col bq0 v0 wj0 c0 c1 c2 c3 qNat t0 t1 t2 t3 &&
    checkLiftedBall4Col bq1 v1 wj1 c0 c1 c2 c3 qNat t0 t1 t2 t3 &&
    checkLiftedBall4Col bq2 v2 wj2 c0 c1 c2 c3 qNat t0 t1 t2 t3 &&
    checkLiftedBall4Col bq3 v3 wj3 c0 c1 c2 c3 qNat t0 t1 t2 t3 &&
    checkLiftedBall4Col bq4 v4 wj4 c0 c1 c2 c3 qNat t0 t1 t2 t3 &&
    checkLiftedBall4Col bq5 v5 wj5 c0 c1 c2 c3 qNat t0 t1 t2 t3

def negCol4ZB (eBit : Nat) (c : Col4Nat) : Col4Nat :=
  match c with
  | ⟨r0, r1, r2, r3⟩ =>
    if Nat.beq eBit 1 then ⟨r0, r1, r2, r3⟩
    else ⟨Nat.sub ZB2 r0, Nat.sub ZB2 r1, Nat.sub ZB2 r2, Nat.sub ZB2 r3⟩

def negCol4MB (eBit : Nat) (c : Col4Nat) : Col4Nat :=
  match c with
  | ⟨r0, r1, r2, r3⟩ =>
    if Nat.beq eBit 1 then ⟨r0, r1, r2, r3⟩
    else ⟨Nat.sub MB2 r0, Nat.sub MB2 r1, Nat.sub MB2 r2, Nat.sub MB2 r3⟩

def checkRowU4 (base dG c0 c1 c2 c3 : Nat)
    (p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 : Col4Nat) (tr : Vec6ZB) : Bool :=
  match tr, p0, p1, p2, p3, p4, p5, m0, m1, m2, m3, m4, m5 with
  | ⟨t0, t1, t2, t3, t4, t5⟩,
    ⟨p00,p01,p02,p03⟩, ⟨p10,p11,p12,p13⟩, ⟨p20,p21,p22,p23⟩,
    ⟨p30,p31,p32,p33⟩, ⟨p40,p41,p42,p43⟩, ⟨p50,p51,p52,p53⟩,
    ⟨m00,m01,m02,m03⟩, ⟨m10,m11,m12,m13⟩, ⟨m20,m21,m22,m23⟩,
    ⟨m30,m31,m32,m33⟩, ⟨m40,m41,m42,m43⟩, ⟨m50,m51,m52,m53⟩ =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m00 m10 m20 m30 m40 m50) fun u0 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m01 m11 m21 m31 m41 m51) fun u1 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m02 m12 m22 m32 m42 m52) fun u2 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m03 m13 m23 m33 m43 m53) fun u3 =>
    inZBSmall u0 && inZBSmall u1 && inZBSmall u2 && inZBSmall u3 &&
    Nat.beq (biasDot4 u0 u1 u2 u3 c0 c1 c2 c3) ZB &&
    Nat.beq (biasDot4 u0 u1 u2 u3 p00 p01 p02 p03) t0 &&
    Nat.beq (biasDot4 u0 u1 u2 u3 p10 p11 p12 p13) t1 &&
    Nat.beq (biasDot4 u0 u1 u2 u3 p20 p21 p22 p23) t2 &&
    Nat.beq (biasDot4 u0 u1 u2 u3 p30 p31 p32 p33) t3 &&
    Nat.beq (biasDot4 u0 u1 u2 u3 p40 p41 p42 p43) t4 &&
    Nat.beq (biasDot4 u0 u1 u2 u3 p50 p51 p52 p53) t5

def checkActiveEdge23 (d3Tree : BTree NodeD3Min) (dG : Nat) (bzb vjMB : Mat4x6Cols)
    (c0 c1 c2 c3 qEdge pay : Nat) : Bool :=
  forceNat (Nat.mod pay 4096) fun tidx =>
  forceNat (Nat.div pay 4096) fun p1 =>
  forceNat (Nat.mod p1 262144) fun sigEnc =>
  forceNat (Nat.div p1 262144) fun epsEnc =>
  match d3Tree.getD tidx dfltD3Min with
  | ⟨⟨tr0, tr1, tr2⟩, tMinMNum, tMinMDen, tDG⟩ =>
    forceNat (Nat.mod sigEnc 8) fun j0 =>
    forceNat (Nat.mod (Nat.div sigEnc 8) 8) fun j1 =>
    forceNat (Nat.mod (Nat.div sigEnc 64) 8) fun j2 =>
    forceNat (Nat.mod (Nat.div sigEnc 512) 8) fun j3 =>
    forceNat (Nat.mod (Nat.div sigEnc 4096) 8) fun j4 =>
    forceNat (Nat.mod (Nat.div sigEnc 32768) 8) fun j5 =>
    if !(Nat.ble 1 tMinMDen && Nat.beq tDG qEdge &&
         Nat.ble (Nat.mul tMinMNum dG) (Nat.mul qEdge tMinMDen) &&
         validPerm6 j0 j1 j2 j3 j4 j5) then false
    else
      forceNat (Nat.mod epsEnc 2) fun e0 =>
      forceNat (Nat.mod (Nat.div epsEnc 2) 2) fun e1 =>
      forceNat (Nat.mod (Nat.div epsEnc 4) 2) fun e2 =>
      forceNat (Nat.mod (Nat.div epsEnc 8) 2) fun e3 =>
      forceNat (Nat.mod (Nat.div epsEnc 16) 2) fun e4 =>
      forceNat (Nat.mod (Nat.div epsEnc 32) 2) fun e5 =>
      forceCol4 (negCol4ZB e0 (bzb.col j0)) fun p0 =>
      forceCol4 (negCol4ZB e1 (bzb.col j1)) fun p1 =>
      forceCol4 (negCol4ZB e2 (bzb.col j2)) fun p2 =>
      forceCol4 (negCol4ZB e3 (bzb.col j3)) fun p3 =>
      forceCol4 (negCol4ZB e4 (bzb.col j4)) fun p4 =>
      forceCol4 (negCol4ZB e5 (bzb.col j5)) fun p5 =>
      forceCol4 (negCol4MB e0 (vjMB.col j0)) fun m0 =>
      forceCol4 (negCol4MB e1 (vjMB.col j1)) fun m1 =>
      forceCol4 (negCol4MB e2 (vjMB.col j2)) fun m2 =>
      forceCol4 (negCol4MB e3 (vjMB.col j3)) fun m3 =>
      forceCol4 (negCol4MB e4 (vjMB.col j4)) fun m4 =>
      forceCol4 (negCol4MB e5 (vjMB.col j5)) fun m5 =>
      forceNat (Nat.mul ZB dG) fun base =>
      checkRowU4 base dG c0 c1 c2 c3 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr0 &&
      checkRowU4 base dG c0 c1 c2 c3 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr1 &&
      checkRowU4 base dG c0 c1 c2 c3 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 tr2

def killedByBalls4 (c0m c1m c2m c3m qNat : Nat) : List FastBall4 → Bool
  | [] => false
  | ⟨th0, th1, th2, th3, fA, fB, fC⟩ :: bs =>
    forceNat (Nat.mod (Nat.add (Nat.add (Nat.add
      (Nat.mul c0m th0) (Nat.mul c1m th1)) (Nat.mul c2m th2)) (Nat.mul c3m th3)) 1024) fun dot =>
    let dQ := if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot
    if Nat.ble (Nat.add (Nat.mul fB (Nat.mul dQ dQ)) fC) (Nat.mul qNat fA) then true
    else killedByBalls4 c0m c1m c2m c3m qNat bs

def sos4Loop0 (d3Tree : BTree NodeD3Min) (ctx : CtxD2) (mwZB : Mat4x4ZB)
    (ns : NatSOS4) (rem0 : Nat) (fbs : List FastBall4)
    (sh0 c1 c2 c3 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c0, es =>
    match ctx, mwZB with
    | ⟨dG, minQ, maxQ, bm5, bmQ, bzb, vjMB, wj0, wj1, wj2, wj3, wj4, wj5, _⟩,
      ⟨mr0, mr1, mr2, mr3⟩ =>
      let lv_b := Nat.sub (Nat.add (Nat.mul ns.l00 c0) sh0) (Nat.mul ZB ns.l00)
      let lva := biasAbs lv_b
      forceNat (Nat.mul ns.a0 (Nat.mul lva lva)) fun term =>
      let res : StepL :=
        if Nat.ble term rem then
          if hz && Nat.beq c0 ZB then .ok es
          else
            match gcd4Opt (biasAbs c0) (biasAbs c1) (biasAbs c2) (biasAbs c3) with
            | none => .fail
            | some gSub =>
              if !Nat.beq gSub 1 then .ok es
              else
                let numQ := Nat.sub rem0 (Nat.sub rem term)
                if !Nat.beq (Nat.mod numQ ns.S) 0 then .fail
                else
                  forceNat (Nat.div numQ ns.S) fun qNat =>
                  if !(Nat.ble minQ qNat && Nat.ble qNat maxQ) then .ok es
                  else if killedByBalls4 (Nat.mod c0 1024) (Nat.mod c1 1024) (Nat.mod c2 1024) (Nat.mod c3 1024) qNat fbs then .ok es
                  else
                    forceNat (biasDot4 mr0.r0 mr0.r1 mr0.r2 mr0.r3 c0 c1 c2 c3) fun co0 =>
                    forceNat (biasDot4 mr1.r0 mr1.r1 mr1.r2 mr1.r3 c0 c1 c2 c3) fun co1 =>
                    forceNat (biasDot4 mr2.r0 mr2.r1 mr2.r2 mr2.r3 c0 c1 c2 c3) fun co2 =>
                    forceNat (biasDot4 mr3.r0 mr3.r1 mr3.r2 mr3.r3 c0 c1 c2 c3) fun co3 =>
                    if !(inZBSmall co0 && inZBSmall co1 && inZBSmall co2 && inZBSmall co3) then .fail
                    else
                      match gcd4Opt (biasAbs co0) (biasAbs co1) (biasAbs co2) (biasAbs co3) with
                      | none => .fail
                      | some gOrig =>
                        if !Nat.beq gOrig 1 then .ok es
                        else
                          match piC4Mat bm5 (Nat.mod co0 5) (Nat.mod co1 5) (Nat.mod co2 5) (Nat.mod co3 5) with
                          | none => .fail
                          | some m3 =>
                            if !isAdmMod5_3x6 m3 then .ok es
                            else
                              match es with
                              | [] => .fail
                              | e :: rest =>
                                let tag := Nat.mod e 4
                                forceNat (Nat.div e 4) fun pay =>
                                let ok :=
                                  if Nat.beq tag 1 then checkLiftedBall4 bmQ vjMB wj0 wj1 wj2 wj3 wj4 wj5 co0 co1 co2 co3 qNat pay
                                  else if Nat.beq tag 2 then checkActiveEdge23 d3Tree dG bzb vjMB co0 co1 co2 co3 qNat pay
                                  else false
                                if ok then .ok rest else .fail
        else .ok es
      match res with
      | .fail => .fail
      | .ok es' =>
        forceNat (Nat.add c0 1) fun c0' =>
        sos4Loop0 d3Tree ctx mwZB ns rem0 fbs sh0 c1 c2 c3 rem hz cnt c0' es'

def sos4Loop1 (d3Tree : BTree NodeD3Min) (ctx : CtxD2) (mwZB : Mat4x4ZB)
    (ns : NatSOS4) (rem0 : Nat) (fbs : List FastBall4)
    (sh1 c2 c3 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c1, es =>
    let lv_b := Nat.sub (Nat.add (Nat.mul ns.l11 c1) sh1) (Nat.mul ZB ns.l11)
    let lva := biasAbs lv_b
    forceNat (Nat.mul ns.a1 (Nat.mul lva lva)) fun term =>
    let res : StepL :=
      if Nat.ble term rem then
        forceNat (Nat.sub rem term) fun rem' =>
        let hz' := hz && Nat.beq c1 ZB
        match isqrtChecked (Nat.div rem' ns.a0) with
        | none => .fail
        | some rad0 =>
          forceNat (biasMulAdd ZB ns.l01 c1) fun s1 =>
          forceNat (biasMulAdd s1 ns.l02 c2) fun s2 =>
          forceNat (biasMulAdd s2 ns.l03 c3) fun sh0 =>
          match sosBoundsOpt rad0 ns.l00 sh0 hz' with
          | none => .fail
          | some (cnt0, lo0) => sos4Loop0 d3Tree ctx mwZB ns rem0 fbs sh0 c1 c2 c3 rem' hz' cnt0 lo0 es
      else .ok es
    match res with
    | .fail => .fail
    | .ok es' =>
      forceNat (Nat.add c1 1) fun c1' =>
      sos4Loop1 d3Tree ctx mwZB ns rem0 fbs sh1 c2 c3 rem hz cnt c1' es'

def sos4Loop2 (d3Tree : BTree NodeD3Min) (ctx : CtxD2) (mwZB : Mat4x4ZB)
    (ns : NatSOS4) (rem0 : Nat) (fbs : List FastBall4)
    (sh2 c3 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c2, es =>
    let lv_b := Nat.sub (Nat.add (Nat.mul ns.l22 c2) sh2) (Nat.mul ZB ns.l22)
    let lva := biasAbs lv_b
    forceNat (Nat.mul ns.a2 (Nat.mul lva lva)) fun term =>
    let res : StepL :=
      if Nat.ble term rem then
        forceNat (Nat.sub rem term) fun rem' =>
        let hz' := hz && Nat.beq c2 ZB
        match isqrtChecked (Nat.div rem' ns.a1) with
        | none => .fail
        | some rad1 =>
          forceNat (biasMulAdd ZB ns.l12 c2) fun s1 =>
          forceNat (biasMulAdd s1 ns.l13 c3) fun sh1 =>
          match sosBoundsOpt rad1 ns.l11 sh1 hz' with
          | none => .fail
          | some (cnt1, lo1) => sos4Loop1 d3Tree ctx mwZB ns rem0 fbs sh1 c2 c3 rem' hz' cnt1 lo1 es
      else .ok es
    match res with
    | .fail => .fail
    | .ok es' =>
      forceNat (Nat.add c2 1) fun c2' =>
      sos4Loop2 d3Tree ctx mwZB ns rem0 fbs sh2 c3 rem hz cnt c2' es'

def sos4Loop3 (d3Tree : BTree NodeD3Min) (ctx : CtxD2) (mwZB : Mat4x4ZB)
    (ns : NatSOS4) (rem0 : Nat) (fbs : List FastBall4) :
    Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c3, es =>
    if !inZBSmall c3 then .fail
    else
      let lva := Nat.mul (biasAbs c3) ns.l33
      forceNat (Nat.mul ns.a3 (Nat.mul lva lva)) fun term =>
      let res : StepL :=
        if Nat.ble term rem0 then
          forceNat (Nat.sub rem0 term) fun rem' =>
          let hz' := Nat.beq c3 ZB
          match isqrtChecked (Nat.div rem' ns.a2) with
          | none => .fail
          | some rad2 =>
            forceNat (biasMulAdd ZB ns.l23 c3) fun sh2 =>
            match sosBoundsOpt rad2 ns.l22 sh2 hz' with
            | none => .fail
            | some (cnt2, lo2) => sos4Loop2 d3Tree ctx mwZB ns rem0 fbs sh2 c3 rem' hz' cnt2 lo2 es
        else .ok es
      match res with
      | .fail => .fail
      | .ok es' =>
        forceNat (Nat.add c3 1) fun c3' =>
        sos4Loop3 d3Tree ctx mwZB ns rem0 fbs cnt c3' es'

def runD2LinesLoop (d3Tree : BTree NodeD3Min) (adj2 : Mat4x4) (ctx : CtxD2) :
    List (Nat × Nat × Nat × Nat) → List (Mat4x4 × SOS4) → List Nat → StepL
  | [], [], es => .ok es
  | w :: ws, (Mw, sos) :: ss, es =>
    if !checkSublat4 w Mw then .fail
    else
      let adjW := quadAdj4 Mw adj2
      if !checkSOS4 adjW sos then .fail
      else
        match mat4ToZB Mw, toNatSOS4 sos with
        | some mwZB, some ns =>
          if !Nat.ble 1 ns.l33 then .fail
          else
            let fbs := ctx.balls.map fun b =>
              let thV : Vec4 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int), (b.th3 : Int)⟩
              let c0 := Vec4.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0 Mw.r3.a0
              let c1 := Vec4.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1 Mw.r3.a1
              let c2 := Vec4.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2 Mw.r3.a2
              let c3 := Vec4.mk Mw.r0.a3 Mw.r1.a3 Mw.r2.a3 Mw.r3.a3
              FastBall4.mk
                (intModNat (dot4 c0 thV) 1024) (intModNat (dot4 c1 thV) 1024)
                (intModNat (dot4 c2 thV) 1024) (intModNat (dot4 c3 thV) 1024)
                (1048576 * (3 * b.rnum)) (3 * ctx.dG * b.rden) (1048576 * (ctx.dG * b.rden))
            let rem0 := Nat.mul ns.S ctx.maxQ
            match isqrtChecked (Nat.div rem0 ns.a3) with
            | none => .fail
            | some rad3 =>
              forceNat (Nat.add (Nat.div rad3 ns.l33) 1) fun cnt3 =>
              match sos4Loop3 d3Tree ctx mwZB ns rem0 fbs cnt3 ZB es with
              | .fail => .fail
              | .ok es' => runD2LinesLoop d3Tree adj2 ctx ws ss es'
        | _, _ => .fail
  | _, _, _ => .fail

def checkD2NodeMeta (nd : NodeD2) (balls : List Ball4) (ctx : CtxD2)
    (ws : List (Nat × Nat × Nat × Nat)) : Bool :=
  let G2 := gram4 nd.B
  checkGramInv4 G2 nd.adj nd.dG &&
  balls.all (checkBall4 nd.B nd.dG nd.adj) &&
  match buildCtxD2 nd balls with
  | none => false
  | some built =>
    checkCtxD2Eq built ctx &&
    if Nat.ble (Nat.add ctx.maxQ 1) ctx.minQ then ws.isEmpty
    else
      let eqW (a b : Nat × Nat × Nat × Nat) : Bool :=
        Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2
      let rec eqWs : List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat) → Bool
        | [], [] => true
        | x :: xs, y :: ys => eqW x y && eqWs xs ys
        | _, _ => false
      eqWs ws (validD2Lines nd.B)

def checkD2LinesSlice (d3Tree : BTree NodeD3Min) (adj2 : Mat4x4) (ctx : CtxD2)
    (wsSlice : List (Nat × Nat × Nat × Nat)) (subsSlice : List (Mat4x4 × SOS4))
    (es : List Nat) : Bool :=
  match runD2LinesLoop d3Tree adj2 ctx wsSlice subsSlice es with
  | .ok [] => true
  | _ => false

def checkD2FullNode (d3Tree : BTree NodeD3Min) (nd : NodeD2) (balls : List Ball4)
    (subs : List (Mat4x4 × SOS4)) (es : List Nat) : Bool :=
  let G2 := gram4 nd.B
  if !checkGramInv4 G2 nd.adj nd.dG then false
  else if !balls.all (checkBall4 nd.B nd.dG nd.adj) then false
  else
    match buildCtxD2 nd balls with
    | none => false
    | some ctx =>
      if Nat.ble (Nat.add ctx.maxQ 1) ctx.minQ then es.isEmpty
      else
        let ws := validD2Lines nd.B
        checkD2LinesSlice d3Tree nd.adj ctx ws subs es

/-! ### Depth `3 → 4` (`d = 3 → 2`) Pure-`Nat` `U'`-Only + Rational `1/5`-Witness Verifier -/

structure CtxD3 where
  (dG minQ maxQ : Nat)
  (bm5 bzb vjMB : Mat3x6Cols)
  (balls : List Ball3)

def buildMat3x6Cols (B : Mat3x6) (adj : Mat3x3) :
    Option (Mat3x6Cols × Mat3x6Cols × Mat3x6Cols) :=
  let colI (j : Nat) : Vec3 := ⟨B.r0.get j, B.r1.get j, B.r2.get j⟩
  let mkM5 (j : Nat) : Col3Nat :=
    let b := colI j
    ⟨intModNat b.a0 5, intModNat b.a1 5, intModNat b.a2 5⟩
  let mkZB (j : Nat) : Option Col3Nat :=
    let b := colI j
    match intToZB b.a0, intToZB b.a1, intToZB b.a2 with
    | some x0, some x1, some x2 => some ⟨x0, x1, x2⟩
    | _, _, _ => none
  let vjI (j : Nat) : Vec3 :=
    let b := colI j
    ⟨dot3 adj.r0 b, dot3 adj.r1 b, dot3 adj.r2 b⟩
  let mkVj (j : Nat) : Option Col3Nat :=
    let v := vjI j
    match intToMB v.a0, intToMB v.a1, intToMB v.a2 with
    | some x0, some x1, some x2 => some ⟨x0, x1, x2⟩
    | _, _, _ => none
  match mkZB 0, mkZB 1, mkZB 2, mkZB 3, mkZB 4, mkZB 5,
        mkVj 0, mkVj 1, mkVj 2, mkVj 3, mkVj 4, mkVj 5 with
  | some bz0, some bz1, some bz2, some bz3, some bz4, some bz5,
    some vj0, some vj1, some vj2, some vj3, some vj4, some vj5 =>
    some (⟨mkM5 0, mkM5 1, mkM5 2, mkM5 3, mkM5 4, mkM5 5⟩,
          ⟨bz0, bz1, bz2, bz3, bz4, bz5⟩,
          ⟨vj0, vj1, vj2, vj3, vj4, vj5⟩)
  | _, _, _, _, _, _, _, _, _, _, _, _ => none

def buildCtxD3 (nd : NodeD3) (balls : List Ball3) : Option CtxD3 :=
  if !Nat.ble 1 nd.minMDen then none
  else
    match balls, buildMat3x6Cols nd.B nd.adj with
    | b0 :: _, some (bm5, bzb, vjMB) =>
      let numHi := nd.dG * 3 * b0.rden
      let denHi := 12 * b0.rnum
      if !Nat.ble 1 numHi || !Nat.ble 1 denHi then none
      else
        let maxQ := Nat.div (Nat.sub numHi 1) denHi
        let numLo := 3 * nd.dG * nd.minMNum
        let denLo := 4 * nd.minMDen
        let minQ := Nat.div (Nat.add numLo (Nat.sub denLo 1)) denLo
        some ⟨nd.dG, minQ, maxQ, bm5, bzb, vjMB, balls⟩
    | _, _ => none

def zbModQ (xb q qm1ZB : Nat) : Nat :=
  Nat.mod (Nat.add xb qm1ZB) q

def checkLiftedRat3Col (bcol : Col3Nat) (q qm1ZB r0 r1 r2 : Nat) : Bool :=
  match bcol with
  | ⟨b0, b1, b2⟩ =>
    let rem := Nat.mod (Nat.add (Nat.add
      (Nat.mul (zbModQ b0 q qm1ZB) r0)
      (Nat.mul (zbModQ b1 q qm1ZB) r1))
      (Nat.mul (zbModQ b2 q qm1ZB) r2)) q
    let d := if Nat.ble rem (Nat.sub q rem) then rem else Nat.sub q rem
    Nat.ble q (Nat.mul 5 d)

def checkLiftedRat3 (bzb : Mat3x6Cols) (co0 co1 co2 pay : Nat) : Bool :=
  forceNat (Nat.mod pay 128) fun q =>
  if !(Nat.ble 2 q && Nat.ble q 64) then false
  else
    forceNat (Nat.div pay 128) fun p1 =>
    forceNat (Nat.mod p1 128) fun r0 =>
    forceNat (Nat.div p1 128) fun p2 =>
    forceNat (Nat.mod p2 128) fun r1 =>
    forceNat (Nat.mod (Nat.div p2 128) 128) fun r2 =>
    if !(Nat.ble (Nat.add r0 1) q && Nat.ble (Nat.add r1 1) q && Nat.ble (Nat.add r2 1) q) then false
    else
      forceNat (Nat.mul (Nat.sub q 1) ZB) fun qm1ZB =>
      let cdot := Nat.mod (Nat.add (Nat.add
        (Nat.mul (zbModQ co0 q qm1ZB) r0)
        (Nat.mul (zbModQ co1 q qm1ZB) r1))
        (Nat.mul (zbModQ co2 q qm1ZB) r2)) q
      match bzb with
      | ⟨bc0, bc1, bc2, bc3, bc4, bc5⟩ =>
        Nat.beq cdot 0 &&
        checkLiftedRat3Col bc0 q qm1ZB r0 r1 r2 &&
        checkLiftedRat3Col bc1 q qm1ZB r0 r1 r2 &&
        checkLiftedRat3Col bc2 q qm1ZB r0 r1 r2 &&
        checkLiftedRat3Col bc3 q qm1ZB r0 r1 r2 &&
        checkLiftedRat3Col bc4 q qm1ZB r0 r1 r2 &&
        checkLiftedRat3Col bc5 q qm1ZB r0 r1 r2

def negCol3ZB (eBit : Nat) (c : Col3Nat) : Col3Nat :=
  match c with
  | ⟨r0, r1, r2⟩ =>
    if Nat.beq eBit 1 then ⟨r0, r1, r2⟩
    else ⟨Nat.sub ZB2 r0, Nat.sub ZB2 r1, Nat.sub ZB2 r2⟩

def negCol3MB (eBit : Nat) (c : Col3Nat) : Col3Nat :=
  match c with
  | ⟨r0, r1, r2⟩ =>
    if Nat.beq eBit 1 then ⟨r0, r1, r2⟩
    else ⟨Nat.sub MB2 r0, Nat.sub MB2 r1, Nat.sub MB2 r2⟩

def checkRowU3 (base dG c0 c1 c2 : Nat)
    (p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 : Col3Nat) (tr : Vec6ZB) : Bool :=
  match tr, p0, p1, p2, p3, p4, p5, m0, m1, m2, m3, m4, m5 with
  | ⟨t0, t1, t2, t3, t4, t5⟩,
    ⟨p00,p01,p02⟩, ⟨p10,p11,p12⟩, ⟨p20,p21,p22⟩,
    ⟨p30,p31,p32⟩, ⟨p40,p41,p42⟩, ⟨p50,p51,p52⟩,
    ⟨m00,m01,m02⟩, ⟨m10,m11,m12⟩, ⟨m20,m21,m22⟩,
    ⟨m30,m31,m32⟩, ⟨m40,m41,m42⟩, ⟨m50,m51,m52⟩ =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m00 m10 m20 m30 m40 m50) fun u0 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m01 m11 m21 m31 m41 m51) fun u1 =>
    forceNat (calcUentry6 base dG t0 t1 t2 t3 t4 t5 m02 m12 m22 m32 m42 m52) fun u2 =>
    inZBSmall u0 && inZBSmall u1 && inZBSmall u2 &&
    Nat.beq (biasDot3 u0 u1 u2 c0 c1 c2) ZB &&
    Nat.beq (biasDot3 u0 u1 u2 p00 p01 p02) t0 &&
    Nat.beq (biasDot3 u0 u1 u2 p10 p11 p12) t1 &&
    Nat.beq (biasDot3 u0 u1 u2 p20 p21 p22) t2 &&
    Nat.beq (biasDot3 u0 u1 u2 p30 p31 p32) t3 &&
    Nat.beq (biasDot3 u0 u1 u2 p40 p41 p42) t4 &&
    Nat.beq (biasDot3 u0 u1 u2 p50 p51 p52) t5

def checkActiveEdge34 (dG : Nat) (bzb vjMB : Mat3x6Cols)
    (c0 c1 c2 qEdge pay : Nat) : Bool :=
  forceNat (Nat.mod pay 262144) fun sigEnc =>
  forceNat (Nat.div pay 262144) fun epsEnc =>
  forceNat (Nat.mod sigEnc 8) fun j0 =>
  forceNat (Nat.mod (Nat.div sigEnc 8) 8) fun j1 =>
  forceNat (Nat.mod (Nat.div sigEnc 64) 8) fun j2 =>
  forceNat (Nat.mod (Nat.div sigEnc 512) 8) fun j3 =>
  forceNat (Nat.mod (Nat.div sigEnc 4096) 8) fun j4 =>
  forceNat (Nat.mod (Nat.div sigEnc 32768) 8) fun j5 =>
  if !(Nat.beq 48 qEdge && validPerm6 j0 j1 j2 j3 j4 j5) then false
  else
    forceNat (Nat.mod epsEnc 2) fun e0 =>
    forceNat (Nat.mod (Nat.div epsEnc 2) 2) fun e1 =>
    forceNat (Nat.mod (Nat.div epsEnc 4) 2) fun e2 =>
    forceNat (Nat.mod (Nat.div epsEnc 8) 2) fun e3 =>
    forceNat (Nat.mod (Nat.div epsEnc 16) 2) fun e4 =>
    forceNat (Nat.mod (Nat.div epsEnc 32) 2) fun e5 =>
    forceCol3 (negCol3ZB e0 (bzb.col j0)) fun p0 =>
    forceCol3 (negCol3ZB e1 (bzb.col j1)) fun p1 =>
    forceCol3 (negCol3ZB e2 (bzb.col j2)) fun p2 =>
    forceCol3 (negCol3ZB e3 (bzb.col j3)) fun p3 =>
    forceCol3 (negCol3ZB e4 (bzb.col j4)) fun p4 =>
    forceCol3 (negCol3ZB e5 (bzb.col j5)) fun p5 =>
    forceCol3 (negCol3MB e0 (vjMB.col j0)) fun m0 =>
    forceCol3 (negCol3MB e1 (vjMB.col j1)) fun m1 =>
    forceCol3 (negCol3MB e2 (vjMB.col j2)) fun m2 =>
    forceCol3 (negCol3MB e3 (vjMB.col j3)) fun m3 =>
    forceCol3 (negCol3MB e4 (vjMB.col j4)) fun m4 =>
    forceCol3 (negCol3MB e5 (vjMB.col j5)) fun m5 =>
    forceNat (Nat.mul ZB dG) fun base =>
    checkRowU3 base dG c0 c1 c2 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 g2Row0ZB &&
    checkRowU3 base dG c0 c1 c2 p0 p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 m5 g2Row1ZB

def killedByBalls3 (c0m c1m c2m qNat : Nat) : List FastBall3 → Bool
  | [] => false
  | ⟨th0, th1, th2, fA, fB, fC⟩ :: bs =>
    forceNat (Nat.mod (Nat.add (Nat.add
      (Nat.mul c0m th0) (Nat.mul c1m th1)) (Nat.mul c2m th2)) 1024) fun dot =>
    let dQ := if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot
    if Nat.ble (Nat.add (Nat.mul fB (Nat.mul dQ dQ)) fC) (Nat.mul qNat fA) then true
    else killedByBalls3 c0m c1m c2m qNat bs

def sos3Loop0 (ctx : CtxD3) (mwZB : Mat3x3ZB)
    (ns : NatSOS3) (rem0 : Nat) (fbs : List FastBall3)
    (sh0 c1 c2 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c0, es =>
    match ctx, mwZB with
    | ⟨dG, minQ, maxQ, bm5, bzb, vjMB, _⟩, ⟨mr0, mr1, mr2⟩ =>
      let lv_b := Nat.sub (Nat.add (Nat.mul ns.l00 c0) sh0) (Nat.mul ZB ns.l00)
      let lva := biasAbs lv_b
      forceNat (Nat.mul ns.a0 (Nat.mul lva lva)) fun term =>
      let res : StepL :=
        if Nat.ble term rem then
          if hz && Nat.beq c0 ZB then .ok es
          else
            match gcd3Opt (biasAbs c0) (biasAbs c1) (biasAbs c2) with
            | none => .fail
            | some gSub =>
              if !Nat.beq gSub 1 then .ok es
              else
                let numQ := Nat.sub rem0 (Nat.sub rem term)
                if !Nat.beq (Nat.mod numQ ns.S) 0 then .fail
                else
                  forceNat (Nat.div numQ ns.S) fun qNat =>
                  if !(Nat.ble minQ qNat && Nat.ble qNat maxQ) then .ok es
                  else if killedByBalls3 (Nat.mod c0 1024) (Nat.mod c1 1024) (Nat.mod c2 1024) qNat fbs then .ok es
                  else
                    forceNat (biasDot3 mr0.r0 mr0.r1 mr0.r2 c0 c1 c2) fun co0 =>
                    forceNat (biasDot3 mr1.r0 mr1.r1 mr1.r2 c0 c1 c2) fun co1 =>
                    forceNat (biasDot3 mr2.r0 mr2.r1 mr2.r2 c0 c1 c2) fun co2 =>
                    if !(inZBSmall co0 && inZBSmall co1 && inZBSmall co2) then .fail
                    else
                      match gcd3Opt (biasAbs co0) (biasAbs co1) (biasAbs co2) with
                      | none => .fail
                      | some gOrig =>
                        if !Nat.beq gOrig 1 then .ok es
                        else
                          match piC3Mat bm5 (Nat.mod co0 5) (Nat.mod co1 5) (Nat.mod co2 5) with
                          | none => .fail
                          | some m2 =>
                            if !isAdmMod5_2x6 m2 then .ok es
                            else
                              match es with
                              | [] => .fail
                              | e :: rest =>
                                let tag := Nat.mod e 4
                                forceNat (Nat.div e 4) fun pay =>
                                let ok :=
                                  if Nat.beq tag 1 then checkLiftedRat3 bzb co0 co1 co2 pay
                                  else if Nat.beq tag 2 then checkActiveEdge34 dG bzb vjMB co0 co1 co2 qNat pay
                                  else false
                                if ok then .ok rest else .fail
        else .ok es
      match res with
      | .fail => .fail
      | .ok es' =>
        forceNat (Nat.add c0 1) fun c0' =>
        sos3Loop0 ctx mwZB ns rem0 fbs sh0 c1 c2 rem hz cnt c0' es'

def sos3Loop1 (ctx : CtxD3) (mwZB : Mat3x3ZB)
    (ns : NatSOS3) (rem0 : Nat) (fbs : List FastBall3)
    (sh1 c2 rem : Nat) (hz : Bool) : Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c1, es =>
    let lv_b := Nat.sub (Nat.add (Nat.mul ns.l11 c1) sh1) (Nat.mul ZB ns.l11)
    let lva := biasAbs lv_b
    forceNat (Nat.mul ns.a1 (Nat.mul lva lva)) fun term =>
    let res : StepL :=
      if Nat.ble term rem then
        forceNat (Nat.sub rem term) fun rem' =>
        let hz' := hz && Nat.beq c1 ZB
        match isqrtChecked (Nat.div rem' ns.a0) with
        | none => .fail
        | some rad0 =>
          forceNat (biasMulAdd ZB ns.l01 c1) fun s1 =>
          forceNat (biasMulAdd s1 ns.l02 c2) fun sh0 =>
          match sosBoundsOpt rad0 ns.l00 sh0 hz' with
          | none => .fail
          | some (cnt0, lo0) => sos3Loop0 ctx mwZB ns rem0 fbs sh0 c1 c2 rem' hz' cnt0 lo0 es
      else .ok es
    match res with
    | .fail => .fail
    | .ok es' =>
      forceNat (Nat.add c1 1) fun c1' =>
      sos3Loop1 ctx mwZB ns rem0 fbs sh1 c2 rem hz cnt c1' es'

def sos3Loop2 (ctx : CtxD3) (mwZB : Mat3x3ZB)
    (ns : NatSOS3) (rem0 : Nat) (fbs : List FastBall3) :
    Nat → Nat → List Nat → StepL
  | 0, _, es => .ok es
  | cnt + 1, c2, es =>
    if !inZBSmall c2 then .fail
    else
      let lva := Nat.mul (biasAbs c2) ns.l22
      forceNat (Nat.mul ns.a2 (Nat.mul lva lva)) fun term =>
      let res : StepL :=
        if Nat.ble term rem0 then
          forceNat (Nat.sub rem0 term) fun rem' =>
          let hz' := Nat.beq c2 ZB
          match isqrtChecked (Nat.div rem' ns.a1) with
          | none => .fail
          | some rad1 =>
            forceNat (biasMulAdd ZB ns.l12 c2) fun sh1 =>
            match sosBoundsOpt rad1 ns.l11 sh1 hz' with
            | none => .fail
            | some (cnt1, lo1) => sos3Loop1 ctx mwZB ns rem0 fbs sh1 c2 rem' hz' cnt1 lo1 es
        else .ok es
      match res with
      | .fail => .fail
      | .ok es' =>
        forceNat (Nat.add c2 1) fun c2' =>
        sos3Loop2 ctx mwZB ns rem0 fbs cnt c2' es'

def runD3LinesLoop (adj3M : Mat3x3) (ctx : CtxD3) :
    List (Nat × Nat × Nat) → List (Mat3x3 × SOS3) → List Nat → StepL
  | [], [], es => .ok es
  | w :: ws, (Mw, sos) :: ss, es =>
    if !checkSublat3 w Mw then .fail
    else
      let adjW := quadAdj3 Mw adj3M
      if !checkSOS3 adjW sos then .fail
      else
        match mat3ToZB Mw, toNatSOS3 sos with
        | some mwZB, some ns =>
          if !Nat.ble 1 ns.l22 then .fail
          else
            let fbs := ctx.balls.map fun b =>
              let thV : Vec3 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int)⟩
              let c0 := Vec3.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0
              let c1 := Vec3.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1
              let c2 := Vec3.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2
              FastBall3.mk
                (intModNat (dot3 c0 thV) 1024) (intModNat (dot3 c1 thV) 1024)
                (intModNat (dot3 c2 thV) 1024)
                (1048576 * (3 * b.rnum)) (3 * ctx.dG * b.rden) 0
            let rem0 := Nat.mul ns.S ctx.maxQ
            match isqrtChecked (Nat.div rem0 ns.a2) with
            | none => .fail
            | some rad2 =>
              forceNat (Nat.add (Nat.div rad2 ns.l22) 1) fun cnt2 =>
              match sos3Loop2 ctx mwZB ns rem0 fbs cnt2 ZB es with
              | .fail => .fail
              | .ok es' => runD3LinesLoop adj3M ctx ws ss es'
        | _, _ => .fail
  | _, _, _ => .fail

def checkD3FullNode (nd : NodeD3) (balls : List Ball3)
    (subs : List (Mat3x3 × SOS3)) (es : List Nat) : Bool :=
  let G3 := gram3 nd.B
  if !checkGramInv3 G3 nd.adj nd.dG then false
  else if !balls.all (checkBall3 nd.B nd.dG nd.adj) then false
  else
    match buildCtxD3 nd balls with
    | none => false
    | some ctx =>
      if Nat.ble (Nat.add ctx.maxQ 1) ctx.minQ then es.isEmpty
      else
        let ws := validD3Lines nd.B
        match runD3LinesLoop nd.adj ctx ws subs es with
        | .ok [] => true
        | _ => false

/-! ### Depth `0 → 1` Exhaustive Root Check (`0 ≤ a0 ≤ ... ≤ a5 ≤ 4`) & Batch Helpers -/

def checkNodeD1Split (nd : NodeD1) : Bool :=
  intEq (dot6 nd.B.r0 nd.h1) 0 && intEq (dot6 nd.B.r1 nd.h1) 0 &&
  intEq (dot6 nd.B.r2 nd.h1) 0 && intEq (dot6 nd.B.r3 nd.h1) 0 &&
  intEq (dot6 nd.B.r4 nd.h1) 0 && intEq (dot6 nd.s1 nd.h1) 1 &&
  ([0, 1, 2, 3, 4] : List Nat).all (fun i =>
    ([0, 1, 2, 3, 4] : List Nat).all (fun j =>
      let bi := nd.B.row i
      let wj : Vec6 :=
        ⟨nd.W1.r0.get j, nd.W1.r1.get j, nd.W1.r2.get j,
         nd.W1.r3.get j, nd.W1.r4.get j, nd.W1.r5.get j⟩
      intEq (dot6 bi wj) (if Nat.beq i j then 1 else 0))) &&
  ([0, 1, 2, 3, 4, 5] : List Nat).all (fun p =>
    ([0, 1, 2, 3, 4, 5] : List Nat).all (fun q =>
      let wp := nd.W1.row p
      let bq : Vec5 :=
        ⟨nd.B.r0.get q, nd.B.r1.get q, nd.B.r2.get q, nd.B.r3.get q, nd.B.r4.get q⟩
      intEq (dot5 wp bq + nd.h1.get p * nd.s1.get q) (if Nat.beq p q then 1 else 0)))

def allDepth0Roots : List Vec6 :=
  let r5 := [0, 1, 2, 3, 4]
  r5.flatMap fun a0 =>
    (r5.filter (Nat.ble a0)).flatMap fun a1 =>
      (r5.filter (Nat.ble a1)).flatMap fun a2 =>
        (r5.filter (Nat.ble a2)).flatMap fun a3 =>
          (r5.filter (Nat.ble a3)).flatMap fun a4 =>
            (r5.filter (Nat.ble a4)).filterMap fun a5 =>
              let m1 := a0*a0 + a1*a1 + a2*a2 + a3*a3 + a4*a4 + a5*a5
              let s := a0 + a1 + a2 + a3 + a4 + a5
              if Nat.beq m1 0 || !Nat.ble m1 18 then none
              else if Nat.beq (Nat.mod s 2) 0 && !Nat.ble m1 15 then none
              else if Nat.beq a3 0 then none
              else
                match gcd6Opt a0 a1 a2 a3 a4 a5 with
                | some 1 => some ⟨(a0 : Int), (a1 : Int), (a2 : Int), (a3 : Int), (a4 : Int), (a5 : Int)⟩
                | _ => none

def checkDepth0To1 (d1List : List NodeD1) : Bool :=
  Nat.beq d1List.length allDepth0Roots.length &&
  (d1List.zip allDepth0Roots).all fun (nd, h) =>
    vec6Eq nd.h1 h && checkNodeD1Split nd

def checkD2MinTreeRange (d2Full : BTree NodeD2) (d2Min : BTree NodeD2Min)
    (dfltFull : NodeD2) : Nat → Nat → Bool
  | 0, _ => true
  | cnt + 1, idx =>
    checkNodeD2MinMatch (d2Full.getD idx dfltFull) (d2Min.getD idx dfltD2Min) &&
    checkD2MinTreeRange d2Full d2Min dfltFull cnt (Nat.add idx 1)

def checkD3MinTreeRange (d3Full : BTree NodeD3) (d3Min : BTree NodeD3Min)
    (dfltFull : NodeD3) : Nat → Nat → Bool
  | 0, _ => true
  | cnt + 1, idx =>
    checkNodeD3MinMatch (d3Full.getD idx dfltFull) (d3Min.getD idx dfltD3Min) &&
    checkD3MinTreeRange d3Full d3Min dfltFull cnt (Nat.add idx 1)

/-! ### Pure-`Init` `Prop` Summary Predicates for Uniform Shard Exporting -/

def dfltNodeD1 : NodeD1 :=
  ⟨⟨0,0,0,0,0,0⟩,
   ⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩,
   ⟨⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩,
   ⟨0,0,0,0,0,0⟩, 0,
   ⟨⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩,⟨0,0,0,0,0⟩⟩⟩

def dfltNodeD2 : NodeD2 :=
  ⟨⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩, 1, 0, 0,
   ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩⟩

def dfltNodeD3 : NodeD3 :=
  ⟨⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩, 1, 0, 0,
   ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩⟩

def NodeD1Verified (d2Min : BTree NodeD2Min) (nd : NodeD1) : Prop :=
  ∃ (balls : List Ball5) (sos : SOS5) (ctx : CtxD1) (slices : List (List D1Work)),
    checkD1NodeMeta nd balls sos ctx slices.flatten = true ∧
    ∀ ws ∈ slices, ∃ es : List Nat, checkD1WorkSlice d2Min ctx ws es = true

def NodeD2Verified (d3Min : BTree NodeD3Min) (nd : NodeD2) : Prop :=
  (∃ (balls : List Ball4) (subs : List (Mat4x4 × SOS4)) (es : List Nat),
    checkD2FullNode d3Min nd balls subs es = true) ∨
  (∃ (balls : List Ball4) (ctx : CtxD2) (slices : List (List (Nat × Nat × Nat × Nat))),
    checkD2NodeMeta nd balls ctx slices.flatten = true ∧
    ∀ ws ∈ slices, ∃ (subs : List (Mat4x4 × SOS4)) (es : List Nat),
      checkD2LinesSlice d3Min nd.adj ctx ws subs es = true)

def NodeD3Verified (nd : NodeD3) : Prop :=
  ∃ (balls : List Ball3) (subs : List (Mat3x3 × SOS3)) (es : List Nat),
    checkD3FullNode nd balls subs es = true

def checkD2Contig (d2Full : BTree NodeD2) (d3Min : BTree NodeD3Min) (start : Nat) :
    List (List Ball4 × List (Mat4x4 × SOS4) × List Nat) → Bool
  | [] => true
  | (balls, subs, es) :: rest =>
    checkD2FullNode d3Min (d2Full.getD start dfltNodeD2) balls subs es &&
    checkD2Contig d2Full d3Min (Nat.add start 1) rest

def checkD3Contig (d3Full : BTree NodeD3) (start : Nat) :
    List (List Ball3 × List (Mat3x3 × SOS3) × List Nat) → Bool
  | [] => true
  | (balls, subs, es) :: rest =>
    checkD3FullNode (d3Full.getD start dfltNodeD3) balls subs es &&
    checkD3Contig d3Full (Nat.add start 1) rest

theorem nodeD2Verified_of_contig (d2Full : BTree NodeD2) (d3Min : BTree NodeD3Min) :
    ∀ (certs : List (List Ball4 × List (Mat4x4 × SOS4) × List Nat)) (start idx : Nat),
      checkD2Contig d2Full d3Min start certs = true →
      start ≤ idx → idx < start + certs.length →
      NodeD2Verified d3Min (d2Full.getD idx dfltNodeD2)
  | [], _, _, _, _, hhi => by simp at hhi; omega
  | (balls, subs, es) :: rest, start, idx, hok, hlo, hhi => by
    simp only [checkD2Contig, Bool.and_eq_true, Nat.add_eq] at hok
    by_cases heq : idx = start
    · subst heq
      exact Or.inl ⟨balls, subs, es, hok.1⟩
    · apply nodeD2Verified_of_contig d2Full d3Min rest (start + 1) idx hok.2
      · omega
      · simp only [List.length_cons] at hhi; omega

theorem nodeD3Verified_of_contig (d3Full : BTree NodeD3) :
    ∀ (certs : List (List Ball3 × List (Mat3x3 × SOS3) × List Nat)) (start idx : Nat),
      checkD3Contig d3Full start certs = true →
      start ≤ idx → idx < start + certs.length →
      NodeD3Verified (d3Full.getD idx dfltNodeD3)
  | [], _, _, _, _, hhi => by simp at hhi; omega
  | (balls, subs, es) :: rest, start, idx, hok, hlo, hhi => by
    simp only [checkD3Contig, Bool.and_eq_true, Nat.add_eq] at hok
    by_cases heq : idx = start
    · subst heq
      exact ⟨balls, subs, es, hok.1⟩
    · apply nodeD3Verified_of_contig d3Full rest (start + 1) idx hok.2
      · omega
      · simp only [List.length_cons] at hhi; omega

end TruthMines.LonelyRunnerCodimensionFour
