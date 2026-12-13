import TruthMines.RealGrothendieckConstant.OuterHermiteProfileEngine
import TruthMines.RealGrothendieckConstant.InnerWaveHermiteEngine

/-!
# Zero-Cache Fast Pure-Kernel `W = 128, SF = 2^54` Rank-104 Head Contraction Engine

Uses primitive `Nat.casesOn` (`letStrict`) and `Bool.casesOn` (`ifB`) together with fully inlined
`Vec104` vector operators so Lean's C++ kernel reduces all inner-loop arithmetic via primitive
recursor rules without retaining `24 KB` intermediate bignums in `m_whnf_cache`.
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

/-- Zero-cache strict `Nat` binding: expands directly to primitive `Nat.casesOn` + `let`. -/
macro "letStrict " x:ident " := " e:term " ; " b:term : term =>
  `(let k := fun ($x : Nat) => $b; Nat.casesOn $e (k 0) (fun p => k (Nat.succ p)))

/-- Zero-cache strict `Bool` binding: expands directly to primitive `Bool.casesOn` + `let`. -/
macro "letStrictB " x:ident " := " e:term " ; " b:term : term =>
  `(let k := fun ($x : Bool) => $b; Bool.casesOn $e (k false) (k true))

/-- Zero-cache `Bool` branch: expands directly to primitive `Bool.casesOn` (avoiding `ite` Const). -/
macro "ifB " c:term " then " t:term " else " f:term : term =>
  `(Bool.casesOn $c $f $t)

structure Block8 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat

structure Weight8 where
  s0 : Bool
  v0 : Nat
  s1 : Bool
  v1 : Nat
  s2 : Bool
  v2 : Nat
  s3 : Bool
  v3 : Nat
  s4 : Bool
  v4 : Nat
  s5 : Bool
  v5 : Nat
  s6 : Bool
  v6 : Nat
  s7 : Bool
  v7 : Nat

structure Vec104 where
  b0 : Block8
  b1 : Block8
  b2 : Block8
  b3 : Block8
  b4 : Block8
  b5 : Block8
  b6 : Block8
  b7 : Block8
  b8 : Block8
  b9 : Block8
  b10 : Block8
  b11 : Block8
  b12 : Block8

structure Weight104 where
  w0 : Weight8
  w1 : Weight8
  w2 : Weight8
  w3 : Weight8
  w4 : Weight8
  w5 : Weight8
  w6 : Weight8
  w7 : Weight8
  w8 : Weight8
  w9 : Weight8
  w10 : Weight8
  w11 : Weight8
  w12 : Weight8

structure SignedScalar where
  neg : Bool
  mag : Nat

structure MiniBandCtx128 where
  sub35To33      : Nat
  one128         : Nat
  limbMask128    : Nat
  mod128         : Nat
  mask128        : Nat
  initSlack128   : Nat
  initVec128     : Vec104
  hadOffset128   : Nat
  keep118_128    : Nat
  negBias116_128 : Nat
  bias128Full    : Nat
  rHalf54_128    : Nat
  keep74_128     : Nat
  addAfter54_128 : Nat
  keep96_128     : Nat
  addAfter32_128 : Nat
  q1Packed41_128 : Nat

def mkConstVec104 (v : Nat) : Vec104 :=
  let b : Block8 := .mk v v v v v v v v
  .mk b b b b b b b b b b b b b

def unpackWeight8CPS {α : Type} (mask36 u0 : Nat) (k : Weight8 → Nat → α) : α :=
  let b35 := 1 <<< 35
  letStrict u0 := u0 ;
  let v0 := u0 &&& mask36
  let s0 := Nat.ble (v0 + 1) b35
  let m0 := ifB s0 then (b35 - v0) else (v0 - b35)
  letStrictB s0 := s0 ; letStrict m0 := m0 ;
  letStrict u1 := u0 >>> 36 ;
  let v1 := u1 &&& mask36
  let s1 := Nat.ble (v1 + 1) b35
  let m1 := ifB s1 then (b35 - v1) else (v1 - b35)
  letStrictB s1 := s1 ; letStrict m1 := m1 ;
  letStrict u2 := u1 >>> 36 ;
  let v2 := u2 &&& mask36
  let s2 := Nat.ble (v2 + 1) b35
  let m2 := ifB s2 then (b35 - v2) else (v2 - b35)
  letStrictB s2 := s2 ; letStrict m2 := m2 ;
  letStrict u3 := u2 >>> 36 ;
  let v3 := u3 &&& mask36
  let s3 := Nat.ble (v3 + 1) b35
  let m3 := ifB s3 then (b35 - v3) else (v3 - b35)
  letStrictB s3 := s3 ; letStrict m3 := m3 ;
  letStrict u4 := u3 >>> 36 ;
  let v4 := u4 &&& mask36
  let s4 := Nat.ble (v4 + 1) b35
  let m4 := ifB s4 then (b35 - v4) else (v4 - b35)
  letStrictB s4 := s4 ; letStrict m4 := m4 ;
  letStrict u5 := u4 >>> 36 ;
  let v5 := u5 &&& mask36
  let s5 := Nat.ble (v5 + 1) b35
  let m5 := ifB s5 then (b35 - v5) else (v5 - b35)
  letStrictB s5 := s5 ; letStrict m5 := m5 ;
  letStrict u6 := u5 >>> 36 ;
  let v6 := u6 &&& mask36
  let s6 := Nat.ble (v6 + 1) b35
  let m6 := ifB s6 then (b35 - v6) else (v6 - b35)
  letStrictB s6 := s6 ; letStrict m6 := m6 ;
  letStrict u7 := u6 >>> 36 ;
  let v7 := u7 &&& mask36
  let s7 := Nat.ble (v7 + 1) b35
  let m7 := ifB s7 then (b35 - v7) else (v7 - b35)
  letStrictB s7 := s7 ; letStrict m7 := m7 ;
  letStrict u8 := u7 >>> 36 ;
  k (.mk s0 m0 s1 m1 s2 m2 s3 m3 s4 m4 s5 m5 s6 m6 s7 m7) u8

def unpackWeight104CPS {α : Type} (packed : Nat) (k : Weight104 → α) : α :=
  let mask36 := (1 <<< 36) - 1
  unpackWeight8CPS mask36 packed fun w0 c1 =>
  unpackWeight8CPS mask36 c1 fun w1 c2 =>
  unpackWeight8CPS mask36 c2 fun w2 c3 =>
  unpackWeight8CPS mask36 c3 fun w3 c4 =>
  unpackWeight8CPS mask36 c4 fun w4 c5 =>
  unpackWeight8CPS mask36 c5 fun w5 c6 =>
  unpackWeight8CPS mask36 c6 fun w6 c7 =>
  unpackWeight8CPS mask36 c7 fun w7 c8 =>
  unpackWeight8CPS mask36 c8 fun w8 c9 =>
  unpackWeight8CPS mask36 c9 fun w9 c10 =>
  unpackWeight8CPS mask36 c10 fun w10 c11 =>
  unpackWeight8CPS mask36 c11 fun w11 c12 =>
  unpackWeight8CPS mask36 c12 fun w12 _ =>
  k (.mk w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12)

def addVec104 (mVal : Nat) (w : Weight104) (v : Vec104) : Vec104 :=
  match w.w0, v.b0 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r0_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r0_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r0_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r0_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r0_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r0_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r0_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r0_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb0 := Block8.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5 r0_6 r0_7
  match w.w1, v.b1 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r1_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r1_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r1_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r1_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r1_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r1_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r1_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r1_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb1 := Block8.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6 r1_7
  match w.w2, v.b2 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r2_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r2_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r2_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r2_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r2_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r2_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r2_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r2_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb2 := Block8.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5 r2_6 r2_7
  match w.w3, v.b3 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r3_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r3_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r3_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r3_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r3_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r3_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r3_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r3_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb3 := Block8.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5 r3_6 r3_7
  match w.w4, v.b4 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r4_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r4_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r4_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r4_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r4_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r4_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r4_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r4_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb4 := Block8.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5 r4_6 r4_7
  match w.w5, v.b5 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r5_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r5_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r5_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r5_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r5_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r5_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r5_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r5_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb5 := Block8.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5 r5_6 r5_7
  match w.w6, v.b6 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r6_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r6_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r6_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r6_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r6_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r6_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r6_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r6_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb6 := Block8.mk r6_0 r6_1 r6_2 r6_3 r6_4 r6_5 r6_6 r6_7
  match w.w7, v.b7 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r7_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r7_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r7_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r7_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r7_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r7_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r7_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r7_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb7 := Block8.mk r7_0 r7_1 r7_2 r7_3 r7_4 r7_5 r7_6 r7_7
  match w.w8, v.b8 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r8_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r8_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r8_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r8_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r8_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r8_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r8_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r8_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb8 := Block8.mk r8_0 r8_1 r8_2 r8_3 r8_4 r8_5 r8_6 r8_7
  match w.w9, v.b9 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r9_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r9_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r9_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r9_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r9_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r9_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r9_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r9_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb9 := Block8.mk r9_0 r9_1 r9_2 r9_3 r9_4 r9_5 r9_6 r9_7
  match w.w10, v.b10 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r10_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r10_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r10_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r10_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r10_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r10_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r10_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r10_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb10 := Block8.mk r10_0 r10_1 r10_2 r10_3 r10_4 r10_5 r10_6 r10_7
  match w.w11, v.b11 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r11_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r11_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r11_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r11_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r11_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r11_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r11_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r11_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb11 := Block8.mk r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7
  match w.w12, v.b12 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r12_0 := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
  letStrict r12_1 := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
  letStrict r12_2 := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
  letStrict r12_3 := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
  letStrict r12_4 := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
  letStrict r12_5 := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
  letStrict r12_6 := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
  letStrict r12_7 := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
  let nb12 := Block8.mk r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7
  .mk nb0 nb1 nb2 nb3 nb4 nb5 nb6 nb7 nb8 nb9 nb10 nb11 nb12

def shr32Vec128 (m128K b128K keep96K add32K : Nat) (v : Vec104) : Vec104 :=
  match v.b0 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r0_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r0_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r0_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r0_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r0_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r0_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r0_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r0_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb0 := Block8.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5 r0_6 r0_7
  match v.b1 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r1_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r1_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r1_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r1_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r1_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r1_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r1_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r1_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb1 := Block8.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6 r1_7
  match v.b2 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r2_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r2_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r2_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r2_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r2_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r2_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r2_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r2_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb2 := Block8.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5 r2_6 r2_7
  match v.b3 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r3_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r3_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r3_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r3_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r3_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r3_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r3_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r3_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb3 := Block8.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5 r3_6 r3_7
  match v.b4 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r4_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r4_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r4_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r4_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r4_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r4_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r4_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r4_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb4 := Block8.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5 r4_6 r4_7
  match v.b5 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r5_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r5_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r5_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r5_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r5_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r5_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r5_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r5_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb5 := Block8.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5 r5_6 r5_7
  match v.b6 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r6_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r6_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r6_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r6_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r6_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r6_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r6_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r6_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb6 := Block8.mk r6_0 r6_1 r6_2 r6_3 r6_4 r6_5 r6_6 r6_7
  match v.b7 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r7_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r7_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r7_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r7_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r7_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r7_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r7_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r7_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb7 := Block8.mk r7_0 r7_1 r7_2 r7_3 r7_4 r7_5 r7_6 r7_7
  match v.b8 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r8_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r8_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r8_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r8_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r8_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r8_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r8_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r8_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb8 := Block8.mk r8_0 r8_1 r8_2 r8_3 r8_4 r8_5 r8_6 r8_7
  match v.b9 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r9_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r9_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r9_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r9_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r9_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r9_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r9_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r9_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb9 := Block8.mk r9_0 r9_1 r9_2 r9_3 r9_4 r9_5 r9_6 r9_7
  match v.b10 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r10_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r10_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r10_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r10_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r10_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r10_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r10_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r10_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb10 := Block8.mk r10_0 r10_1 r10_2 r10_3 r10_4 r10_5 r10_6 r10_7
  match v.b11 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r11_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r11_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r11_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r11_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r11_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r11_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r11_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r11_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb11 := Block8.mk r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7
  match v.b12 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r12_0 := (((((((a0 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r12_1 := (((((((a1 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r12_2 := (((((((a2 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r12_3 := (((((((a3 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r12_4 := (((((((a4 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r12_5 := (((((((a5 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r12_6 := (((((((a6 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  letStrict r12_7 := (((((((a7 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K) ;
  let nb12 := Block8.mk r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7
  .mk nb0 nb1 nb2 nb3 nb4 nb5 nb6 nb7 nb8 nb9 nb10 nb11 nb12

def maskVec128 (mKeep : Nat) (v : Vec104) : Vec104 :=
  match v.b0 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r0_0 := a0 &&& mKeep ;
  letStrict r0_1 := a1 &&& mKeep ;
  letStrict r0_2 := a2 &&& mKeep ;
  letStrict r0_3 := a3 &&& mKeep ;
  letStrict r0_4 := a4 &&& mKeep ;
  letStrict r0_5 := a5 &&& mKeep ;
  letStrict r0_6 := a6 &&& mKeep ;
  letStrict r0_7 := a7 &&& mKeep ;
  let nb0 := Block8.mk r0_0 r0_1 r0_2 r0_3 r0_4 r0_5 r0_6 r0_7
  match v.b1 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r1_0 := a0 &&& mKeep ;
  letStrict r1_1 := a1 &&& mKeep ;
  letStrict r1_2 := a2 &&& mKeep ;
  letStrict r1_3 := a3 &&& mKeep ;
  letStrict r1_4 := a4 &&& mKeep ;
  letStrict r1_5 := a5 &&& mKeep ;
  letStrict r1_6 := a6 &&& mKeep ;
  letStrict r1_7 := a7 &&& mKeep ;
  let nb1 := Block8.mk r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6 r1_7
  match v.b2 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r2_0 := a0 &&& mKeep ;
  letStrict r2_1 := a1 &&& mKeep ;
  letStrict r2_2 := a2 &&& mKeep ;
  letStrict r2_3 := a3 &&& mKeep ;
  letStrict r2_4 := a4 &&& mKeep ;
  letStrict r2_5 := a5 &&& mKeep ;
  letStrict r2_6 := a6 &&& mKeep ;
  letStrict r2_7 := a7 &&& mKeep ;
  let nb2 := Block8.mk r2_0 r2_1 r2_2 r2_3 r2_4 r2_5 r2_6 r2_7
  match v.b3 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r3_0 := a0 &&& mKeep ;
  letStrict r3_1 := a1 &&& mKeep ;
  letStrict r3_2 := a2 &&& mKeep ;
  letStrict r3_3 := a3 &&& mKeep ;
  letStrict r3_4 := a4 &&& mKeep ;
  letStrict r3_5 := a5 &&& mKeep ;
  letStrict r3_6 := a6 &&& mKeep ;
  letStrict r3_7 := a7 &&& mKeep ;
  let nb3 := Block8.mk r3_0 r3_1 r3_2 r3_3 r3_4 r3_5 r3_6 r3_7
  match v.b4 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r4_0 := a0 &&& mKeep ;
  letStrict r4_1 := a1 &&& mKeep ;
  letStrict r4_2 := a2 &&& mKeep ;
  letStrict r4_3 := a3 &&& mKeep ;
  letStrict r4_4 := a4 &&& mKeep ;
  letStrict r4_5 := a5 &&& mKeep ;
  letStrict r4_6 := a6 &&& mKeep ;
  letStrict r4_7 := a7 &&& mKeep ;
  let nb4 := Block8.mk r4_0 r4_1 r4_2 r4_3 r4_4 r4_5 r4_6 r4_7
  match v.b5 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r5_0 := a0 &&& mKeep ;
  letStrict r5_1 := a1 &&& mKeep ;
  letStrict r5_2 := a2 &&& mKeep ;
  letStrict r5_3 := a3 &&& mKeep ;
  letStrict r5_4 := a4 &&& mKeep ;
  letStrict r5_5 := a5 &&& mKeep ;
  letStrict r5_6 := a6 &&& mKeep ;
  letStrict r5_7 := a7 &&& mKeep ;
  let nb5 := Block8.mk r5_0 r5_1 r5_2 r5_3 r5_4 r5_5 r5_6 r5_7
  match v.b6 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r6_0 := a0 &&& mKeep ;
  letStrict r6_1 := a1 &&& mKeep ;
  letStrict r6_2 := a2 &&& mKeep ;
  letStrict r6_3 := a3 &&& mKeep ;
  letStrict r6_4 := a4 &&& mKeep ;
  letStrict r6_5 := a5 &&& mKeep ;
  letStrict r6_6 := a6 &&& mKeep ;
  letStrict r6_7 := a7 &&& mKeep ;
  let nb6 := Block8.mk r6_0 r6_1 r6_2 r6_3 r6_4 r6_5 r6_6 r6_7
  match v.b7 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r7_0 := a0 &&& mKeep ;
  letStrict r7_1 := a1 &&& mKeep ;
  letStrict r7_2 := a2 &&& mKeep ;
  letStrict r7_3 := a3 &&& mKeep ;
  letStrict r7_4 := a4 &&& mKeep ;
  letStrict r7_5 := a5 &&& mKeep ;
  letStrict r7_6 := a6 &&& mKeep ;
  letStrict r7_7 := a7 &&& mKeep ;
  let nb7 := Block8.mk r7_0 r7_1 r7_2 r7_3 r7_4 r7_5 r7_6 r7_7
  match v.b8 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r8_0 := a0 &&& mKeep ;
  letStrict r8_1 := a1 &&& mKeep ;
  letStrict r8_2 := a2 &&& mKeep ;
  letStrict r8_3 := a3 &&& mKeep ;
  letStrict r8_4 := a4 &&& mKeep ;
  letStrict r8_5 := a5 &&& mKeep ;
  letStrict r8_6 := a6 &&& mKeep ;
  letStrict r8_7 := a7 &&& mKeep ;
  let nb8 := Block8.mk r8_0 r8_1 r8_2 r8_3 r8_4 r8_5 r8_6 r8_7
  match v.b9 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r9_0 := a0 &&& mKeep ;
  letStrict r9_1 := a1 &&& mKeep ;
  letStrict r9_2 := a2 &&& mKeep ;
  letStrict r9_3 := a3 &&& mKeep ;
  letStrict r9_4 := a4 &&& mKeep ;
  letStrict r9_5 := a5 &&& mKeep ;
  letStrict r9_6 := a6 &&& mKeep ;
  letStrict r9_7 := a7 &&& mKeep ;
  let nb9 := Block8.mk r9_0 r9_1 r9_2 r9_3 r9_4 r9_5 r9_6 r9_7
  match v.b10 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r10_0 := a0 &&& mKeep ;
  letStrict r10_1 := a1 &&& mKeep ;
  letStrict r10_2 := a2 &&& mKeep ;
  letStrict r10_3 := a3 &&& mKeep ;
  letStrict r10_4 := a4 &&& mKeep ;
  letStrict r10_5 := a5 &&& mKeep ;
  letStrict r10_6 := a6 &&& mKeep ;
  letStrict r10_7 := a7 &&& mKeep ;
  let nb10 := Block8.mk r10_0 r10_1 r10_2 r10_3 r10_4 r10_5 r10_6 r10_7
  match v.b11 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r11_0 := a0 &&& mKeep ;
  letStrict r11_1 := a1 &&& mKeep ;
  letStrict r11_2 := a2 &&& mKeep ;
  letStrict r11_3 := a3 &&& mKeep ;
  letStrict r11_4 := a4 &&& mKeep ;
  letStrict r11_5 := a5 &&& mKeep ;
  letStrict r11_6 := a6 &&& mKeep ;
  letStrict r11_7 := a7 &&& mKeep ;
  let nb11 := Block8.mk r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7
  match v.b12 with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict r12_0 := a0 &&& mKeep ;
  letStrict r12_1 := a1 &&& mKeep ;
  letStrict r12_2 := a2 &&& mKeep ;
  letStrict r12_3 := a3 &&& mKeep ;
  letStrict r12_4 := a4 &&& mKeep ;
  letStrict r12_5 := a5 &&& mKeep ;
  letStrict r12_6 := a6 &&& mKeep ;
  letStrict r12_7 := a7 &&& mKeep ;
  let nb12 := Block8.mk r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7
  .mk nb0 nb1 nb2 nb3 nb4 nb5 nb6 nb7 nb8 nb9 nb10 nb11 nb12

def dotWeight104Shr10 (u v : Weight104) : SignedScalar :=
  let p := 0; let n := 0
  match u.w0, v.w0 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w1, v.w1 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w2, v.w2 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w3, v.w3 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w4, v.w4 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w5, v.w5 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w6, v.w6 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w7, v.w7 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w8, v.w8 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w9, v.w9 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w10, v.w10 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w11, v.w11 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  match u.w12, v.w12 with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
  let pr := va0 * vb0
  let same := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va1 * vb1
  let same := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va2 * vb2
  let same := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va3 * vb3
  let same := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va4 * vb4
  let same := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va5 * vb5
  let same := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va6 * vb6
  let same := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  let pr := va7 * vb7
  let same := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
  letStrict p := Bool.casesOn same p (p + pr) ;
  letStrict n := Bool.casesOn same (n + pr) n ;
  Bool.casesOn (Nat.ble n p) (.mk true (((n - p) + ((1 <<< 10) - 1)) >>> 10)) (.mk false ((p - n) >>> 10))

def dotPolyVec104 (initSlack maskKeep128 : Nat) (w : Weight104) (v : Vec104) : Nat :=
  let acc := initSlack
  match w.w0, v.b0 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w1, v.b1 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w2, v.b2 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w3, v.b3 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w4, v.b4 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w5, v.b5 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w6, v.b6 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w7, v.b7 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w8, v.b8 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w9, v.b9 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w10, v.b10 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w11, v.b11 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  match w.w12, v.b12 with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7, .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
  letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
  letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
  letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
  letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
  letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
  letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
  letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
  acc &&& maskKeep128

def bitSlice4Strict : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat
  | [], _, acc => acc
  | (m3, m2, m1, m0) :: ms, h2, acc =>
      letStrict acc1 := (acc <<< 4) + ((h2 &&& m3) <<< 3) + ((h2 &&& m2) <<< 2) +
        ((h2 &&& m1) <<< 1) + (h2 &&& m0) ;
      bitSlice4Strict ms h2 acc1

def extractBitMasks128CPS {α : Type} (one128 limbMask128 u128 : Nat)
    (k : Nat → Nat → List (Nat × Nat × Nat × Nat) → α) : α :=
  let mkPlane (b : Nat) : Nat := (((u128 >>> b) &&& one128) * limbMask128)
  letStrict m33 := mkPlane 33 ;
  letStrict m32 := mkPlane 32 ;
  let rec go : Nat → List (Nat × Nat × Nat × Nat) → (List (Nat × Nat × Nat × Nat) → α) → α
    | 0, acc, kf => kf acc
    | j + 1, acc, kf =>
        let base := 7 - j
        let bShift := 4 * base
        letStrict b3 := mkPlane (bShift + 3) ;
        letStrict b2 := mkPlane (bShift + 2) ;
        letStrict b1 := mkPlane (bShift + 1) ;
        letStrict b0 := mkPlane bShift ;
        go j ((b3, b2, b1, b0) :: acc) kf
  go 8 [] (fun quads => k m33 m32 quads)

structure Col128 where
  he128 : Nat
  ho128 : Nat
  veW   : Weight104
  voW   : Weight104

structure PairVec104 where
  tE : Vec104
  tO : Vec104

structure RowResult128 where
  veW   : Weight104
  voW   : Weight104
  tEM54 : Vec104
  tOM54 : Vec104

def strictRevCols128 {β : Type} : List Col128 → List Col128 → (List Col128 → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => strictRevCols128 xs (x :: acc) k

def strictRevRowRes128 {β : Type} : List RowResult128 → List RowResult128 → (List RowResult128 → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => strictRevRowRes128 xs (x :: acc) k

def maskRowResults128 {β : Type} (mKeep128 : Nat) :
    List RowResult128 → List RowResult128 → (List RowResult128 → β) → β
  | [], acc, k => strictRevRowRes128 acc [] k
  | (.mk veW voW tE tO) :: rs, acc, k =>
      match maskVec128 mKeep128 tE with
      | .mk e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 =>
      match maskVec128 mKeep128 tO with
      | .mk o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 =>
      maskRowResults128 mKeep128 rs
        (.mk veW voW (.mk e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12)
                     (.mk o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12) :: acc) k

def mkPengQ1Scaled54 : List Int :=
  let sf54 : Int := ((1 <<< 54 : Nat) : Int)
  let den : Int := (pengOddDenom : Int)
  let half : Int := den / 2
  pengOddNumer41.map fun num =>
    if num >= 0 then (num * sf54 + half) / den
    else -(((-num) * sf54 + half) / den)

def mkMiniBandCtx128CPS {α : Type} (k : MiniBandCtx128 → α) : α :=
  letStrict sub35To33 := repLimbMaskStrict 1472 36 ((1 <<< 35) - (1 <<< 33)) ;
  letStrict one128 := repLimbMaskStrict 1472 128 1 ;
  letStrict limbMask128 := (1 <<< 128) - 1 ;
  letStrict mod128 := 1 <<< (1472 * 128) ;
  letStrict mask128 := mod128 - 1 ;
  letStrict initSlack128 := mod128 <<< 68 ;
  let initVec128 := mkConstVec104 initSlack128
  letStrict hadOffset128 := repLimbMaskStrict 1472 128 ((1 <<< 126) + (1 <<< 66)) ;
  letStrict keep118_128 := repLimbMaskStrict 1472 128 ((1 <<< 118) - 1) ;
  letStrict negBias116_128 := mod128 - repLimbMaskStrict 1472 128 (1 <<< 116) ;
  letStrict bias128Full := repLimbMaskStrict 1472 128 (1 <<< 126) ;
  letStrict rHalf54_128 := repLimbMaskStrict 1472 128 (1 <<< 53) ;
  letStrict keep74_128 := repLimbMaskStrict 1472 128 ((1 <<< 74) - 1) ;
  letStrict addAfter54_128 := mod128 - repLimbMaskStrict 1472 128 (1 <<< 72) ;
  letStrict keep96_128 := repLimbMaskStrict 1472 128 ((1 <<< 96) - 1) ;
  letStrict addAfter32_128 := mod128 - repLimbMaskStrict 1472 128 (1 <<< 94) ;
  let (u41, _, _) := packTreeConsume 128 (1 <<< 126) 6 mkPengQ1Scaled54
  letStrict q1Packed41_128 := (u41 + mod128 - repLimbMaskStrict 41 128 (1 <<< 126)) &&& mask128 ;
  k { sub35To33 := sub35To33, one128 := one128, limbMask128 := limbMask128,
      mod128 := mod128, mask128 := mask128, initSlack128 := initSlack128,
      initVec128 := initVec128, hadOffset128 := hadOffset128,
      keep118_128 := keep118_128, negBias116_128 := negBias116_128,
      bias128Full := bias128Full, rHalf54_128 := rHalf54_128,
      keep74_128 := keep74_128, addAfter54_128 := addAfter54_128,
      keep96_128 := keep96_128, addAfter32_128 := addAfter32_128,
      q1Packed41_128 := q1Packed41_128 }

def prepCols128 (sub35To33 : Nat) (exp36To128 : List (Nat × Nat × Nat)) :
    List Nat → List Nat → List Nat → List Nat → List Col128 → (List Col128 → Nat) → Nat
  | he :: hes, ho :: hos, ve :: ves, vo :: vos, acc, k =>
      letStrict he128 := applyStrideSteps exp36To128 (he - sub35To33) ;
      letStrict ho128 := applyStrideSteps exp36To128 (ho - sub35To33) ;
      unpackWeight104CPS ve fun veW =>
      unpackWeight104CPS vo fun voW =>
      prepCols128 sub35To33 exp36To128 hes hos ves vos (.mk he128 ho128 veW voW :: acc) k
  | _, _, _, _, acc, k => strictRevCols128 acc [] k

def innerPairs128 (ctx : MiniBandCtx128) :
    Bool → Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) →
    Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) →
    List Col128 → Vec104 → Vec104 → PairVec104
  | _, _, _, _, _, _, _, _, _, [], tE, tO => .mk tE tO
  | isDiag, he1, me33, me32, meQ, ho1, mo33, mo32, moQ, (.mk he2 ho2 veW2 voW2) :: rest, tE, tO =>
      let m128 := ctx.mask128
      let b128 := ctx.bias128Full
      let kp74 := ctx.keep74_128
      let ad54 := ctx.addAfter54_128
      letStrict accUe0 := ((he2 &&& me33) <<< 1) + (he2 &&& me32) ;
      let prodUe := bitSlice4Strict meQ he2 accUe0
      letStrict aS := (((((prodUe + ctx.hadOffset128 - ((he1 + he2) <<< 33)) >>> 10) &&& ctx.keep118_128) + ctx.negBias116_128) &&& m128) ;
      letStrict accUo0 := ((ho2 &&& mo33) <<< 1) + (ho2 &&& mo32) ;
      let prodUo := bitSlice4Strict moQ ho2 accUo0
      letStrict dS := (((((prodUo + ctx.hadOffset128 - ((ho1 + ho2) <<< 33)) >>> 10) &&& ctx.keep118_128) + ctx.negBias116_128) &&& m128) ;
      letStrict a2 := (((((((aS * aS) &&& m128) + b128) &&& m128) >>> 54) &&& kp74) + ad54) &&& m128 ;
      letStrict d2 := (((((((dS * dS) &&& m128) + b128) &&& m128) >>> 54) &&& kp74) + ad54) &&& m128 ;
      letStrict ad := (((((((aS * dS) &&& m128) + b128) &&& m128) >>> 54) &&& kp74) + ad54) &&& m128 ;
      letStrict uD2 := (d2 <<< 128) &&& m128 ;
      letStrict sumAD := (a2 + uD2) &&& m128 ;
      let shFactor := ifB isDiag then 2 else 3
      let adSumShift := ((ad * sumAD) &&& m128) <<< shFactor
      letStrict mEv := ((((((adSumShift &&& m128) + b128) &&& m128) >>> 54) &&& kp74) + ad54) &&& m128 ;
      let s2 := (sumAD * sumAD) &&& m128
      let p2 := (a2 * uD2) &&& m128
      let modRaw := ifB isDiag then (s2 + (p2 <<< 2)) else ((s2 <<< 1) + (p2 <<< 3))
      letStrict mOd := ((((((modRaw &&& m128) + b128) &&& m128) >>> 54) &&& kp74) + ad54) &&& m128 ;
      match addVec104 mEv veW2 tE with
      | .mk e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 =>
        match addVec104 mOd voW2 tO with
        | .mk o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 =>
          innerPairs128 ctx false he1 me33 me32 meQ ho1 mo33 mo32 moQ rest
            (.mk e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12)
            (.mk o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12)

def buildRows128 (ctx : MiniBandCtx128) :
    Nat → List Col128 → List RowResult128 → (List RowResult128 → Nat) → Nat
  | 0, _, acc, k => strictRevRowRes128 acc [] k
  | rem + 1, (.mk he1 ho1 ve1 vo1) :: cRest, acc, k =>
      extractBitMasks128CPS ctx.one128 ctx.limbMask128 he1 fun me33 me32 meQ =>
      extractBitMasks128CPS ctx.one128 ctx.limbMask128 ho1 fun mo33 mo32 moQ =>
      match innerPairs128 ctx true he1 me33 me32 meQ ho1 mo33 mo32 moQ
              ((.mk he1 ho1 ve1 vo1) :: cRest) ctx.initVec128 ctx.initVec128 with
      | .mk tE tO =>
        match shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tE with
        | .mk e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 =>
        match shr32Vec128 ctx.mask128 ctx.bias128Full ctx.keep96_128 ctx.addAfter32_128 tO with
        | .mk o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 =>
        buildRows128 ctx rem cRest
          (.mk ve1 vo1 (.mk e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12)
                       (.mk o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12) :: acc) k
  | _, _, acc, k => strictRevRowRes128 acc [] k

def sumRowsAtA128 (initSlack128 m128K b128K keep96K add32K keep74K add54K : Nat)
    (ueW uoW : Weight104) : List RowResult128 → Nat → Nat → StrictPairNat
  | [], accEv, accOd =>
      letStrict bEv54 := ((((((accEv &&& m128K) + b128K) &&& m128K) >>> 54) &&& keep74K) + add54K) &&& m128K ;
      letStrict bOd54 := ((((((accOd &&& m128K) + b128K) &&& m128K) >>> 54) &&& keep74K) + add54K) &&& m128K ;
      .mk bEv54 bOd54
  | (.mk veW1 voW1 tE54 tO54) :: rs, accEv, accOd =>
      match dotWeight104Shr10 ueW veW1 with
      | .mk geNeg geMag54 =>
      match dotWeight104Shr10 uoW voW1 with
      | .mk goNeg goMag54 =>
      letStrict accEvS :=
        Nat.casesOn geMag54 accEv (fun _ =>
          let pEv86 := dotPolyVec104 initSlack128 m128K ueW tE54
          let pEv54 := ((((((pEv86 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K
          ifB geNeg then (accEv - geMag54 * pEv54) else (accEv + geMag54 * pEv54)) ;
      letStrict accOdS :=
        Nat.casesOn goMag54 accOd (fun _ =>
          let pOd86 := dotPolyVec104 initSlack128 m128K uoW tO54
          let pOd54 := ((((((pOd86 &&& m128K) + b128K) &&& m128K) >>> 32) &&& keep96K) + add32K) &&& m128K
          ifB goNeg then (accOd - goMag54 * pOd54) else (accOd + goMag54 * pOd54)) ;
      sumRowsAtA128 initSlack128 m128K b128K keep96K add32K keep74K add54K ueW uoW rs accEvS accOdS

def outerALoop128 (ctx : MiniBandCtx128) :
    Nat → List RowResult128 →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → List Nat → List Nat → Nat → Nat
  | aIdx, rowsCur, m1K, b1K, rh54K, kp96K, ad32K, kp74K, ad54K,
    curEvQ, ueP :: ues, uoP :: uos, acc128 =>
      let doShrink := Nat.casesOn aIdx false (fun _ => Nat.beq (aIdx &&& 63) 0)
      ifB doShrink then
        let newKeep := 1472 - aIdx
        letStrict nm1K := (1 <<< (newKeep * 128)) - 1 ;
        letStrict nb1K := ctx.bias128Full &&& nm1K ;
        letStrict nrh54K := ctx.rHalf54_128 &&& nm1K ;
        letStrict nkp96K := ctx.keep96_128 &&& nm1K ;
        letStrict nad32K := ((1 <<< (newKeep * 128)) - repLimbMaskStrict newKeep 128 (1 <<< 94)) &&& nm1K ;
        letStrict nkp74K := ctx.keep74_128 &&& nm1K ;
        letStrict nad54K := ((1 <<< (newKeep * 128)) - repLimbMaskStrict newKeep 128 (1 <<< 72)) &&& nm1K ;
        letStrict curEvShrunk := curEvQ &&& nm1K ;
        maskRowResults128 nm1K rowsCur [] fun rowsShrunk =>
        unpackWeight104CPS ueP fun ueW =>
        unpackWeight104CPS uoP fun uoW =>
        let shiftBits := aIdx * 128
        let q1K := ctx.q1Packed41_128 &&& nm1K
        let raw1 := (curEvShrunk * q1K) &&& nm1K
        let u1 := (raw1 + nb1K) &&& nm1K
        letStrict curOdK := ((((u1 + nrh54K) >>> 54) &&& nkp74K) + nad54K) &&& nm1K ;
        let raw2 := (curOdK * q1K) &&& nm1K
        let u2 := (raw2 + nb1K) &&& nm1K
        letStrict nextEvK := ((((u2 + nrh54K) >>> 54) &&& nkp74K) + nad54K) &&& nm1K ;
        match sumRowsAtA128 ctx.initSlack128 nm1K nb1K nkp96K nad32K nkp74K nad54K ueW uoW rowsShrunk ctx.initSlack128 ctx.initSlack128 with
        | .mk bEv54 bOd54 =>
          let prodEv := ((bEv54 * curEvShrunk) <<< shiftBits) &&& ctx.mask128
          let prodOd := ((bOd54 * curOdK) <<< shiftBits) &&& ctx.mask128
          letStrict acc' := (acc128 + prodOd + (ctx.mod128 - prodEv)) &&& ctx.mask128 ;
          outerALoop128 ctx (aIdx + 1) rowsShrunk nm1K nb1K nrh54K nkp96K nad32K nkp74K nad54K nextEvK ues uos acc'
      else
        unpackWeight104CPS ueP fun ueW =>
        unpackWeight104CPS uoP fun uoW =>
        let shiftBits := aIdx * 128
        let q1K := ctx.q1Packed41_128 &&& m1K
        let raw1 := (curEvQ * q1K) &&& m1K
        let u1 := (raw1 + b1K) &&& m1K
        letStrict curOdK := ((((u1 + rh54K) >>> 54) &&& kp74K) + ad54K) &&& m1K ;
        let raw2 := (curOdK * q1K) &&& m1K
        let u2 := (raw2 + b1K) &&& m1K
        letStrict nextEvK := ((((u2 + rh54K) >>> 54) &&& kp74K) + ad54K) &&& m1K ;
        match sumRowsAtA128 ctx.initSlack128 m1K b1K kp96K ad32K kp74K ad54K ueW uoW rowsCur ctx.initSlack128 ctx.initSlack128 with
        | .mk bEv54 bOd54 =>
          let prodEv := ((bEv54 * curEvQ) <<< shiftBits) &&& ctx.mask128
          let prodOd := ((bOd54 * curOdK) <<< shiftBits) &&& ctx.mask128
          letStrict acc' := (acc128 + prodOd + (ctx.mod128 - prodEv)) &&& ctx.mask128 ;
          outerALoop128 ctx (aIdx + 1) rowsCur m1K b1K rh54K kp96K ad32K kp74K ad54K nextEvK ues uos acc'
  | _, _, _, _, _, _, _, _, _, _, _, _, acc128 => acc128

def computeMiniBandAll128 (n1Lo count : Nat) : Nat :=
  let exp36To128 := mkExpandStrideSteps 11 36 128
  mkMiniBandCtx128CPS fun ctx =>
  prepCols128 ctx.sub35To33 exp36To128
    (allInnerEvenRows36.drop n1Lo) (allInnerOddRows36.drop n1Lo)
    (vePackedCols36.drop n1Lo) (voPackedCols36.drop n1Lo) [] fun cols =>
  buildRows128 ctx count cols [] fun initRows =>
  outerALoop128 ctx 0 initRows ctx.mask128 ctx.bias128Full ctx.rHalf54_128
    ctx.keep96_128 ctx.addAfter32_128 ctx.keep74_128 ctx.addAfter54_128
    (1 <<< 54) uePackedRows36 uoPackedRows36 0

end TruthMines.RealGrothendieckConstant
