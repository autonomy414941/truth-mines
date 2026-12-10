module

/-!
# Kernel-Verified Decision-Tree Certificates for Exact `δ(H) = 4` Nine-Vertex Graphs

Pure Lean 4 decision-tree certificate checker (`Eq.refl true`, zero `native_decide`, zero external
axioms) classifying all `9`-vertex `K_4`-free (`ω(H) ≤ 3`) simple graphs `H` with independence
number `α(H) ≤ 3` (equivalently `α(H) = 3` by `R(4, 3) = 9`) and exact minimum degree `δ(H) = 4`.
On `9` vertices, there are `929` isomorphism types with `δ(H) ≥ 4`, `ω(H) ≤ 3`, and `α(H) ≤ 3`
(`916` with `δ(H) = 4`, `12` with `δ(H) = 5`, and `1` with `δ(H) = 6`); the `13` types with
`δ(H) ≥ 5` are ruled out unconditionally in `8`-minor-critical `K_7`-minor-free graphs by
`exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique`. Rooted at a vertex `.v0` of
exact degree `4`, `rootTopTree` and `canonTree` (`25` canonical independent-triple incidence types)
cover all `916` exact `δ(H) = 4` isomorphism types: every branch either violates `δ(H) ≥ 4`,
contains a `4`-clique, contains an independent `4`-set, yields a `K_6` minor under an
idempotent Kempe star-forest hub map on `H \ I`, or is explicitly isomorphic to the unique
`19`-edge planar `3`-partite graph `H_{9,19}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadwigerK7.DeltaFourCert

inductive V9
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8
  deriving DecidableEq

def V9.beq : V9 → V9 → Bool
  | .v0, .v0 | .v1, .v1 | .v2, .v2 | .v3, .v3 | .v4, .v4
  | .v5, .v5 | .v6, .v6 | .v7, .v7 | .v8, .v8 => true
  | _, _ => false

structure Row9 where
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool)

def Row9.empty : Row9 := ⟨false, false, false, false, false, false, false, false, false⟩

def Row9.get (r : Row9) : V9 → Bool
  | .v0 => r.b0 | .v1 => r.b1 | .v2 => r.b2 | .v3 => r.b3 | .v4 => r.b4
  | .v5 => r.b5 | .v6 => r.b6 | .v7 => r.b7 | .v8 => r.b8

def Row9.setTrue (r : Row9) : V9 → Row9
  | .v0 => { r with b0 := true } | .v1 => { r with b1 := true } | .v2 => { r with b2 := true }
  | .v3 => { r with b3 := true } | .v4 => { r with b4 := true } | .v5 => { r with b5 := true }
  | .v6 => { r with b6 := true } | .v7 => { r with b7 := true } | .v8 => { r with b8 := true }

structure Mat9 where
  (r0 r1 r2 r3 r4 r5 r6 r7 r8 : Row9)

def Mat9.empty : Mat9 := ⟨.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty⟩

def Mat9.getRow (m : Mat9) : V9 → Row9
  | .v0 => m.r0 | .v1 => m.r1 | .v2 => m.r2 | .v3 => m.r3 | .v4 => m.r4
  | .v5 => m.r5 | .v6 => m.r6 | .v7 => m.r7 | .v8 => m.r8

def Mat9.get (m : Mat9) (u v : V9) : Bool := (m.getRow u).get v

def Mat9.setDir (m : Mat9) (u v : V9) : Mat9 :=
  match u with
  | .v0 => { m with r0 := m.r0.setTrue v } | .v1 => { m with r1 := m.r1.setTrue v }
  | .v2 => { m with r2 := m.r2.setTrue v } | .v3 => { m with r3 := m.r3.setTrue v }
  | .v4 => { m with r4 := m.r4.setTrue v } | .v5 => { m with r5 := m.r5.setTrue v }
  | .v6 => { m with r6 := m.r6.setTrue v } | .v7 => { m with r7 := m.r7.setTrue v }
  | .v8 => { m with r8 := m.r8.setTrue v }

def Mat9.setSym (m : Mat9) (u v : V9) : Mat9 := (m.setDir u v).setDir v u

def Mat9.setList : Mat9 → List (V9 × V9) → Mat9
  | m, [] => m
  | m, (u, v) :: rest => (m.setSym u v).setList rest

structure Map9 where
  (f0 f1 f2 f3 f4 f5 f6 f7 f8 : V9)

def Map9.app (p : Map9) : V9 → V9
  | .v0 => p.f0 | .v1 => p.f1 | .v2 => p.f2 | .v3 => p.f3 | .v4 => p.f4
  | .v5 => p.f5 | .v6 => p.f6 | .v7 => p.f7 | .v8 => p.f8

def Map9.isPerm (p : Map9) : Bool :=
  let u0 := Row9.empty.setTrue p.f0
  !u0.get p.f1 && let u1 := u0.setTrue p.f1
  !u1.get p.f2 && let u2 := u1.setTrue p.f2
  !u2.get p.f3 && let u3 := u2.setTrue p.f3
  !u3.get p.f4 && let u4 := u3.setTrue p.f4
  !u4.get p.f5 && let u5 := u4.setTrue p.f5
  !u5.get p.f6 && let u6 := u5.setTrue p.f6
  !u6.get p.f7 && let u7 := u6.setTrue p.f7
  !u7.get p.f8

inductive BagTree
  | single (r : V9)
  | add (base : BagTree) (parent child : V9)

structure SixBags where
  (b0 b1 b2 b3 b4 b5 : BagTree)

structure Pair15 where
  (e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : V9 × V9)

inductive CoreCertTree
  | branch (u v : V9) (ifEdge ifNonEdge : CoreCertTree)
  | degLt4 (v u1 u2 u3 u4 u5 : V9)
  | clique4 (a b c d : V9)
  | indep4 (a b c d : V9)
  | kempe6 (i0 i1 i2 : V9) (pi : Map9) (bags : SixBags) (links : Pair15)
  | isoH919 (perm : Map9)

inductive TopCertTree
  | topBranch (u v : V9) (ifEdge ifNonEdge : TopCertTree)
  | degLt4 (v u1 u2 u3 u4 u5 : V9)
  | indep4 (a b c d : V9)
  | relabel (perm : Map9) (tIdx : Nat)

def allV9 : List V9 := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8]

def isInTriple (i0 i1 i2 x : V9) : Bool := x.beq i0 || x.beq i1 || x.beq i2

def augAdj (m1 : Mat9) (i0 i1 i2 : V9) (pi : Map9) (u v : V9) : Bool :=
  !u.beq v && (m1.get u v ||
    (!isInTriple i0 i1 i2 u && (pi.app u).beq v) ||
    (!isInTriple i0 i1 i2 v && (pi.app v).beq u))

def evalBag (m1 : Mat9) (i0 i1 i2 : V9) (pi : Map9) :
    BagTree → Row9 → Option (Row9 × Row9)
  | .single r, used =>
    if used.get r then none else some (Row9.empty.setTrue r, used.setTrue r)
  | .add base p c, used =>
    match evalBag m1 i0 i1 i2 pi base used with
    | none => none
    | some (bag, used') =>
      if bag.get p && !used'.get c && augAdj m1 i0 i1 i2 pi p c then
        some (bag.setTrue c, used'.setTrue c)
      else none

def checkLink (m1 : Mat9) (i0 i1 i2 : V9) (pi : Map9) (ba bb : Row9) (uv : V9 × V9) : Bool :=
  ba.get uv.1 && bb.get uv.2 && augAdj m1 i0 i1 i2 pi uv.1 uv.2

def checkKempe6 (m1 m0 : Mat9) (i0 i1 i2 : V9) (pi : Map9) (bags : SixBags) (lk : Pair15) : Bool :=
  !i0.beq i1 && !i0.beq i2 && !i1.beq i2 &&
  m0.get i0 i1 && m0.get i0 i2 && m0.get i1 i2 &&
  allV9.all (fun z => isInTriple i0 i1 i2 z ||
    (!isInTriple i0 i1 i2 (pi.app z) && (pi.app (pi.app z)).beq (pi.app z))) &&
  match evalBag m1 i0 i1 i2 pi bags.b0 Row9.empty with
  | none => false | some (r0, u0) =>
  match evalBag m1 i0 i1 i2 pi bags.b1 u0 with
  | none => false | some (r1, u1) =>
  match evalBag m1 i0 i1 i2 pi bags.b2 u1 with
  | none => false | some (r2, u2) =>
  match evalBag m1 i0 i1 i2 pi bags.b3 u2 with
  | none => false | some (r3, u3) =>
  match evalBag m1 i0 i1 i2 pi bags.b4 u3 with
  | none => false | some (r4, u4) =>
  match evalBag m1 i0 i1 i2 pi bags.b5 u4 with
  | none => false | some (r5, _) =>
    checkLink m1 i0 i1 i2 pi r0 r1 lk.e01 && checkLink m1 i0 i1 i2 pi r0 r2 lk.e02 &&
    checkLink m1 i0 i1 i2 pi r0 r3 lk.e03 && checkLink m1 i0 i1 i2 pi r0 r4 lk.e04 &&
    checkLink m1 i0 i1 i2 pi r0 r5 lk.e05 && checkLink m1 i0 i1 i2 pi r1 r2 lk.e12 &&
    checkLink m1 i0 i1 i2 pi r1 r3 lk.e13 && checkLink m1 i0 i1 i2 pi r1 r4 lk.e14 &&
    checkLink m1 i0 i1 i2 pi r1 r5 lk.e15 && checkLink m1 i0 i1 i2 pi r2 r3 lk.e23 &&
    checkLink m1 i0 i1 i2 pi r2 r4 lk.e24 && checkLink m1 i0 i1 i2 pi r2 r5 lk.e25 &&
    checkLink m1 i0 i1 i2 pi r3 r4 lk.e34 && checkLink m1 i0 i1 i2 pi r3 r5 lk.e35 &&
    checkLink m1 i0 i1 i2 pi r4 r5 lk.e45

def h919Edges : List (V9 × V9) := [
  (.v0, .v1), (.v0, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v2), (.v1, .v3), (.v1, .v7),
  (.v2, .v4), (.v2, .v7), (.v3, .v5), (.v3, .v7), (.v3, .v8), (.v4, .v6), (.v4, .v8),
  (.v5, .v6), (.v5, .v7), (.v5, .v8), (.v6, .v7), (.v6, .v8)]

def h919Mat : Mat9 := Mat9.empty.setList h919Edges

def upperPairs9 : List (V9 × V9) := [
  (.v0, .v1), (.v0, .v2), (.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8),
  (.v1, .v2), (.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8),
  (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v6), (.v2, .v7), (.v2, .v8),
  (.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v8),
  (.v4, .v5), (.v4, .v6), (.v4, .v7), (.v4, .v8),
  (.v5, .v6), (.v5, .v7), (.v5, .v8), (.v6, .v7), (.v6, .v8), (.v7, .v8)]

def checkIsoH919 (m1 m0 : Mat9) (perm : Map9) : Bool :=
  perm.isPerm && upperPairs9.all (fun uv =>
    if h919Mat.get uv.1 uv.2 then m1.get (perm.app uv.1) (perm.app uv.2)
    else m0.get (perm.app uv.1) (perm.app uv.2))

def checkDegLt4 (m0 : Mat9) (v u1 u2 u3 u4 u5 : V9) : Bool :=
  let s0 := Row9.empty.setTrue v
  !s0.get u1 && let s1 := s0.setTrue u1
  !s1.get u2 && let s2 := s1.setTrue u2
  !s2.get u3 && let s3 := s2.setTrue u3
  !s3.get u4 && let s4 := s3.setTrue u4
  !s4.get u5 &&
  m0.get v u1 && m0.get v u2 && m0.get v u3 && m0.get v u4 && m0.get v u5

def checkIndep4 (m0 : Mat9) (a b c d : V9) : Bool :=
  !a.beq b && !a.beq c && !a.beq d && !b.beq c && !b.beq d && !c.beq d &&
  m0.get a b && m0.get a c && m0.get a d && m0.get b c && m0.get b d && m0.get c d

def checkCoreCert (m1 m0 : Mat9) : CoreCertTree → Bool
  | .branch u v L R => checkCoreCert (m1.setSym u v) m0 L && checkCoreCert m1 (m0.setSym u v) R
  | .degLt4 v u1 u2 u3 u4 u5 => checkDegLt4 m0 v u1 u2 u3 u4 u5
  | .clique4 a b c d =>
    m1.get a b && m1.get a c && m1.get a d && m1.get b c && m1.get b d && m1.get c d
  | .indep4 a b c d => checkIndep4 m0 a b c d
  | .kempe6 i0 i1 i2 pi bags lk => checkKempe6 m1 m0 i0 i1 i2 pi bags lk
  | .isoH919 perm => checkIsoH919 m1 m0 perm

def canonSpec : Nat → Option (List (V9 × V9) × List (V9 × V9))
  | 0 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4), (.v1,
    .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v6),
    (.v2, .v7), (.v2, .v8)], [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4)])
  | 1 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4), (.v1,
    .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v4), (.v2, .v5), (.v2, .v6), (.v2, .v7),
    (.v2, .v8)], [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v2, .v3)])
  | 2 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4), (.v1,
    .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v5), (.v2, .v6), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v2, .v3), (.v2, .v4)])
  | 3 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4), (.v1,
    .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v6), (.v2, .v7),
    (.v2, .v8)], [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v2, .v5)])
  | 4 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4), (.v1,
    .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v4), (.v2, .v6), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v2, .v3), (.v2, .v5)])
  | 5 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4), (.v1,
    .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v2, .v5), (.v2, .v6)])
  | 6 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v4), (.v1, .v5), (.v1,
    .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v5), (.v2, .v6), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v2, .v4)])
  | 7 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v4), (.v1, .v5), (.v1,
    .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v6), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v2, .v5)])
  | 8 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v4), (.v1, .v5), (.v1,
    .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v6), (.v2, .v7), (.v2, .v8)], [(.v0,
    .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v2, .v4), (.v2, .v5)])
  | 9 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v4), (.v1, .v5), (.v1,
    .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8)], [(.v0,
    .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v2, .v5), (.v2, .v6)])
  | 10 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v5), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v6), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v1, .v4),
    (.v2, .v5)])
  | 11 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v5), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8)], [(.v0, .v1),
    (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v1, .v4), (.v2, .v5), (.v2,
    .v6)])
  | 12 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v6), (.v2, .v7), (.v2,
    .v8)], [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v2,
    .v5)])
  | 13 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v4), (.v2, .v6), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v2, .v3),
    (.v2, .v5)])
  | 14 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v7), (.v2,
    .v8)], [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v2,
    .v6)])
  | 15 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v4), (.v2, .v5), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v2, .v3),
    (.v2, .v6)])
  | 16 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v2, .v5),
    (.v2, .v6)])
  | 17 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v8)],
    [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v2, .v6),
    (.v2, .v7)])
  | 18 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v4), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v6), (.v2, .v7), (.v2, .v8)], [(.v0, .v1),
    (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v1, .v5), (.v2, .v4), (.v2,
    .v5)])
  | 19 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v4), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v5), (.v2, .v7), (.v2, .v8)], [(.v0, .v1),
    (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v1, .v5), (.v2, .v4), (.v2,
    .v6)])
  | 20 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v4), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8)], [(.v0, .v1),
    (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v1, .v5), (.v2, .v5), (.v2,
    .v6)])
  | 21 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v4), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v8)], [(.v0, .v1),
    (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v3), (.v1, .v5), (.v2, .v6), (.v2,
    .v7)])
  | 22 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8)], [(.v0, .v1),
    (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v1, .v6), (.v2, .v5), (.v2,
    .v6)])
  | 23 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v6), (.v2, .v8)], [(.v0, .v1),
    (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v1, .v6), (.v2, .v5), (.v2,
    .v7)])
  | 24 => some ([(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v6)], [(.v0, .v1),
    (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v1, .v6), (.v2, .v7), (.v2,
    .v8)])
  | _ => none

def checkTopCert (m1 m0 : Mat9) : TopCertTree → Bool
  | .topBranch u v L R => checkTopCert (m1.setSym u v) m0 L && checkTopCert m1 (m0.setSym u v) R
  | .degLt4 v u1 u2 u3 u4 u5 => checkDegLt4 m0 v u1 u2 u3 u4 u5
  | .indep4 a b c d => checkIndep4 m0 a b c d
  | .relabel perm tIdx =>
    perm.isPerm &&
    match canonSpec tIdx with
    | none => false
    | some (e1, e0) =>
      e1.all (fun uv => m1.get (perm.app uv.1) (perm.app uv.2)) &&
      e0.all (fun uv => m0.get (perm.app uv.1) (perm.app uv.2))

def canonTree : Nat → CoreCertTree
  | 0 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v6),
    (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v5, .v0), (.v5, .v2), (.v0, .v7)⟩)
    (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2
    .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v6),
    (.v1, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v4, .v5), (.v4, .v2), (.v4,
    .v7), (.v5, .v2), (.v5, .v0), (.v2, .v7)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v2),
    (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v8), (.v5, .v2), (.v5, .v0), (.v2, .v8)⟩)
    (.branch .v4 .v5 (.clique4 .v1 .v3 .v4 .v5) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v7),
    (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v7, .v2), (.v7, .v0), (.v2,
    .v5)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4,
    .v6), (.v4, .v2), (.v4, .v7), (.v6, .v2), (.v6, .v0), (.v2, .v5)⟩) (.branch .v4 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7),
    (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v8), (.v6, .v2), (.v6, .v0), (.v2, .v5)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))))
    (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v5), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6),
    (.v4, .v2), (.v4, .v7), (.v6, .v2), (.v6, .v0), (.v2, .v7)⟩) (.branch .v3 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v0)
    .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v8), (.v3, .v4),
    (.v3, .v6), (.v3, .v2), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6,
    .v0), (.v2, .v8)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7,
    .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2, .v5)⟩)
    (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v6) .v0 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v5, .v2), (.v5, .v0), (.v2,
    .v6)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single
    .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v5), (.v1, .v7), (.v1, .v6), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v6), (.v4,
    .v5), (.v4, .v2), (.v4, .v8), (.v5, .v2), (.v5, .v0), (.v2, .v6)⟩) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2
    .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6),
    (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2, .v5)⟩) (.branch .v4 .v6 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v8), (.v1, .v6),
    (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v4, .v5), (.v4, .v2), (.v4, .v6), (.v5,
    .v2), (.v5, .v0), (.v2, .v6)⟩) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch
    .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add
    (.add (.single .v0) .v0 .v7) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1,
    .v6), (.v1, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v4, .v5), (.v4, .v2),
    (.v4, .v8), (.v5, .v2), (.v5, .v0), (.v2, .v7)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))
    (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6,
    .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2, .v5)⟩) (.branch
    .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v7), (.add
    (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1,
    .v7), (.v1, .v6), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v6), (.v5, .v2), (.v5, .v0), (.v2, .v6)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.add (.single .v0)
    .v0 .v7) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v3,
    .v4), (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v5, .v2),
    (.v5, .v0), (.v2, .v7)⟩) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8))))) (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8))))) (.branch .v3 .v5 (.branch
    .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7),
    (.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v5,
    .v0), (.v5, .v2), (.v0, .v7)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1,
    .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7),
    (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v5, .v2), (.v5, .v0), (.v2, .v7)⟩) (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v8),
    (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v8), (.v5,
    .v2), (.v5, .v0), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v4 .v6 .v7 .v8)))) (.branch .v3 .v6
    (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2
    .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v5),
    (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6), (.v4, .v2), (.v4,
    .v7), (.v6, .v2), (.v6, .v0), (.v2, .v7)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩)
    (.degLt4 .v3 .v0 .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v7),
    (.v3, .v2), (.v3, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v7, .v2), (.v7, .v0), (.v2,
    .v8)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))
  | 1 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v5),
    (.add (.single .v3) .v3 .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v5), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v5), (.v4, .v3),
    (.v4, .v7), (.v4, .v2), (.v5, .v3), (.v5, .v0), (.v5, .v2), (.v6, .v0), (.v6, .v2), (.v0,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5),
    (.v1, .v6), (.v1, .v3), (.v1, .v8), (.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4, .v2), (.v5,
    .v0), (.v5, .v3), (.v5, .v2), (.v0, .v7), (.v0, .v8), (.v7, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1,
    .v3), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v3), (.v5, .v0), (.v5, .v2), (.v5, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6),
    (.v1, .v5), (.v1, .v3), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v6,
    .v0), (.v6, .v3), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v7, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1,
    .v3), (.v4, .v6), (.v4, .v5), (.v4, .v2), (.v4, .v3), (.v6, .v0), (.v6, .v2), (.v6, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v4, .v3), (.v7,
    .v0), (.v7, .v2), (.v7, .v3), (.v0, .v6), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0
    .v2 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v2 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3
    .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v0)
    .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v3), (.v1,
    .v7), (.v1, .v8), (.v4, .v5), (.v4, .v3), (.v4, .v7), (.v4, .v2), (.v5, .v3), (.v5, .v0),
    (.v5, .v2), (.v6, .v0), (.v6, .v2), (.v0, .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4),
    (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v3) .v3 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v1, .v8), (.v4,
    .v5), (.v4, .v6), (.v4, .v3), (.v4, .v2), (.v5, .v0), (.v5, .v3), (.v5, .v2), (.v0, .v7),
    (.v0, .v8), (.v7, .v2)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v3)
    .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1,
    .v3), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v6, .v0), (.v6, .v3),
    (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v7, .v2)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v5 .v7))
    (.degLt4 .v3 .v0 .v2 .v4 .v5 .v6))))
  | 2 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v5),
    (.add (.single .v3) .v3 .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v5), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v5), (.v4, .v3),
    (.v4, .v7), (.v4, .v8), (.v5, .v3), (.v5, .v0), (.v5, .v2), (.v6, .v0), (.v6, .v2), (.v0,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5),
    (.v1, .v6), (.v1, .v3), (.v1, .v8), (.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4, .v8), (.v5,
    .v0), (.v5, .v3), (.v5, .v2), (.v0, .v7), (.v0, .v8), (.v7, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1,
    .v3), (.v4, .v5), (.v4, .v6), (.v4, .v7), (.v4, .v3), (.v5, .v0), (.v5, .v2), (.v5, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6),
    (.v1, .v5), (.v1, .v3), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v8), (.v6,
    .v0), (.v6, .v3), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v7, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1,
    .v3), (.v4, .v6), (.v4, .v5), (.v4, .v7), (.v4, .v3), (.v6, .v0), (.v6, .v2), (.v6, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v4, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v3), (.v7,
    .v0), (.v7, .v2), (.v7, .v3), (.v0, .v6), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0
    .v2 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v2 .v5 .v6 .v7)))) (.indep4 .v0 .v2 .v3 .v4))
  | 3 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v5),
    (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v2), (.v6, .v0), (.v6, .v2), (.v0, .v7)⟩)
    (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0
    .v5), (.add (.single .v2) .v2 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5),
    (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4,
    .v2), (.v7, .v0), (.v7, .v2), (.v0, .v6)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v8), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1, .v6), (.v3, .v4), (.v3, .v8), (.v3, .v5),
    (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v6)⟩)
    (.branch .v4 .v5 (.clique4 .v1 .v3 .v4 .v5) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v7),
    (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v7, .v2), (.v7, .v0), (.v2,
    .v6)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4,
    .v6), (.v4, .v2), (.v4, .v7), (.v6, .v2), (.v6, .v0), (.v2, .v7)⟩) (.branch .v4 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7),
    (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v8), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))))
    (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v6),
    (.v4, .v7), (.v4, .v2), (.v6, .v0), (.v6, .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.single .v0)
    .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4),
    (.v3, .v6), (.v3, .v2), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6,
    .v0), (.v2, .v8)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7,
    .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2, .v6)⟩)
    (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v6) .v0 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v5, .v8), (.v5, .v0), (.v2,
    .v6)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single
    .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v5), (.v1, .v7), (.v1, .v6), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v6), (.v4,
    .v5), (.v4, .v2), (.v4, .v8), (.v5, .v7), (.v5, .v0), (.v2, .v6)⟩) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2
    .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6),
    (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2, .v7)⟩) (.branch .v4 .v6 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v8), (.v1, .v6),
    (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v4, .v5), (.v4, .v2), (.v4, .v6), (.v5,
    .v8), (.v5, .v0), (.v2, .v6)⟩) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch
    .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add
    (.add (.single .v0) .v0 .v7) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1,
    .v6), (.v1, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v4, .v5), (.v4, .v2),
    (.v4, .v8), (.v5, .v6), (.v5, .v0), (.v2, .v7)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))
    (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6,
    .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩) (.branch
    .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v7), (.add
    (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1,
    .v7), (.v1, .v6), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v6), (.v5, .v7), (.v5, .v0), (.v2, .v6)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.add (.single .v0)
    .v0 .v7) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v3,
    .v4), (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v5, .v6),
    (.v5, .v0), (.v2, .v7)⟩) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8))))) (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8))))) (.branch .v3 .v5 (.branch
    .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add
    (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7),
    (.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v2), (.v6,
    .v0), (.v6, .v2), (.v0, .v7)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v6)⟩ ⟨(.v1, .v3), (.v1,
    .v4), (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v2),
    (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v6)⟩) (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v5), (.add
    (.single .v2) .v2 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1, .v6),
    (.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v8,
    .v0), (.v8, .v2), (.v0, .v6)⟩) (.degLt4 .v3 .v0 .v4 .v6 .v7 .v8)))) (.branch .v3 .v6
    (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0
    .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7),
    (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4, .v7), (.v4,
    .v2), (.v6, .v0), (.v6, .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩)
    (.degLt4 .v3 .v0 .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7),
    (.v3, .v2), (.v3, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v7, .v2), (.v7, .v0), (.v2,
    .v8)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))
  | 4 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v6),
    (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v6), (.v1, .v7), (.v1, .v4), (.v1, .v5), (.v3, .v6), (.v3, .v7),
    (.v3, .v4), (.v3, .v5), (.v6, .v7), (.v6, .v2), (.v6, .v0), (.v7, .v2), (.v7, .v0), (.v2,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v7), (.v1, .v4), (.v1, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v4), (.v3, .v5), (.v6,
    .v7), (.v6, .v2), (.v6, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4),
    (.v1, .v5), (.v3, .v6), (.v3, .v8), (.v3, .v4), (.v3, .v5), (.v6, .v8), (.v6, .v2), (.v6,
    .v0), (.v8, .v2), (.v8, .v0), (.v2, .v7)⟩) (.degLt4 .v3 .v0 .v2 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6),
    (.v1, .v5), (.v1, .v3), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v6,
    .v0), (.v6, .v3), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v7, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1,
    .v3), (.v4, .v6), (.v4, .v5), (.v4, .v2), (.v4, .v3), (.v6, .v0), (.v6, .v2), (.v6, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v4, .v3), (.v7,
    .v0), (.v7, .v2), (.v7, .v3), (.v0, .v6), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0
    .v2 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v2 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3
    .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v0) .v0 .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6),
    (.v1, .v5), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v7), (.v4, .v6), (.v4,
    .v5), (.v4, .v2), (.v6, .v0), (.v6, .v2), (.v0, .v7)⟩) (.branch .v3 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2)
    .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v8), (.v3, .v4),
    (.v3, .v6), (.v3, .v5), (.v3, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v2), (.v6, .v0), (.v6,
    .v2), (.v0, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v7 .v8))) (.branch .v3 .v7 (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v8),
    (.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v8), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v7,
    .v0), (.v7, .v2), (.v0, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v6 .v8)) (.degLt4 .v3 .v0
    .v2 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6),
    (.add (.single .v0) .v0 .v5), (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v3), (.v1, .v8), (.v4, .v6), (.v4, .v5),
    (.v4, .v3), (.v4, .v2), (.v6, .v0), (.v6, .v3), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v7,
    .v2)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v5 .v7)) (.degLt4 .v3 .v0 .v2 .v4 .v5 .v6))))
  | 5 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v7),
    (.v3, .v5), (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0,
    .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v0) .v0 .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8),
    (.v1, .v5), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v4, .v8), (.v4,
    .v5), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4 .v5 (.clique4 .v1
    .v3 .v4 .v5) (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v8), (.v1, .v6),
    (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v5,
    .v8), (.v5, .v0), (.v2, .v7)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v5), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v5), (.v1, .v7), (.v1, .v6), (.v3, .v4), (.v3, .v5), (.v3, .v2),
    (.v3, .v6), (.v4, .v5), (.v4, .v2), (.v4, .v8), (.v5, .v7), (.v5, .v0), (.v2, .v8)⟩)
    (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v5),
    (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩)
    (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0
    .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v5),
    (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4,
    .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4 .v5 (.clique4 .v1 .v3 .v4 .v5)
    (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2
    .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v7), (.v1, .v8), (.v1, .v5), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4, .v7),
    (.v4, .v2), (.v4, .v6), (.v7, .v2), (.v7, .v0), (.v8, .v0)⟩) (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v5),
    (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v6,
    .v8), (.v6, .v0), (.v2, .v7)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v0), (.v2, .v8)⟩)
    (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))))) (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v2)
    .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4),
    (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7,
    .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4,
    .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v8), (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4,
    .v8), (.v4, .v6), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4 .v5
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8),
    (.v1, .v5), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v4, .v7), (.v4, .v2), (.v4,
    .v5), (.v7, .v2), (.v7, .v0), (.v8, .v0)⟩) (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6)
    (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2
    .v8), (.add (.add (.single .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v5), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v6), (.v4, .v5),
    (.v4, .v2), (.v4, .v7), (.v5, .v8), (.v5, .v0), (.v2, .v7)⟩) (.branch .v4 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v7), (.add (.add (.single
    .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v7), (.v1, .v6),
    (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v2), (.v4, .v8), (.v5,
    .v7), (.v5, .v0), (.v2, .v8)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v5), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v5), (.v1, .v7),
    (.v1, .v4), (.v1, .v8), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5,
    .v4), (.v5, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.branch .v4 .v5 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v5),
    (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6,
    .v8), (.v6, .v0), (.v2, .v7)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v5), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v5), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v5), (.v3, .v2),
    (.v3, .v7), (.v4, .v5), (.v4, .v2), (.v4, .v6), (.v5, .v8), (.v5, .v0), (.v2, .v7)⟩)
    (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v5), (.single .v7), (.add (.single
    .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v5), (.v1, .v7),
    (.v1, .v6), (.v1, .v8), (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v5, .v7), (.v5,
    .v0), (.v5, .v8), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0
    .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v4, .v4, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v8), (.add (.single .v5) .v5 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1,
    .v4), (.v1, .v8), (.v1, .v5), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2),
    (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v8, .v6), (.v8, .v2), (.v5, .v7)⟩) (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v8), (.add (.single .v5) .v5 .v6), (.add (.single .v2)
    .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1, .v7), (.v3, .v4),
    (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v8, .v6), (.v8,
    .v2), (.v5, .v7)⟩)) (.degLt4 .v6 .v2 .v3 .v4 .v7 .v8)))) (.branch .v5 .v8 (.branch
    .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v8), (.add (.single .v5) .v5 .v6), (.add (.single .v2) .v2 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1, .v7), (.v3, .v4), (.v3, .v8),
    (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v8, .v5), (.v8, .v2), (.v6,
    .v7)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v3, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single .v5) .v5 .v6), (.add
    (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1, .v7),
    (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v8,
    .v5), (.v8, .v2), (.v6, .v7)⟩))) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4
    .v6 .v2 .v3 .v4 .v7 .v8))) (.degLt4 .v5 .v2 .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch
    .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v5), (.single .v7), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v5), (.v1, .v7), (.v1, .v6), (.v1, .v8),
    (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v5, .v7), (.v5, .v0), (.v5, .v8), (.v7,
    .v0), (.v7, .v2), (.v0, .v8)⟩) (.degLt4 .v5 .v2 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v2
    .v3 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch .v3 .v8 (.branch .v4
    .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1,
    .v7), (.v1, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v5), (.v6, .v7), (.v6, .v0), (.v2, .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0)
    .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v7), (.v1, .v6), (.v3,
    .v4), (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v6), (.v5, .v7),
    (.v5, .v0), (.v2, .v8)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8)
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v5), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v5), (.v3, .v7), (.v3, .v6),
    (.v3, .v2), (.v5, .v7), (.v5, .v0), (.v5, .v8), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v7), (.add (.single .v5) .v5 .v6), (.add (.single .v2)
    .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v8), (.v3, .v4),
    (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v7, .v5), (.v7,
    .v2), (.v6, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v3,
    .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v5) .v5 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4,
    .v5), (.v4, .v2), (.v7, .v5), (.v7, .v2), (.v6, .v8)⟩)) (.degLt4 .v6 .v2 .v3 .v4 .v7
    .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v3, .v3⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v5) .v5
    .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5),
    (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4,
    .v2), (.v7, .v6), (.v7, .v2), (.v5, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v4, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v5) .v5 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4,
    .v7), (.v4, .v5), (.v4, .v2), (.v7, .v6), (.v7, .v2), (.v5, .v8)⟩))) (.branch .v6 .v8
    (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v2 .v3 .v4 .v7 .v8))) (.degLt4 .v5 .v2 .v3 .v4
    .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v5), (.single .v7),
    (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v5),
    (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v5,
    .v7), (.v5, .v0), (.v5, .v8), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩) (.degLt4 .v5 .v2
    .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v2 .v3 .v4 .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1
    .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8)))))
    (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v5),
    (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩)
    (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0
    .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v5),
    (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4,
    .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v5), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v3, .v5), (.v3, .v7),
    (.v3, .v2), (.v3, .v6), (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v7, .v2), (.v7, .v0), (.v2,
    .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v7), (.v1, .v4), (.v1, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v6,
    .v7), (.v6, .v4), (.v6, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.branch .v4 .v7
    (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v1), (.single .v4), (.single .v5), (.single .v7), (.add (.single .v2) .v2
    .v3), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v7), (.v1, .v3),
    (.v1, .v8), (.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v5, .v7), (.v5, .v3), (.v5,
    .v0), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4
    .v4 .v0 .v3 .v5 .v6 .v7)))))) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1,
    .v4), (.v1, .v7), (.v1, .v5), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v2),
    (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩) (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v5), (.add
    (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1, .v7),
    (.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v8,
    .v0), (.v8, .v2), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v4 .v6 .v7 .v8)))) (.branch .v3 .v6
    (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0
    .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6),
    (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4,
    .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v8), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6),
    (.v3, .v2), (.v4, .v8), (.v4, .v6), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩)
    (.degLt4 .v3 .v0 .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v5), (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3, .v5), (.v3, .v7),
    (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v7, .v2), (.v7, .v0), (.v2,
    .v8)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))
  | 6 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v5),
    (.add (.single .v3) .v3 .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v4, .v5), (.v4, .v3),
    (.v4, .v7), (.v4, .v8), (.v5, .v3), (.v5, .v0), (.v5, .v2), (.v6, .v0), (.v3, .v2), (.v0,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4, .v8), (.v5,
    .v0), (.v5, .v3), (.v5, .v2), (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1,
    .v8), (.v4, .v5), (.v4, .v6), (.v4, .v7), (.v4, .v3), (.v5, .v0), (.v5, .v2), (.v5, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v3)⟩) (.degLt4 .v3 .v0 .v1 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6),
    (.v1, .v5), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v8), (.v6,
    .v0), (.v6, .v3), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1,
    .v8), (.v4, .v6), (.v4, .v5), (.v4, .v7), (.v4, .v3), (.v6, .v0), (.v6, .v2), (.v6, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v3)⟩) (.degLt4 .v3 .v0 .v1 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v3), (.v7,
    .v0), (.v7, .v2), (.v7, .v3), (.v0, .v6), (.v0, .v8), (.v2, .v3)⟩) (.degLt4 .v3 .v0
    .v1 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3
    .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v0)
    .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1,
    .v7), (.v1, .v8), (.v4, .v5), (.v4, .v3), (.v4, .v7), (.v4, .v8), (.v5, .v3), (.v5, .v0),
    (.v5, .v2), (.v6, .v0), (.v3, .v2), (.v0, .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4),
    (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v3) .v3 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v4,
    .v5), (.v4, .v6), (.v4, .v3), (.v4, .v8), (.v5, .v0), (.v5, .v3), (.v5, .v2), (.v0, .v7),
    (.v0, .v8), (.v3, .v2)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v3)
    .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1,
    .v7), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v8), (.v6, .v0), (.v6, .v3),
    (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v7))
    (.degLt4 .v3 .v0 .v1 .v4 .v5 .v6))))
  | 7 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v3),
    (.v4, .v7), (.v4, .v2), (.v6, .v3), (.v6, .v0), (.v6, .v2), (.v5, .v0), (.v3, .v2), (.v0,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v3) .v3 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v6), (.v4, .v2), (.v7,
    .v3), (.v7, .v0), (.v7, .v2), (.v5, .v0), (.v3, .v2), (.v0, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1, .v6), (.v1,
    .v7), (.v4, .v8), (.v4, .v3), (.v4, .v6), (.v4, .v2), (.v8, .v3), (.v8, .v0), (.v8, .v2),
    (.v5, .v0), (.v3, .v2), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6),
    (.v1, .v5), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v6,
    .v0), (.v6, .v3), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1,
    .v8), (.v4, .v6), (.v4, .v5), (.v4, .v2), (.v4, .v3), (.v6, .v0), (.v6, .v2), (.v6, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v3)⟩) (.degLt4 .v3 .v0 .v1 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v4, .v3), (.v7,
    .v0), (.v7, .v2), (.v7, .v3), (.v0, .v6), (.v0, .v8), (.v2, .v3)⟩) (.degLt4 .v3 .v0
    .v1 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3
    .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v6), (.add (.single .v3) .v3 .v5), (.add (.single .v0)
    .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1,
    .v7), (.v1, .v8), (.v4, .v6), (.v4, .v3), (.v4, .v7), (.v4, .v2), (.v6, .v3), (.v6, .v0),
    (.v6, .v2), (.v5, .v0), (.v3, .v2), (.v0, .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4),
    (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4,
    .v7), (.v4, .v3), (.v4, .v6), (.v4, .v2), (.v7, .v3), (.v7, .v0), (.v7, .v2), (.v5, .v0),
    (.v3, .v2), (.v0, .v8)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v3)
    .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1,
    .v7), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v6, .v0), (.v6, .v3),
    (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v7))
    (.degLt4 .v3 .v0 .v1 .v4 .v5 .v6))))
  | 8 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v3),
    (.v4, .v7), (.v4, .v8), (.v6, .v3), (.v6, .v0), (.v6, .v2), (.v5, .v0), (.v3, .v2), (.v0,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v3) .v3 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v6), (.v4, .v8), (.v7,
    .v3), (.v7, .v0), (.v7, .v2), (.v5, .v0), (.v3, .v2), (.v0, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1, .v6), (.v1,
    .v7), (.v4, .v8), (.v4, .v3), (.v4, .v6), (.v4, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v2),
    (.v5, .v0), (.v3, .v2), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6),
    (.v1, .v5), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v8), (.v6,
    .v0), (.v6, .v3), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1,
    .v8), (.v4, .v6), (.v4, .v5), (.v4, .v7), (.v4, .v3), (.v6, .v0), (.v6, .v2), (.v6, .v3),
    (.v0, .v7), (.v0, .v8), (.v2, .v3)⟩) (.degLt4 .v3 .v0 .v1 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7),
    (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v3), (.v7,
    .v0), (.v7, .v2), (.v7, .v3), (.v0, .v6), (.v0, .v8), (.v2, .v3)⟩) (.degLt4 .v3 .v0
    .v1 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3
    .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v6), (.add (.single .v3) .v3 .v5), (.add (.single .v0)
    .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1,
    .v7), (.v1, .v8), (.v4, .v6), (.v4, .v3), (.v4, .v7), (.v4, .v8), (.v6, .v3), (.v6, .v0),
    (.v6, .v2), (.v5, .v0), (.v3, .v2), (.v0, .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4),
    (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4,
    .v7), (.v4, .v3), (.v4, .v6), (.v4, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v2), (.v5, .v0),
    (.v3, .v2), (.v0, .v8)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v3)
    .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1,
    .v7), (.v1, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3), (.v4, .v8), (.v6, .v0), (.v6, .v3),
    (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v7))
    (.degLt4 .v3 .v0 .v1 .v4 .v5 .v6))))
  | 9 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v3) .v3 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4,
    .v7), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v7, .v0), (.v7, .v3), (.v7, .v2), (.v0, .v6),
    (.v0, .v8), (.v3, .v2)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v8), (.add (.single
    .v0) .v0 .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1,
    .v4), (.v1, .v8), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v4, .v8), (.v4, .v5), (.v4, .v3),
    (.v4, .v2), (.v8, .v0), (.v8, .v3), (.v8, .v2), (.v0, .v6), (.v0, .v7), (.v3, .v2)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v1), (.single .v4), (.single .v5), (.single .v7), (.add (.single .v3) .v3
    .v6), (.add (.add (.single .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1,
    .v7), (.v1, .v6), (.v1, .v8), (.v4, .v5), (.v4, .v7), (.v4, .v3), (.v4, .v2), (.v5, .v7),
    (.v5, .v3), (.v5, .v0), (.v7, .v3), (.v7, .v0), (.v3, .v2)⟩) (.branch .v4 .v6 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single
    .v4), (.single .v6), (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.add (.single
    .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v5), (.v1, .v8),
    (.v4, .v6), (.v4, .v7), (.v4, .v3), (.v4, .v2), (.v6, .v7), (.v6, .v3), (.v6, .v0), (.v7,
    .v3), (.v7, .v0), (.v3, .v2)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v4), (.single .v5), (.single
    .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v3)⟩ ⟨(.v1,
    .v4), (.v1, .v5), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v4, .v5), (.v4, .v7), (.v4, .v2),
    (.v4, .v3), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v3)⟩)
    (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v1), (.single .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2
    .v7), (.add (.add (.single .v0) .v0 .v6) .v6 .v3)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1,
    .v8), (.v1, .v7), (.v1, .v6), (.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v3), (.v5, .v8),
    (.v5, .v7), (.v5, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v3)⟩) (.degLt4 .v4 .v0 .v5 .v6
    .v7 .v8))))))) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v3)
    .v3 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4),
    (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v6), (.v4,
    .v2), (.v7, .v3), (.v7, .v0), (.v7, .v2), (.v5, .v0), (.v3, .v2), (.v0, .v8)⟩) (.branch
    .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single .v0)
    .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1,
    .v6), (.v1, .v7), (.v4, .v8), (.v4, .v3), (.v4, .v6), (.v4, .v2), (.v8, .v3), (.v8, .v0),
    (.v8, .v2), (.v5, .v0), (.v3, .v2), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v6 .v7 .v8))))
    (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v0)
    .v0 .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4),
    (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v5), (.v4, .v3), (.v4,
    .v2), (.v7, .v0), (.v7, .v3), (.v7, .v2), (.v0, .v6), (.v0, .v8), (.v3, .v2)⟩) (.branch
    .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v5), (.add (.single .v3)
    .v3 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v4), (.v1, .v8), (.v1, .v5), (.v1,
    .v6), (.v1, .v7), (.v4, .v8), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v8, .v0), (.v8, .v3),
    (.v8, .v2), (.v0, .v6), (.v0, .v7), (.v3, .v2)⟩) (.degLt4 .v3 .v0 .v1 .v5 .v7 .v8)))
    (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v4), (.single .v6),
    (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7), (.add (.single .v3) .v3 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v6), (.v1, .v5), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v5),
    (.v4, .v2), (.v4, .v3), (.v6, .v0), (.v6, .v7), (.v6, .v3), (.v0, .v7), (.v0, .v8), (.v2,
    .v3)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v1), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v2) .v2 .v7), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v3), (.v5,
    .v0), (.v5, .v7), (.v5, .v3), (.v0, .v7), (.v0, .v8), (.v2, .v3)⟩) (.branch .v4 .v7
    (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8))))) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6
    .v7)))) (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7),
    (.add (.single .v0) .v0 .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v5),
    (.v4, .v3), (.v4, .v2), (.v7, .v0), (.v7, .v3), (.v7, .v2), (.v0, .v6), (.v0, .v8), (.v3,
    .v2)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v5),
    (.add (.single .v3) .v3 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v4), (.v1, .v8),
    (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v4, .v8), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v8,
    .v0), (.v8, .v3), (.v8, .v2), (.v0, .v6), (.v0, .v7), (.v3, .v2)⟩) (.degLt4 .v3 .v0
    .v1 .v4 .v7 .v8))) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4,
    .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single
    .v3) .v3 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1,
    .v4), (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v6),
    (.v4, .v2), (.v7, .v3), (.v7, .v0), (.v7, .v2), (.v5, .v0), (.v3, .v2), (.v0, .v8)⟩)
    (.degLt4 .v3 .v0 .v1 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v3) .v3 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v5), (.v1, .v6), (.v1, .v8), (.v4,
    .v7), (.v4, .v5), (.v4, .v3), (.v4, .v2), (.v7, .v0), (.v7, .v3), (.v7, .v2), (.v0, .v6),
    (.v0, .v8), (.v3, .v2)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v3 .v0 .v1 .v4
    .v5 .v6))))
  | 10 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v2), (.single .v4), (.single .v6),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v2, .v4), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v4, .v6), (.v4, .v3),
    (.v4, .v7), (.v4, .v8), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v5, .v0), (.v5, .v1), (.v0,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v2), (.single .v4), (.single .v7), (.add (.single .v3) .v3 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v4), (.v2, .v7),
    (.v2, .v3), (.v2, .v6), (.v2, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v6), (.v4, .v8), (.v7,
    .v3), (.v7, .v0), (.v7, .v1), (.v5, .v0), (.v5, .v1), (.v0, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v2),
    (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7)⟩ ⟨(.v2, .v4), (.v2, .v8), (.v2, .v3), (.v2, .v6), (.v2,
    .v7), (.v4, .v8), (.v4, .v3), (.v4, .v6), (.v4, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1),
    (.v5, .v0), (.v5, .v1), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v2), (.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v3), (.v2, .v4),
    (.v2, .v6), (.v2, .v7), (.v2, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v8), (.v4,
    .v6), (.v4, .v7), (.v4, .v8), (.v6, .v0), (.v6, .v1), (.v0, .v8)⟩) (.branch .v4 .v5
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v2),
    (.single .v3), (.single .v6), (.single .v8), (.add (.single .v0) .v0 .v7), (.add (.add
    (.single .v1) .v1 .v5) .v5 .v4)⟩ ⟨(.v2, .v3), (.v2, .v6), (.v2, .v8), (.v2, .v7),
    (.v2, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v7), (.v3, .v4), (.v6, .v8), (.v6, .v0), (.v6,
    .v1), (.v8, .v0), (.v8, .v1), (.v0, .v5)⟩) (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6)
    (.branch .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7))))) (.branch
    .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7,
    .v7⟩ ⟨(.single .v2), (.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v5) .v5 .v4)⟩ ⟨(.v2, .v3), (.v2, .v6),
    (.v2, .v7), (.v2, .v8), (.v2, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v8), (.v3, .v4), (.v6,
    .v7), (.v6, .v0), (.v6, .v1), (.v7, .v0), (.v7, .v1), (.v0, .v5)⟩) (.branch .v4 .v6
    (.clique4 .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v5, .v3,
    .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single .v5), (.single .v6), (.add (.single
    .v3) .v3 .v4), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2,
    .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v0),
    (.v5, .v1), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v4, .v7), (.v3, .v8), (.v0, .v8)⟩)
    (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7)))) (.degLt4 .v3 .v0 .v1 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v2), (.single .v3), (.single .v6), (.single .v7),
    (.add (.single .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v5) .v5 .v4)⟩ ⟨(.v2,
    .v3), (.v2, .v6), (.v2, .v7), (.v2, .v8), (.v2, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v8),
    (.v3, .v4), (.v6, .v7), (.v6, .v0), (.v6, .v1), (.v7, .v0), (.v7, .v1), (.v0, .v5)⟩)
    (.branch .v4 .v6 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v5, .v3, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v2), (.single .v5), (.single .v6), (.add (.single .v3) .v3 .v4), (.add (.single
    .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v5), (.v2, .v6), (.v2, .v3),
    (.v2, .v7), (.v2, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6, .v4), (.v6,
    .v0), (.v6, .v1), (.v3, .v7), (.v3, .v8), (.v0, .v8)⟩) (.branch .v4 .v7 (.clique4 .v2
    .v3 .v4 .v7) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7)))) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v8))
    (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.indep4 .v0 .v1 .v3 .v4))
  | 11 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4,
    .v7), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v1), (.v7, .v2), (.v0, .v6),
    (.v0, .v8), (.v1, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v3,
    .v4), (.v3, .v8), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v6),
    (.v4, .v2), (.v8, .v0), (.v8, .v1), (.v8, .v2), (.v0, .v6), (.v0, .v7), (.v1, .v7)⟩)
    (.branch .v4 .v5 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7,
    .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v7), (.add
    (.single .v0) .v0 .v6), (.add (.add (.single .v1) .v1 .v8) .v8 .v2)⟩ ⟨(.v3, .v4),
    (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v5), (.v4, .v7), (.v4, .v6), (.v4,
    .v2), (.v5, .v7), (.v5, .v0), (.v5, .v1), (.v7, .v0), (.v7, .v1), (.v0, .v8)⟩) (.branch
    .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6),
    (.v4, .v2), (.v4, .v7), (.v4, .v8), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5, .v1), (.v6,
    .v3), (.v6, .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.branch .v5 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4),
    (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v7),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v4,
    .v8), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5, .v1), (.v6, .v3), (.v6, .v0), (.v6, .v1),
    (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3,
    .v5, .v6, .v3, .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v7), (.add (.single
    .v4) .v4 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0,
    .v3), (.v0, .v7), (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v3, .v7), (.v3, .v4), (.v3, .v1),
    (.v3, .v2), (.v7, .v4), (.v7, .v1), (.v7, .v2), (.v5, .v1), (.v4, .v2), (.v1, .v8)⟩)))
    (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.add (.single .v2)
    .v2 .v3), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5),
    (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v4, .v8), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5,
    .v1), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.kempe6
    .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6, .v3, .v3⟩ ⟨(.single .v0), (.single
    .v3), (.single .v8), (.add (.single .v4) .v4 .v5), (.add (.single .v1) .v1 .v6), (.add
    (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v3), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v0, .v7),
    (.v3, .v8), (.v3, .v4), (.v3, .v1), (.v3, .v2), (.v8, .v4), (.v8, .v1), (.v8, .v2), (.v5,
    .v1), (.v4, .v2), (.v1, .v7)⟩)) (.degLt4 .v4 .v0 .v1 .v6 .v7 .v8)))) (.branch .v4 .v6
    (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5,
    .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.add (.single .v2)
    .v2 .v3), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5),
    (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v4, .v8), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5,
    .v1), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.branch
    .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v0)
    .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v7), (.v4, .v8), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5, .v1), (.v6, .v3), (.v6, .v0),
    (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3,
    .v2, .v3, .v3, .v5, .v6, .v3, .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v7),
    (.add (.single .v1) .v1 .v5), (.add (.single .v4) .v4 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v3), (.v0, .v7), (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v3, .v7), (.v3, .v1),
    (.v3, .v4), (.v3, .v2), (.v7, .v1), (.v7, .v4), (.v7, .v2), (.v1, .v6), (.v1, .v8), (.v4,
    .v2)⟩))) (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.add (.single
    .v2) .v2 .v3), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4,
    .v5), (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v4, .v8), (.v5, .v6), (.v5, .v3), (.v5, .v0),
    (.v5, .v1), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩)
    (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6, .v3, .v3⟩ ⟨(.single .v0),
    (.single .v3), (.single .v8), (.add (.single .v1) .v1 .v5), (.add (.single .v4) .v4 .v6),
    (.add (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v3), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v0,
    .v7), (.v3, .v8), (.v3, .v1), (.v3, .v4), (.v3, .v2), (.v8, .v1), (.v8, .v4), (.v8, .v2),
    (.v1, .v6), (.v1, .v7), (.v4, .v2)⟩)) (.degLt4 .v4 .v0 .v1 .v5 .v7 .v8))) (.branch
    .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v5, .v3, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v2), (.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v6) .v6 .v3)⟩ ⟨(.v2, .v4), (.v2, .v5),
    (.v2, .v7), (.v2, .v8), (.v2, .v3), (.v4, .v5), (.v4, .v7), (.v4, .v8), (.v4, .v3), (.v5,
    .v7), (.v5, .v0), (.v5, .v1), (.v7, .v0), (.v7, .v1), (.v0, .v6)⟩) (.degLt4 .v4 .v0
    .v1 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7)))))) (.branch .v3 .v7 (.branch .v3
    .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v2), (.v3, .v7), (.v3, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6,
    .v4), (.v6, .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v6
    (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v5, .v3, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2),
    (.single .v3), (.single .v5), (.single .v7), (.add (.single .v0) .v0 .v8), (.add (.add
    (.single .v1) .v1 .v6) .v6 .v4)⟩ ⟨(.v2, .v3), (.v2, .v5), (.v2, .v7), (.v2, .v8),
    (.v2, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v8), (.v3, .v4), (.v5, .v7), (.v5, .v0), (.v5,
    .v1), (.v7, .v0), (.v7, .v1), (.v0, .v6)⟩) (.branch .v4 .v7 (.clique4 .v2 .v3 .v4 .v7)
    (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7)))) (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7
    (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v3,
    .v4), (.v3, .v8), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v6),
    (.v4, .v2), (.v8, .v0), (.v8, .v1), (.v8, .v2), (.v0, .v6), (.v0, .v7), (.v1, .v7)⟩)
    (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2),
    (.v3, .v7), (.v3, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6, .v4), (.v6,
    .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5 .v6 ⟨.v4,
    .v4, .v2, .v4, .v4, .v5, .v6, .v4, .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v7),
    (.add (.single .v3) .v3 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v4), (.v0, .v7), (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v4, .v7), (.v4, .v3),
    (.v4, .v1), (.v4, .v2), (.v7, .v3), (.v7, .v1), (.v7, .v2), (.v5, .v1), (.v3, .v2), (.v1,
    .v8)⟩)))) (.branch .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5
    .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6
    .v4 .v6 .v7 ⟨.v2, .v2, .v2, .v2, .v4, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single
    .v2), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v6), (.add (.add (.single
    .v3) .v3 .v4) .v4 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v7), (.v0, .v6), (.v0, .v8),
    (.v2, .v5), (.v2, .v7), (.v2, .v1), (.v2, .v3), (.v5, .v7), (.v5, .v1), (.v5, .v3), (.v7,
    .v1), (.v7, .v3), (.v1, .v8)⟩)) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6
    .v4 .v6 .v7 ⟨.v2, .v2, .v2, .v2, .v4, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single
    .v2), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v6), (.add (.add (.single
    .v3) .v3 .v4) .v4 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v7), (.v0, .v6), (.v0, .v8),
    (.v2, .v5), (.v2, .v7), (.v2, .v1), (.v2, .v3), (.v5, .v7), (.v5, .v1), (.v5, .v3), (.v7,
    .v1), (.v7, .v3), (.v1, .v8)⟩))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8
    (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v3 .v6 .v8 ⟨.v2, .v2, .v2, .v3, .v2, .v2, .v6,
    .v2, .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.single .v8), (.add (.single
    .v1) .v1 .v6), (.add (.add (.single .v3) .v3 .v4) .v3 .v7)⟩ ⟨(.v0, .v2), (.v0, .v5),
    (.v0, .v8), (.v0, .v6), (.v0, .v7), (.v2, .v5), (.v2, .v8), (.v2, .v1), (.v2, .v3), (.v5,
    .v8), (.v5, .v1), (.v5, .v3), (.v8, .v1), (.v8, .v4), (.v1, .v7)⟩)) (.kempe6 .v4 .v6
    .v7 ⟨.v2, .v2, .v2, .v2, .v4, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single .v2),
    (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v6), (.add (.add (.single .v3)
    .v3 .v4) .v3 .v7)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v8), (.v0, .v6), (.v0, .v7), (.v2,
    .v5), (.v2, .v8), (.v2, .v1), (.v2, .v3), (.v5, .v8), (.v5, .v1), (.v5, .v3), (.v8, .v1),
    (.v8, .v4), (.v1, .v7)⟩)) (.branch .v6 .v7 (.branch .v6 .v8 (.branch .v7 .v8 (.clique4
    .v0 .v6 .v7 .v8) (.kempe6 .v5 .v7 .v8 ⟨.v0, .v0, .v0, .v0, .v0, .v5, .v0, .v7, .v8⟩
    ⟨(.single .v0), (.single .v1), (.single .v5), (.single .v6), (.add (.single .v3) .v3
    .v7), (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0, .v1), (.v0, .v5), (.v0, .v6), (.v0, .v3),
    (.v0, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v5, .v6), (.v5, .v3), (.v5,
    .v4), (.v6, .v7), (.v6, .v8), (.v3, .v4)⟩)) (.kempe6 .v3 .v6 .v8 ⟨.v2, .v2, .v2,
    .v3, .v2, .v2, .v6, .v2, .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.add
    (.single .v1) .v1 .v6), (.add (.single .v3) .v3 .v7), (.add (.single .v4) .v4 .v8)⟩
    ⟨(.v0, .v2), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v2, .v5), (.v2, .v1),
    (.v2, .v3), (.v2, .v4), (.v5, .v1), (.v5, .v3), (.v5, .v4), (.v1, .v7), (.v1, .v8), (.v3,
    .v4)⟩)) (.kempe6 .v4 .v6 .v7 ⟨.v2, .v2, .v2, .v2, .v4, .v2, .v6, .v7, .v2⟩ ⟨(.single
    .v0), (.single .v2), (.single .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v3)
    .v3 .v7), (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v6), (.v0,
    .v7), (.v0, .v8), (.v2, .v5), (.v2, .v1), (.v2, .v3), (.v2, .v4), (.v5, .v1), (.v5, .v3),
    (.v5, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v4)⟩)))) (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3,
    .v2, .v3, .v3, .v5, .v6, .v3, .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v8),
    (.add (.single .v4) .v4 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v7)⟩
    ⟨(.v0, .v3), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v3, .v8), (.v3, .v4),
    (.v3, .v1), (.v3, .v2), (.v8, .v4), (.v8, .v1), (.v8, .v2), (.v5, .v1), (.v4, .v2), (.v1,
    .v7)⟩)) (.degLt4 .v4 .v0 .v1 .v6 .v7 .v8)))) (.branch .v4 .v6 (.branch .v4 .v7 (.clique4
    .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1,
    .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v5), (.single .v6),
    (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v5, .v6), (.v5, .v3),
    (.v5, .v0), (.v5, .v1), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v3, .v7), (.v4, .v8), (.v0,
    .v8)⟩) (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6, .v3, .v3⟩ ⟨(.single
    .v0), (.single .v3), (.single .v8), (.add (.single .v1) .v1 .v5), (.add (.single .v4)
    .v4 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v3), (.v0, .v8), (.v0, .v5), (.v0,
    .v6), (.v0, .v7), (.v3, .v8), (.v3, .v1), (.v3, .v4), (.v3, .v2), (.v8, .v1), (.v8, .v4),
    (.v8, .v2), (.v1, .v6), (.v1, .v7), (.v4, .v2)⟩)) (.degLt4 .v4 .v0 .v1 .v5 .v7 .v8)))
    (.branch .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7))))) (.branch
    .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v5),
    (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v1), (.v7, .v2), (.v0, .v6), (.v0, .v8), (.v1,
    .v8)⟩) (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v7), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8), (.v5,
    .v6), (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v2, .v7),
    (.v2, .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5 .v6 ⟨.v4, .v4, .v2, .v4, .v4, .v5, .v6,
    .v4, .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v5),
    (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v4), (.v0, .v8),
    (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v4, .v8), (.v4, .v3), (.v4, .v1), (.v4, .v2), (.v8,
    .v3), (.v8, .v1), (.v8, .v2), (.v5, .v1), (.v3, .v2), (.v1, .v7)⟩)))) (.branch .v4
    .v7 (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch
    .v5 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v3 .v6 .v7 ⟨.v2, .v2,
    .v2, .v3, .v2, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v6), (.add (.add (.single .v3) .v3 .v4) .v3 .v8)⟩
    ⟨(.v0, .v2), (.v0, .v5), (.v0, .v7), (.v0, .v6), (.v0, .v8), (.v2, .v5), (.v2, .v7),
    (.v2, .v1), (.v2, .v3), (.v5, .v7), (.v5, .v1), (.v5, .v3), (.v7, .v1), (.v7, .v4), (.v1,
    .v8)⟩)) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v3 .v6 .v7 ⟨.v2, .v2,
    .v2, .v3, .v2, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v6), (.add (.add (.single .v3) .v3 .v4) .v3 .v8)⟩
    ⟨(.v0, .v2), (.v0, .v5), (.v0, .v7), (.v0, .v6), (.v0, .v8), (.v2, .v5), (.v2, .v7),
    (.v2, .v1), (.v2, .v3), (.v5, .v7), (.v5, .v1), (.v5, .v3), (.v7, .v1), (.v7, .v4), (.v1,
    .v8)⟩))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.kempe6 .v4 .v6 .v8 ⟨.v2, .v2, .v2, .v2, .v4, .v2, .v6, .v2, .v8⟩ ⟨(.single .v0),
    (.single .v2), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v6), (.add (.add
    (.single .v3) .v3 .v4) .v4 .v7)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v8), (.v0, .v6),
    (.v0, .v7), (.v2, .v5), (.v2, .v8), (.v2, .v1), (.v2, .v3), (.v5, .v8), (.v5, .v1), (.v5,
    .v3), (.v8, .v1), (.v8, .v3), (.v1, .v7)⟩)) (.kempe6 .v3 .v6 .v7 ⟨.v2, .v2, .v2,
    .v3, .v2, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.single
    .v8), (.add (.single .v1) .v1 .v6), (.add (.add (.single .v3) .v3 .v4) .v4 .v7)⟩ ⟨(.v0,
    .v2), (.v0, .v5), (.v0, .v8), (.v0, .v6), (.v0, .v7), (.v2, .v5), (.v2, .v8), (.v2, .v1),
    (.v2, .v3), (.v5, .v8), (.v5, .v1), (.v5, .v3), (.v8, .v1), (.v8, .v3), (.v1, .v7)⟩))
    (.branch .v6 .v7 (.branch .v6 .v8 (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6
    .v5 .v7 .v8 ⟨.v0, .v0, .v0, .v0, .v0, .v5, .v0, .v7, .v8⟩ ⟨(.single .v0), (.single
    .v1), (.single .v5), (.single .v6), (.add (.single .v4) .v4 .v7), (.add (.single .v3)
    .v3 .v8)⟩ ⟨(.v0, .v1), (.v0, .v5), (.v0, .v6), (.v0, .v4), (.v0, .v3), (.v1, .v5),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v3), (.v6, .v7), (.v6,
    .v8), (.v4, .v3)⟩)) (.kempe6 .v4 .v6 .v8 ⟨.v2, .v2, .v2, .v2, .v4, .v2, .v6, .v2,
    .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.add (.single .v1) .v1 .v6),
    (.add (.single .v4) .v4 .v7), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5),
    (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v2, .v5), (.v2, .v1), (.v2, .v4), (.v2, .v3), (.v5,
    .v1), (.v5, .v4), (.v5, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v3)⟩)) (.kempe6 .v3 .v6
    .v7 ⟨.v2, .v2, .v2, .v3, .v2, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single .v2),
    (.single .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v4) .v4 .v7), (.add (.single
    .v3) .v3 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v2,
    .v5), (.v2, .v1), (.v2, .v4), (.v2, .v3), (.v5, .v1), (.v5, .v4), (.v5, .v3), (.v1, .v7),
    (.v1, .v8), (.v4, .v3)⟩)))) (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6,
    .v3, .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v7), (.add (.single .v4) .v4 .v5),
    (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v7),
    (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v3, .v7), (.v3, .v4), (.v3, .v1), (.v3, .v2), (.v7,
    .v4), (.v7, .v1), (.v7, .v2), (.v5, .v1), (.v4, .v2), (.v1, .v8)⟩))) (.branch .v4 .v8
    (.clique4 .v2 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v1 .v6 .v7 .v8)))) (.branch .v4 .v6 (.branch
    .v4 .v7 (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6 (.kempe6 .v0 .v1
    .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v5),
    (.single .v6), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v7), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v5,
    .v6), (.v5, .v3), (.v5, .v0), (.v5, .v1), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v4, .v7),
    (.v3, .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6,
    .v3, .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v7), (.add (.single .v1) .v1 .v5),
    (.add (.single .v4) .v4 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v7),
    (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v3, .v7), (.v3, .v1), (.v3, .v4), (.v3, .v2), (.v7,
    .v1), (.v7, .v4), (.v7, .v2), (.v1, .v6), (.v1, .v8), (.v4, .v2)⟩))) (.branch .v4 .v8
    (.clique4 .v2 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v1 .v5 .v7 .v8))) (.branch .v4 .v7 (.branch
    .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v4 .v0
    .v1 .v5 .v6 .v7)))) (.degLt4 .v3 .v0 .v1 .v6 .v7 .v8)))) (.branch .v3 .v6 (.branch .v3
    .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v2), (.single .v3), (.single .v6), (.single .v7),
    (.add (.single .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v5) .v5 .v4)⟩ ⟨(.v2,
    .v3), (.v2, .v6), (.v2, .v7), (.v2, .v8), (.v2, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v8),
    (.v3, .v4), (.v6, .v7), (.v6, .v0), (.v6, .v1), (.v7, .v0), (.v7, .v1), (.v0, .v5)⟩)
    (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2),
    (.v3, .v7), (.v3, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6, .v4), (.v6,
    .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v7 (.clique4 .v2
    .v3 .v4 .v7) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7)))) (.branch .v4 .v5 (.branch .v4 .v6 (.branch
    .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v5),
    (.v4, .v6), (.v4, .v2), (.v8, .v0), (.v8, .v1), (.v8, .v2), (.v0, .v6), (.v0, .v7), (.v1,
    .v7)⟩) (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v2), (.v3, .v7), (.v3, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6,
    .v4), (.v6, .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5
    .v6 ⟨.v4, .v4, .v2, .v4, .v4, .v5, .v6, .v4, .v4⟩ ⟨(.single .v0), (.single .v4),
    (.single .v7), (.add (.single .v1) .v1 .v5), (.add (.single .v3) .v3 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v4), (.v0, .v7), (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v4,
    .v7), (.v4, .v1), (.v4, .v3), (.v4, .v2), (.v7, .v1), (.v7, .v3), (.v7, .v2), (.v1, .v6),
    (.v1, .v8), (.v3, .v2)⟩)))) (.branch .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.branch .v4
    .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2,
    .v2⟩ ⟨(.single .v2), (.single .v5), (.single .v6), (.add (.single .v3) .v3 .v4),
    (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v5), (.v2, .v6),
    (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6,
    .v3), (.v6, .v0), (.v6, .v1), (.v3, .v7), (.v4, .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5
    .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6, .v3, .v3⟩ ⟨(.single .v0), (.single .v3),
    (.single .v8), (.add (.single .v4) .v4 .v5), (.add (.single .v1) .v1 .v6), (.add (.single
    .v2) .v2 .v7)⟩ ⟨(.v0, .v3), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v3,
    .v8), (.v3, .v4), (.v3, .v1), (.v3, .v2), (.v8, .v4), (.v8, .v1), (.v8, .v2), (.v5, .v1),
    (.v4, .v2), (.v1, .v7)⟩)) (.degLt4 .v4 .v0 .v1 .v6 .v7 .v8)))) (.branch .v4 .v6 (.branch
    .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7
    (.branch .v5 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.clique4
    .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v6 .v7 .v8 ⟨.v0,
    .v0, .v0, .v0, .v0, .v0, .v6, .v7, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v5),
    (.single .v6), (.add (.single .v3) .v3 .v7), (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0,
    .v1), (.v0, .v5), (.v0, .v6), (.v0, .v3), (.v0, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7),
    (.v1, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v8), (.v6, .v3), (.v6, .v4), (.v3, .v4)⟩))))
    (.kempe6 .v3 .v5 .v8 ⟨.v2, .v2, .v2, .v3, .v2, .v5, .v2, .v2, .v8⟩ ⟨(.single .v0),
    (.single .v2), (.single .v6), (.add (.single .v1) .v1 .v5), (.add (.single .v3) .v3 .v7),
    (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0, .v2), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0,
    .v8), (.v2, .v6), (.v2, .v1), (.v2, .v3), (.v2, .v4), (.v6, .v1), (.v6, .v3), (.v6, .v4),
    (.v1, .v7), (.v1, .v8), (.v3, .v4)⟩)) (.kempe6 .v4 .v5 .v7 ⟨.v2, .v2, .v2, .v2, .v4,
    .v5, .v2, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v6), (.add (.single
    .v1) .v1 .v5), (.add (.single .v3) .v3 .v7), (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0,
    .v2), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v2, .v6), (.v2, .v1), (.v2, .v3),
    (.v2, .v4), (.v6, .v1), (.v6, .v3), (.v6, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v4)⟩))
    (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6, .v3, .v3⟩ ⟨(.single .v0),
    (.single .v3), (.single .v8), (.add (.single .v1) .v1 .v5), (.add (.single .v4) .v4 .v6),
    (.add (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v3), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v0,
    .v7), (.v3, .v8), (.v3, .v1), (.v3, .v4), (.v3, .v2), (.v8, .v1), (.v8, .v4), (.v8, .v2),
    (.v1, .v6), (.v1, .v7), (.v4, .v2)⟩)) (.degLt4 .v4 .v0 .v1 .v5 .v7 .v8))) (.branch
    .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7))))) (.branch .v3
    .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v5),
    (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v1), (.v7, .v2), (.v0, .v6), (.v0, .v8), (.v1,
    .v8)⟩) (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v7), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8), (.v5,
    .v6), (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v2, .v7),
    (.v2, .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5 .v6 ⟨.v4, .v4, .v2, .v4, .v4, .v5, .v6,
    .v4, .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v8), (.add (.single .v1) .v1 .v5),
    (.add (.single .v3) .v3 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v4), (.v0, .v8),
    (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v4, .v8), (.v4, .v1), (.v4, .v3), (.v4, .v2), (.v8,
    .v1), (.v8, .v3), (.v8, .v2), (.v1, .v6), (.v1, .v7), (.v3, .v2)⟩)))) (.branch .v4
    .v7 (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6 (.kempe6 .v0 .v1 .v3
    ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v5), (.single
    .v6), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v7), (.add (.single .v1)
    .v1 .v8)⟩ ⟨(.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v5, .v6),
    (.v5, .v4), (.v5, .v0), (.v5, .v1), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v4, .v7), (.v3,
    .v8), (.v0, .v8)⟩) (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6, .v3,
    .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v7), (.add (.single .v4) .v4 .v5),
    (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v7),
    (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v3, .v7), (.v3, .v4), (.v3, .v1), (.v3, .v2), (.v7,
    .v4), (.v7, .v1), (.v7, .v2), (.v5, .v1), (.v4, .v2), (.v1, .v8)⟩))) (.branch .v4 .v8
    (.clique4 .v2 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v1 .v6 .v7 .v8)))) (.branch .v4 .v6 (.branch
    .v4 .v7 (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7
    (.branch .v5 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.clique4
    .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v6 .v7 .v8 ⟨.v0,
    .v0, .v0, .v0, .v0, .v0, .v6, .v7, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v5),
    (.single .v6), (.add (.single .v4) .v4 .v7), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0,
    .v1), (.v0, .v5), (.v0, .v6), (.v0, .v4), (.v0, .v3), (.v1, .v5), (.v1, .v6), (.v1, .v7),
    (.v1, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v8), (.v6, .v4), (.v6, .v3), (.v4, .v3)⟩))))
    (.kempe6 .v4 .v5 .v8 ⟨.v2, .v2, .v2, .v2, .v4, .v5, .v2, .v2, .v8⟩ ⟨(.single .v0),
    (.single .v2), (.single .v6), (.add (.single .v1) .v1 .v5), (.add (.single .v4) .v4 .v7),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0, .v2), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0,
    .v8), (.v2, .v6), (.v2, .v1), (.v2, .v4), (.v2, .v3), (.v6, .v1), (.v6, .v4), (.v6, .v3),
    (.v1, .v7), (.v1, .v8), (.v4, .v3)⟩)) (.kempe6 .v3 .v5 .v7 ⟨.v2, .v2, .v2, .v3, .v2,
    .v5, .v2, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v6), (.add (.single
    .v1) .v1 .v5), (.add (.single .v4) .v4 .v7), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0,
    .v2), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v2, .v6), (.v2, .v1), (.v2, .v4),
    (.v2, .v3), (.v6, .v1), (.v6, .v4), (.v6, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v3)⟩))
    (.kempe6 .v2 .v5 .v6 ⟨.v3, .v3, .v2, .v3, .v3, .v5, .v6, .v3, .v3⟩ ⟨(.single .v0),
    (.single .v3), (.single .v7), (.add (.single .v1) .v1 .v5), (.add (.single .v4) .v4 .v6),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v7), (.v0, .v5), (.v0, .v6), (.v0,
    .v8), (.v3, .v7), (.v3, .v1), (.v3, .v4), (.v3, .v2), (.v7, .v1), (.v7, .v4), (.v7, .v2),
    (.v1, .v6), (.v1, .v8), (.v4, .v2)⟩))) (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8)
    (.degLt4 .v4 .v0 .v1 .v5 .v7 .v8))) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v2 .v3
    .v4 .v8) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7)))) (.degLt4
    .v3 .v0 .v1 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6
    .v0 .v1 .v4 ⟨.v0, .v1, .v6, .v6, .v4, .v6, .v6, .v6, .v6⟩ ⟨(.single .v2), (.single
    .v3), (.single .v6), (.single .v7), (.add (.single .v0) .v0 .v8), (.add (.add (.single
    .v1) .v1 .v5) .v5 .v4)⟩ ⟨(.v2, .v3), (.v2, .v6), (.v2, .v7), (.v2, .v8), (.v2, .v4),
    (.v3, .v6), (.v3, .v7), (.v3, .v8), (.v3, .v4), (.v6, .v7), (.v6, .v0), (.v6, .v1), (.v7,
    .v0), (.v7, .v1), (.v0, .v5)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v4 ⟨.v0, .v1, .v5,
    .v5, .v4, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single .v3), (.single .v5), (.single
    .v7), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v6) .v6 .v4)⟩ ⟨(.v2,
    .v3), (.v2, .v5), (.v2, .v7), (.v2, .v8), (.v2, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v8),
    (.v3, .v4), (.v5, .v7), (.v5, .v0), (.v5, .v1), (.v7, .v0), (.v7, .v1), (.v0, .v6)⟩)
    (.branch .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.degLt4 .v4 .v0 .v1 .v5 .v6 .v7)))) (.degLt4
    .v3 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.indep4 .v0 .v1 .v3 .v4))
  | 12 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4,
    .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v6), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6),
    (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v4, .v8), (.v4, .v2), (.v4,
    .v5), (.v8, .v2), (.v8, .v0), (.v2, .v7)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2,
    .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4,
    .v7), (.v4, .v2), (.v4, .v6), (.v7, .v2), (.v7, .v0), (.v2, .v6)⟩) (.branch .v4 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8),
    (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v7), (.v6, .v2), (.v6, .v0), (.v2, .v7)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6, .v0), (.v2,
    .v8)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))))) (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2)
    .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4),
    (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v6, .v0), (.v6,
    .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4,
    .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v2) .v2 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v8), (.v4,
    .v6), (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩) (.branch .v4 .v5
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8),
    (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v4, .v7), (.v4, .v2), (.v4,
    .v5), (.v7, .v2), (.v7, .v0), (.v2, .v6)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single
    .v3), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4), (.v1, .v7), (.v1, .v8),
    (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v3, .v8), (.v6, .v2), (.v6, .v5), (.v6, .v0), (.v2,
    .v7), (.v2, .v8), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1
    .v2 .v3 .v4 .v6))))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2
    .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6),
    (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2, .v7)⟩) (.branch .v5 .v6 (.branch
    .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v5)
    .v5 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4), (.v1,
    .v7), (.v1, .v8), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v3, .v8), (.v6, .v2), (.v6, .v5),
    (.v6, .v0), (.v2, .v7), (.v2, .v8), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7))
    (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6)))) (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2),
    (.v6, .v0), (.v2, .v8)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v6),
    (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v6), (.v3, .v2),
    (.v3, .v5), (.v3, .v8), (.v6, .v2), (.v6, .v5), (.v6, .v0), (.v2, .v7), (.v2, .v8), (.v5,
    .v0)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))) (.degLt4
    .v3 .v0 .v5 .v6 .v7 .v8))))) (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4,
    .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v6), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6),
    (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v4, .v8), (.v4, .v2), (.v4,
    .v5), (.v8, .v2), (.v8, .v0), (.v2, .v7)⟩) (.degLt4 .v3 .v0 .v4 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4,
    .v7), (.v4, .v2), (.v6, .v0), (.v6, .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.single .v0)
    .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4),
    (.v3, .v6), (.v3, .v2), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6,
    .v0), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v6), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8),
    (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v7,
    .v2), (.v7, .v0), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8)) (.degLt4 .v3 .v0
    .v4 .v5 .v6 .v7)))))
  | 13 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v6),
    (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v6), (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3, .v6), (.v3, .v7),
    (.v3, .v4), (.v3, .v5), (.v6, .v7), (.v6, .v2), (.v6, .v0), (.v7, .v2), (.v7, .v0), (.v2,
    .v8)⟩) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3, .v6), (.v3, .v7), (.v3, .v4), (.v3, .v5), (.v6,
    .v7), (.v6, .v2), (.v6, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4),
    (.v1, .v7), (.v3, .v6), (.v3, .v8), (.v3, .v4), (.v3, .v5), (.v6, .v8), (.v6, .v2), (.v6,
    .v0), (.v8, .v2), (.v8, .v0), (.v2, .v7)⟩) (.degLt4 .v3 .v0 .v2 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v7), (.add (.single .v5) .v5 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v5), (.v6,
    .v2), (.v6, .v0), (.v6, .v5), (.v2, .v7), (.v2, .v8), (.v0, .v5)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4), (.v1, .v7), (.v1,
    .v8), (.v3, .v6), (.v3, .v4), (.v3, .v5), (.v3, .v8), (.v6, .v2), (.v6, .v5), (.v6, .v0),
    (.v2, .v7), (.v2, .v8), (.v5, .v0)⟩) (.degLt4 .v3 .v0 .v2 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v7), (.add (.single .v2) .v2 .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v7),
    (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v8), (.v7,
    .v2), (.v7, .v5), (.v7, .v0), (.v2, .v6), (.v2, .v8), (.v5, .v0)⟩) (.degLt4 .v3 .v0
    .v2 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v2 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3
    .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v5), (.v4,
    .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8),
    (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v5), (.v6, .v2), (.v6, .v0), (.v2, .v7)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v7 .v8))) (.branch
    .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v5), (.v4,
    .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2, .v6)⟩) (.degLt4 .v3 .v0
    .v2 .v4 .v6 .v8)) (.degLt4 .v3 .v0 .v2 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch .v3 .v7
    (.kempe6 .v0 .v2 .v3 ⟨.v0, .v5, .v2, .v3, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1),
    (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v3) .v3 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v5), (.v1, .v6), (.v1, .v4), (.v1, .v3), (.v1,
    .v8), (.v5, .v6), (.v5, .v4), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v3), (.v6, .v0),
    (.v2, .v7), (.v2, .v8), (.v7, .v0)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v5 .v7)) (.degLt4 .v3
    .v0 .v2 .v4 .v5 .v6))))
  | 14 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7),
    (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0,
    .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8),
    (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4,
    .v6), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4 .v5 (.clique4 .v2
    .v3 .v4 .v5) (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v1) .v1 .v8), (.add (.add (.single
    .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v8), (.v2, .v7),
    (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v7), (.v5,
    .v8), (.v5, .v0), (.v1, .v6)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single .v3), (.single .v4), (.single
    .v5), (.add (.single .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v2,
    .v3), (.v2, .v4), (.v2, .v5), (.v2, .v7), (.v2, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1),
    (.v3, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v8), (.v5, .v7), (.v5, .v0), (.v1, .v6)⟩)
    (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7),
    (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2,
    .v5)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v8), (.v1, .v7), (.v1, .v6), (.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v4,
    .v8), (.v4, .v2), (.v4, .v5), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.branch .v4 .v5
    (.clique4 .v2 .v3 .v4 .v5) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7,
    .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v7, .v2), (.v7, .v0), (.v2, .v5)⟩)
    (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2
    .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6),
    (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v0), (.v2, .v5)⟩) (.branch .v4 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8),
    (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6,
    .v7), (.v6, .v0), (.v2, .v5)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))))) (.branch .v3
    .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7),
    (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4,
    .v6), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v6), (.add (.single .v2)
    .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6), (.v1, .v7), (.v3, .v4),
    (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v6), (.v4, .v2), (.v8, .v0), (.v8,
    .v2), (.v0, .v7)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7,
    .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2, .v5)⟩)
    (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v0 .v7)⟩
    ⟨(.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v8), (.v2, .v7), (.v3, .v4), (.v3, .v5),
    (.v3, .v1), (.v3, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v7), (.v5, .v8), (.v5, .v0), (.v1,
    .v6)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v2), (.single .v3), (.single .v4), (.single .v5), (.add (.single
    .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v2, .v3), (.v2, .v4),
    (.v2, .v5), (.v2, .v7), (.v2, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v6), (.v4,
    .v5), (.v4, .v1), (.v4, .v8), (.v5, .v7), (.v5, .v0), (.v1, .v6)⟩) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v2),
    (.v3, .v5), (.v3, .v8), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5,
    .v0)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4,
    .v6), (.v4, .v2), (.v4, .v5), (.v6, .v8), (.v6, .v0), (.v2, .v5)⟩) (.branch .v4 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2),
    (.single .v3), (.single .v4), (.single .v5), (.add (.single .v1) .v1 .v8), (.add (.add
    (.single .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v8),
    (.v2, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v7), (.v4, .v5), (.v4, .v1), (.v4,
    .v6), (.v5, .v8), (.v5, .v0), (.v1, .v6)⟩) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7)
    (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v2),
    (.v3, .v5), (.v3, .v8), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5,
    .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v8),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v7), (.v8,
    .v2), (.v8, .v5), (.v8, .v0), (.v2, .v5), (.v2, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1
    .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8
    (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v4, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v8), (.v1, .v7), (.v1, .v6), (.v3, .v4), (.v3, .v8), (.v3, .v2),
    (.v3, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩))
    (.degLt4 .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v5 .v1
    .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))
    (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6,
    .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v7), (.v6, .v0), (.v2, .v5)⟩) (.branch
    .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v2), (.single .v3), (.single .v4), (.single .v5), (.add (.single .v1) .v1 .v7), (.add
    (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2,
    .v7), (.v2, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v1),
    (.v4, .v6), (.v5, .v7), (.v5, .v0), (.v1, .v6)⟩) (.branch .v4 .v7 (.branch .v4 .v8
    (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v2),
    (.v3, .v5), (.v3, .v8), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5,
    .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v8),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v7), (.v8,
    .v2), (.v8, .v5), (.v8, .v0), (.v2, .v5), (.v2, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1
    .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8
    (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v4, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2, .v5)⟩))
    (.degLt4 .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v5 .v1
    .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1
    .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8)))))
    (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6),
    (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩)
    (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0
    .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6),
    (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v6), (.v4,
    .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.add (.single .v4) .v4 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v5),
    (.v3, .v6), (.v3, .v2), (.v7, .v4), (.v7, .v0), (.v7, .v2), (.v5, .v0), (.v4, .v2), (.v0,
    .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v6,
    .v7), (.v6, .v4), (.v6, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v7
    (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.single
    .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v3),
    (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v4, .v8), (.v7, .v2), (.v7,
    .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6
    .v8)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))))) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7),
    (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v2,
    .v5)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v8), (.v1, .v7), (.v1, .v6), (.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v4,
    .v8), (.v4, .v2), (.v4, .v5), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.degLt4 .v3 .v0
    .v4 .v6 .v7 .v8)))) (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6),
    (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩)
    (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0
    .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6),
    (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v6), (.v4,
    .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v7 .v8))) (.branch
    .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v7), (.add (.single .v2) .v2 .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v7),
    (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v3, .v8), (.v7,
    .v2), (.v7, .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩) (.degLt4 .v3 .v0
    .v4 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))
  | 15 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.add (.single .v2)
    .v2 .v5) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3,
    .v4), (.v3, .v7), (.v3, .v6), (.v3, .v5), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0),
    (.v7, .v2), (.v0, .v5)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v0) .v0 .v6), (.add (.add (.single .v2) .v2 .v5) .v2 .v7)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6),
    (.v3, .v5), (.v4, .v8), (.v4, .v6), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v5)⟩)
    (.branch .v4 .v5 (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6),
    (.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7,
    .v2), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v8), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v8), (.v1, .v7), (.v1, .v6), (.v3, .v4), (.v3, .v8), (.v3, .v7),
    (.v3, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩)
    (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v7), (.add (.single .v2)
    .v2 .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v4), (.v3, .v5), (.v3,
    .v8), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩) (.branch
    .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v5)
    .v5 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v8), (.v1, .v4), (.v1,
    .v6), (.v1, .v7), (.v3, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v7), (.v8, .v2), (.v8, .v5),
    (.v8, .v0), (.v2, .v5), (.v2, .v7), (.v5, .v0)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3),
    (.single .v6), (.single .v7), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v2)
    .v2 .v4) .v2 .v5)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v1, .v4), (.v3,
    .v6), (.v3, .v7), (.v3, .v8), (.v3, .v4), (.v6, .v7), (.v6, .v0), (.v6, .v5), (.v7, .v0),
    (.v7, .v2), (.v0, .v5)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v7), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v7), (.v1, .v8), (.v1, .v4), (.v1, .v6), (.v3, .v7), (.v3, .v8), (.v3, .v4),
    (.v3, .v5), (.v7, .v8), (.v7, .v2), (.v7, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩)
    (.degLt4 .v7 .v3 .v4 .v5 .v6 .v8))))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.add (.single .v4) .v4 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v4),
    (.v3, .v6), (.v3, .v8), (.v7, .v5), (.v7, .v0), (.v7, .v2), (.v5, .v0), (.v4, .v2), (.v0,
    .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v8), (.add (.single .v4) .v4 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v8),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v3, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v7), (.v8,
    .v5), (.v8, .v0), (.v8, .v2), (.v5, .v0), (.v4, .v2), (.v0, .v7)⟩) (.branch .v6 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v6), (.single .v7), (.add (.single .v0) .v0 .v8), (.add (.add
    (.single .v2) .v2 .v5) .v5 .v3)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8),
    (.v1, .v3), (.v4, .v6), (.v4, .v7), (.v4, .v8), (.v4, .v2), (.v6, .v7), (.v6, .v0), (.v6,
    .v3), (.v7, .v0), (.v7, .v2), (.v0, .v5)⟩) (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6),
    (.single .v8), (.add (.single .v0) .v0 .v7), (.add (.add (.single .v2) .v2 .v5) .v5 .v3)⟩
    ⟨(.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v1, .v3), (.v4, .v6), (.v4, .v8),
    (.v4, .v7), (.v4, .v2), (.v6, .v8), (.v6, .v0), (.v6, .v3), (.v8, .v0), (.v8, .v2), (.v0,
    .v5)⟩) (.degLt4 .v6 .v2 .v4 .v5 .v7 .v8))))))))) (.branch .v4 .v6 (.clique4 .v1 .v3
    .v4 .v6) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.single .v7), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v5 .v3)⟩ ⟨(.v1, .v4), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v1, .v3), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v3), (.v6,
    .v7), (.v6, .v8), (.v6, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v4), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v7), (.add (.add
    (.single .v0) .v0 .v5) .v5 .v3)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7),
    (.v1, .v3), (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v3), (.v6, .v8), (.v6, .v7), (.v6,
    .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))))
    (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v4), (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single
    .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v3),
    (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v6), (.v4, .v2), (.v7, .v3), (.v7,
    .v0), (.v7, .v2), (.v5, .v0), (.v5, .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v4), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v4), (.v1, .v8), (.v1, .v3), (.v1, .v6), (.v1, .v7),
    (.v4, .v8), (.v4, .v3), (.v4, .v6), (.v4, .v2), (.v8, .v3), (.v8, .v0), (.v8, .v2), (.v5,
    .v0), (.v5, .v2), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v2 .v6 .v7 .v8)))) (.branch .v3 .v6
    (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩
    ⟨(.single .v1), (.single .v3), (.single .v7), (.single .v8), (.add (.single .v2) .v2
    .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v7), (.v1,
    .v8), (.v1, .v4), (.v1, .v6), (.v3, .v7), (.v3, .v8), (.v3, .v4), (.v3, .v6), (.v7, .v8),
    (.v7, .v2), (.v7, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.branch .v3 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single
    .v3), (.single .v7), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v7), (.v1, .v8), (.v1, .v4), (.v1, .v6),
    (.v3, .v7), (.v3, .v8), (.v3, .v4), (.v3, .v6), (.v7, .v8), (.v7, .v2), (.v7, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v5)⟩) (.degLt4 .v3 .v0 .v2 .v5 .v7 .v8))) (.branch .v3 .v7
    (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v1), (.single .v3), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single
    .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4),
    (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v8), (.v7, .v2), (.v7,
    .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩) (.degLt4 .v3 .v0 .v2 .v5 .v6
    .v8)) (.degLt4 .v3 .v0 .v2 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3 .v6 (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add
    (.add (.single .v2) .v2 .v5) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1,
    .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v5), (.v4, .v7), (.v4, .v6),
    (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v5)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v6), (.add (.add (.single .v2)
    .v2 .v5) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6), (.v1, .v7), (.v3,
    .v4), (.v3, .v8), (.v3, .v6), (.v3, .v5), (.v4, .v8), (.v4, .v6), (.v4, .v2), (.v8, .v0),
    (.v8, .v2), (.v0, .v5)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v7 .v8))) (.branch .v3 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v4), (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v3), (.v1, .v6), (.v1, .v8),
    (.v4, .v7), (.v4, .v3), (.v4, .v6), (.v4, .v2), (.v7, .v3), (.v7, .v0), (.v7, .v2), (.v5,
    .v0), (.v5, .v2), (.v0, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v4 .v6 .v7))) (.branch .v3 .v6
    (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add
    (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v8), (.v4, .v7),
    (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩) (.degLt4 .v3 .v0 .v2 .v4
    .v5 .v8)) (.degLt4 .v3 .v0 .v2 .v4 .v5 .v7)) (.degLt4 .v3 .v0 .v2 .v4 .v5 .v6))))
  | 16 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7),
    (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0,
    .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8),
    (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4,
    .v6), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4 .v5 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8),
    (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6,
    .v7), (.v6, .v0), (.v2, .v8)⟩) (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch
    .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1,
    .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2),
    (.v4, .v7), (.v6, .v8), (.v6, .v0), (.v2, .v7)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v8), (.v6, .v7),
    (.v6, .v0), (.v2, .v8)⟩) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6),
    (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7,
    .v2), (.v7, .v0), (.v8, .v0)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v8), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v8), (.v1, .v7), (.v1, .v6), (.v3, .v4), (.v3, .v8), (.v3, .v2),
    (.v3, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v8, .v2), (.v8, .v0), (.v7, .v0)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2
    .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6),
    (.v4, .v2), (.v4, .v5), (.v6, .v7), (.v6, .v0), (.v2, .v8)⟩) (.branch .v4 .v6 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6),
    (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v7,
    .v2), (.v7, .v0), (.v8, .v0)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v0), (.v2, .v7)⟩)
    (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2
    .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6),
    (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v0), (.v2, .v8)⟩) (.degLt4 .v4 .v0 .v5 .v6
    .v7 .v8)))))))) (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1,
    .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2),
    (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v2), (.v0, .v8)⟩) (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v6), (.v1, .v7),
    (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v6), (.v4, .v2), (.v8,
    .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v8, .v0)⟩)
    (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single .v2)
    .v2 .v3), (.add (.single .v5) .v5 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v4),
    (.v1, .v6), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v4,
    .v8), (.v6, .v3), (.v6, .v5), (.v6, .v0), (.v2, .v7), (.v2, .v8), (.v5, .v0)⟩) (.degLt4
    .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))))) (.branch .v3 .v7 (.branch
    .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v1), (.single .v3), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v5)
    .v5 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1,
    .v6), (.v1, .v8), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v3, .v8), (.v7, .v2), (.v7, .v5),
    (.v7, .v0), (.v4, .v5), (.v2, .v8), (.v5, .v0)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v8),
    (.v6, .v0), (.v2, .v7)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch
    .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v0)
    .v0 .v7), (.add (.single .v5) .v5 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4), (.v1,
    .v7), (.v1, .v8), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v5), (.v6, .v4), (.v6, .v0),
    (.v6, .v5), (.v2, .v7), (.v2, .v8), (.v0, .v5)⟩) (.branch .v4 .v7 (.clique4 .v1 .v3
    .v4 .v7) (.branch .v4 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v4 .v6
    .v7 ⟨.v2, .v2, .v2, .v2, .v4, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single .v2),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v6), (.add (.add (.single .v3)
    .v3 .v4) .v4 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v7), (.v0, .v6), (.v0, .v8), (.v2,
    .v5), (.v2, .v7), (.v2, .v1), (.v2, .v3), (.v5, .v7), (.v5, .v6), (.v5, .v8), (.v7, .v1),
    (.v7, .v3), (.v1, .v3)⟩)) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))) (.degLt4 .v5 .v1 .v2
    .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))))
    (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6,
    .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v7), (.v6, .v0), (.v2, .v8)⟩) (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v6),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v7), (.add (.single .v5) .v5 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v6), (.v3, .v2),
    (.v3, .v7), (.v3, .v5), (.v6, .v4), (.v6, .v0), (.v6, .v5), (.v2, .v7), (.v2, .v8), (.v0,
    .v5)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v6 .v7
    (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v3 .v6 .v7 ⟨.v2, .v2, .v2, .v3, .v2, .v2, .v6,
    .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.single .v7), (.add (.single
    .v1) .v1 .v6), (.add (.add (.single .v3) .v3 .v4) .v3 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5),
    (.v0, .v7), (.v0, .v6), (.v0, .v8), (.v2, .v5), (.v2, .v7), (.v2, .v1), (.v2, .v3), (.v5,
    .v7), (.v5, .v6), (.v5, .v8), (.v7, .v1), (.v7, .v4), (.v1, .v3)⟩))) (.branch .v4 .v8
    (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))) (.degLt4 .v5 .v1 .v2
    .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6)))
    (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8))))) (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3
    .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8),
    (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7,
    .v0), (.v7, .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v8), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1,
    .v4), (.v1, .v8), (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2),
    (.v4, .v8), (.v4, .v6), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.branch .v4
    .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single
    .v1), (.single .v3), (.single .v7), (.add (.single .v4) .v4 .v5), (.add (.single .v0)
    .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1,
    .v6), (.v1, .v8), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v7, .v4), (.v7, .v0),
    (.v7, .v2), (.v5, .v0), (.v4, .v2), (.v0, .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3),
    (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3,
    .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v6, .v7), (.v6, .v4), (.v6, .v0), (.v7, .v2),
    (.v7, .v0), (.v2, .v8)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v3), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v4), (.v1, .v7), (.v1, .v3), (.v1, .v6), (.v1, .v8), (.v4, .v7), (.v4, .v2),
    (.v4, .v5), (.v4, .v8), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v3, .v5), (.v2, .v8), (.v5,
    .v0)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))))) (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1,
    .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2),
    (.v4, .v5), (.v7, .v2), (.v7, .v0), (.v8, .v0)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v8), (.v1, .v7), (.v1, .v6), (.v3,
    .v4), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v8, .v2),
    (.v8, .v0), (.v7, .v0)⟩) (.degLt4 .v3 .v0 .v4 .v6 .v7 .v8)))) (.branch .v3 .v6 (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8),
    (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7,
    .v0), (.v7, .v2), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single
    .v8), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v1, .v3), (.v1,
    .v4), (.v1, .v8), (.v1, .v6), (.v1, .v7), (.v3, .v4), (.v3, .v8), (.v3, .v6), (.v3, .v2),
    (.v4, .v8), (.v4, .v6), (.v4, .v2), (.v8, .v0), (.v8, .v2), (.v0, .v7)⟩) (.degLt4 .v3
    .v0 .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v2),
    (.v3, .v5), (.v3, .v8), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v4, .v5), (.v2, .v8), (.v5,
    .v0)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))
  | 17 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4),
    (.v1, .v7), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v6, .v8), (.v6, .v4), (.v6,
    .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5)
    (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7)
    (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v0) .v0 .v7), (.add (.add (.single .v2) .v2 .v5) .v2 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3,
    .v2), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v6, .v0), (.v6, .v5), (.v0, .v5)⟩) (.branch
    .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add
    (.add (.single .v2) .v2 .v5) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1,
    .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v6),
    (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩) (.branch .v5 .v8 (.branch .v6 .v7
    (.clique4 .v1 .v3 .v6 .v7) (.indep4 .v4 .v5 .v6 .v7)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))
    (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3, .v6), (.v3, .v8),
    (.v3, .v2), (.v3, .v5), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2,
    .v5)⟩) (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch .v4 .v6 (.clique4 .v1 .v3
    .v4 .v6) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4,
    .v6), (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v0), (.v2, .v5)⟩) (.branch .v4 .v8
    (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v5) .v5 .v7), (.add (.add (.single .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v1, .v3),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3,
    .v2), (.v4, .v6), (.v4, .v5), (.v4, .v2), (.v6, .v5), (.v6, .v0), (.v5, .v0)⟩) (.branch
    .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v8), (.add (.add
    (.single .v2) .v2 .v5) .v5 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8),
    (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v4, .v6), (.v4, .v8), (.v4,
    .v2), (.v6, .v0), (.v6, .v5), (.v0, .v5)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7
    .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v8), (.add
    (.add (.single .v2) .v2 .v5) .v5 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1,
    .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v4, .v6), (.v4, .v8),
    (.v4, .v2), (.v6, .v0), (.v6, .v5), (.v0, .v5)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8))
    (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.add (.single .v0) .v0 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6),
    (.v3, .v5), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v2), (.v0, .v5), (.v0, .v8), (.v5,
    .v2)⟩) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v6 .v8 (.clique4
    .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0
    .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v4, .v6),
    (.v4, .v8), (.v4, .v2), (.v6, .v0), (.v6, .v7), (.v0, .v5)⟩)) (.degLt4 .v7 .v2 .v3
    .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))
    (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single
    .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7),
    (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v5)⟩) (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch
    .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1,
    .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2),
    (.v4, .v6), (.v7, .v8), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v7 (.clique4 .v1 .v3
    .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.add (.single
    .v5) .v5 .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v7),
    (.v3, .v2), (.v4, .v5), (.v4, .v7), (.v4, .v2), (.v5, .v0), (.v5, .v2), (.v0, .v8)⟩)
    (.branch .v6 .v7 (.branch .v6 .v8 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v7 .v8
    (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v5,
    .v4, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v2), (.v4,
    .v7), (.v4, .v8), (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩)) (.branch .v7 .v8
    (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v5,
    .v4, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v2), (.v4,
    .v7), (.v4, .v8), (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩))) (.branch .v5 .v8
    (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v5, .v4, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v6)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v8),
    (.v3, .v2), (.v4, .v7), (.v4, .v8), (.v4, .v2), (.v7, .v0), (.v7, .v6), (.v0, .v5)⟩))
    (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2
    .v3 .v4 .v5 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch .v3 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single
    .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7),
    (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v5)⟩) (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch
    .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1,
    .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v4, .v7), (.v4, .v2),
    (.v4, .v6), (.v7, .v8), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v6, .v8),
    (.v6, .v0), (.v2, .v5)⟩) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch
    .v5 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.clique4 .v0 .v5
    .v6 .v8) (.degLt4 .v6 .v2 .v3 .v4 .v7 .v8))) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7)
    (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v8), (.add (.single .v0) .v0
    .v7), (.add (.add (.single .v2) .v2 .v4) .v2 .v5)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1,
    .v8), (.v1, .v7), (.v1, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v7), (.v3, .v2), (.v6, .v8),
    (.v6, .v0), (.v6, .v5), (.v8, .v0), (.v8, .v2), (.v0, .v5)⟩) (.degLt4 .v6 .v2 .v3 .v4
    .v7 .v8)))) (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8 (.branch .v6 .v8 (.clique4
    .v0 .v5 .v6 .v8) (.kempe6 .v3 .v6 .v8 ⟨.v0, .v0, .v2, .v3, .v0, .v0, .v6, .v2, .v8⟩
    ⟨(.single .v0), (.single .v1), (.single .v4), (.single .v8), (.add (.single .v3) .v3
    .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v8), (.v0, .v5),
    (.v0, .v7), (.v1, .v4), (.v1, .v8), (.v1, .v3), (.v1, .v7), (.v4, .v8), (.v4, .v3), (.v4,
    .v2), (.v8, .v5), (.v8, .v2), (.v3, .v2)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7
    .v8) (.isoH919 ⟨.v6, .v7, .v0, .v1, .v5, .v4, .v2, .v8, .v3⟩))) (.degLt4 .v7 .v2
    .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch .v6 .v7 (.branch .v6 .v8
    (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6
    .v3 .v7 .v8 ⟨.v0, .v0, .v2, .v3, .v0, .v0, .v2, .v7, .v8⟩ ⟨(.single .v0), (.single
    .v1), (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single .v2)
    .v2 .v6)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v1, .v4),
    (.v1, .v8), (.v1, .v3), (.v1, .v6), (.v4, .v8), (.v4, .v3), (.v4, .v2), (.v8, .v5), (.v8,
    .v2), (.v3, .v2)⟩)) (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.isoH919 ⟨.v3, .v4,
    .v2, .v1, .v5, .v6, .v0, .v8, .v7⟩))) (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0
    .v6 .v7 .v8) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))) (.degLt4
    .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7))) (.degLt4 .v4 .v0 .v5 .v6
    .v7 .v8)))))))) (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single
    .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5)
    .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3, .v6),
    (.v3, .v8), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v8, .v2), (.v8,
    .v0), (.v2, .v5)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v3, .v7), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v8), (.v6, .v0), (.v2, .v5)⟩)
    (.branch .v4 .v6 (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7)
    (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4,
    .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v0) .v0 .v7), (.add (.add (.single .v2) .v2 .v5) .v2 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3,
    .v2), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v6, .v0), (.v6, .v5), (.v0, .v5)⟩) (.branch
    .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v6), (.add
    (.add (.single .v2) .v2 .v5) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1,
    .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v6),
    (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7)))
    (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v8), (.v1, .v4), (.v1, .v6), (.v3, .v7), (.v3, .v8),
    (.v3, .v2), (.v3, .v6), (.v7, .v8), (.v7, .v4), (.v7, .v0), (.v8, .v2), (.v8, .v0), (.v2,
    .v5)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v4,
    .v7), (.v4, .v2), (.v4, .v5), (.v7, .v8), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v6
    (.clique4 .v1 .v3 .v4 .v6) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v4), (.single .v6),
    (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩
    ⟨(.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v3), (.v1, .v7), (.v4, .v6), (.v4, .v8),
    (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v3), (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2,
    .v5)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v2), (.v3, .v5),
    (.v3, .v8), (.v7, .v4), (.v7, .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v1), (.single .v3), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single
    .v5) .v5 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v8), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v7), (.v8, .v2), (.v8,
    .v5), (.v8, .v0), (.v2, .v5), (.v4, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v7
    .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v8), (.add (.single
    .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v5) .v5 .v7)⟩ ⟨(.v1,
    .v4), (.v1, .v8), (.v1, .v3), (.v1, .v6), (.v1, .v7), (.v4, .v8), (.v4, .v2), (.v4, .v6),
    (.v4, .v5), (.v8, .v2), (.v8, .v0), (.v8, .v5), (.v3, .v6), (.v2, .v5), (.v0, .v5)⟩)
    (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7)))) (.branch .v4
    .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4,
    .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v3), (.add (.single .v5) .v5 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v4), (.v1, .v6), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5),
    (.v4, .v8), (.v6, .v3), (.v6, .v5), (.v6, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩)
    (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5
    .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v8), (.add
    (.add (.single .v2) .v2 .v5) .v5 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1,
    .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v4, .v6), (.v4, .v8),
    (.v4, .v2), (.v6, .v0), (.v6, .v5), (.v0, .v5)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8))
    (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5 .v7
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v1), (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single
    .v0) .v0 .v6), (.add (.single .v5) .v5 .v7)⟩ ⟨(.v1, .v4), (.v1, .v8), (.v1, .v3),
    (.v1, .v6), (.v1, .v7), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v5), (.v8, .v2), (.v8,
    .v0), (.v8, .v5), (.v3, .v6), (.v2, .v5), (.v0, .v5)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6
    .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))) (.branch
    .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v7), (.v6,
    .v8), (.v6, .v4), (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.branch .v4 .v5
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8),
    (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6), (.v4, .v2), (.v4,
    .v5), (.v6, .v8), (.v6, .v0), (.v2, .v5)⟩) (.branch .v4 .v6 (.branch .v4 .v7 (.clique4
    .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7,
    .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v4), (.single .v7), (.single .v8), (.add
    (.single .v2) .v2 .v3), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v1, .v3), (.v1, .v6), (.v4, .v7), (.v4, .v8), (.v4, .v2), (.v4,
    .v6), (.v7, .v8), (.v7, .v3), (.v7, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.branch
    .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.add (.single .v2) .v2 .v4),
    (.add (.single .v5) .v5 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v3, .v8), (.v6,
    .v4), (.v6, .v5), (.v6, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩) (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1),
    (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v5) .v5 .v6),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v4), (.v1, .v8), (.v1, .v3), (.v1, .v6), (.v1,
    .v7), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v4, .v7), (.v8, .v2), (.v8, .v5), (.v8, .v0),
    (.v2, .v5), (.v3, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5
    .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v6), (.add (.single .v5) .v5 .v7)⟩ ⟨(.v1, .v3), (.v1, .v8),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v5), (.v8,
    .v2), (.v8, .v0), (.v8, .v5), (.v4, .v6), (.v2, .v5), (.v0, .v5)⟩) (.degLt4 .v5 .v1
    .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))))) (.branch .v4 .v7 (.clique4 .v1
    .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single
    .v7), (.add (.single .v2) .v2 .v3), (.add (.single .v5) .v5 .v6), (.add (.single .v0)
    .v0 .v8)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v3), (.v1, .v6), (.v1, .v8), (.v4, .v7),
    (.v4, .v2), (.v4, .v5), (.v4, .v8), (.v7, .v3), (.v7, .v5), (.v7, .v0), (.v2, .v5), (.v2,
    .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4,
    .v4, .v4, .v4, .v4⟩ ⟨(.single .v1), (.single .v4), (.single .v8), (.add (.single
    .v2) .v2 .v3), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1,
    .v4), (.v1, .v8), (.v1, .v3), (.v1, .v6), (.v1, .v7), (.v4, .v8), (.v4, .v2), (.v4, .v5),
    (.v4, .v7), (.v8, .v2), (.v8, .v5), (.v8, .v0), (.v2, .v5), (.v3, .v7), (.v5, .v0)⟩)
    (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7
    (.branch .v6 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v5, .v4, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v6)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7),
    (.v3, .v8), (.v3, .v2), (.v4, .v7), (.v4, .v8), (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0,
    .v5)⟩)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7)) (.degLt4
    .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6
    .v7 .v8)))))) (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.branch
    .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v0) .v0 .v7), (.add (.add (.single .v2) .v2 .v5) .v2 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6),
    (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v6, .v0), (.v6, .v5), (.v0,
    .v5)⟩) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v0) .v0 .v6), (.add (.add (.single .v2) .v2 .v5) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4,
    .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩) (.branch .v5 .v8
    (.branch .v6 .v7 (.clique4 .v1 .v4 .v6 .v7) (.indep4 .v3 .v5 .v6 .v7)) (.degLt4 .v5 .v1
    .v3 .v6 .v7 .v8))))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch
    .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v5) .v5 .v7), (.add
    (.add (.single .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1,
    .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v2), (.v4, .v6), (.v4, .v5),
    (.v4, .v2), (.v6, .v5), (.v6, .v0), (.v5, .v0)⟩) (.branch .v6 .v7 (.branch .v7 .v8
    (.branch .v5 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6),
    (.v3, .v8), (.v3, .v2), (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v6, .v0), (.v6, .v5), (.v0,
    .v5)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6),
    (.v3, .v8), (.v3, .v2), (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v6, .v0), (.v6, .v5), (.v0,
    .v5)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch
    .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v5)
    .v5 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1,
    .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v2), (.v4, .v6), (.v4, .v5),
    (.v4, .v2), (.v0, .v5), (.v0, .v8), (.v5, .v2)⟩) (.branch .v5 .v8 (.branch .v6 .v7
    (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6),
    (.v3, .v8), (.v3, .v2), (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v6, .v0), (.v6, .v7), (.v0,
    .v5)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4
    .v5 .v1 .v3 .v6 .v7 .v8)))))) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4
    .v8) (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6),
    (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v4,
    .v5), (.v4, .v7), (.v4, .v2), (.v5, .v0), (.v5, .v2), (.v0, .v8)⟩) (.branch .v6 .v7
    (.branch .v6 .v8 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5
    .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v5, .v3, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v8), (.add
    (.add (.single .v2) .v2 .v5) .v5 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1,
    .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v2), (.v4, .v7), (.v4, .v8),
    (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩)) (.branch .v7 .v8 (.clique4 .v0 .v6
    .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v5, .v3, .v4⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v8), (.add
    (.add (.single .v2) .v2 .v5) .v5 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1,
    .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v2), (.v4, .v7), (.v4, .v8),
    (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩))) (.branch .v5 .v8 (.branch .v7 .v8
    (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v5,
    .v3, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v2), (.v4,
    .v7), (.v4, .v8), (.v4, .v2), (.v7, .v0), (.v7, .v6), (.v0, .v5)⟩)) (.degLt4 .v5 .v1
    .v3 .v6 .v7 .v8))) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7))))
    (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch
    .v5 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.clique4 .v0 .v5
    .v6 .v8) (.degLt4 .v6 .v2 .v3 .v4 .v7 .v8))) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7)
    (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v8), (.add (.single .v0) .v0
    .v7), (.add (.add (.single .v2) .v2 .v4) .v2 .v5)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1,
    .v8), (.v1, .v7), (.v1, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v7), (.v3, .v2), (.v6, .v8),
    (.v6, .v0), (.v6, .v5), (.v8, .v0), (.v8, .v2), (.v0, .v5)⟩) (.degLt4 .v6 .v2 .v3 .v4
    .v7 .v8)))) (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8 (.branch .v6 .v8 (.clique4
    .v0 .v5 .v6 .v8) (.kempe6 .v4 .v6 .v8 ⟨.v0, .v0, .v2, .v0, .v4, .v0, .v6, .v2, .v8⟩
    ⟨(.single .v0), (.single .v1), (.single .v3), (.single .v8), (.add (.single .v4) .v4
    .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v8), (.v0, .v5),
    (.v0, .v7), (.v1, .v3), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3, .v8), (.v3, .v4), (.v3,
    .v2), (.v8, .v5), (.v8, .v2), (.v4, .v2)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7
    .v8) (.isoH919 ⟨.v6, .v7, .v0, .v1, .v5, .v3, .v2, .v8, .v4⟩))) (.degLt4 .v7 .v2
    .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch .v6 .v7 (.branch .v6 .v8
    (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6
    .v4 .v7 .v8 ⟨.v0, .v0, .v2, .v0, .v4, .v0, .v2, .v7, .v8⟩ ⟨(.single .v0), (.single
    .v1), (.single .v3), (.single .v8), (.add (.single .v4) .v4 .v5), (.add (.single .v2)
    .v2 .v6)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v1, .v3),
    (.v1, .v8), (.v1, .v4), (.v1, .v6), (.v3, .v8), (.v3, .v4), (.v3, .v2), (.v8, .v5), (.v8,
    .v2), (.v4, .v2)⟩)) (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.isoH919 ⟨.v4, .v3,
    .v2, .v1, .v5, .v6, .v0, .v8, .v7⟩))) (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0
    .v6 .v7 .v8) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8))) (.degLt4
    .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7)))))) (.branch .v4 .v6 (.branch
    .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v7), (.add (.add (.single .v2)
    .v2 .v5) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3,
    .v4), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v6, .v0),
    (.v6, .v5), (.v0, .v5)⟩) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v0) .v0 .v6), (.add (.add (.single .v2) .v2 .v5) .v2 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v6), (.v1, .v8), (.v3, .v4), (.v3, .v7), (.v3, .v6),
    (.v3, .v2), (.v4, .v7), (.v4, .v6), (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩)
    (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch
    .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.add (.single .v2) .v2 .v4),
    (.add (.single .v5) .v5 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v3, .v8), (.v6,
    .v4), (.v6, .v5), (.v6, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩) (.branch .v5 .v8
    (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v1), (.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v8), (.add (.add (.single
    .v2) .v2 .v5) .v5 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7),
    (.v3, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v6,
    .v0), (.v6, .v5), (.v0, .v5)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2
    .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1),
    (.single .v3), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v5) .v5 .v7)⟩ ⟨(.v1, .v3), (.v1, .v8), (.v1, .v4), (.v1, .v6), (.v1,
    .v7), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v5), (.v8, .v2), (.v8, .v0), (.v8, .v5),
    (.v4, .v6), (.v2, .v5), (.v0, .v5)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5
    .v1 .v3 .v4 .v6 .v7))))) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8)
    (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v7), (.add (.single .v2)
    .v2 .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v3,
    .v8), (.v7, .v4), (.v7, .v5), (.v7, .v0), (.v2, .v5), (.v2, .v8), (.v5, .v0)⟩) (.branch
    .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v1), (.single .v3), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v5)
    .v5 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v8), (.v1, .v4), (.v1,
    .v6), (.v1, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v7), (.v8, .v2), (.v8, .v5),
    (.v8, .v0), (.v2, .v5), (.v4, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8)))
    (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.branch .v7 .v8
    (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v5,
    .v3, .v4⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v0) .v0 .v8), (.add (.add (.single .v2) .v2 .v5) .v5 .v6)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v2), (.v4,
    .v7), (.v4, .v8), (.v4, .v2), (.v7, .v0), (.v7, .v5), (.v0, .v5)⟩)) (.degLt4 .v6 .v2
    .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8))
    (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4
    .v4 .v0 .v5 .v6 .v7 .v8))))) (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8))))) (.branch .v3 .v5 (.branch
    .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6,
    .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1,
    .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3, .v6), (.v3, .v8), (.v3, .v2),
    (.v3, .v5), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v6), (.add (.single .v4) .v4 .v5), (.add (.single
    .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v3, .v6), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v6, .v4), (.v6,
    .v0), (.v6, .v8), (.v5, .v0), (.v4, .v2), (.v0, .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single
    .v3), (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v7), (.v1, .v4), (.v1, .v8),
    (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v6, .v7), (.v6, .v4), (.v6, .v0), (.v7,
    .v4), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.single
    .v7), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v6), (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3, .v6), (.v3, .v7), (.v3, .v2),
    (.v3, .v5), (.v6, .v7), (.v6, .v4), (.v6, .v0), (.v7, .v4), (.v7, .v0), (.v2, .v5)⟩)
    (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3, .v6), (.v3, .v8),
    (.v3, .v2), (.v3, .v5), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2,
    .v5)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single .v7), (.add (.single .v4) .v4 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v7),
    (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v7,
    .v4), (.v7, .v0), (.v7, .v8), (.v5, .v0), (.v4, .v2), (.v0, .v8)⟩) (.branch .v4 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v7), (.v1, .v4),
    (.v1, .v8), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v6, .v7), (.v6, .v4), (.v6,
    .v0), (.v7, .v4), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single
    .v4), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v3), (.v1, .v7),
    (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v3), (.v6, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v5)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4 .v4 .v0
    .v3 .v5 .v6 .v7)))))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3, .v6), (.v3, .v8),
    (.v3, .v2), (.v3, .v5), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2,
    .v5)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6), (.add (.single .v4) .v4 .v5),
    (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6),
    (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v6), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v6,
    .v4), (.v6, .v0), (.v6, .v8), (.v5, .v0), (.v4, .v2), (.v0, .v8)⟩) (.branch .v4 .v6
    (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v6), (.single .v7), (.add (.single .v2) .v2
    .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1,
    .v7), (.v1, .v4), (.v1, .v8), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v6, .v7),
    (.v6, .v4), (.v6, .v0), (.v7, .v4), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single
    .v4), (.single .v7), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v3), (.v1, .v6),
    (.v4, .v7), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v7, .v8), (.v7, .v3), (.v7, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v5)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v7 .v8))) (.branch .v4 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v7), (.v1, .v4),
    (.v1, .v8), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v6, .v7), (.v6, .v4), (.v6,
    .v0), (.v7, .v4), (.v7, .v0), (.v2, .v5)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))))) (.branch
    .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v1), (.single .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1,
    .v4), (.v1, .v7), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v6, .v8), (.v6, .v4),
    (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.degLt4 .v3 .v0 .v4 .v6 .v7 .v8))))
    (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v6),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩
    ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3, .v6), (.v3, .v8),
    (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2,
    .v5)⟩) (.branch .v4 .v5 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7,
    .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.single .v7),
    (.add (.single .v2) .v2 .v3), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1,
    .v4), (.v1, .v6), (.v1, .v7), (.v1, .v3), (.v1, .v8), (.v4, .v6), (.v4, .v7), (.v4, .v2),
    (.v4, .v5), (.v6, .v7), (.v6, .v3), (.v6, .v0), (.v7, .v3), (.v7, .v0), (.v2, .v5)⟩)
    (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v1), (.single .v4), (.single .v6), (.single .v7), (.add (.single .v2) .v2
    .v3), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1,
    .v7), (.v1, .v3), (.v1, .v8), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v6, .v7),
    (.v6, .v3), (.v6, .v0), (.v7, .v3), (.v7, .v0), (.v2, .v5)⟩) (.branch .v4 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single
    .v4), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v3), (.v1, .v7),
    (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v6, .v8), (.v6, .v3), (.v6, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v5)⟩) (.degLt4 .v4 .v0 .v3 .v6 .v7 .v8)))) (.branch .v4 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4),
    (.v1, .v7), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6,
    .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v8), (.v1, .v4), (.v1, .v6), (.v3, .v7), (.v3, .v8),
    (.v3, .v2), (.v3, .v6), (.v7, .v8), (.v7, .v4), (.v7, .v0), (.v8, .v2), (.v8, .v0), (.v2,
    .v5)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v1), (.single .v3), (.single
    .v7), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v5)
    .v0 .v6)⟩ ⟨(.v1, .v3), (.v1, .v7), (.v1, .v8), (.v1, .v4), (.v1, .v6), (.v3, .v7),
    (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v7, .v8), (.v7, .v4), (.v7, .v0), (.v8, .v2), (.v8,
    .v0), (.v2, .v5)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v1), (.single .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1,
    .v4), (.v1, .v7), (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4),
    (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v5)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8))
    (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))
  | 18 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v4,
    .v6), (.v4, .v5), (.v4, .v1), (.v4, .v8), (.v6, .v0), (.v6, .v1), (.v6, .v2), (.v0, .v7),
    (.v0, .v8), (.v1, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v0) .v0 .v5), (.add (.single .v2) .v2 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v6), (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v6, .v0), (.v6, .v2), (.v6, .v1), (.v0, .v7), (.v0, .v8), (.v2, .v8)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single
    .v0) .v0 .v5), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v4),
    (.v3, .v5), (.v3, .v2), (.v6, .v7), (.v6, .v1), (.v6, .v0), (.v6, .v2), (.v7, .v1), (.v7,
    .v0), (.v7, .v2), (.v4, .v5), (.v1, .v8), (.v0, .v8)⟩) (.branch .v4 .v6 (.branch .v4
    .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v0)
    .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4,
    .v7), (.v4, .v1), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5, .v8), (.v6, .v2), (.v6, .v0),
    (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5),
    (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4, .v1), (.v4, .v8), (.v5,
    .v6), (.v5, .v3), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v1), (.v6, .v0), (.v2, .v7),
    (.v2, .v8), (.v1, .v8)⟩) (.degLt4 .v4 .v0 .v2 .v5 .v7 .v8))) (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v3 ⟨.v0, .v1, .v5, .v3, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single
    .v5), (.single .v6), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v7), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8),
    (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5, .v8), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v4,
    .v7), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v4 .v0 .v2 .v5 .v6 .v7)))))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7),
    (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v7,
    .v0), (.v7, .v2), (.v7, .v1), (.v0, .v6), (.v0, .v8), (.v2, .v8)⟩) (.branch .v4 .v5
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3),
    (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v4), (.v3, .v5), (.v3,
    .v2), (.v6, .v7), (.v6, .v1), (.v6, .v0), (.v6, .v2), (.v7, .v1), (.v7, .v0), (.v7, .v2),
    (.v4, .v5), (.v1, .v8), (.v0, .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v3 ⟨.v0,
    .v1, .v5, .v3, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single .v5), (.single .v6),
    (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v5, .v6), (.v5, .v3),
    (.v5, .v0), (.v5, .v8), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v3, .v7), (.v4, .v1), (.v0,
    .v8)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5,
    .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v2) .v2 .v3), (.add (.single .v1) .v1 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4,
    .v5), (.v4, .v7), (.v4, .v3), (.v4, .v1), (.v4, .v8), (.v5, .v7), (.v5, .v3), (.v5, .v6),
    (.v5, .v0), (.v7, .v2), (.v7, .v1), (.v7, .v0), (.v2, .v6), (.v2, .v8), (.v1, .v8)⟩)
    (.degLt4 .v4 .v0 .v2 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v2 .v5 .v6 .v7))))) (.branch .v3
    .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4),
    (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8),
    (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v6, .v8), (.v6, .v1), (.v6, .v0), (.v6, .v2), (.v8,
    .v1), (.v8, .v0), (.v8, .v2), (.v4, .v5), (.v1, .v7), (.v0, .v7)⟩) (.branch .v4 .v6
    (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v5, .v3, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2),
    (.single .v5), (.single .v6), (.add (.single .v3) .v3 .v4), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2,
    .v8), (.v5, .v6), (.v5, .v3), (.v5, .v7), (.v5, .v0), (.v6, .v4), (.v6, .v1), (.v6, .v0),
    (.v4, .v1), (.v3, .v8), (.v1, .v8)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0,
    .v1, .v5, .v3, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single .v5), (.single .v7),
    (.add (.single .v3) .v3 .v4), (.add (.single .v1) .v1 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v2, .v5), (.v2, .v7), (.v2, .v3), (.v2, .v6), (.v2, .v8), (.v5, .v7), (.v5, .v3),
    (.v5, .v6), (.v5, .v0), (.v7, .v4), (.v7, .v1), (.v7, .v0), (.v4, .v1), (.v3, .v8), (.v1,
    .v8)⟩) (.degLt4 .v4 .v0 .v2 .v5 .v6 .v7)))) (.degLt4 .v3 .v0 .v1 .v6 .v7 .v8)))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v4),
    (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v4), (.v3, .v7), (.v3, .v2), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v8), (.v6,
    .v1), (.v6, .v0), (.v6, .v2), (.v1, .v7), (.v1, .v8), (.v0, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3),
    (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v4), (.v3, .v2), (.v3,
    .v8), (.v5, .v6), (.v5, .v4), (.v5, .v7), (.v5, .v0), (.v6, .v1), (.v6, .v2), (.v6, .v0),
    (.v1, .v7), (.v1, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v1 .v5 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7),
    (.v3, .v4), (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v7,
    .v1), (.v7, .v2), (.v7, .v0), (.v1, .v6), (.v1, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0
    .v1 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3
    .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v8), (.v6,
    .v0), (.v6, .v1), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v2), (.v3,
    .v8), (.v4, .v6), (.v4, .v5), (.v4, .v7), (.v4, .v1), (.v6, .v0), (.v6, .v2), (.v6, .v1),
    (.v0, .v7), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7),
    (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v7,
    .v0), (.v7, .v2), (.v7, .v1), (.v0, .v6), (.v0, .v8), (.v2, .v8)⟩) (.degLt4 .v3 .v0
    .v1 .v4 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch .v3 .v7
    (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v7), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v2), (.v3, .v8), (.v4,
    .v6), (.v4, .v5), (.v4, .v7), (.v4, .v1), (.v6, .v0), (.v6, .v2), (.v6, .v1), (.v0, .v7),
    (.v0, .v8), (.v2, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v6), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1),
    (.v4, .v8), (.v6, .v0), (.v6, .v1), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩)
    (.degLt4 .v4 .v0 .v2 .v3 .v7 .v8))) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4,
    .v7), (.v4, .v5), (.v4, .v1), (.v4, .v8), (.v7, .v0), (.v7, .v1), (.v7, .v2), (.v0, .v6),
    (.v0, .v8), (.v1, .v8)⟩) (.degLt4 .v4 .v0 .v2 .v3 .v6 .v8)) (.degLt4 .v4 .v0 .v2 .v3
    .v6 .v7))) (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.branch
    .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8
    (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v6 .v7
    .v8 ⟨.v0, .v0, .v0, .v0, .v0, .v0, .v6, .v7, .v8⟩ ⟨(.single .v0), (.single .v1),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.single .v3) .v3 .v8)⟩
    ⟨(.v0, .v1), (.v0, .v4), (.v0, .v6), (.v0, .v2), (.v0, .v3), (.v1, .v4), (.v1, .v6),
    (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v7), (.v4, .v8), (.v6, .v2), (.v6, .v3), (.v2,
    .v3)⟩)))) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4
    .v5 .v1 .v2 .v3 .v4 .v6)) (.degLt4 .v4 .v0 .v2 .v3 .v5 .v8)) (.degLt4 .v4 .v0 .v2 .v3
    .v5 .v7)) (.degLt4 .v4 .v0 .v2 .v3 .v5 .v6))) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v8)) (.degLt4
    .v3 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v6))))
  | 19 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4,
    .v7), (.v4, .v5), (.v4, .v1), (.v4, .v8), (.v7, .v0), (.v7, .v1), (.v7, .v2), (.v0, .v6),
    (.v0, .v8), (.v1, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v3,
    .v4), (.v3, .v8), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v1),
    (.v4, .v7), (.v8, .v0), (.v8, .v1), (.v8, .v2), (.v0, .v6), (.v0, .v7), (.v1, .v7)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single
    .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v4),
    (.v3, .v6), (.v3, .v2), (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v5, .v2), (.v7, .v1), (.v7,
    .v0), (.v7, .v2), (.v1, .v6), (.v1, .v8), (.v0, .v8)⟩) (.branch .v4 .v6 (.branch .v4
    .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v0)
    .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4,
    .v7), (.v4, .v1), (.v5, .v6), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v6, .v3), (.v6, .v0),
    (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5),
    (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4, .v1), (.v4, .v8), (.v5,
    .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v3), (.v6, .v1), (.v6, .v0), (.v2, .v7),
    (.v2, .v8), (.v1, .v8)⟩) (.degLt4 .v4 .v0 .v2 .v5 .v7 .v8))) (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v2), (.single
    .v6), (.single .v7), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7), (.v2, .v3), (.v2, .v5), (.v2, .v8),
    (.v6, .v7), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v3,
    .v5), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v4 .v0 .v2 .v5 .v6 .v7)))))) (.branch .v3
    .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v2), (.single .v6), (.single .v7), (.add (.single .v3) .v3 .v4), (.add (.single .v0)
    .v0 .v5), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7), (.v2, .v3), (.v2,
    .v5), (.v2, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v7, .v3), (.v7, .v0),
    (.v7, .v1), (.v3, .v5), (.v4, .v1), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1
    .v3 ⟨.v0, .v1, .v6, .v3, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v2), (.single .v6),
    (.single .v8), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v5), (.add (.single
    .v1) .v1 .v7)⟩ ⟨(.v2, .v6), (.v2, .v8), (.v2, .v3), (.v2, .v5), (.v2, .v7), (.v6,
    .v8), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v3, .v5),
    (.v4, .v1), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v6 .v7 .v8)))) (.branch .v3 .v6 (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v3), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v0)
    .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v4), (.v3,
    .v6), (.v3, .v2), (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v5, .v2), (.v7, .v1), (.v7, .v0),
    (.v7, .v2), (.v1, .v6), (.v1, .v8), (.v0, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5),
    (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v6), (.add (.single
    .v2) .v2 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v5,
    .v8), (.v5, .v4), (.v5, .v0), (.v5, .v2), (.v8, .v1), (.v8, .v0), (.v8, .v2), (.v1, .v6),
    (.v1, .v7), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch
    .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7),
    (.v3, .v4), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v1), (.v6, .v5), (.v6, .v0), (.v7,
    .v1), (.v7, .v2), (.v7, .v0), (.v4, .v5), (.v1, .v8), (.v2, .v8)⟩) (.branch .v4 .v6
    (.kempe6 .v0 .v2 .v4 ⟨.v0, .v5, .v2, .v5, .v4, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1),
    (.single .v5), (.single .v7), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v5), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1,
    .v8), (.v5, .v7), (.v5, .v3), (.v5, .v0), (.v5, .v2), (.v7, .v3), (.v7, .v0), (.v7, .v2),
    (.v4, .v6), (.v3, .v2), (.v0, .v8)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5
    .v6 (.kempe6 .v1 .v3 .v5 ⟨.v4, .v1, .v4, .v3, .v4, .v5, .v4, .v4, .v4⟩ ⟨(.single
    .v0), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v5), (.add (.single .v1)
    .v1 .v6), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0, .v4), (.v0, .v7), (.v0, .v5), (.v0,
    .v6), (.v0, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v1), (.v4, .v3), (.v7, .v2), (.v7, .v1),
    (.v7, .v3), (.v5, .v6), (.v2, .v3), (.v1, .v8)⟩) (.branch .v5 .v7 (.branch .v5 .v8
    (.branch .v6 .v7 (.branch .v6 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single
    .v4), (.single .v7), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.add (.single
    .v0) .v0 .v6) .v6 .v1)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v6),
    (.v4, .v7), (.v4, .v8), (.v4, .v5), (.v4, .v1), (.v7, .v8), (.v7, .v2), (.v7, .v0), (.v8,
    .v2), (.v8, .v0), (.v5, .v0)⟩)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2
    .v3 .v4 .v5 .v7)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7)))
    (.degLt4 .v4 .v0 .v2 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v2 .v5 .v6 .v7)))) (.degLt4 .v3
    .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7),
    (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4, .v1), (.v4, .v8), (.v7,
    .v0), (.v7, .v1), (.v7, .v2), (.v0, .v6), (.v0, .v8), (.v1, .v8)⟩) (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3),
    (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6),
    (.add (.single .v2) .v2 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v6), (.v3,
    .v2), (.v4, .v8), (.v4, .v5), (.v4, .v1), (.v4, .v7), (.v8, .v0), (.v8, .v1), (.v8, .v2),
    (.v0, .v6), (.v0, .v7), (.v1, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v7 .v8))) (.branch .v3
    .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v7), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v8),
    (.v4, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v7, .v2), (.v7, .v0), (.v7, .v1), (.v5,
    .v0), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add
    (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v7), (.v4, .v8), (.v4, .v5),
    (.v4, .v6), (.v4, .v1), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v5, .v0), (.v2, .v7), (.v0,
    .v7)⟩) (.degLt4 .v4 .v0 .v2 .v3 .v7 .v8))) (.branch .v4 .v7 (.kempe6 .v0 .v2 .v4 ⟨.v0,
    .v3, .v2, .v3, .v4, .v3, .v3, .v3, .v3⟩ ⟨(.single .v1), (.single .v3), (.single .v7),
    (.add (.single .v4) .v4 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v3, .v7), (.v3, .v5),
    (.v3, .v6), (.v3, .v2), (.v7, .v4), (.v7, .v0), (.v7, .v2), (.v5, .v0), (.v5, .v2), (.v0,
    .v8)⟩) (.degLt4 .v4 .v0 .v2 .v3 .v6 .v7))) (.branch .v4 .v6 (.branch .v4 .v7 (.branch
    .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.clique4 .v2 .v3 .v5 .v7) (.branch .v5 .v8
    (.clique4 .v2 .v3 .v5 .v8) (.branch .v6 .v7 (.clique4 .v1 .v4 .v6 .v7) (.branch .v6 .v8
    (.clique4 .v1 .v4 .v6 .v8) (.branch .v7 .v8 (.clique4 .v1 .v4 .v7 .v8) (.kempe6 .v5 .v7
    .v8 ⟨.v0, .v0, .v0, .v0, .v0, .v5, .v0, .v7, .v8⟩ ⟨(.single .v0), (.single .v1),
    (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v3)
    .v3 .v5) .v5 .v6)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v7), (.v0, .v2), (.v0, .v3), (.v1,
    .v4), (.v1, .v7), (.v1, .v8), (.v1, .v6), (.v4, .v7), (.v4, .v8), (.v4, .v6), (.v7, .v2),
    (.v7, .v3), (.v2, .v3)⟩)))))) (.branch .v5 .v7 (.clique4 .v2 .v3 .v5 .v7) (.branch
    .v5 .v8 (.clique4 .v2 .v3 .v5 .v8) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))) (.degLt4 .v4
    .v0 .v2 .v3 .v5 .v8)) (.degLt4 .v4 .v0 .v2 .v3 .v5 .v7)) (.degLt4 .v4 .v0 .v2 .v3 .v5
    .v6))) (.degLt4 .v3 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v4 .v6 .v7))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v4, .v3, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v2), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v3) .v3 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v4), (.v2, .v7),
    (.v2, .v5), (.v2, .v3), (.v2, .v8), (.v4, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v7,
    .v0), (.v7, .v3), (.v7, .v1), (.v0, .v6), (.v0, .v8), (.v6, .v1)⟩) (.degLt4 .v3 .v0
    .v1 .v4 .v5 .v7)) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v6))))
  | 20 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4,
    .v7), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v7, .v0), (.v7, .v1), (.v7, .v2), (.v0, .v6),
    (.v0, .v8), (.v1, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v3,
    .v4), (.v3, .v8), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4, .v8), (.v4, .v5), (.v4, .v1),
    (.v4, .v2), (.v8, .v0), (.v8, .v1), (.v8, .v2), (.v0, .v6), (.v0, .v7), (.v1, .v7)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single
    .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5),
    (.v3, .v6), (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v7, .v0), (.v7,
    .v1), (.v7, .v2), (.v0, .v6), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6 (.branch .v4
    .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v0)
    .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v7), (.v4, .v1), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5, .v8), (.v6, .v3), (.v6, .v0),
    (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5),
    (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5,
    .v6), (.v5, .v3), (.v5, .v7), (.v5, .v0), (.v6, .v3), (.v6, .v1), (.v6, .v0), (.v2, .v7),
    (.v2, .v8), (.v1, .v8)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v5), (.single .v6),
    (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v3),
    (.v5, .v7), (.v5, .v0), (.v6, .v3), (.v6, .v1), (.v6, .v0), (.v2, .v7), (.v2, .v8), (.v1,
    .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6),
    (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v5, .v8), (.v6,
    .v3), (.v6, .v0), (.v6, .v1), (.v2, .v7), (.v2, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1
    .v2 .v4 .v7 .v8))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2,
    .v6), (.v2, .v7), (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v6, .v7), (.v6, .v1), (.v6, .v3),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v3), (.v1, .v8), (.v5, .v0)⟩)
    (.degLt4 .v5 .v1 .v2 .v4 .v6 .v7))))) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1,
    .v5, .v3, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v2), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v3)⟩
    ⟨(.v2, .v4), (.v2, .v5), (.v2, .v7), (.v2, .v8), (.v2, .v3), (.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v3), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v1,
    .v6)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v5, .v3, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v2), (.single .v4), (.single .v5), (.single .v8), (.add (.single
    .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v6) .v6 .v3)⟩ ⟨(.v2, .v4), (.v2, .v5),
    (.v2, .v8), (.v2, .v7), (.v2, .v3), (.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v3), (.v5,
    .v8), (.v5, .v7), (.v5, .v0), (.v8, .v1), (.v8, .v0), (.v1, .v6)⟩) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2,
    .v6), (.v2, .v7), (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v6, .v7), (.v6, .v1), (.v6, .v5),
    (.v6, .v0), (.v7, .v1), (.v7, .v3), (.v7, .v0), (.v4, .v3), (.v1, .v8), (.v5, .v0)⟩)
    (.branch .v3 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v2), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single
    .v3) .v3 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v2, .v6), (.v2, .v8), (.v2, .v4),
    (.v2, .v3), (.v2, .v7), (.v6, .v8), (.v6, .v1), (.v6, .v5), (.v6, .v0), (.v8, .v1), (.v8,
    .v3), (.v8, .v0), (.v4, .v3), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v3 .v0 .v1 .v6 .v7
    .v8)))) (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5,
    .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3,
    .v5), (.v3, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v5, .v7), (.v5, .v4), (.v5, .v0),
    (.v5, .v8), (.v7, .v1), (.v7, .v0), (.v7, .v2), (.v1, .v6), (.v1, .v8), (.v0, .v8)⟩)
    (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single
    .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v4),
    (.v3, .v6), (.v3, .v2), (.v5, .v8), (.v5, .v4), (.v5, .v0), (.v5, .v7), (.v8, .v1), (.v8,
    .v0), (.v8, .v2), (.v1, .v6), (.v1, .v7), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v5 .v7
    .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4
    .v7 (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5
    .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v6), (.add (.single
    .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5,
    .v6), (.v5, .v7), (.v5, .v0), (.v6, .v1), (.v6, .v0), (.v1, .v8)⟩) (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v8), (.add (.add
    (.single .v0) .v0 .v7) .v7 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v8),
    (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v6), (.v5, .v8), (.v5,
    .v0), (.v6, .v1), (.v6, .v0), (.v1, .v7)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.branch
    .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v3, .v1, .v2, .v3, .v3, .v5, .v3, .v3, .v3⟩ ⟨(.single
    .v0), (.single .v3), (.single .v7), (.add (.single .v4) .v4 .v5), (.add (.single .v1)
    .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v7), (.v0, .v5), (.v0,
    .v6), (.v0, .v8), (.v3, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v7, .v5), (.v7, .v1),
    (.v7, .v2), (.v4, .v1), (.v4, .v2), (.v1, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v7)))))
    (.branch .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8)
    (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v2)
    .v2 .v4), (.add (.single .v1) .v1 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5),
    (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v6), (.v5,
    .v0), (.v7, .v2), (.v7, .v1), (.v7, .v0), (.v4, .v1), (.v2, .v8), (.v1, .v8)⟩) (.branch
    .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v1)
    .v1 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3,
    .v6), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v8, .v2), (.v8, .v1),
    (.v8, .v0), (.v4, .v1), (.v2, .v7), (.v1, .v7)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8)))
    (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v3, .v1, .v2, .v3, .v3, .v5, .v3, .v3, .v3⟩
    ⟨(.single .v0), (.single .v3), (.single .v7), (.add (.single .v4) .v4 .v5), (.add (.single
    .v1) .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v7), (.v0, .v5),
    (.v0, .v6), (.v0, .v8), (.v3, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v7, .v5), (.v7,
    .v1), (.v7, .v2), (.v4, .v1), (.v4, .v2), (.v1, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v6
    .v7)))))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v4 .v6 (.branch
    .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch
    .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v4 .v7 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v0,
    .v0, .v7, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v7), (.add (.single .v2)
    .v2 .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0, .v1),
    (.v0, .v7), (.v0, .v2), (.v0, .v5), (.v0, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1,
    .v8), (.v7, .v2), (.v7, .v5), (.v7, .v3), (.v4, .v6), (.v2, .v3), (.v5, .v8)⟩))))))
    (.branch .v4 .v7 (.clique4 .v2 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8)
    (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5
    .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))) (.degLt4 .v3 .v0 .v1 .v5 .v6
    .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch .v3 .v6 (.branch
    .v3 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v1)
    .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3,
    .v6), (.v3, .v2), (.v4, .v7), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v7, .v0), (.v7, .v1),
    (.v7, .v2), (.v0, .v6), (.v0, .v8), (.v1, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v8), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add (.single
    .v2) .v2 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v4,
    .v8), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v8, .v0), (.v8, .v1), (.v8, .v2), (.v0, .v6),
    (.v0, .v7), (.v1, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v7 .v8))) (.branch .v3 .v7 (.branch
    .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7),
    (.v3, .v2), (.v3, .v5), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v7,
    .v2), (.v7, .v0), (.v7, .v1), (.v4, .v5), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v6
    (.kempe6 .v0 .v3 .v4 ⟨.v0, .v5, .v5, .v3, .v4, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1),
    (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v5), (.v1, .v7), (.v1, .v4), (.v1, .v6), (.v1,
    .v8), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v3), (.v7, .v2), (.v7, .v0), (.v7, .v3),
    (.v4, .v6), (.v2, .v3), (.v0, .v8)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5
    .v6 (.kempe6 .v1 .v2 .v5 ⟨.v4, .v1, .v2, .v4, .v4, .v5, .v4, .v4, .v4⟩ ⟨(.single
    .v0), (.single .v4), (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single .v1)
    .v1 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v4), (.v0, .v7), (.v0, .v5), (.v0,
    .v6), (.v0, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v1), (.v4, .v2), (.v7, .v3), (.v7, .v1),
    (.v7, .v2), (.v5, .v6), (.v3, .v2), (.v1, .v8)⟩) (.branch .v5 .v7 (.branch .v5 .v8
    (.branch .v6 .v7 (.branch .v6 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single
    .v5), (.single .v7), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single
    .v0) .v0 .v6) .v6 .v1)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v6),
    (.v5, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v0), (.v7, .v8), (.v7, .v2), (.v7, .v0), (.v8,
    .v2), (.v8, .v0), (.v4, .v1)⟩)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2
    .v3 .v4 .v5 .v7)) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v7)))
    (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))) (.degLt4 .v3
    .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch .v3
    .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v5, .v3, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v2), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v3)
    .v3 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v5), (.v2, .v7), (.v2, .v4), (.v2,
    .v3), (.v2, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v7, .v1), (.v7, .v3),
    (.v7, .v0), (.v1, .v6), (.v1, .v8), (.v6, .v0)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v7))
    (.degLt4 .v3 .v0 .v1 .v4 .v5 .v6))))
  | 21 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3),
    (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v4), (.v3, .v2), (.v3,
    .v7), (.v6, .v8), (.v6, .v1), (.v6, .v5), (.v6, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0),
    (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩) (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch
    .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v7), (.add
    (.add (.single .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3,
    .v7), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v6), (.v5, .v7),
    (.v5, .v0), (.v6, .v1), (.v6, .v0), (.v1, .v8)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v4),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v6), (.add (.add (.single .v0)
    .v0 .v8) .v8 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4,
    .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v6), (.v5, .v0), (.v7, .v1),
    (.v7, .v0), (.v1, .v8)⟩) (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v6), (.add (.single .v0) .v0 .v7), (.add (.add (.single .v1) .v1 .v8) .v8 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v5), (.v4, .v6),
    (.v4, .v7), (.v4, .v1), (.v5, .v6), (.v5, .v0), (.v5, .v2), (.v6, .v0), (.v6, .v1), (.v0,
    .v8)⟩) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4,
    .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v0) .v0 .v6), (.add (.add (.single .v1) .v1 .v8) .v8 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v7), (.v3, .v6), (.v3, .v2), (.v4, .v5), (.v4, .v7), (.v4, .v6), (.v4, .v1), (.v5,
    .v7), (.v5, .v0), (.v5, .v2), (.v7, .v0), (.v7, .v1), (.v0, .v8)⟩) (.branch .v5 .v8
    (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v3), (.single .v4), (.single .v6), (.single .v7), (.add (.single .v0) .v0
    .v5), (.add (.add (.single .v1) .v1 .v8) .v8 .v2)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3,
    .v7), (.v3, .v5), (.v3, .v2), (.v4, .v6), (.v4, .v7), (.v4, .v5), (.v4, .v1), (.v6, .v7),
    (.v6, .v0), (.v6, .v1), (.v7, .v0), (.v7, .v1), (.v0, .v8)⟩) (.indep4 .v4 .v5 .v6 .v7))
    (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch
    .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single
    .v3), (.single .v7), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2)
    .v2 .v5), (.add (.single .v0) .v0 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v4), (.v3,
    .v2), (.v3, .v6), (.v7, .v8), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v8, .v1), (.v8, .v2),
    (.v8, .v0), (.v4, .v2), (.v1, .v6), (.v5, .v0)⟩) (.branch .v4 .v5 (.clique4 .v2 .v3
    .v4 .v5) (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8),
    (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v6, .v5), (.v6, .v0), (.v6, .v1), (.v5,
    .v0), (.v2, .v8), (.v0, .v8)⟩) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add
    (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v8), (.v4, .v7), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v7, .v5), (.v7, .v0), (.v7, .v1), (.v5, .v0), (.v2, .v8), (.v0,
    .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2,
    .v2, .v2⟩ ⟨(.single .v2), (.single .v4), (.single .v6), (.add (.single .v3) .v3 .v5),
    (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v4), (.v2, .v6),
    (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v4, .v6), (.v4, .v3), (.v4, .v7), (.v4, .v1), (.v6,
    .v3), (.v6, .v0), (.v6, .v1), (.v5, .v0), (.v5, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1
    .v4 .v6 .v7 .v8)))) (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3,
    .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v7),
    (.v4, .v1), (.v6, .v5), (.v6, .v0), (.v6, .v1), (.v5, .v0), (.v2, .v8), (.v0, .v8)⟩)
    (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v5), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v3, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v7, .v5), (.v7,
    .v0), (.v7, .v1), (.v5, .v0), (.v2, .v8), (.v0, .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0
    .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single
    .v4), (.single .v6), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v7), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v4), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8),
    (.v4, .v6), (.v4, .v3), (.v4, .v7), (.v4, .v1), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v5,
    .v0), (.v5, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))) (.branch .v4 .v8
    (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2)
    .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4),
    (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4,
    .v8), (.v6, .v5), (.v6, .v1), (.v6, .v0), (.v5, .v7), (.v2, .v8), (.v1, .v8)⟩) (.branch
    .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v3, .v6⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v2),
    (.v3, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v2), (.v5,
    .v0), (.v6, .v8), (.v6, .v0), (.v8, .v0)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7
    .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v3, .v6⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v8), (.add
    (.add (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3,
    .v2), (.v3, .v7), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v2),
    (.v5, .v0), (.v6, .v8), (.v6, .v0), (.v8, .v0)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8))
    (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v7), (.v4, .v8), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v5, .v0), (.v5, .v7), (.v0,
    .v7)⟩) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v6 .v8 (.clique4
    .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v3, .v6⟩
    ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single
    .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5),
    (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6,
    .v1), (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5
    .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))) (.branch
    .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v2), (.v3, .v7), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6,
    .v4), (.v6, .v1), (.v6, .v0), (.v4, .v1), (.v2, .v8), (.v1, .v8)⟩) (.branch .v6 .v7
    (.branch .v7 .v8 (.branch .v5 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v3, .v6⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v7),
    (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v2), (.v5, .v0), (.v6,
    .v8), (.v6, .v0), (.v8, .v0)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v3, .v6⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single
    .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v7),
    (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v2), (.v5, .v0), (.v6,
    .v8), (.v6, .v0), (.v8, .v0)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2
    .v3 .v4 .v5 .v6))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v7), (.v5, .v8), (.v5, .v2),
    (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v4, .v6), (.v4, .v1), (.v0,
    .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2,
    .v2, .v2⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7),
    (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v6, .v7), (.v6, .v1), (.v6, .v3), (.v6, .v0), (.v7,
    .v1), (.v7, .v5), (.v7, .v0), (.v4, .v3), (.v1, .v8), (.v5, .v0)⟩) (.kempe6 .v2 .v6
    .v7 ⟨.v4, .v4, .v2, .v4, .v4, .v4, .v6, .v7, .v4⟩ ⟨(.single .v0), (.single .v4),
    (.single .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v4), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v4,
    .v5), (.v4, .v3), (.v4, .v1), (.v4, .v2), (.v5, .v3), (.v5, .v7), (.v5, .v2), (.v6, .v1),
    (.v3, .v2), (.v1, .v8)⟩))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7 .v8 (.branch
    .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4,
    .v6, .v3, .v6⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v0)
    .v0 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4),
    (.v3, .v6), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4,
    .v2), (.v6, .v0), (.v6, .v1), (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩)) (.degLt4
    .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1 .v4 .v6
    .v7 .v8)))))) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single
    .v8), (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v0)
    .v0 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v7), (.v4, .v8),
    (.v4, .v2), (.v4, .v1), (.v4, .v7), (.v8, .v2), (.v8, .v1), (.v8, .v0), (.v5, .v6), (.v5,
    .v0), (.v1, .v7)⟩) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2,
    .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v4), (.single .v7), (.add (.single
    .v3) .v3 .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2,
    .v4), (.v2, .v7), (.v2, .v3), (.v2, .v6), (.v2, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v1),
    (.v4, .v8), (.v7, .v5), (.v7, .v1), (.v7, .v0), (.v3, .v6), (.v5, .v0), (.v1, .v8)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩
    ⟨(.single .v2), (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single
    .v1) .v1 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v2, .v4), (.v2, .v8), (.v2, .v3),
    (.v2, .v6), (.v2, .v7), (.v4, .v8), (.v4, .v3), (.v4, .v1), (.v4, .v7), (.v8, .v5), (.v8,
    .v1), (.v8, .v0), (.v3, .v6), (.v5, .v0), (.v1, .v7)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7
    .v8)))) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.single .v1) .v1 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v8), (.v5, .v7), (.v5, .v2), (.v5, .v6),
    (.v5, .v0), (.v7, .v4), (.v7, .v1), (.v7, .v0), (.v4, .v1), (.v2, .v8), (.v1, .v8)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single
    .v1) .v1 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2),
    (.v3, .v6), (.v3, .v7), (.v5, .v8), (.v5, .v2), (.v5, .v6), (.v5, .v0), (.v8, .v2), (.v8,
    .v1), (.v8, .v0), (.v4, .v1), (.v4, .v7), (.v1, .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0
    .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single
    .v6), (.single .v7), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7), (.v2, .v3), (.v2, .v5), (.v2, .v8),
    (.v6, .v7), (.v6, .v3), (.v6, .v0), (.v6, .v1), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v3,
    .v5), (.v4, .v1), (.v0, .v8)⟩) (.kempe6 .v2 .v6 .v7 ⟨.v5, .v5, .v2, .v5, .v5, .v5,
    .v6, .v7, .v5⟩ ⟨(.single .v1), (.single .v4), (.single .v5), (.add (.single .v3)
    .v3 .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4),
    (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v4, .v5), (.v4, .v3), (.v4, .v7), (.v4,
    .v2), (.v5, .v3), (.v5, .v0), (.v5, .v2), (.v6, .v0), (.v3, .v2), (.v0, .v8)⟩)))) (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2,
    .v2⟩ ⟨(.single .v2), (.single .v5), (.single .v7), (.add (.single .v3) .v3 .v4),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v5), (.v2, .v7),
    (.v2, .v3), (.v2, .v6), (.v2, .v8), (.v5, .v7), (.v5, .v3), (.v5, .v0), (.v5, .v8), (.v7,
    .v4), (.v7, .v0), (.v7, .v1), (.v3, .v6), (.v4, .v1), (.v0, .v8)⟩) (.branch .v6 .v7
    (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2),
    (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v3) .v3 .v5),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7), (.v2, .v4), (.v2, .v3), (.v2,
    .v8), (.v6, .v7), (.v6, .v1), (.v6, .v3), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0),
    (.v4, .v3), (.v1, .v8), (.v5, .v0)⟩) (.kempe6 .v2 .v6 .v7 ⟨.v0, .v0, .v2, .v0, .v0,
    .v0, .v6, .v7, .v0⟩ ⟨(.single .v0), (.single .v1), (.single .v4), (.add (.single
    .v3) .v3 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0,
    .v1), (.v0, .v4), (.v0, .v3), (.v0, .v5), (.v0, .v8), (.v1, .v4), (.v1, .v6), (.v1, .v7),
    (.v1, .v8), (.v4, .v3), (.v4, .v7), (.v4, .v2), (.v3, .v5), (.v3, .v2), (.v5, .v2)⟩)))
    (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2,
    .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single .v3)
    .v3 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v6),
    (.v2, .v7), (.v2, .v3), (.v2, .v5), (.v2, .v8), (.v6, .v7), (.v6, .v3), (.v6, .v0), (.v6,
    .v1), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v3, .v5), (.v4, .v1), (.v0, .v8)⟩) (.kempe6
    .v2 .v6 .v7 ⟨.v5, .v5, .v2, .v5, .v5, .v5, .v6, .v7, .v5⟩ ⟨(.single .v1), (.single
    .v4), (.single .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v0) .v0 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8),
    (.v4, .v5), (.v4, .v3), (.v4, .v7), (.v4, .v2), (.v5, .v3), (.v5, .v0), (.v5, .v2), (.v6,
    .v0), (.v3, .v2), (.v0, .v8)⟩)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))) (.branch .v4
    .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2,
    .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v5), (.single .v6), (.add (.single
    .v3) .v3 .v4), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2,
    .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v5, .v6), (.v5, .v3), (.v5, .v7),
    (.v5, .v0), (.v6, .v3), (.v6, .v1), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩)
    (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5
    .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v3, .v6⟩ ⟨(.single
    .v3), (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v4), (.add (.single .v0)
    .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v4), (.v3,
    .v7), (.v3, .v2), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v2), (.v6, .v1), (.v6, .v0),
    (.v6, .v8), (.v1, .v7), (.v1, .v8), (.v0, .v8)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6
    .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v3, .v6⟩ ⟨(.single
    .v3), (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v4), (.add (.single .v0)
    .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v4), (.v3,
    .v7), (.v3, .v2), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v2), (.v6, .v1), (.v6, .v0),
    (.v6, .v8), (.v1, .v7), (.v1, .v8), (.v0, .v8)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8))
    (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v5),
    (.single .v8), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v7)⟩ ⟨(.v2, .v5), (.v2, .v8), (.v2, .v3), (.v2, .v6), (.v2, .v7), (.v5,
    .v8), (.v5, .v3), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v3, .v6),
    (.v4, .v1), (.v0, .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3,
    .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2,
    .v6), (.v2, .v7), (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v6, .v7), (.v6, .v1), (.v6, .v3),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v3), (.v1, .v8), (.v5, .v0)⟩)
    (.kempe6 .v2 .v6 .v7 ⟨.v4, .v4, .v2, .v4, .v4, .v4, .v6, .v7, .v4⟩ ⟨(.single .v0),
    (.single .v4), (.single .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v4), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0,
    .v8), (.v4, .v5), (.v4, .v3), (.v4, .v1), (.v4, .v2), (.v5, .v3), (.v5, .v7), (.v5, .v2),
    (.v6, .v1), (.v3, .v2), (.v1, .v8)⟩))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7
    .v8 (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v4, .v4, .v6, .v3, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add
    (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v3, .v6), (.v3, .v7), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v6, .v7), (.v6, .v1),
    (.v6, .v0), (.v6, .v8), (.v7, .v1), (.v7, .v0), (.v7, .v8), (.v4, .v5), (.v1, .v8), (.v0,
    .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4
    .v5 .v1 .v4 .v6 .v7 .v8)))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7
    (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v4),
    (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v1), (.v6, .v5), (.v6, .v0), (.v8, .v1), (.v8,
    .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩) (.branch .v4 .v5 (.clique4 .v2
    .v3 .v4 .v5) (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8),
    (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v6, .v5), (.v6, .v0), (.v6, .v1), (.v5,
    .v0), (.v2, .v8), (.v0, .v8)⟩) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add
    (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v8), (.v4, .v7), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v7, .v5), (.v7, .v0), (.v7, .v1), (.v5, .v0), (.v2, .v8), (.v0,
    .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2,
    .v2, .v2⟩ ⟨(.single .v2), (.single .v4), (.single .v7), (.add (.single .v3) .v3 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v4), (.v2, .v7),
    (.v2, .v3), (.v2, .v6), (.v2, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v6), (.v4, .v1), (.v7,
    .v3), (.v7, .v0), (.v7, .v1), (.v5, .v0), (.v5, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1
    .v4 .v6 .v7 .v8)))) (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3,
    .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v7),
    (.v4, .v1), (.v6, .v5), (.v6, .v0), (.v6, .v1), (.v5, .v0), (.v2, .v8), (.v0, .v8)⟩)
    (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v5), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v3, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v7, .v5), (.v7,
    .v0), (.v7, .v1), (.v5, .v0), (.v2, .v8), (.v0, .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0
    .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single
    .v4), (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v4), (.v2, .v7), (.v2, .v3), (.v2, .v6), (.v2, .v8),
    (.v4, .v7), (.v4, .v3), (.v4, .v6), (.v4, .v1), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v5,
    .v0), (.v5, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))) (.branch .v4 .v8
    (.branch .v5 .v6 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩
    ⟨(.single .v2), (.single .v4), (.single .v6), (.add (.single .v3) .v3 .v5), (.add (.single
    .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v4), (.v2, .v6), (.v2, .v3),
    (.v2, .v7), (.v2, .v8), (.v4, .v6), (.v4, .v3), (.v4, .v1), (.v4, .v8), (.v6, .v5), (.v6,
    .v1), (.v6, .v0), (.v3, .v7), (.v5, .v0), (.v1, .v8)⟩) (.branch .v5 .v7 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v7),
    (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v5,
    .v0), (.v5, .v7), (.v0, .v7)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2,
    .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v4), (.single .v8), (.add
    (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v2, .v4), (.v2, .v8), (.v2, .v3), (.v2, .v6), (.v2, .v7), (.v4, .v8), (.v4, .v3),
    (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v5, .v0), (.v3, .v7), (.v0,
    .v7)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8),
    (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v4), (.v6, .v1), (.v6, .v0), (.v4,
    .v1), (.v2, .v8), (.v1, .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2,
    .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v5), (.single .v6), (.add
    (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v7), (.v2, .v8), (.v5, .v6), (.v5, .v3),
    (.v5, .v0), (.v5, .v8), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v3, .v7), (.v4, .v1), (.v0,
    .v8)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2,
    .v2, .v2⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7),
    (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v6, .v7), (.v6, .v1), (.v6, .v5), (.v6, .v0), (.v7,
    .v1), (.v7, .v3), (.v7, .v0), (.v4, .v3), (.v1, .v8), (.v5, .v0)⟩) (.kempe6 .v2 .v6
    .v7 ⟨.v0, .v0, .v2, .v0, .v0, .v0, .v6, .v7, .v0⟩ ⟨(.single .v0), (.single .v1),
    (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v3) .v3 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v5), (.v0, .v3), (.v0, .v8), (.v1,
    .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v3), (.v4, .v2), (.v5, .v3),
    (.v5, .v2), (.v3, .v2)⟩)))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single
    .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1)
    .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v7), (.v5, .v8),
    (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v4, .v6), (.v4,
    .v1), (.v0, .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2,
    .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single
    .v3) .v3 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2,
    .v6), (.v2, .v7), (.v2, .v3), (.v2, .v5), (.v2, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v0),
    (.v6, .v1), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v3, .v5), (.v4, .v1), (.v0, .v8)⟩)
    (.kempe6 .v2 .v6 .v7 ⟨.v5, .v5, .v2, .v5, .v5, .v5, .v6, .v7, .v5⟩ ⟨(.single .v1),
    (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v3) .v3 .v7),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1,
    .v8), (.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4, .v2), (.v5, .v0), (.v5, .v3), (.v5, .v2),
    (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩))) (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6 .v0
    .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single
    .v6), (.single .v7), (.add (.single .v3) .v3 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7), (.v2, .v3), (.v2, .v5), (.v2, .v8),
    (.v6, .v7), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v3,
    .v5), (.v4, .v1), (.v0, .v8)⟩) (.kempe6 .v2 .v6 .v7 ⟨.v5, .v5, .v2, .v5, .v5, .v5,
    .v6, .v7, .v5⟩ ⟨(.single .v1), (.single .v4), (.single .v5), (.add (.single .v0)
    .v0 .v6), (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v4),
    (.v1, .v5), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v4, .v5), (.v4, .v6), (.v4, .v3), (.v4,
    .v2), (.v5, .v0), (.v5, .v3), (.v5, .v2), (.v0, .v7), (.v0, .v8), (.v3, .v2)⟩)) (.degLt4
    .v5 .v1 .v4 .v6 .v7 .v8)))))) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v6), (.add
    (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v7),
    (.v4, .v8), (.v4, .v2), (.v4, .v1), (.v4, .v7), (.v8, .v2), (.v8, .v1), (.v8, .v0), (.v5,
    .v6), (.v5, .v0), (.v1, .v7)⟩) (.branch .v6 .v7 (.branch .v6 .v8 (.branch .v5 .v7 (.branch
    .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v1)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v7),
    (.v4, .v2), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v7, .v8), (.v7, .v0), (.v8,
    .v0)⟩)) (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v1)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v7),
    (.v4, .v2), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v7, .v8), (.v7, .v0), (.v8,
    .v0)⟩))) (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single
    .v4), (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2),
    (.v4, .v7), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v7, .v0), (.v7, .v1), (.v7, .v8), (.v0,
    .v6), (.v0, .v8), (.v1, .v8)⟩)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))) (.degLt4 .v6 .v2
    .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7))) (.branch .v5 .v6 (.branch .v5 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v6),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3,
    .v8), (.v5, .v7), (.v5, .v2), (.v5, .v6), (.v5, .v0), (.v7, .v4), (.v7, .v1), (.v7, .v0),
    (.v4, .v1), (.v2, .v8), (.v1, .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v6), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v7), (.v5, .v8), (.v5, .v2),
    (.v5, .v6), (.v5, .v0), (.v8, .v2), (.v8, .v1), (.v8, .v0), (.v4, .v1), (.v4, .v7), (.v1,
    .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2,
    .v2, .v2⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7),
    (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v6, .v7), (.v6, .v1), (.v6, .v5), (.v6, .v0), (.v7,
    .v1), (.v7, .v3), (.v7, .v0), (.v4, .v3), (.v1, .v8), (.v5, .v0)⟩) (.kempe6 .v2 .v6
    .v7 ⟨.v4, .v4, .v2, .v4, .v4, .v4, .v6, .v7, .v4⟩ ⟨(.single .v0), (.single .v4),
    (.single .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v3) .v3 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v4), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v4,
    .v5), (.v4, .v1), (.v4, .v3), (.v4, .v2), (.v5, .v6), (.v5, .v3), (.v5, .v2), (.v1, .v7),
    (.v1, .v8), (.v3, .v2)⟩)))) (.branch .v6 .v7 (.branch .v6 .v8 (.branch .v5 .v7 (.branch
    .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v1)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v7),
    (.v4, .v2), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v7, .v8), (.v7, .v0), (.v8,
    .v0)⟩)) (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v1)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v7),
    (.v4, .v2), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v7, .v8), (.v7, .v0), (.v8,
    .v0)⟩))) (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single
    .v4), (.single .v7), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v5), (.v3, .v6), (.v3, .v2),
    (.v4, .v7), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v7, .v0), (.v7, .v1), (.v7, .v8), (.v0,
    .v6), (.v0, .v8), (.v1, .v8)⟩)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))) (.degLt4 .v6 .v2
    .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7)))) (.branch .v4 .v8 (.branch .v5
    .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2,
    .v2⟩ ⟨(.single .v2), (.single .v5), (.single .v7), (.add (.single .v3) .v3 .v4),
    (.add (.single .v1) .v1 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v5), (.v2, .v7),
    (.v2, .v3), (.v2, .v6), (.v2, .v8), (.v5, .v7), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v7,
    .v3), (.v7, .v1), (.v7, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩) (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2),
    (.single .v5), (.single .v8), (.add (.single .v3) .v3 .v4), (.add (.single .v1) .v1 .v6),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v2, .v5), (.v2, .v8), (.v2, .v3), (.v2, .v6), (.v2,
    .v7), (.v5, .v8), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v8, .v4), (.v8, .v1), (.v8, .v0),
    (.v4, .v1), (.v3, .v7), (.v1, .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v3 ⟨.v0,
    .v1, .v2, .v3, .v2, .v2, .v2, .v2, .v2⟩ ⟨(.single .v2), (.single .v6), (.single .v7),
    (.add (.single .v1) .v1 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v2, .v6), (.v2, .v7), (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v6, .v7), (.v6, .v1),
    (.v6, .v5), (.v6, .v0), (.v7, .v1), (.v7, .v3), (.v7, .v0), (.v4, .v3), (.v1, .v8), (.v5,
    .v0)⟩) (.kempe6 .v2 .v6 .v7 ⟨.v4, .v4, .v2, .v4, .v4, .v4, .v6, .v7, .v4⟩ ⟨(.single
    .v0), (.single .v4), (.single .v5), (.add (.single .v1) .v1 .v6), (.add (.single .v3)
    .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v4), (.v0, .v5), (.v0, .v6), (.v0,
    .v7), (.v0, .v8), (.v4, .v5), (.v4, .v1), (.v4, .v3), (.v4, .v2), (.v5, .v6), (.v5, .v3),
    (.v5, .v2), (.v1, .v7), (.v1, .v8), (.v3, .v2)⟩)))) (.branch .v6 .v7 (.branch .v6 .v8
    (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single
    .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v5, .v2), (.v7, .v1), (.v7, .v0), (.v7, .v8), (.v1,
    .v6), (.v1, .v8), (.v0, .v8)⟩)) (.branch .v7 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single .v3), (.single
    .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v5, .v2), (.v7, .v1), (.v7, .v0), (.v7, .v8), (.v1,
    .v6), (.v1, .v8), (.v0, .v8)⟩))) (.branch .v5 .v8 (.branch .v7 .v8 (.clique4 .v0 .v6
    .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v3, .v7, .v7⟩ ⟨(.single
    .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v0)
    .v0 .v5), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v4), (.v3,
    .v5), (.v3, .v2), (.v6, .v7), (.v6, .v1), (.v6, .v0), (.v6, .v8), (.v7, .v1), (.v7, .v0),
    (.v7, .v8), (.v4, .v5), (.v1, .v8), (.v0, .v8)⟩)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))
    (.degLt4 .v6 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v2 .v3 .v4 .v5 .v7))) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8)))))) (.branch .v3 .v8 (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch
    .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3,
    .v8), (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v6, .v5), (.v6, .v0), (.v6, .v1),
    (.v5, .v0), (.v2, .v8), (.v0, .v8)⟩) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v8), (.v4, .v7), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v7, .v5), (.v7, .v0), (.v7, .v1), (.v5, .v0), (.v2, .v8), (.v0,
    .v8)⟩) (.branch .v5 .v8 (.clique4 .v2 .v3 .v5 .v8) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))))
    (.branch .v4 .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8),
    (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v4), (.v6, .v1), (.v6, .v0), (.v4,
    .v1), (.v2, .v8), (.v1, .v8)⟩) (.kempe6 .v4 .v5 .v7 ⟨.v6, .v6, .v6, .v6, .v4, .v5,
    .v6, .v7, .v6⟩ ⟨(.single .v2), (.single .v3), (.single .v6), (.single .v8), (.add
    (.single .v1) .v1 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v2, .v3),
    (.v2, .v6), (.v2, .v8), (.v2, .v4), (.v2, .v5), (.v3, .v6), (.v3, .v8), (.v3, .v4), (.v3,
    .v5), (.v6, .v8), (.v6, .v1), (.v6, .v0), (.v8, .v1), (.v8, .v0), (.v1, .v7)⟩)) (.branch
    .v5 .v7 (.branch .v5 .v8 (.clique4 .v2 .v3 .v5 .v8) (.kempe6 .v4 .v5 .v8 ⟨.v6, .v6,
    .v6, .v6, .v4, .v5, .v6, .v6, .v8⟩ ⟨(.single .v2), (.single .v3), (.single .v6),
    (.add (.single .v1) .v1 .v4), (.add (.single .v5) .v5 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v2, .v3), (.v2, .v6), (.v2, .v4), (.v2, .v5), (.v2, .v8), (.v3, .v6), (.v3, .v4),
    (.v3, .v5), (.v3, .v8), (.v6, .v1), (.v6, .v7), (.v6, .v0), (.v1, .v7), (.v1, .v8), (.v5,
    .v0)⟩)) (.kempe6 .v4 .v5 .v7 ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6, .v7, .v6⟩ ⟨(.single
    .v2), (.single .v3), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v2, .v3), (.v2, .v6), (.v2, .v8), (.v2,
    .v4), (.v2, .v5), (.v3, .v6), (.v3, .v8), (.v3, .v4), (.v3, .v5), (.v6, .v8), (.v6, .v1),
    (.v6, .v0), (.v8, .v1), (.v8, .v0), (.v1, .v7)⟩))))) (.branch .v4 .v7 (.branch .v4
    .v8 (.clique4 .v2 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single
    .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v6), (.add (.single .v0)
    .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v8), (.v5, .v7),
    (.v5, .v2), (.v5, .v6), (.v5, .v0), (.v7, .v4), (.v7, .v1), (.v7, .v0), (.v4, .v1), (.v2,
    .v8), (.v1, .v8)⟩) (.branch .v5 .v8 (.clique4 .v2 .v3 .v5 .v8) (.kempe6 .v4 .v5 .v8
    ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6, .v6, .v8⟩ ⟨(.single .v2), (.single .v3), (.single
    .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v4) .v4 .v7), (.add (.single .v1)
    .v1 .v8)⟩ ⟨(.v2, .v3), (.v2, .v6), (.v2, .v5), (.v2, .v4), (.v2, .v8), (.v3, .v6),
    (.v3, .v5), (.v3, .v4), (.v3, .v8), (.v6, .v0), (.v6, .v7), (.v6, .v1), (.v0, .v7), (.v0,
    .v8), (.v4, .v1)⟩))) (.kempe6 .v4 .v5 .v6 ⟨.v7, .v7, .v7, .v7, .v4, .v5, .v6, .v7,
    .v7⟩ ⟨(.single .v2), (.single .v3), (.single .v7), (.single .v8), (.add (.single
    .v1) .v1 .v4), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v2, .v3), (.v2, .v7),
    (.v2, .v8), (.v2, .v4), (.v2, .v5), (.v3, .v7), (.v3, .v8), (.v3, .v4), (.v3, .v5), (.v7,
    .v8), (.v7, .v1), (.v7, .v0), (.v8, .v1), (.v8, .v0), (.v1, .v6)⟩))) (.branch .v4 .v8
    (.clique4 .v2 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.degLt4 .v3 .v0 .v1
    .v6 .v7 .v8)))) (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single
    .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0)
    .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v7), (.v6, .v8),
    (.v6, .v1), (.v6, .v5), (.v6, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1,
    .v7), (.v5, .v0)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v2), (.single .v4), (.single .v6), (.add (.single
    .v0) .v0 .v5), (.add (.single .v3) .v3 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2,
    .v4), (.v2, .v6), (.v2, .v5), (.v2, .v3), (.v2, .v8), (.v4, .v6), (.v4, .v5), (.v4, .v3),
    (.v4, .v1), (.v6, .v0), (.v6, .v3), (.v6, .v1), (.v0, .v7), (.v0, .v8), (.v7, .v1)⟩)
    (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v6), (.add (.single .v1) .v1
    .v7), (.add (.add (.single .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3,
    .v6), (.v3, .v7), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v6),
    (.v5, .v7), (.v5, .v0), (.v6, .v1), (.v6, .v0), (.v1, .v8)⟩) (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v6), (.add (.add (.single
    .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v2),
    (.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v6), (.v5, .v0), (.v7,
    .v1), (.v7, .v0), (.v1, .v8)⟩) (.branch .v4 .v8 (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single .v6), (.single
    .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0)
    .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v7), (.v6, .v8),
    (.v6, .v1), (.v6, .v5), (.v6, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1,
    .v7), (.v5, .v0)⟩) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8,
    .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single .v7), (.single .v8), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6)⟩ ⟨(.v3,
    .v7), (.v3, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v6), (.v7, .v8), (.v7, .v1), (.v7, .v5),
    (.v7, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v6), (.v5, .v0)⟩)
    (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single
    .v3), (.single .v7), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2)
    .v2 .v5), (.add (.single .v0) .v0 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v4), (.v3,
    .v2), (.v3, .v6), (.v7, .v8), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v8, .v1), (.v8, .v2),
    (.v8, .v0), (.v4, .v2), (.v1, .v6), (.v5, .v0)⟩) (.degLt4 .v3 .v0 .v1 .v5 .v7 .v8)))
    (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6,
    .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single .v1)
    .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6),
    (.v3, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v1), (.v6, .v5), (.v6,
    .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4
    .v3 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v1 .v5 .v6 .v7)))) (.branch .v3 .v5 (.branch
    .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6,
    .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v0),
    (.v6, .v1), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0, .v7)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v2), (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v4), (.add (.single
    .v3) .v3 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v5), (.v2, .v6), (.v2, .v4),
    (.v2, .v3), (.v2, .v8), (.v5, .v6), (.v5, .v4), (.v5, .v3), (.v5, .v0), (.v6, .v1), (.v6,
    .v3), (.v6, .v0), (.v1, .v7), (.v1, .v8), (.v7, .v0)⟩) (.branch .v4 .v6 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single
    .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v7),
    (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2,
    .v5), (.v4, .v1), (.v0, .v7)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single .v7), (.single .v8), (.add
    (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v6)⟩
    ⟨(.v3, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v6), (.v7, .v8), (.v7, .v4),
    (.v7, .v0), (.v7, .v1), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0,
    .v6)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v7), (.single
    .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1)
    .v1 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v6), (.v7, .v8),
    (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4,
    .v1), (.v0, .v6)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v7 .v8))) (.branch .v3 .v7 (.branch .v3
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0)
    .v0 .v5), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3,
    .v5), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v0), (.v6, .v1), (.v8, .v2), (.v8, .v0),
    (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0, .v7)⟩) (.degLt4 .v3 .v0 .v1 .v4 .v6 .v8))
    (.degLt4 .v3 .v0 .v1 .v4 .v6 .v7))) (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v3 ⟨.v0, .v1, .v6, .v3, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v2), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single
    .v0) .v0 .v5), (.add (.single .v3) .v3 .v7)⟩ ⟨(.v2, .v6), (.v2, .v8), (.v2, .v4),
    (.v2, .v5), (.v2, .v3), (.v6, .v8), (.v6, .v1), (.v6, .v0), (.v6, .v3), (.v8, .v1), (.v8,
    .v0), (.v8, .v3), (.v4, .v5), (.v1, .v7), (.v0, .v7)⟩) (.branch .v4 .v6 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v8),
    (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v4), (.v6, .v1), (.v6, .v0), (.v4,
    .v1), (.v2, .v8), (.v1, .v8)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add
    (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v8), (.v5, .v7), (.v5, .v2),
    (.v5, .v6), (.v5, .v0), (.v7, .v4), (.v7, .v1), (.v7, .v0), (.v4, .v1), (.v2, .v8), (.v1,
    .v8)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v8)) (.degLt4
    .v3 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v3 .v0 .v1 .v4 .v5 .v6))))
  | 22 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single
    .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5),
    (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6,
    .v7), (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2),
    (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0,
    .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch
    .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.branch .v4
    .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3,
    .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6, .v7),
    (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4,
    .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7),
    (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v1), (.v4, .v5), (.v4, .v7), (.v4, .v6),
    (.v4, .v1), (.v5, .v7), (.v5, .v0), (.v5, .v8), (.v7, .v0), (.v7, .v1), (.v0, .v8)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v4 .v6 .v7 ⟨.v5, .v5, .v5, .v5,
    .v4, .v5, .v6, .v7, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v5), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v5), (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3, .v5), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩)))
    (.branch .v5 .v8 (.kempe6 .v4 .v5 .v7 ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6, .v7, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v7), (.add (.single .v5) .v5 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v5), (.v6, .v2), (.v6,
    .v0), (.v6, .v5), (.v2, .v7), (.v2, .v8), (.v0, .v5)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7
    .v8))) (.indep4 .v1 .v2 .v5 .v6)) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch .v3
    .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6,
    .v0), (.v6, .v7), (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3,
    .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8),
    (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1
    .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single
    .v5), (.single .v8), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v8), (.v3, .v6), (.v3, .v1), (.v4, .v5), (.v4, .v8), (.v4, .v6),
    (.v4, .v1), (.v5, .v8), (.v5, .v0), (.v5, .v7), (.v8, .v0), (.v8, .v1), (.v0, .v7)⟩)
    (.kempe6 .v4 .v5 .v8 ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6, .v6, .v8⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4), (.v1, .v7), (.v1,
    .v8), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v3, .v8), (.v6, .v2), (.v6, .v5), (.v6, .v0),
    (.v2, .v7), (.v2, .v8), (.v5, .v0)⟩)) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6
    .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v4 .v6 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v0,
    .v6, .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v3), (.single .v8), (.add
    (.single .v2) .v2 .v4), (.add (.add (.single .v5) .v5 .v6) .v6 .v7)⟩ ⟨(.v0, .v1),
    (.v0, .v3), (.v0, .v8), (.v0, .v2), (.v0, .v5), (.v1, .v3), (.v1, .v8), (.v1, .v4), (.v1,
    .v7), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v8, .v2), (.v8, .v5), (.v2, .v7)⟩)) (.branch
    .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v2 .v4 .v7 .v8))) (.degLt4 .v5 .v1
    .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4
    .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5),
    (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6, .v7), (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1,
    .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5,
    .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v7
    (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4,
    .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7),
    (.v0, .v8), (.v1, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8
    (.branch .v7 .v8 (.clique4 .v1 .v4 .v7 .v8) (.kempe6 .v3 .v7 .v8 ⟨.v0, .v0, .v0, .v3,
    .v0, .v0, .v0, .v7, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v3), (.add (.add (.single .v5) .v5 .v6) .v6 .v8)⟩ ⟨(.v0,
    .v1), (.v0, .v4), (.v0, .v7), (.v0, .v2), (.v0, .v5), (.v1, .v4), (.v1, .v7), (.v1, .v3),
    (.v1, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v7, .v2), (.v7, .v5), (.v2, .v8)⟩))
    (.degLt4 .v6 .v1 .v2 .v4 .v7 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8
    (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.clique4 .v1 .v4 .v7 .v8) (.kempe6 .v3 .v7
    .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v0, .v0, .v7, .v8⟩ ⟨(.single .v0), (.single .v1),
    (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.add (.single .v5)
    .v5 .v6) .v5 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v7), (.v0, .v2), (.v0, .v5), (.v1,
    .v4), (.v1, .v7), (.v1, .v3), (.v1, .v8), (.v4, .v7), (.v4, .v2), (.v4, .v8), (.v7, .v2),
    (.v7, .v6), (.v2, .v8)⟩))) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6
    .v1 .v2 .v4 .v7 .v8))) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6),
    (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1,
    .v8)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6, .v6, .v8⟩ ⟨(.single
    .v1), (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v3)
    .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v6), (.v1, .v7), (.v1, .v4), (.v1,
    .v3), (.v1, .v8), (.v6, .v7), (.v6, .v2), (.v6, .v3), (.v6, .v0), (.v7, .v2), (.v7, .v5),
    (.v7, .v0), (.v2, .v3), (.v2, .v8), (.v5, .v0)⟩)) (.branch .v5 .v8 (.branch .v6 .v7
    (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v4 .v6 .v8 ⟨.v0, .v0, .v0, .v0,
    .v4, .v0, .v6, .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v3), (.add (.single
    .v2) .v2 .v4), (.add (.single .v6) .v6 .v7), (.add (.single .v5) .v5 .v8)⟩ ⟨(.v0,
    .v1), (.v0, .v3), (.v0, .v2), (.v0, .v6), (.v0, .v5), (.v1, .v3), (.v1, .v4), (.v1, .v7),
    (.v1, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v5), (.v2, .v7), (.v2, .v8), (.v6, .v5)⟩))
    (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v2 .v4 .v7 .v8))) (.degLt4
    .v5 .v1 .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))) (.branch .v4 .v8 (.branch .v5
    .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4,
    .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1),
    (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.kempe6 .v4 .v6 .v7 ⟨.v0,
    .v0, .v0, .v0, .v4, .v0, .v6, .v7, .v0⟩ ⟨(.single .v0), (.single .v1), (.single .v3),
    (.add (.single .v2) .v2 .v4), (.add (.single .v5) .v5 .v7), (.add (.single .v6) .v6 .v8)⟩
    ⟨(.v0, .v1), (.v0, .v3), (.v0, .v2), (.v0, .v5), (.v0, .v6), (.v1, .v3), (.v1, .v4),
    (.v1, .v7), (.v1, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v6), (.v2, .v7), (.v2, .v8), (.v5,
    .v6)⟩) (.degLt4 .v6 .v1 .v2 .v4 .v7 .v8)))) (.branch .v5 .v8 (.kempe6 .v4 .v5 .v7 ⟨.v6,
    .v6, .v6, .v6, .v4, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v6, .v8), (.v6, .v2),
    (.v6, .v3), (.v6, .v0), (.v8, .v2), (.v8, .v5), (.v8, .v0), (.v2, .v3), (.v2, .v7), (.v5,
    .v0)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6)) (.degLt4 .v4
    .v0 .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single
    .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v1), (.v3, .v2),
    (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6, .v7), (.v6, .v8), (.v0,
    .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6 (.branch .v4 .v7 (.clique4 .v1 .v3
    .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7
    (.branch .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩
    ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single
    .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5),
    (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4,
    .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v0,
    .v0, .v0, .v0, .v4, .v5, .v0, .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v3),
    (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v4) .v4 .v6) .v6 .v5)⟩
    ⟨(.v0, .v1), (.v0, .v3), (.v0, .v7), (.v0, .v2), (.v0, .v5), (.v1, .v3), (.v1, .v7),
    (.v1, .v8), (.v1, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v4), (.v7, .v2), (.v7, .v5), (.v2,
    .v4)⟩)) (.kempe6 .v4 .v5 .v7 ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6, .v7, .v6⟩ ⟨(.single
    .v1), (.single .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add
    (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7),
    (.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v2), (.v6, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v7)⟩)) (.indep4 .v1 .v2 .v5 .v6)))) (.branch .v5 .v6 (.branch
    .v6 .v7 (.branch .v6 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v4, .v1, .v2, .v4, .v4, .v5, .v4, .v4,
    .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v6), (.single .v7), (.add (.single
    .v3) .v3 .v5), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v4), (.v0, .v6), (.v0, .v7),
    (.v0, .v5), (.v0, .v8), (.v4, .v6), (.v4, .v7), (.v4, .v3), (.v4, .v1), (.v6, .v7), (.v6,
    .v5), (.v6, .v8), (.v7, .v3), (.v7, .v1), (.v3, .v1)⟩) (.degLt4 .v6 .v1 .v2 .v3 .v4
    .v8)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v5)))) (.branch
    .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3,
    .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6, .v7),
    (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6 (.branch .v4 .v7
    (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch
    .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single
    .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0,
    .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1),
    (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5
    .v6 .v7) (.branch .v6 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0,
    .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4),
    (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4,
    .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v6, .v8), (.v1, .v8)⟩) (.degLt4 .v6 .v1
    .v2 .v3 .v7 .v8)))) (.kempe6 .v4 .v5 .v7 ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6, .v7, .v6⟩
    ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2
    .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1,
    .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6),
    (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩)) (.indep4 .v1 .v2 .v5
    .v6)) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0,
    .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5),
    (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1,
    .v8)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0, .v0, .v8⟩ ⟨(.single
    .v0), (.single .v1), (.single .v3), (.single .v7), (.add (.single .v2) .v2 .v8), (.add
    (.add (.single .v4) .v4 .v6) .v6 .v5)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v7), (.v0,
    .v2), (.v0, .v5), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v1, .v4), (.v3, .v7), (.v3, .v2),
    (.v3, .v4), (.v7, .v2), (.v7, .v5), (.v2, .v4)⟩)) (.branch .v5 .v8 (.kempe6 .v4 .v5
    .v7 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0, .v7, .v0⟩ ⟨(.single .v0), (.single .v1),
    (.single .v3), (.add (.single .v4) .v4 .v6), (.add (.single .v2) .v2 .v7), (.add (.single
    .v5) .v5 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v6), (.v0, .v2), (.v0, .v5), (.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v5), (.v4, .v2),
    (.v6, .v5), (.v2, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))))
    (.branch .v5 .v6 (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v4, .v1,
    .v2, .v4, .v4, .v5, .v4, .v4, .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v6),
    (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0,
    .v4), (.v0, .v6), (.v0, .v7), (.v0, .v5), (.v0, .v8), (.v4, .v6), (.v4, .v7), (.v4, .v3),
    (.v4, .v1), (.v6, .v7), (.v6, .v5), (.v6, .v8), (.v7, .v3), (.v7, .v1), (.v3, .v1)⟩)
    (.degLt4 .v6 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v6 .v1
    .v2 .v3 .v4 .v5))))) (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5),
    (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6, .v7), (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1,
    .v8)⟩) (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8)
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1,
    .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5),
    (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1,
    .v8)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0, .v0, .v8⟩ ⟨(.single
    .v0), (.single .v1), (.single .v3), (.add (.single .v4) .v4 .v6), (.add (.single .v5)
    .v5 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v6), (.v0,
    .v5), (.v0, .v2), (.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v4, .v7), (.v4, .v2), (.v7, .v2)⟩)) (.branch .v5 .v8 (.branch .v6 .v7
    (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0),
    (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0,
    .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2),
    (.v6, .v7), (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v3 .v6 .v7 ⟨.v5, .v5, .v5, .v3, .v5,
    .v5, .v6, .v7, .v5⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1,
    .v3), (.v1, .v4), (.v1, .v5), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v2),
    (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v6), (.v5, .v2), (.v5, .v0), (.v2, .v8)⟩))
    (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))) (.branch .v4 .v8 (.clique4
    .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2
    .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3),
    (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3,
    .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7),
    (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0,
    .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v3), (.add (.single .v4) .v4 .v6),
    (.add (.single .v5) .v5 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3),
    (.v0, .v6), (.v0, .v5), (.v0, .v2), (.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3,
    .v4), (.v3, .v5), (.v3, .v2), (.v6, .v5), (.v4, .v2), (.v7, .v2)⟩)) (.kempe6 .v4 .v5
    .v7 ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1), (.single .v3),
    (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3,
    .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v6, .v8), (.v6, .v2), (.v6, .v0), (.v8, .v2),
    (.v8, .v0), (.v2, .v7)⟩)) (.indep4 .v1 .v2 .v5 .v6)))) (.branch .v5 .v6 (.branch .v6
    .v7 (.branch .v6 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v4, .v1, .v2, .v4, .v4, .v5, .v4, .v4,
    .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v8), (.add (.add (.single .v2) .v2 .v3) .v3 .v5)⟩ ⟨(.v0, .v4), (.v0, .v6),
    (.v0, .v7), (.v0, .v8), (.v0, .v5), (.v4, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v6,
    .v7), (.v6, .v8), (.v6, .v5), (.v7, .v1), (.v7, .v2), (.v1, .v3)⟩) (.degLt4 .v6 .v1
    .v2 .v3 .v4 .v8)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v5))))
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single
    .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5),
    (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6,
    .v7), (.v6, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6 (.branch .v4
    .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1
    .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single
    .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8),
    (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5,
    .v7), (.v5, .v8), (.v1, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6
    .v3 .v6 .v7 ⟨.v0, .v0, .v0, .v3, .v0, .v0, .v6, .v7, .v0⟩ ⟨(.single .v0), (.single
    .v1), (.single .v4), (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single .v2)
    .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v7), (.v0, .v5), (.v0, .v2), (.v1, .v4),
    (.v1, .v7), (.v1, .v3), (.v1, .v8), (.v4, .v7), (.v4, .v3), (.v4, .v2), (.v7, .v5), (.v7,
    .v2), (.v3, .v2)⟩))) (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0,
    .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5),
    (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v6, .v7), (.v5, .v8), (.v1,
    .v8)⟩) (.kempe6 .v3 .v6 .v7 ⟨.v0, .v0, .v0, .v3, .v0, .v0, .v6, .v7, .v0⟩ ⟨(.single
    .v0), (.single .v1), (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v5), (.add
    (.single .v2) .v2 .v7)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v8), (.v0, .v5), (.v0, .v2),
    (.v1, .v4), (.v1, .v8), (.v1, .v3), (.v1, .v7), (.v4, .v8), (.v4, .v3), (.v4, .v2), (.v8,
    .v5), (.v8, .v2), (.v3, .v2)⟩)) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2
    .v5 .v6)) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0,
    .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5),
    (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1,
    .v8)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0, .v0, .v8⟩ ⟨(.single
    .v0), (.single .v1), (.single .v3), (.add (.single .v4) .v4 .v6), (.add (.single .v5)
    .v5 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v6), (.v0,
    .v5), (.v0, .v2), (.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v4, .v7), (.v4, .v2), (.v7, .v2)⟩)) (.branch .v5 .v8 (.branch .v6 .v7
    (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0),
    (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0,
    .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2),
    (.v6, .v7), (.v5, .v8), (.v1, .v8)⟩) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4
    .v6 .v1 .v2 .v3 .v7 .v8))) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6)))
    (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2
    .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3),
    (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3,
    .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7),
    (.v5, .v8), (.v1, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v3 .v6
    .v7 ⟨.v5, .v5, .v5, .v3, .v5, .v5, .v6, .v7, .v5⟩ ⟨(.single .v1), (.single .v4),
    (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.add (.single .v0)
    .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v8), (.v1, .v3), (.v1, .v7), (.v4,
    .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v8, .v2),
    (.v8, .v0), (.v2, .v7)⟩))) (.kempe6 .v4 .v5 .v7 ⟨.v6, .v6, .v6, .v6, .v4, .v5, .v6,
    .v7, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4),
    (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4,
    .v6), (.v4, .v2), (.v4, .v8), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩)) (.indep4 .v1 .v2
    .v5 .v6)) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0,
    .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4),
    (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5),
    (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1,
    .v8)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0, .v0, .v8⟩ ⟨(.single
    .v0), (.single .v1), (.single .v3), (.add (.single .v4) .v4 .v6), (.add (.single .v5)
    .v5 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v6), (.v0,
    .v5), (.v0, .v2), (.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v6, .v5), (.v4, .v2), (.v7, .v2)⟩)) (.branch .v5 .v8 (.kempe6 .v4 .v5
    .v7 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0, .v7, .v0⟩ ⟨(.single .v0), (.single .v1),
    (.single .v3), (.add (.single .v4) .v4 .v6), (.add (.single .v2) .v2 .v7), (.add (.single
    .v5) .v5 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v6), (.v0, .v2), (.v0, .v5), (.v1,
    .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v5), (.v4, .v2),
    (.v6, .v5), (.v2, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))))
    (.branch .v5 .v6 (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v4, .v1,
    .v2, .v4, .v4, .v5, .v4, .v4, .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v6),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v2) .v2 .v3) .v3 .v5)⟩
    ⟨(.v0, .v4), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v0, .v5), (.v4, .v6), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v6, .v7), (.v6, .v8), (.v6, .v5), (.v7, .v1), (.v7, .v2), (.v1,
    .v3)⟩) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7)) (.degLt4
    .v6 .v1 .v2 .v3 .v4 .v5))))))) (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.branch
    .v4 .v5 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5,
    .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v7
    (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6
    (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5,
    .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v5)
    .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3),
    (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3,
    .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1, .v8)⟩) (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v4 .v6 .v7 ⟨.v0, .v0, .v0, .v0, .v4, .v0,
    .v6, .v7, .v0⟩ ⟨(.single .v0), (.single .v1), (.single .v3), (.single .v7), (.add
    (.single .v4) .v4 .v5), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0,
    .v7), (.v0, .v5), (.v0, .v2), (.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3, .v7),
    (.v3, .v4), (.v3, .v2), (.v7, .v5), (.v7, .v2), (.v4, .v2)⟩))) (.branch .v5 .v8 (.branch
    .v6 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single
    .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0,
    .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1),
    (.v4, .v2), (.v6, .v7), (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v4 .v6 .v7 ⟨.v0, .v0,
    .v0, .v0, .v4, .v0, .v6, .v7, .v0⟩ ⟨(.single .v0), (.single .v1), (.single .v3),
    (.single .v8), (.add (.single .v4) .v4 .v5), (.add (.single .v2) .v2 .v7)⟩ ⟨(.v0,
    .v1), (.v0, .v3), (.v0, .v8), (.v0, .v5), (.v0, .v2), (.v1, .v3), (.v1, .v8), (.v1, .v4),
    (.v1, .v7), (.v3, .v8), (.v3, .v4), (.v3, .v2), (.v8, .v5), (.v8, .v2), (.v4, .v2)⟩))
    (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))))) (.branch .v5 .v6 (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v6 ⟨.v4, .v1, .v2, .v4, .v4, .v4, .v6, .v4,
    .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v3) .v3 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v4), (.v0, .v5), (.v0, .v7),
    (.v0, .v6), (.v0, .v8), (.v4, .v5), (.v4, .v7), (.v4, .v3), (.v4, .v1), (.v5, .v7), (.v5,
    .v6), (.v5, .v8), (.v7, .v3), (.v7, .v1), (.v3, .v1)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v4
    .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))) (.branch
    .v4 .v5 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5,
    .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v7
    (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch
    .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single
    .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0,
    .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1),
    (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v3 .v5 .v8 ⟨.v0, .v0,
    .v0, .v3, .v0, .v5, .v0, .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v4),
    (.add (.single .v3) .v3 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v1), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v2), (.v1, .v4), (.v1, .v3),
    (.v1, .v7), (.v1, .v8), (.v4, .v3), (.v4, .v5), (.v4, .v2), (.v3, .v7), (.v3, .v2), (.v7,
    .v2)⟩)) (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0,
    .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single
    .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0,
    .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1),
    (.v3, .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v7), (.v5, .v8), (.v1, .v8)⟩)
    (.kempe6 .v4 .v6 .v7 ⟨.v5, .v5, .v5, .v5, .v4, .v5, .v6, .v7, .v5⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v7), (.add (.add
    (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v5), (.v1, .v7),
    (.v1, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v6), (.v4, .v5), (.v4, .v2), (.v4,
    .v8), (.v5, .v2), (.v5, .v0), (.v2, .v8)⟩)) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.indep4
    .v1 .v2 .v5 .v6)) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2
    .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3),
    (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3,
    .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5, .v7),
    (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v3 .v5 .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0,
    .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v4), (.add (.single .v3) .v3 .v6),
    (.add (.single .v5) .v5 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4),
    (.v0, .v6), (.v0, .v5), (.v0, .v2), (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4,
    .v3), (.v4, .v5), (.v4, .v2), (.v3, .v7), (.v3, .v2), (.v7, .v2)⟩)) (.branch .v5 .v8
    (.branch .v6 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩
    ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single
    .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5),
    (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4,
    .v1), (.v4, .v2), (.v6, .v7), (.v5, .v8), (.v1, .v8)⟩) (.branch .v6 .v8 (.clique4 .v0
    .v5 .v6 .v8) (.degLt4 .v6 .v1 .v2 .v4 .v7 .v8))) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8)))
    (.indep4 .v1 .v2 .v5 .v6))))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v1 .v2 .v6 ⟨.v4, .v1, .v2, .v4, .v4, .v4, .v6, .v4, .v4⟩ ⟨(.single .v0), (.single
    .v4), (.single .v5), (.single .v7), (.add (.single .v3) .v3 .v6), (.add (.single .v1)
    .v1 .v8)⟩ ⟨(.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v6), (.v0, .v8), (.v4, .v5),
    (.v4, .v7), (.v4, .v3), (.v4, .v1), (.v5, .v7), (.v5, .v6), (.v5, .v8), (.v7, .v3), (.v7,
    .v1), (.v3, .v1)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4
    .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6)))) (.branch .v3 .v8 (.branch .v4 .v5 (.branch
    .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3,
    .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7),
    (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v7 (.branch .v4 .v8
    (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single
    .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8),
    (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5,
    .v7), (.v5, .v8), (.v1, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch
    .v6 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single
    .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0,
    .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1),
    (.v4, .v2), (.v5, .v7), (.v6, .v8), (.v1, .v8)⟩) (.degLt4 .v6 .v1 .v2 .v4 .v7 .v8))))
    (.kempe6 .v3 .v5 .v7 ⟨.v6, .v6, .v6, .v3, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v7), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v7),
    (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4,
    .v5), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩)) (.indep4 .v1 .v2 .v5 .v6))) (.branch .v4
    .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single
    .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8),
    (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5,
    .v7), (.v5, .v8), (.v1, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6
    .v4 .v6 .v7 ⟨.v5, .v5, .v5, .v5, .v4, .v5, .v6, .v7, .v5⟩ ⟨(.single .v1), (.single
    .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single
    .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v5), (.v1, .v8), (.v1, .v4), (.v1, .v7),
    (.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v7)⟩))) (.kempe6 .v3 .v5 .v7 ⟨.v6, .v6, .v6, .v3, .v6, .v5,
    .v6, .v7, .v6⟩ ⟨(.single .v1), (.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v7), (.add (.add (.single .v0) .v0 .v5) .v0 .v8)⟩ ⟨(.v1, .v3),
    (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v2, .v8)⟩)) (.indep4
    .v1 .v2 .v5 .v6))))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1
    .v2 .v6 ⟨.v4, .v1, .v2, .v4, .v4, .v4, .v6, .v4, .v4⟩ ⟨(.single .v0), (.single
    .v4), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single
    .v2) .v2 .v3) .v3 .v6)⟩ ⟨(.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v0, .v6),
    (.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v6), (.v7,
    .v1), (.v7, .v2), (.v1, .v3)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1
    .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))) (.branch .v4 .v5 (.branch .v4 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3,
    .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8),
    (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5
    .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0,
    .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single
    .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0,
    .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1),
    (.v3, .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1, .v8)⟩)
    (.kempe6 .v3 .v5 .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0, .v0, .v8⟩ ⟨(.single .v0),
    (.single .v1), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v3) .v3 .v6) .v6 .v5)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v7), (.v0, .v2),
    (.v0, .v5), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v3), (.v4, .v7), (.v4, .v2), (.v4,
    .v3), (.v7, .v2), (.v7, .v5), (.v2, .v3)⟩)) (.kempe6 .v3 .v5 .v7 ⟨.v6, .v6, .v6,
    .v3, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.single
    .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v4), (.v1,
    .v6), (.v1, .v8), (.v1, .v3), (.v1, .v7), (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v7),
    (.v6, .v8), (.v6, .v2), (.v6, .v0), (.v8, .v2), (.v8, .v0), (.v2, .v7)⟩)) (.indep4
    .v1 .v2 .v5 .v6)) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2
    .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3),
    (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3,
    .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5, .v7),
    (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v3 .v5 .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0,
    .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v4), (.single .v7), (.add (.single
    .v2) .v2 .v8), (.add (.add (.single .v3) .v3 .v6) .v6 .v5)⟩ ⟨(.v0, .v1), (.v0, .v4),
    (.v0, .v7), (.v0, .v2), (.v0, .v5), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v1, .v3), (.v4,
    .v7), (.v4, .v2), (.v4, .v3), (.v7, .v2), (.v7, .v5), (.v2, .v3)⟩)) (.branch .v5 .v8
    (.kempe6 .v3 .v5 .v7 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0, .v7, .v0⟩ ⟨(.single .v0),
    (.single .v1), (.single .v4), (.add (.single .v3) .v3 .v6), (.add (.single .v2) .v2 .v7),
    (.add (.single .v5) .v5 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v6), (.v0, .v2), (.v0,
    .v5), (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v3), (.v4, .v2), (.v4, .v5),
    (.v3, .v2), (.v6, .v5), (.v2, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.indep4 .v1
    .v2 .v5 .v6))) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single
    .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8),
    (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5,
    .v7), (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v3 .v5 .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v5,
    .v0, .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v4), (.add (.single .v3)
    .v3 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1),
    (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v2), (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v1,
    .v8), (.v4, .v3), (.v4, .v5), (.v4, .v2), (.v6, .v5), (.v3, .v2), (.v7, .v2)⟩)) (.kempe6
    .v3 .v5 .v7 ⟨.v6, .v6, .v6, .v3, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1), (.single
    .v4), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.add (.single
    .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v3), (.v1, .v7),
    (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v6, .v8), (.v6, .v2), (.v6, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v7)⟩)) (.indep4 .v1 .v2 .v5 .v6)) (.branch .v5 .v6 (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0,
    .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4),
    (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4,
    .v5), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v1, .v8)⟩) (.kempe6 .v3 .v5
    .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0, .v0, .v8⟩ ⟨(.single .v0), (.single .v1),
    (.single .v4), (.add (.single .v3) .v3 .v6), (.add (.single .v5) .v5 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v2), (.v1,
    .v4), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v3), (.v4, .v5), (.v4, .v2), (.v6, .v5),
    (.v3, .v2), (.v7, .v2)⟩)) (.branch .v5 .v8 (.kempe6 .v3 .v5 .v7 ⟨.v0, .v0, .v0, .v3,
    .v0, .v5, .v0, .v7, .v0⟩ ⟨(.single .v0), (.single .v1), (.single .v4), (.add (.single
    .v3) .v3 .v6), (.add (.single .v2) .v2 .v7), (.add (.single .v5) .v5 .v8)⟩ ⟨(.v0,
    .v1), (.v0, .v4), (.v0, .v6), (.v0, .v2), (.v0, .v5), (.v1, .v4), (.v1, .v3), (.v1, .v7),
    (.v1, .v8), (.v4, .v3), (.v4, .v2), (.v4, .v5), (.v3, .v2), (.v6, .v5), (.v2, .v8)⟩)
    (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))))) (.branch .v5 .v6 (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v1 .v2 .v6 ⟨.v4, .v1, .v2, .v4, .v4, .v4, .v6, .v4,
    .v4⟩ ⟨(.single .v0), (.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v1) .v1 .v8), (.add (.add (.single .v2) .v2 .v3) .v3 .v6)⟩ ⟨(.v0, .v4), (.v0, .v5),
    (.v0, .v7), (.v0, .v8), (.v0, .v6), (.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5,
    .v7), (.v5, .v8), (.v5, .v6), (.v7, .v1), (.v7, .v2), (.v1, .v3)⟩) (.degLt4 .v5 .v1
    .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6)))))
    (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7
    (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6
    (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v0)
    .v0 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4),
    (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4,
    .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.clique4 .v1 .v3
    .v7 .v8) (.kempe6 .v4 .v7 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v0, .v0, .v7, .v8⟩ ⟨(.single
    .v0), (.single .v1), (.single .v3), (.single .v7), (.add (.single .v2) .v2 .v4), (.add
    (.add (.single .v5) .v5 .v6) .v6 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v7), (.v0,
    .v2), (.v0, .v5), (.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1, .v8), (.v3, .v7), (.v3, .v2),
    (.v3, .v8), (.v7, .v2), (.v7, .v5), (.v2, .v8)⟩)) (.degLt4 .v6 .v1 .v2 .v3 .v7 .v8))))
    (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch
    .v7 .v8 (.clique4 .v1 .v3 .v7 .v8) (.kempe6 .v4 .v7 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v0,
    .v0, .v7, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v3), (.single .v7), (.add
    (.single .v2) .v2 .v4), (.add (.add (.single .v5) .v5 .v6) .v5 .v8)⟩ ⟨(.v0, .v1),
    (.v0, .v3), (.v0, .v7), (.v0, .v2), (.v0, .v5), (.v1, .v3), (.v1, .v7), (.v1, .v4), (.v1,
    .v8), (.v3, .v7), (.v3, .v2), (.v3, .v8), (.v7, .v2), (.v7, .v6), (.v2, .v8)⟩))) (.branch
    .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v2 .v3 .v7 .v8))) (.degLt4 .v5 .v1
    .v2 .v3 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6)))) (.branch .v5 .v6 (.branch .v6 .v7 (.branch
    .v6 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v3, .v1, .v2, .v3, .v3, .v5, .v3, .v3, .v3⟩ ⟨(.single
    .v0), (.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v8), (.add
    (.add (.single .v2) .v2 .v4) .v4 .v5)⟩ ⟨(.v0, .v3), (.v0, .v6), (.v0, .v7), (.v0,
    .v8), (.v0, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v6, .v7), (.v6, .v8),
    (.v6, .v5), (.v7, .v1), (.v7, .v2), (.v1, .v4)⟩) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v8))
    (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v5))) (.branch .v5 .v6
    (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v4 .v6 (.kempe6 .v1 .v2 .v6 ⟨.v3, .v1,
    .v2, .v3, .v3, .v3, .v6, .v3, .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v2) .v2 .v4) .v4 .v6)⟩
    ⟨(.v0, .v3), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v0, .v6), (.v3, .v5), (.v3, .v7),
    (.v3, .v1), (.v3, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v6), (.v7, .v1), (.v7, .v2), (.v1,
    .v4)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7)))
    (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1
    .v2 .v3 .v4 .v6))) (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.clique4 .v1 .v3
    .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.single .v8), (.add (.single .v0) .v0 .v6), (.add (.single .v1)
    .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v8), (.v3, .v6), (.v3, .v1), (.v4, .v5),
    (.v4, .v8), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v0), (.v5, .v7), (.v8, .v0), (.v8,
    .v1), (.v0, .v7)⟩) (.kempe6 .v3 .v5 .v8 ⟨.v6, .v6, .v6, .v3, .v6, .v5, .v6, .v6,
    .v8⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v3),
    (.add (.single .v5) .v5 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1, .v4), (.v1, .v6),
    (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v4, .v8), (.v6,
    .v2), (.v6, .v5), (.v6, .v0), (.v2, .v7), (.v2, .v8), (.v5, .v0)⟩)) (.branch .v5 .v8
    (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v3 .v6 .v8 ⟨.v0,
    .v0, .v0, .v3, .v0, .v0, .v6, .v0, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v4),
    (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.add (.single .v5) .v5 .v6) .v6 .v7)⟩
    ⟨(.v0, .v1), (.v0, .v4), (.v0, .v8), (.v0, .v2), (.v0, .v5), (.v1, .v4), (.v1, .v8),
    (.v1, .v3), (.v1, .v7), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v8, .v2), (.v8, .v5), (.v2,
    .v7)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v2 .v3 .v7 .v8)))
    (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6)) (.branch .v5 .v6 (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5,
    .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.kempe6 .v3 .v5
    .v8 ⟨.v6, .v6, .v6, .v3, .v6, .v5, .v6, .v6, .v8⟩ ⟨(.single .v1), (.single .v6),
    (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.single .v4) .v4 .v5), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v1, .v6), (.v1, .v7), (.v1, .v3), (.v1, .v4), (.v1, .v8), (.v6,
    .v7), (.v6, .v2), (.v6, .v4), (.v6, .v0), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v2, .v4),
    (.v2, .v8), (.v5, .v0)⟩)) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4
    .v0 .v5 .v6 .v8) (.kempe6 .v3 .v6 .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v0, .v6, .v0, .v8⟩
    ⟨(.single .v0), (.single .v1), (.single .v4), (.add (.single .v2) .v2 .v3), (.add (.single
    .v6) .v6 .v7), (.add (.single .v5) .v5 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v2),
    (.v0, .v6), (.v0, .v5), (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v2), (.v4,
    .v6), (.v4, .v5), (.v2, .v7), (.v2, .v8), (.v6, .v5)⟩)) (.branch .v6 .v8 (.clique4
    .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v2 .v3 .v7 .v8))) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8)))
    (.indep4 .v1 .v2 .v5 .v6)))) (.branch .v5 .v6 (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6
    .v1 .v2 .v5 ⟨.v3, .v1, .v2, .v3, .v3, .v5, .v3, .v3, .v3⟩ ⟨(.single .v0), (.single
    .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single
    .v2) .v2 .v4) .v4 .v5)⟩ ⟨(.v0, .v3), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v0, .v5),
    (.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v6, .v7), (.v6, .v8), (.v6, .v5), (.v7,
    .v1), (.v7, .v2), (.v1, .v4)⟩) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v6 .v1
    .v2 .v3 .v4 .v7)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v5))) (.branch .v5 .v6 (.branch .v5 .v7
    (.branch .v5 .v8 (.branch .v4 .v6 (.kempe6 .v1 .v2 .v6 ⟨.v3, .v1, .v2, .v3, .v3, .v3,
    .v6, .v3, .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v5), (.single .v7), (.add
    (.single .v1) .v1 .v8), (.add (.add (.single .v2) .v2 .v4) .v4 .v6)⟩ ⟨(.v0, .v3),
    (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v0, .v6), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3,
    .v2), (.v5, .v7), (.v5, .v8), (.v5, .v6), (.v7, .v1), (.v7, .v2), (.v1, .v4)⟩) (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7))) (.degLt4 .v5 .v1
    .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))))
    (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8
    (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v1)
    .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v1), (.v4, .v5),
    (.v4, .v7), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v0), (.v5, .v8), (.v7, .v0), (.v7,
    .v1), (.v0, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v3 .v6 .v7
    ⟨.v5, .v5, .v5, .v3, .v5, .v5, .v6, .v7, .v5⟩ ⟨(.single .v1), (.single .v4), (.single
    .v5), (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.add (.single .v0) .v0 .v6)
    .v0 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v7), (.v1, .v3), (.v1, .v8), (.v4, .v5),
    (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v7, .v2), (.v7,
    .v0), (.v2, .v8)⟩))) (.branch .v5 .v8 (.kempe6 .v3 .v5 .v7 ⟨.v6, .v6, .v6, .v3, .v6,
    .v5, .v6, .v7, .v6⟩ ⟨(.single .v1), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v3), (.add (.single .v0) .v0 .v7), (.add (.single .v5) .v5 .v8)⟩ ⟨(.v1,
    .v4), (.v1, .v6), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v7),
    (.v4, .v5), (.v6, .v2), (.v6, .v0), (.v6, .v5), (.v2, .v7), (.v2, .v8), (.v0, .v5)⟩)
    (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6))) (.branch .v4 .v8 (.clique4
    .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4,
    .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7),
    (.v0, .v8), (.v1, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8
    (.kempe6 .v3 .v6 .v7 ⟨.v0, .v0, .v0, .v3, .v0, .v0, .v6, .v7, .v0⟩ ⟨(.single .v0),
    (.single .v1), (.single .v4), (.add (.single .v2) .v2 .v3), (.add (.single .v5) .v5 .v7),
    (.add (.single .v6) .v6 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v2), (.v0, .v5), (.v0,
    .v6), (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v2), (.v4, .v5), (.v4, .v6),
    (.v2, .v7), (.v2, .v8), (.v5, .v6)⟩) (.degLt4 .v6 .v1 .v2 .v3 .v7 .v8)))) (.branch
    .v5 .v8 (.kempe6 .v3 .v5 .v7 ⟨.v6, .v6, .v6, .v3, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single
    .v1), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v4)
    .v4 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v6), (.v1, .v8), (.v1, .v3), (.v1,
    .v4), (.v1, .v7), (.v6, .v8), (.v6, .v2), (.v6, .v4), (.v6, .v0), (.v8, .v2), (.v8, .v5),
    (.v8, .v0), (.v2, .v4), (.v2, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8)))
    (.indep4 .v1 .v2 .v5 .v6)))) (.branch .v5 .v6 (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6
    .v1 .v2 .v5 ⟨.v3, .v1, .v2, .v3, .v3, .v5, .v3, .v3, .v3⟩ ⟨(.single .v0), (.single
    .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single
    .v2) .v2 .v4) .v4 .v5)⟩ ⟨(.v0, .v3), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v0, .v5),
    (.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v6, .v7), (.v6, .v8), (.v6, .v5), (.v7,
    .v1), (.v7, .v2), (.v1, .v4)⟩) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v6 .v1
    .v2 .v3 .v4 .v7)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v5))) (.branch .v5 .v6 (.branch .v5 .v7
    (.branch .v5 .v8 (.branch .v4 .v6 (.kempe6 .v1 .v2 .v6 ⟨.v3, .v1, .v2, .v3, .v3, .v3,
    .v6, .v3, .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v5), (.single .v7), (.add
    (.single .v1) .v1 .v8), (.add (.add (.single .v2) .v2 .v4) .v4 .v6)⟩ ⟨(.v0, .v3),
    (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v0, .v6), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3,
    .v2), (.v5, .v7), (.v5, .v8), (.v5, .v6), (.v7, .v1), (.v7, .v2), (.v1, .v4)⟩) (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7))) (.degLt4 .v5 .v1
    .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6)))
    (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8))))) (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3
    .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v5, .v5, .v3, .v4, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v1), (.single .v3), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add
    (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v3), (.v1, .v5), (.v1, .v7), (.v1,
    .v4), (.v1, .v8), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v5, .v7), (.v5, .v2),
    (.v5, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v3
    .v4 ⟨.v0, .v5, .v5, .v3, .v4, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v3),
    (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.add (.single .v0)
    .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v5), (.v1, .v8), (.v1, .v4), (.v1, .v7), (.v3,
    .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v8, .v2),
    (.v8, .v0), (.v2, .v7)⟩) (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single
    .v5), (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single .v0) .v0 .v6), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v6), (.v4, .v2),
    (.v5, .v7), (.v5, .v3), (.v5, .v0), (.v5, .v8), (.v7, .v1), (.v7, .v0), (.v7, .v2), (.v3,
    .v6), (.v1, .v8), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add
    (.single .v1) .v1 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v7)⟩
    ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v6), (.v4, .v2), (.v5, .v8), (.v5, .v3),
    (.v5, .v0), (.v5, .v7), (.v8, .v1), (.v8, .v0), (.v8, .v2), (.v3, .v6), (.v1, .v7), (.v0,
    .v7)⟩) (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.add (.single .v0) .v0 .v8) .v8 .v2)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v5, .v6), (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v6,
    .v7), (.v6, .v4), (.v6, .v0), (.v7, .v1), (.v7, .v0), (.v1, .v8)⟩) (.indep4 .v1 .v2
    .v5 .v6)))) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v3),
    (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v4, .v6), (.v4, .v7),
    (.v4, .v1), (.v4, .v5), (.v4, .v2), (.v6, .v7), (.v6, .v3), (.v6, .v0), (.v6, .v8), (.v7,
    .v1), (.v7, .v0), (.v7, .v2), (.v3, .v5), (.v1, .v8), (.v0, .v8)⟩) (.branch .v4 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4),
    (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8), (.v4, .v1), (.v4, .v5), (.v4,
    .v2), (.v6, .v8), (.v6, .v3), (.v6, .v0), (.v6, .v7), (.v8, .v1), (.v8, .v0), (.v8, .v2),
    (.v3, .v5), (.v1, .v7), (.v0, .v7)⟩) (.degLt4 .v4 .v0 .v3 .v6 .v7 .v8)))) (.branch
    .v4 .v6 (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v3),
    (.add (.single .v0) .v0 .v6), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v6), (.v4, .v2), (.v5, .v7), (.v5, .v3), (.v5, .v0), (.v5, .v8), (.v7,
    .v1), (.v7, .v0), (.v7, .v2), (.v3, .v6), (.v1, .v8), (.v0, .v8)⟩) (.branch .v4 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4),
    (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v0) .v0 .v6),
    (.add (.single .v2) .v2 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v6), (.v4,
    .v2), (.v5, .v8), (.v5, .v3), (.v5, .v0), (.v5, .v7), (.v8, .v1), (.v8, .v0), (.v8, .v2),
    (.v3, .v6), (.v1, .v7), (.v0, .v7)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v7 .v8))) (.branch .v4
    .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6,
    .v6, .v3, .v4, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v6), (.v1, .v7), (.v1, .v4), (.v1, .v3), (.v1, .v8), (.v6, .v7), (.v6, .v2),
    (.v6, .v3), (.v6, .v0), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v2, .v3), (.v2, .v8), (.v5,
    .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6, .v6, .v3, .v4, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v6), (.v1, .v8),
    (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v6, .v8), (.v6, .v2), (.v6, .v3), (.v6, .v0), (.v8,
    .v2), (.v8, .v5), (.v8, .v0), (.v2, .v3), (.v2, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1
    .v2 .v4 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4
    .v4 .v0 .v3 .v5 .v6 .v7)))))) (.branch .v3 .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6, .v6,
    .v3, .v4, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v7), (.add
    (.single .v2) .v2 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v6), (.v1, .v7), (.v1, .v4), (.v1, .v3), (.v1, .v8), (.v6, .v7), (.v6, .v2),
    (.v6, .v5), (.v6, .v0), (.v7, .v2), (.v7, .v3), (.v7, .v0), (.v2, .v3), (.v2, .v8), (.v5,
    .v0)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6, .v6, .v3, .v4, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v6), (.v1, .v8),
    (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v6, .v8), (.v6, .v2), (.v6, .v5), (.v6, .v0), (.v8,
    .v2), (.v8, .v3), (.v8, .v0), (.v2, .v3), (.v2, .v7), (.v5, .v0)⟩) (.degLt4 .v3 .v0
    .v4 .v6 .v7 .v8)))) (.branch .v3 .v6 (.branch .v3 .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v5,
    .v5, .v3, .v4, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single .v5), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v3) .v3 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v1, .v5), (.v1, .v7), (.v1, .v4), (.v1, .v3), (.v1, .v8), (.v5, .v7), (.v5, .v2),
    (.v5, .v6), (.v5, .v0), (.v7, .v2), (.v7, .v3), (.v7, .v0), (.v2, .v3), (.v2, .v8), (.v6,
    .v0)⟩) (.branch .v3 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v5, .v5, .v3, .v4, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v1), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v3) .v3 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v5), (.v1, .v8),
    (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v5, .v8), (.v5, .v2), (.v5, .v6), (.v5, .v0), (.v8,
    .v2), (.v8, .v3), (.v8, .v0), (.v2, .v3), (.v2, .v7), (.v6, .v0)⟩) (.degLt4 .v3 .v0
    .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6
    (.branch .v4 .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v5, .v5, .v3, .v4, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v1), (.single .v4), (.single .v5), (.single .v7), (.add (.single .v2) .v2
    .v3), (.add (.add (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1,
    .v7), (.v1, .v3), (.v1, .v8), (.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v5, .v7),
    (.v5, .v2), (.v5, .v0), (.v7, .v2), (.v7, .v0), (.v2, .v8)⟩) (.branch .v4 .v8 (.kempe6
    .v0 .v3 .v4 ⟨.v0, .v5, .v5, .v3, .v4, .v5, .v5, .v5, .v5⟩ ⟨(.single .v1), (.single
    .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.add (.single
    .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v4), (.v1, .v5), (.v1, .v8), (.v1, .v3), (.v1, .v7),
    (.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v8,
    .v2), (.v8, .v0), (.v2, .v7)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v3 .v4
    ⟨.v0, .v6, .v6, .v3, .v4, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single
    .v7), (.add (.single .v2) .v2 .v3), (.add (.single .v4) .v4 .v5), (.add (.single .v0)
    .v0 .v8)⟩ ⟨(.v1, .v6), (.v1, .v7), (.v1, .v3), (.v1, .v4), (.v1, .v8), (.v6, .v7),
    (.v6, .v2), (.v6, .v4), (.v6, .v0), (.v7, .v2), (.v7, .v5), (.v7, .v0), (.v2, .v4), (.v2,
    .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6, .v6, .v3, .v4,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v8), (.add (.single
    .v2) .v2 .v3), (.add (.single .v4) .v4 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1,
    .v6), (.v1, .v8), (.v1, .v3), (.v1, .v4), (.v1, .v7), (.v6, .v8), (.v6, .v2), (.v6, .v4),
    (.v6, .v0), (.v8, .v2), (.v8, .v5), (.v8, .v0), (.v2, .v4), (.v2, .v7), (.v5, .v0)⟩)
    (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.indep4 .v1 .v2 .v5 .v6)))) (.branch .v5 .v6 (.branch
    .v6 .v7 (.branch .v6 .v8 (.kempe6 .v1 .v2 .v5 ⟨.v3, .v1, .v2, .v3, .v3, .v5, .v3, .v3,
    .v3⟩ ⟨(.single .v0), (.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v8), (.add (.add (.single .v2) .v2 .v4) .v4 .v5)⟩ ⟨(.v0, .v3), (.v0, .v6),
    (.v0, .v7), (.v0, .v8), (.v0, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v6,
    .v7), (.v6, .v8), (.v6, .v5), (.v7, .v1), (.v7, .v2), (.v1, .v4)⟩) (.degLt4 .v6 .v1
    .v2 .v3 .v4 .v8)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v5)))
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v4 .v6 (.kempe6 .v1 .v2
    .v6 ⟨.v3, .v1, .v2, .v3, .v3, .v3, .v6, .v3, .v3⟩ ⟨(.single .v0), (.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v2)
    .v2 .v4) .v4 .v6)⟩ ⟨(.v0, .v3), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v0, .v6), (.v3,
    .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v6), (.v7, .v1),
    (.v7, .v2), (.v1, .v4)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v6 .v7 (.clique4
    .v0 .v5 .v6 .v7) (.degLt4 .v6 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8))
    (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1
    .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8))
    (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))
  | 23 =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3),
    (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3,
    .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0),
    (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5),
    (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6, .v7), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v1,
    .v8)⟩) (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.clique4 .v1 .v3
    .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2)
    .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v5),
    (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v5, .v6), (.v5, .v0), (.v5, .v8), (.v6, .v0), (.v6,
    .v2), (.v0, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7),
    (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1,
    .v8)⟩)) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6,
    .v6, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5,
    .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4,
    .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7),
    (.v2, .v8), (.v1, .v8)⟩))))) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single
    .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3,
    .v5), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v7), (.v4, .v2),
    (.v5, .v6), (.v5, .v0), (.v5, .v8), (.v6, .v0), (.v6, .v2), (.v0, .v8)⟩) (.degLt4 .v5
    .v1 .v2 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v7), (.v3, .v6), (.v3, .v1), (.v4, .v5), (.v4, .v7), (.v4, .v6),
    (.v4, .v1), (.v5, .v7), (.v5, .v0), (.v5, .v8), (.v7, .v0), (.v7, .v1), (.v0, .v8)⟩)
    (.degLt4 .v5 .v1 .v2 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v7))) (.degLt4 .v4 .v0
    .v5 .v6 .v7 .v8)))))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5,
    .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v4), (.v5, .v0),
    (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩)
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single
    .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5),
    (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6,
    .v7), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6 (.clique4 .v2
    .v3 .v4 .v6) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add
    (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v5, .v8), (.v5, .v3),
    (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v6,
    .v0)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0,
    .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single
    .v2) .v2 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0,
    .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v5),
    (.v3, .v1), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7, .v1)⟩)
    (.kempe6 .v2 .v5 .v7 ⟨.v6, .v6, .v2, .v6, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8),
    (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v7), (.v6, .v2), (.v6, .v0), (.v8, .v0)⟩)) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2),
    (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0,
    .v7), (.v0, .v8), (.v1, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v8)) (.degLt4 .v5 .v1
    .v2 .v4 .v6 .v7)))) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v2),
    (.v3, .v1), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v8), (.v5,
    .v0), (.v6, .v2), (.v6, .v0), (.v8, .v0)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7)
    (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4,
    .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2)
    .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4),
    (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4,
    .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8),
    (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6,
    .v7), (.v2, .v8), (.v1, .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)))) (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v2),
    (.v3, .v1), (.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v8), (.v5,
    .v0), (.v6, .v2), (.v6, .v0), (.v8, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5,
    .v0), (.v5, .v7), (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.degLt4 .v5 .v1
    .v2 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))))
    (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5,
    .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v1)
    .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5),
    (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6), (.v5,
    .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch
    .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v0) .v0 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v5), (.v3,
    .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v6, .v0), (.v6, .v7),
    (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch .v4 .v6 (.branch .v4 .v7
    (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5,
    .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4,
    .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v3), (.v5, .v0),
    (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩)
    (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5,
    .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v5)
    .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3),
    (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3,
    .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v6, .v2), (.v1, .v8)⟩) (.branch
    .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v0)
    .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v7), (.v3, .v1), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v5, .v6), (.v5, .v0),
    (.v5, .v8), (.v6, .v0), (.v2, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8)))
    (.kempe6 .v1 .v5 .v6 ⟨.v7, .v1, .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single .v2),
    (.single .v3), (.single .v4), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8),
    (.v2, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v1), (.v3, .v5), (.v4, .v7), (.v4, .v1), (.v4,
    .v6), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩)))) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4
    .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single
    .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2),
    (.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7,
    .v1), (.v7, .v0), (.v8, .v0)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch
    .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6,
    .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5,
    .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4,
    .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7),
    (.v2, .v8), (.v1, .v8)⟩)) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))) (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v3, .v1),
    (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v5, .v6), (.v5, .v0), (.v5, .v8), (.v6,
    .v0), (.v2, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.branch .v5 .v7
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v7), (.add (.single .v1) .v1
    .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3,
    .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5, .v7),
    (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v4
    .v6 .v8)) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))
    (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6,
    .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v0)
    .v0 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4),
    (.v3, .v6), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1), (.v4,
    .v2), (.v6, .v0), (.v6, .v7), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.branch
    .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6
    (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩
    ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v2) .v2 .v6), (.add (.single
    .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v6),
    (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v4, .v2), (.v4,
    .v7), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7, .v1)⟩) (.kempe6 .v2 .v5 .v7 ⟨.v1,
    .v1, .v2, .v1, .v1, .v5, .v1, .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v6),
    (.add (.single .v3) .v3 .v5), (.add (.single .v4) .v4 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v0, .v1), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v1, .v6), (.v1, .v3),
    (.v1, .v4), (.v1, .v8), (.v6, .v5), (.v6, .v4), (.v6, .v2), (.v3, .v4), (.v3, .v2), (.v4,
    .v2)⟩)) (.kempe6 .v1 .v5 .v6 ⟨.v7, .v1, .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single
    .v2), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v1) .v1 .v8), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2,
    .v8), (.v2, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v1), (.v3, .v5), (.v4, .v7), (.v4, .v1),
    (.v4, .v6), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩))) (.branch .v4 .v8 (.clique4 .v1 .v3
    .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0,
    .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single
    .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0,
    .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1),
    (.v3, .v2), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v6, .v2), (.v1, .v8)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2
    .v6), (.add (.add (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3,
    .v8), (.v3, .v2), (.v3, .v1), (.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v1), (.v5, .v8),
    (.v5, .v6), (.v5, .v0), (.v8, .v2), (.v8, .v0), (.v6, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v4
    .v7 .v8))) (.kempe6 .v1 .v5 .v6 ⟨.v7, .v1, .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single
    .v2), (.single .v3), (.single .v4), (.single .v7), (.add (.single .v1) .v1 .v8), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2,
    .v8), (.v2, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v1), (.v3, .v5), (.v4, .v7), (.v4, .v1),
    (.v4, .v6), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩)))) (.branch .v4 .v7 (.branch .v4 .v8
    (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0,
    .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4),
    (.add (.single .v2) .v2 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v0, .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2),
    (.v3, .v5), (.v3, .v1), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7,
    .v1)⟩) (.kempe6 .v2 .v5 .v7 ⟨.v6, .v6, .v2, .v6, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single
    .v1), (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add
    (.add (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1,
    .v8), (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2),
    (.v4, .v7), (.v6, .v2), (.v6, .v0), (.v8, .v0)⟩)) (.branch .v5 .v7 (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v7), (.add (.add
    (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v8), (.v3, .v1),
    (.v3, .v2), (.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v5, .v8), (.v5, .v7), (.v5,
    .v0), (.v8, .v1), (.v8, .v0), (.v7, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v8)) (.degLt4
    .v5 .v1 .v2 .v4 .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4
    .v0 .v5 .v6 .v7 .v8))))) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6,
    .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v6), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v5), (.v4, .v1),
    (.v4, .v2), (.v6, .v0), (.v6, .v7), (.v6, .v2), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩)
    (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8),
    (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v5, .v8), (.v5, .v3),
    (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v6,
    .v0)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0,
    .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single
    .v2) .v2 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0,
    .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v5),
    (.v3, .v1), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7, .v1)⟩)
    (.kempe6 .v2 .v5 .v7 ⟨.v1, .v1, .v2, .v1, .v1, .v5, .v1, .v7, .v1⟩ ⟨(.single .v0),
    (.single .v1), (.single .v6), (.add (.single .v3) .v3 .v5), (.add (.single .v4) .v4 .v7),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0,
    .v8), (.v1, .v6), (.v1, .v3), (.v1, .v4), (.v1, .v8), (.v6, .v5), (.v6, .v4), (.v6, .v2),
    (.v3, .v4), (.v3, .v2), (.v4, .v2)⟩)) (.kempe6 .v1 .v5 .v6 ⟨.v7, .v1, .v7, .v7, .v7,
    .v5, .v6, .v7, .v7⟩ ⟨(.single .v2), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v2,
    .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8), (.v2, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v1),
    (.v3, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v6), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩)))
    (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v3), (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8,
    .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.branch .v5 .v6 (.branch .v5
    .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single
    .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0,
    .v7), (.v0, .v8), (.v3, .v4), (.v3, .v5), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v1),
    (.v4, .v2), (.v5, .v7), (.v6, .v2), (.v1, .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v5),
    (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6), (.add (.single
    .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v5,
    .v8), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v3, .v2),
    (.v1, .v7), (.v6, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.kempe6 .v1 .v5 .v6 ⟨.v7,
    .v1, .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single .v2), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩
    ⟨(.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8), (.v2, .v6), (.v3, .v4), (.v3, .v7),
    (.v3, .v1), (.v3, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v6), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩)))) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add
    (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v5, .v8), (.v5, .v3),
    (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v6,
    .v0)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0,
    .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single
    .v2) .v2 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0,
    .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v5),
    (.v3, .v1), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7, .v1)⟩)
    (.kempe6 .v2 .v5 .v7 ⟨.v6, .v6, .v2, .v6, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8),
    (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v7), (.v6, .v2), (.v6, .v0), (.v8, .v0)⟩)) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single
    .v5), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1),
    (.v5, .v8), (.v5, .v3), (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2,
    .v6), (.v3, .v1), (.v0, .v7)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v8)) (.degLt4 .v5 .v1
    .v2 .v4 .v6 .v7)))) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4),
    (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4,
    .v7), (.v5, .v8), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0),
    (.v3, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch
    .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6,
    .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5,
    .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩) (.degLt4 .v7 .v2
    .v3 .v4 .v6 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))) (.branch .v5 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single
    .v5), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6), (.add
    (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7),
    (.v5, .v8), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v3,
    .v2), (.v1, .v7), (.v6, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v7 .v8))) (.branch .v5 .v7
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v3), (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8,
    .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.degLt4 .v5 .v1 .v2 .v4 .v6
    .v8)) (.degLt4 .v5 .v1 .v2 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))))) (.branch
    .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5,
    .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6),
    (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩)
    (.branch .v4 .v5 (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.clique4
    .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2
    .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3),
    (.single .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v5) .v5 .v7), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3,
    .v4), (.v3, .v2), (.v3, .v7), (.v3, .v1), (.v4, .v2), (.v4, .v5), (.v4, .v1), (.v6, .v5),
    (.v2, .v8), (.v7, .v1)⟩) (.kempe6 .v2 .v5 .v7 ⟨.v1, .v1, .v2, .v1, .v1, .v5, .v1,
    .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v6), (.add (.single .v4) .v4 .v5),
    (.add (.single .v3) .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v6),
    (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v1, .v6), (.v1, .v4), (.v1, .v3), (.v1, .v8), (.v6,
    .v5), (.v6, .v3), (.v6, .v2), (.v4, .v3), (.v4, .v2), (.v3, .v2)⟩)) (.kempe6 .v1 .v5
    .v6 ⟨.v7, .v1, .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single .v2), (.single .v3),
    (.single .v4), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v6)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8), (.v2, .v6), (.v3,
    .v4), (.v3, .v7), (.v3, .v1), (.v3, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v5), (.v7, .v1),
    (.v7, .v0), (.v8, .v0)⟩)) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0,
    .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4),
    (.add (.single .v2) .v2 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v0, .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2),
    (.v3, .v7), (.v3, .v1), (.v4, .v2), (.v4, .v5), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7,
    .v1)⟩) (.kempe6 .v2 .v5 .v7 ⟨.v1, .v1, .v2, .v1, .v1, .v5, .v1, .v7, .v1⟩ ⟨(.single
    .v0), (.single .v1), (.single .v6), (.add (.single .v4) .v4 .v5), (.add (.single .v3)
    .v3 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v1), (.v0, .v6), (.v0, .v5), (.v0,
    .v7), (.v0, .v8), (.v1, .v6), (.v1, .v4), (.v1, .v3), (.v1, .v8), (.v6, .v5), (.v6, .v3),
    (.v6, .v2), (.v4, .v3), (.v4, .v2), (.v3, .v2)⟩)) (.kempe6 .v1 .v5 .v6 ⟨.v7, .v1,
    .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single .v2), (.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩
    ⟨(.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8), (.v2, .v6), (.v3, .v4), (.v3, .v7),
    (.v3, .v1), (.v3, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v5), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩))))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v4 .v6 (.clique4
    .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v4 .v6 .v7 ⟨.v1, .v1, .v1, .v1, .v4, .v1,
    .v6, .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v5), (.single .v8), (.add
    (.single .v2) .v2 .v6), (.add (.add (.single .v3) .v3 .v4) .v3 .v7)⟩ ⟨(.v0, .v1),
    (.v0, .v5), (.v0, .v8), (.v0, .v6), (.v0, .v7), (.v1, .v5), (.v1, .v8), (.v1, .v2), (.v1,
    .v3), (.v5, .v8), (.v5, .v6), (.v5, .v7), (.v8, .v2), (.v8, .v4), (.v2, .v3)⟩)) (.degLt4
    .v4 .v0 .v5 .v6 .v7 .v8)))) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3
    .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6)))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single
    .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1)
    .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8),
    (.v5, .v4), (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4,
    .v1), (.v0, .v7)⟩) (.branch .v4 .v5 (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch
    .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v3),
    (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8),
    (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v5, .v8), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v8,
    .v1), (.v8, .v2), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v5 .v6
    (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩
    ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single
    .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5),
    (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4,
    .v1), (.v4, .v2), (.v5, .v7), (.v6, .v2), (.v1, .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v3, .v1),
    (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v5, .v6), (.v5, .v0), (.v5, .v8), (.v6,
    .v0), (.v2, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.kempe6 .v1 .v5
    .v6 ⟨.v7, .v1, .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single .v2), (.single .v3),
    (.single .v4), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v6)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8), (.v2, .v6), (.v3,
    .v4), (.v3, .v7), (.v3, .v1), (.v3, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v5), (.v7, .v1),
    (.v7, .v0), (.v8, .v0)⟩))) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6
    .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single
    .v3), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8),
    (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5,
    .v7), (.v6, .v2), (.v1, .v8)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single
    .v8), (.add (.single .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v1), (.v4, .v5), (.v4, .v8), (.v4, .v2),
    (.v4, .v1), (.v5, .v8), (.v5, .v6), (.v5, .v0), (.v8, .v2), (.v8, .v0), (.v6, .v0)⟩)
    (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.kempe6 .v1 .v5 .v6 ⟨.v7, .v1, .v7, .v7, .v7,
    .v5, .v6, .v7, .v7⟩ ⟨(.single .v2), (.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v2,
    .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8), (.v2, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v1),
    (.v3, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v5), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩))
    (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5,
    .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v5)
    .v5 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v0, .v3),
    (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v3,
    .v2), (.v4, .v5), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v6, .v2), (.v1, .v8)⟩) (.branch
    .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v3), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2)
    .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3,
    .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2),
    (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8)))
    (.kempe6 .v1 .v5 .v6 ⟨.v7, .v1, .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single .v2),
    (.single .v3), (.single .v4), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v6)⟩ ⟨(.v2, .v3), (.v2, .v4), (.v2, .v7), (.v2, .v8),
    (.v2, .v6), (.v3, .v4), (.v3, .v7), (.v3, .v1), (.v3, .v6), (.v4, .v7), (.v4, .v1), (.v4,
    .v5), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩))))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch
    .v5 .v8 (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.branch .v4 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4),
    (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4,
    .v7), (.v5, .v8), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0),
    (.v3, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch
    .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v4 .v6 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v0,
    .v6, .v0, .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v3), (.add (.single .v5)
    .v5 .v6), (.add (.single .v4) .v4 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v2),
    (.v0, .v3), (.v0, .v5), (.v0, .v7), (.v0, .v1), (.v2, .v3), (.v2, .v6), (.v2, .v4), (.v2,
    .v8), (.v3, .v6), (.v3, .v4), (.v3, .v1), (.v5, .v7), (.v5, .v8), (.v4, .v1)⟩)))) (.branch
    .v4 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v4 .v6 .v7 ⟨.v2, .v2,
    .v2, .v2, .v4, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v5),
    (.single .v8), (.add (.single .v1) .v1 .v7), (.add (.add (.single .v3) .v3 .v4) .v3 .v6)⟩
    ⟨(.v0, .v2), (.v0, .v5), (.v0, .v8), (.v0, .v7), (.v0, .v6), (.v2, .v5), (.v2, .v8),
    (.v2, .v1), (.v2, .v3), (.v5, .v8), (.v5, .v7), (.v5, .v6), (.v8, .v1), (.v8, .v4), (.v1,
    .v3)⟩)) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4
    .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6))))) (.branch .v3 .v7 (.branch
    .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v3), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2)
    .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3,
    .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2),
    (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v4 .v5 (.branch .v4 .v6
    (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v3),
    (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0,
    .v7)⟩) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0,
    .v0, .v5, .v0, .v0, .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single
    .v2) .v2 .v6), (.add (.single .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0,
    .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v7),
    (.v3, .v1), (.v4, .v2), (.v4, .v5), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7, .v1)⟩)
    (.kempe6 .v2 .v5 .v7 ⟨.v6, .v6, .v2, .v6, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add
    (.single .v0) .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8),
    (.v1, .v7), (.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6), (.v4, .v2), (.v4,
    .v5), (.v6, .v2), (.v6, .v0), (.v8, .v0)⟩)) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v2),
    (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7), (.v5, .v8), (.v0,
    .v7), (.v0, .v8), (.v1, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v8)) (.degLt4 .v5 .v1
    .v2 .v3 .v6 .v7))))) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch
    .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0,
    .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v2) .v2 .v6),
    (.add (.single .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4),
    (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v7), (.v3, .v1), (.v4,
    .v2), (.v4, .v5), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7, .v1)⟩) (.kempe6 .v2 .v5
    .v7 ⟨.v6, .v6, .v2, .v6, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2),
    (.v6, .v0), (.v8, .v0)⟩)) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v8), (.add (.single .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v8),
    (.v4, .v1), (.v4, .v2), (.v5, .v8), (.v5, .v7), (.v5, .v0), (.v8, .v1), (.v8, .v0), (.v7,
    .v0)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v7))) (.branch
    .v5 .v6 (.branch .v5 .v7 (.kempe6 .v1 .v2 .v5 ⟨.v0, .v1, .v2, .v0, .v0, .v5, .v0, .v0,
    .v0⟩ ⟨(.single .v0), (.single .v3), (.single .v4), (.add (.single .v2) .v2 .v6),
    (.add (.single .v5) .v5 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v3), (.v0, .v4),
    (.v0, .v6), (.v0, .v5), (.v0, .v8), (.v3, .v4), (.v3, .v2), (.v3, .v7), (.v3, .v1), (.v4,
    .v2), (.v4, .v5), (.v4, .v1), (.v6, .v5), (.v2, .v8), (.v7, .v1)⟩) (.kempe6 .v2 .v5
    .v7 ⟨.v6, .v6, .v2, .v6, .v6, .v5, .v6, .v7, .v6⟩ ⟨(.single .v1), (.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0)
    .v0 .v5) .v0 .v7)⟩ ⟨(.v1, .v3), (.v1, .v4), (.v1, .v6), (.v1, .v8), (.v1, .v7), (.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v4, .v6), (.v4, .v2), (.v4, .v5), (.v6, .v2),
    (.v6, .v0), (.v8, .v0)⟩)) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v4),
    (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v7)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v7)))))) (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v4 .v6 (.branch .v4 .v7 (.clique4
    .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5,
    .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v2)
    .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5),
    (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v3), (.v5, .v0), (.v5,
    .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6
    .v3 .v6 .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v0, .v6, .v0, .v8⟩ ⟨(.single .v0), (.single
    .v2), (.single .v4), (.add (.single .v5) .v5 .v6), (.add (.single .v3) .v3 .v7), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v2), (.v0, .v4), (.v0, .v5), (.v0, .v7), (.v0, .v1),
    (.v2, .v4), (.v2, .v6), (.v2, .v3), (.v2, .v8), (.v4, .v6), (.v4, .v3), (.v4, .v1), (.v5,
    .v7), (.v5, .v8), (.v3, .v1)⟩))))) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch
    .v4 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v4 .v6 .v7 ⟨.v1, .v1,
    .v1, .v1, .v4, .v1, .v6, .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v5),
    (.single .v8), (.add (.single .v2) .v2 .v6), (.add (.add (.single .v3) .v3 .v4) .v3 .v7)⟩
    ⟨(.v0, .v1), (.v0, .v5), (.v0, .v8), (.v0, .v6), (.v0, .v7), (.v1, .v5), (.v1, .v8),
    (.v1, .v2), (.v1, .v3), (.v5, .v8), (.v5, .v6), (.v5, .v7), (.v8, .v2), (.v8, .v4), (.v2,
    .v3)⟩)) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v8)) (.degLt4
    .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v6)))) (.branch .v3 .v8 (.branch
    .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8)
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v7),
    (.v4, .v2), (.v5, .v6), (.v5, .v0), (.v5, .v8), (.v6, .v0), (.v6, .v2), (.v0, .v8)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8),
    (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6,
    .v7), (.v2, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3,
    .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2)
    .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4),
    (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4,
    .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩)) (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7),
    (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1,
    .v8)⟩))))) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v6), (.add (.single
    .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6),
    (.v3, .v7), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v5, .v6), (.v5,
    .v0), (.v5, .v8), (.v6, .v0), (.v6, .v2), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7
    .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v7),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v7), (.v3, .v6), (.v3, .v1), (.v4, .v5), (.v4, .v7), (.v4, .v6), (.v4, .v1), (.v5,
    .v7), (.v5, .v0), (.v5, .v8), (.v7, .v0), (.v7, .v1), (.v0, .v8)⟩) (.degLt4 .v5 .v1
    .v2 .v3 .v6 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1
    .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v7)
    .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v4, .v5),
    (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v8), (.v5, .v0), (.v6, .v2), (.v6,
    .v0), (.v8, .v0)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v7 .v8 (.branch
    .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7),
    (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1,
    .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)))) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v8), (.add (.add (.single .v0) .v0 .v7)
    .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v4, .v5),
    (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v8), (.v5, .v0), (.v6, .v2), (.v6,
    .v0), (.v8, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.branch .v5 .v7 (.branch .v5
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v6), (.v3,
    .v1), (.v3, .v2), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v4, .v2), (.v5, .v0), (.v5, .v7),
    (.v5, .v8), (.v0, .v7), (.v0, .v8), (.v1, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v8))
    (.degLt4 .v5 .v1 .v2 .v3 .v6 .v7))))) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1
    .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single
    .v5), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6)
    .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5),
    (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7,
    .v0), (.v8, .v0)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7),
    (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v2, .v8), (.v1,
    .v8)⟩)) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single
    .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7), (.add (.single .v1)
    .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v3, .v1), (.v4, .v5),
    (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v5, .v6), (.v5, .v0), (.v5, .v8), (.v6, .v0), (.v2,
    .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.branch .v5 .v7 (.branch .v5
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v8), (.add
    (.add (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3,
    .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8),
    (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v8))
    (.degLt4 .v5 .v1 .v2 .v3 .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6),
    (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8),
    (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6,
    .v7), (.v2, .v8), (.v1, .v8)⟩) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)) (.degLt4 .v6 .v1
    .v3 .v4 .v7 .v8)))) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3,
    .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6),
    (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩)
    (.degLt4 .v5 .v1 .v2 .v3 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5,
    .v8), (.v5, .v4), (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6),
    (.v4, .v1), (.v0, .v7)⟩) (.degLt4 .v5 .v1 .v2 .v3 .v6 .v8)) (.degLt4 .v5 .v1 .v2 .v3
    .v6 .v7)))))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v4 .v6 (.branch
    .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v6 .v7 (.clique4 .v0 .v5
    .v6 .v7) (.kempe6 .v3 .v6 .v7 ⟨.v1, .v1, .v1, .v3, .v1, .v1, .v6, .v7, .v1⟩ ⟨(.single
    .v0), (.single .v1), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v6), (.add
    (.add (.single .v3) .v3 .v4) .v4 .v7)⟩ ⟨(.v0, .v1), (.v0, .v5), (.v0, .v8), (.v0,
    .v6), (.v0, .v7), (.v1, .v5), (.v1, .v8), (.v1, .v2), (.v1, .v3), (.v5, .v8), (.v5, .v6),
    (.v5, .v7), (.v8, .v2), (.v8, .v3), (.v2, .v3)⟩))) (.branch .v4 .v8 (.clique4 .v1 .v3
    .v4 .v8) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v3 .v6 .v7 ⟨.v2, .v2,
    .v2, .v3, .v2, .v2, .v6, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v5),
    (.single .v8), (.add (.single .v1) .v1 .v7), (.add (.add (.single .v3) .v3 .v4) .v4 .v6)⟩
    ⟨(.v0, .v2), (.v0, .v5), (.v0, .v8), (.v0, .v7), (.v0, .v6), (.v2, .v5), (.v2, .v8),
    (.v2, .v1), (.v2, .v3), (.v5, .v8), (.v5, .v7), (.v5, .v6), (.v8, .v1), (.v8, .v3), (.v1,
    .v3)⟩)))) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v6
    .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v3 .v6 .v7 ⟨.v1, .v1, .v1, .v3, .v1, .v1,
    .v6, .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v5), (.single .v8), (.add
    (.single .v2) .v2 .v6), (.add (.add (.single .v3) .v3 .v4) .v4 .v7)⟩ ⟨(.v0, .v1),
    (.v0, .v5), (.v0, .v8), (.v0, .v6), (.v0, .v7), (.v1, .v5), (.v1, .v8), (.v1, .v2), (.v1,
    .v3), (.v5, .v8), (.v5, .v6), (.v5, .v7), (.v8, .v2), (.v8, .v3), (.v2, .v3)⟩))) (.branch
    .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))) (.degLt4 .v5
    .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4
    .v6))) (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8))))) (.branch .v3 .v5 (.branch .v3 .v6 (.branch
    .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8),
    (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v8,
    .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v4 .v5
    (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6, .v6, .v3, .v4, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1),
    (.single .v3), (.single .v6), (.add (.single .v4) .v4 .v5), (.add (.single .v0) .v0 .v7),
    (.add (.single .v2) .v2 .v8)⟩ ⟨(.v1, .v3), (.v1, .v6), (.v1, .v4), (.v1, .v7), (.v1,
    .v8), (.v3, .v6), (.v3, .v5), (.v3, .v7), (.v3, .v2), (.v6, .v5), (.v6, .v0), (.v6, .v2),
    (.v5, .v0), (.v4, .v2), (.v0, .v8)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v6),
    (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v6), (.v3, .v1), (.v3, .v7), (.v3, .v2), (.v5, .v6), (.v5, .v4),
    (.v5, .v0), (.v5, .v8), (.v6, .v4), (.v6, .v0), (.v6, .v2), (.v1, .v7), (.v1, .v8), (.v0,
    .v8)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7),
    (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v5, .v8), (.v7,
    .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v2, .v8), (.v0, .v8)⟩) (.degLt4 .v4 .v0
    .v3 .v5 .v6 .v7))))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5,
    .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v4), (.v5, .v0),
    (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩)
    (.branch .v4 .v5 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7,
    .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1)
    .v1 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v6),
    (.v3, .v7), (.v3, .v1), (.v3, .v5), (.v3, .v2), (.v6, .v7), (.v6, .v4), (.v6, .v0), (.v6,
    .v2), (.v7, .v1), (.v7, .v0), (.v7, .v8), (.v4, .v5), (.v1, .v8), (.v0, .v8)⟩) (.branch
    .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v3),
    (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8),
    (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v5, .v8), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v8,
    .v1), (.v8, .v2), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v5 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3),
    (.single .v5), (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.add
    (.single .v0) .v0 .v8) .v8 .v1)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v7), (.v3, .v2),
    (.v3, .v1), (.v5, .v6), (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v6, .v7), (.v6, .v2), (.v6,
    .v0), (.v7, .v4), (.v7, .v0), (.v2, .v8)⟩) (.kempe6 .v1 .v5 .v6 ⟨.v7, .v1, .v7, .v7,
    .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single .v2), (.single .v3), (.single .v7), (.add (.single
    .v4) .v4 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v2,
    .v3), (.v2, .v7), (.v2, .v4), (.v2, .v6), (.v2, .v8), (.v3, .v7), (.v3, .v5), (.v3, .v6),
    (.v3, .v1), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v5, .v0), (.v4, .v1), (.v0, .v8)⟩)))
    (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v4), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8), (.v4, .v2),
    (.v4, .v5), (.v4, .v1), (.v6, .v8), (.v6, .v2), (.v6, .v0), (.v6, .v7), (.v8, .v2), (.v8,
    .v0), (.v8, .v1), (.v3, .v5), (.v3, .v1), (.v0, .v7)⟩) (.degLt4 .v4 .v0 .v3 .v6 .v7
    .v8)))) (.branch .v4 .v6 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v7, .v7, .v3, .v4, .v7, .v7, .v7,
    .v7⟩ ⟨(.single .v2), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v2, .v6), (.v2, .v7),
    (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v3), (.v6, .v0), (.v7,
    .v1), (.v7, .v5), (.v7, .v0), (.v1, .v3), (.v1, .v8), (.v5, .v0)⟩) (.branch .v4 .v7
    (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single
    .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1),
    (.v4, .v2), (.v4, .v7), (.v5, .v8), (.v5, .v3), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8,
    .v2), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v6, .v0)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6
    .v8)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v5), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add
    (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7),
    (.v5, .v8), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4,
    .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single
    .v5), (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1),
    (.v5, .v7), (.v5, .v3), (.v5, .v0), (.v5, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2,
    .v6), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add
    (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v3),
    (.v5, .v0), (.v5, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0,
    .v7)⟩) (.branch .v5 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.single .v7), (.add (.single
    .v2) .v2 .v3), (.add (.add (.single .v0) .v0 .v8) .v8 .v1)⟩ ⟨(.v4, .v5), (.v4, .v6),
    (.v4, .v7), (.v4, .v2), (.v4, .v1), (.v5, .v6), (.v5, .v7), (.v5, .v3), (.v5, .v0), (.v6,
    .v7), (.v6, .v2), (.v6, .v0), (.v7, .v3), (.v7, .v0), (.v2, .v8)⟩) (.kempe6 .v1 .v5
    .v6 ⟨.v7, .v1, .v7, .v7, .v7, .v5, .v6, .v7, .v7⟩ ⟨(.single .v2), (.single .v4),
    (.single .v7), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v2, .v4), (.v2, .v7), (.v2, .v3), (.v2, .v6), (.v2, .v8), (.v4,
    .v7), (.v4, .v5), (.v4, .v6), (.v4, .v1), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v5, .v0),
    (.v3, .v1), (.v0, .v8)⟩)))) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add
    (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6, .v7), (.v6, .v2),
    (.v6, .v0), (.v6, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v4, .v5), (.v2, .v8), (.v0,
    .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8),
    (.v4, .v2), (.v4, .v5), (.v4, .v1), (.v6, .v8), (.v6, .v2), (.v6, .v0), (.v6, .v7), (.v8,
    .v2), (.v8, .v0), (.v8, .v1), (.v3, .v5), (.v3, .v1), (.v0, .v7)⟩) (.degLt4 .v4 .v0
    .v3 .v6 .v7 .v8)))) (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v7),
    (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v3),
    (.v5, .v0), (.v5, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v2, .v8), (.v0,
    .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8),
    (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v3), (.v5, .v0), (.v5, .v7), (.v8,
    .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.degLt4 .v4 .v0
    .v3 .v5 .v7 .v8))) (.branch .v4 .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6, .v6, .v3, .v4,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v1,
    .v6), (.v1, .v7), (.v1, .v4), (.v1, .v3), (.v1, .v8), (.v6, .v7), (.v6, .v2), (.v6, .v5),
    (.v6, .v0), (.v7, .v4), (.v7, .v3), (.v7, .v0), (.v2, .v3), (.v2, .v8), (.v5, .v0)⟩)
    (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))))) (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single
    .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v1),
    (.v6, .v8), (.v6, .v2), (.v6, .v0), (.v6, .v7), (.v8, .v2), (.v8, .v0), (.v8, .v1), (.v4,
    .v5), (.v4, .v1), (.v0, .v7)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v7, .v7,
    .v3, .v4, .v7, .v7, .v7, .v7⟩ ⟨(.single .v2), (.single .v7), (.single .v8), (.add
    (.single .v1) .v1 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6)⟩
    ⟨(.v2, .v7), (.v2, .v8), (.v2, .v4), (.v2, .v3), (.v2, .v6), (.v7, .v8), (.v7, .v1),
    (.v7, .v5), (.v7, .v0), (.v8, .v1), (.v8, .v3), (.v8, .v0), (.v1, .v3), (.v4, .v6), (.v5,
    .v0)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6, .v6, .v3, .v4, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v1, .v6), (.v1, .v8),
    (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v6, .v8), (.v6, .v2), (.v6, .v5), (.v6, .v0), (.v8,
    .v2), (.v8, .v3), (.v8, .v0), (.v2, .v3), (.v4, .v7), (.v5, .v0)⟩) (.degLt4 .v4 .v0
    .v3 .v5 .v6 .v7)))) (.degLt4 .v3 .v0 .v4 .v6 .v7 .v8)))) (.branch .v3 .v6 (.branch .v3
    .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8),
    (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v6), (.v5, .v0), (.v8,
    .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v4 .v5
    (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v4), (.add (.single
    .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v1),
    (.v3, .v7), (.v3, .v2), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v8), (.v6, .v4), (.v6,
    .v0), (.v6, .v2), (.v1, .v7), (.v1, .v8), (.v0, .v8)⟩) (.branch .v4 .v7 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1),
    (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2,
    .v6), (.v2, .v8), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v6, .v6,
    .v3, .v4, .v6, .v6, .v6, .v6⟩ ⟨(.single .v1), (.single .v6), (.single .v8), (.add
    (.single .v2) .v2 .v3), (.add (.single .v4) .v4 .v5), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v1, .v6), (.v1, .v8), (.v1, .v3), (.v1, .v4), (.v1, .v7), (.v6, .v8), (.v6, .v2),
    (.v6, .v5), (.v6, .v0), (.v8, .v2), (.v8, .v4), (.v8, .v0), (.v2, .v4), (.v3, .v7), (.v5,
    .v0)⟩) (.degLt4 .v4 .v0 .v3 .v6 .v7 .v8)))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch
    .v5 .v8 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v1) .v1 .v4),
    (.add (.single .v0) .v0 .v7), (.add (.single .v2) .v2 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v1), (.v3, .v7), (.v3, .v2), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v5, .v8), (.v6,
    .v4), (.v6, .v0), (.v6, .v2), (.v1, .v7), (.v1, .v8), (.v0, .v8)⟩) (.branch .v4 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3,
    .v1), (.v5, .v7), (.v5, .v4), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1),
    (.v2, .v6), (.v2, .v8), (.v0, .v8)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))) (.degLt4 .v5
    .v1 .v2 .v3 .v4 .v8)) (.degLt4 .v5 .v1 .v2 .v3 .v4 .v7)) (.degLt4 .v5 .v1 .v2 .v3 .v4
    .v6)))) (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8),
    (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v4), (.v5, .v0), (.v5, .v7), (.v8,
    .v2), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.degLt4 .v3 .v0
    .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8),
    (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4),
    (.v5, .v6), (.v5, .v0), (.v8, .v1), (.v8, .v2), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6,
    .v0)⟩) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))
  | _ =>
    (.branch .v3 .v4 (.branch .v3 .v5 (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8
    (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6)
    (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8)
    (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch
    .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch
    .v4 .v8 (.branch .v5 .v6 (.clique4 .v2 .v3 .v5 .v6) (.branch .v5 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single .v5),
    (.single .v7), (.single .v8), (.add (.single .v0) .v0 .v6), (.add (.add (.single .v1)
    .v1 .v4) .v4 .v2)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v8), (.v3, .v6), (.v3, .v1), (.v5,
    .v7), (.v5, .v8), (.v5, .v0), (.v5, .v2), (.v7, .v8), (.v7, .v0), (.v7, .v1), (.v8, .v0),
    (.v8, .v1), (.v6, .v2)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7,
    .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3,
    .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0),
    (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v8)⟩)
    (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch
    .v3 .v8 (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch .v4 .v6 (.clique4 .v2 .v3
    .v4 .v6) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6
    (.clique4 .v2 .v3 .v5 .v6) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8,
    .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0),
    (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v3), (.single .v5), (.single .v7), (.single .v8), (.add (.single .v0) .v0
    .v6), (.add (.add (.single .v1) .v1 .v4) .v4 .v2)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3,
    .v8), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v5, .v2), (.v7, .v8),
    (.v7, .v0), (.v7, .v1), (.v8, .v0), (.v8, .v1), (.v6, .v2)⟩) (.degLt4 .v5 .v1 .v4 .v6
    .v7 .v8))))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7
    .v8))))) (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch .v4 .v6 (.clique4 .v2 .v3
    .v4 .v6) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.clique4 .v2 .v3 .v5 .v6)
    (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v4), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v6), (.v4, .v7), (.v4, .v1),
    (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7,
    .v5), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single
    .v6), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add
    (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7),
    (.v6, .v8), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v3,
    .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))) (.branch .v5 .v6
    (.clique4 .v2 .v3 .v5 .v6) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8,
    .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0),
    (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7,
    .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7
    .v8))))) (.branch .v4 .v8 (.branch .v5 .v6 (.clique4 .v2 .v3 .v5 .v6) (.branch .v5 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3),
    (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3,
    .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1),
    (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v5), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2),
    (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v8)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8)))))))
    (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch
    .v4 .v6 (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3
    .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6,
    .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.single .v7),
    (.add (.single .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v4) .v4 .v2)⟩ ⟨(.v3,
    .v5), (.v3, .v6), (.v3, .v7), (.v3, .v8), (.v3, .v1), (.v5, .v6), (.v5, .v7), (.v5, .v0),
    (.v5, .v2), (.v6, .v7), (.v6, .v0), (.v6, .v2), (.v7, .v0), (.v7, .v1), (.v8, .v1)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v3), (.single .v5), (.single .v6), (.single .v8), (.add (.single .v0) .v0
    .v7), (.add (.add (.single .v1) .v1 .v4) .v4 .v2)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3,
    .v8), (.v3, .v7), (.v3, .v1), (.v5, .v6), (.v5, .v8), (.v5, .v0), (.v5, .v2), (.v6, .v8),
    (.v6, .v0), (.v6, .v2), (.v8, .v0), (.v8, .v1), (.v7, .v1)⟩) (.branch .v6 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8),
    (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4,
    .v2), (.v1, .v8), (.v6, .v0)⟩) (.branch .v7 .v8 (.clique4 .v1 .v3 .v7 .v8) (.degLt4
    .v7 .v2 .v4 .v5 .v6 .v8))))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.single
    .v7), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v4) .v4 .v2)⟩ ⟨(.v3,
    .v5), (.v3, .v6), (.v3, .v7), (.v3, .v8), (.v3, .v1), (.v5, .v6), (.v5, .v7), (.v5, .v0),
    (.v5, .v2), (.v6, .v7), (.v6, .v0), (.v6, .v2), (.v7, .v0), (.v7, .v1), (.v8, .v1)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v3), (.single .v5), (.single .v6), (.single .v8), (.add (.single .v0) .v0
    .v7), (.add (.add (.single .v1) .v1 .v4) .v4 .v2)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3,
    .v8), (.v3, .v7), (.v3, .v1), (.v5, .v6), (.v5, .v8), (.v5, .v0), (.v5, .v2), (.v6, .v8),
    (.v6, .v0), (.v6, .v2), (.v8, .v0), (.v8, .v1), (.v7, .v1)⟩) (.degLt4 .v5 .v1 .v4 .v6
    .v7 .v8)))))) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4
    .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.branch .v4 .v5 (.clique4 .v2
    .v3 .v4 .v5) (.branch .v4 .v6 (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4
    .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0,
    .v7)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3,
    .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0),
    (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4,
    .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single
    .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1),
    (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩))
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩
    ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single
    .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2),
    (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5,
    .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.degLt4 .v8 .v2 .v3 .v5 .v6
    .v7))))) (.branch .v5 .v8 (.kempe6 .v4 .v5 .v7 ⟨.v1, .v1, .v1, .v1, .v4, .v5, .v1,
    .v7, .v1⟩ ⟨(.single .v1), (.single .v2), (.single .v3), (.single .v4), (.add (.single
    .v5) .v5 .v8), (.add (.add (.single .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v2), (.v1, .v3),
    (.v1, .v4), (.v1, .v8), (.v1, .v0), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v6), (.v3,
    .v4), (.v3, .v5), (.v3, .v7), (.v4, .v8), (.v4, .v6), (.v5, .v0)⟩) (.branch .v6 .v7
    (.kempe6 .v4 .v5 .v7 ⟨.v1, .v1, .v1, .v1, .v4, .v5, .v1, .v7, .v1⟩ ⟨(.single .v0),
    (.single .v1), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v3) .v3 .v7),
    (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0, .v1), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0,
    .v8), (.v1, .v6), (.v1, .v2), (.v1, .v3), (.v1, .v4), (.v6, .v2), (.v6, .v7), (.v6, .v4),
    (.v2, .v3), (.v2, .v4), (.v3, .v4)⟩) (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v8), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v6), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v3, .v1),
    (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v8, .v0), (.v8, .v6), (.v8, .v1), (.v0,
    .v6), (.v0, .v7), (.v6, .v7)⟩) (.isoH919 ⟨.v7, .v1, .v8, .v3, .v0, .v2, .v6, .v4,
    .v5⟩)) (.degLt4 .v7 .v2 .v4 .v5 .v6 .v8))))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1),
    (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2,
    .v6), (.v5, .v7), (.v0, .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single
    .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1),
    (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3,
    .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0),
    (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩)) (.degLt4 .v6 .v1 .v3 .v5 .v7 .v8)))) (.branch
    .v5 .v8 (.kempe6 .v1 .v5 .v6 ⟨.v2, .v1, .v2, .v2, .v2, .v5, .v6, .v2, .v2⟩ ⟨(.single
    .v0), (.single .v2), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single .v4)
    .v4 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v0, .v2), (.v0, .v8), (.v0, .v5), (.v0,
    .v6), (.v0, .v7), (.v2, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v7), (.v8, .v5), (.v8, .v4),
    (.v8, .v1), (.v3, .v4), (.v3, .v1), (.v4, .v1)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3,
    .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0),
    (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8
    .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v8 (.kempe6 .v4 .v5 .v7 ⟨.v2, .v2, .v2, .v2, .v4,
    .v5, .v2, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.add (.single
    .v4) .v4 .v6), (.add (.single .v3) .v3 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0,
    .v2), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v2, .v5), (.v2, .v4), (.v2, .v3),
    (.v2, .v1), (.v5, .v6), (.v5, .v3), (.v5, .v8), (.v4, .v3), (.v4, .v1), (.v3, .v1)⟩)
    (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v6 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single
    .v7), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v2) .v2 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v1), (.v3, .v5), (.v3, .v2),
    (.v7, .v8), (.v7, .v1), (.v7, .v0), (.v7, .v6), (.v8, .v1), (.v8, .v0), (.v8, .v6), (.v4,
    .v5), (.v4, .v2), (.v0, .v6)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8 .v2
    .v3 .v4 .v5 .v6)))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v6 .v7 .v8)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3,
    .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0),
    (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8
    .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6 .v1 .v5 .v6 ⟨.v0,
    .v1, .v0, .v0, .v0, .v5, .v6, .v0, .v0⟩ ⟨(.single .v0), (.single .v2), (.single .v3),
    (.single .v4), (.add (.single .v6) .v6 .v7), (.add (.add (.single .v1) .v1 .v8) .v8 .v5)⟩
    ⟨(.v0, .v2), (.v0, .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v2, .v3), (.v2, .v4),
    (.v2, .v6), (.v2, .v5), (.v3, .v4), (.v3, .v7), (.v3, .v1), (.v4, .v6), (.v4, .v1), (.v7,
    .v1)⟩) (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8),
    (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v8,
    .v1), (.v8, .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v6 .v1
    .v3 .v5 .v7 .v8))) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))))) (.branch .v4 .v7 (.clique4
    .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3,
    .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1),
    (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch
    .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6,
    .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5,
    .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4),
    (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4,
    .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7),
    (.v6, .v0), (.v1, .v8)⟩)) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))) (.branch .v5 .v8 (.branch
    .v6 .v7 (.kempe6 .v4 .v5 .v7 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0, .v7, .v0⟩ ⟨(.single
    .v0), (.single .v1), (.single .v3), (.add (.single .v2) .v2 .v4), (.add (.single .v6)
    .v6 .v7), (.add (.single .v5) .v5 .v8)⟩ ⟨(.v0, .v1), (.v0, .v3), (.v0, .v2), (.v0,
    .v6), (.v0, .v5), (.v1, .v3), (.v1, .v4), (.v1, .v7), (.v1, .v8), (.v3, .v2), (.v3, .v7),
    (.v3, .v5), (.v2, .v6), (.v2, .v5), (.v6, .v5)⟩) (.kempe6 .v4 .v6 .v7 ⟨.v1, .v1,
    .v1, .v1, .v4, .v1, .v6, .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v3) .v3 .v7), (.add (.single .v4) .v4 .v8)⟩
    ⟨(.v0, .v1), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v5), (.v1, .v2),
    (.v1, .v3), (.v1, .v4), (.v5, .v2), (.v5, .v3), (.v5, .v8), (.v2, .v3), (.v2, .v4), (.v3,
    .v4)⟩)) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6, .v8), (.v6, .v2), (.v6, .v0),
    (.v6, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0, .v7)⟩)
    (.kempe6 .v3 .v6 .v8 ⟨.v1, .v1, .v1, .v3, .v1, .v1, .v6, .v1, .v8⟩ ⟨(.single .v1),
    (.single .v2), (.single .v3), (.single .v5), (.add (.single .v6) .v6 .v7), (.add (.add
    (.single .v0) .v0 .v8) .v8 .v4)⟩ ⟨(.v1, .v2), (.v1, .v3), (.v1, .v5), (.v1, .v7),
    (.v1, .v0), (.v2, .v3), (.v2, .v5), (.v2, .v6), (.v2, .v4), (.v3, .v5), (.v3, .v7), (.v3,
    .v4), (.v5, .v6), (.v5, .v0), (.v6, .v0)⟩)) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v8), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v6), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v3, .v1),
    (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v8, .v0), (.v8, .v6), (.v8, .v1), (.v0,
    .v6), (.v0, .v7), (.v6, .v7)⟩) (.degLt4 .v7 .v2 .v4 .v5 .v6 .v8)) (.degLt4 .v6 .v1
    .v3 .v4 .v7 .v8))))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6, .v8), (.v6, .v2),
    (.v6, .v0), (.v6, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0,
    .v7)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7))) (.degLt4
    .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch .v3 .v8 (.branch .v4 .v5 (.clique4 .v2 .v3 .v4
    .v5) (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v7), (.v4, .v2), (.v4, .v6),
    (.v4, .v1), (.v7, .v5), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v5, .v8), (.v0, .v8)⟩)
    (.kempe6 .v4 .v5 .v8 ⟨.v1, .v1, .v1, .v1, .v4, .v5, .v1, .v1, .v8⟩ ⟨(.single .v1),
    (.single .v2), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v7), (.add (.add
    (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v2), (.v1, .v3), (.v1, .v4), (.v1, .v7),
    (.v1, .v0), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v6), (.v3, .v4), (.v3, .v5), (.v3,
    .v8), (.v4, .v7), (.v4, .v6), (.v5, .v0)⟩)) (.branch .v5 .v8 (.branch .v6 .v7 (.branch
    .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩))) (.branch .v7 .v8 (.branch .v6 .v8
    (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3,
    .v5, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8),
    (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8,
    .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0, .v7)⟩)) (.degLt4 .v7 .v2
    .v3 .v5 .v6 .v8))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v5) .v5 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v6, .v7), (.v6, .v8), (.v6, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3,
    .v5, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩) (.degLt4 .v8 .v2
    .v4 .v5 .v6 .v7))) (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v3 .v6 .v7 ⟨.v1, .v1,
    .v1, .v3, .v1, .v1, .v6, .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v8),
    (.add (.single .v3) .v3 .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v4) .v4 .v7)⟩
    ⟨(.v0, .v1), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v1, .v8), (.v1, .v3),
    (.v1, .v2), (.v1, .v4), (.v8, .v3), (.v8, .v6), (.v8, .v7), (.v3, .v2), (.v3, .v4), (.v2,
    .v4)⟩) (.isoH919 ⟨.v5, .v2, .v6, .v3, .v0, .v1, .v7, .v4, .v8⟩)) (.degLt4 .v7 .v2
    .v3 .v5 .v6 .v8))))) (.branch .v5 .v7 (.kempe6 .v1 .v5 .v6 ⟨.v2, .v1, .v2, .v2, .v2,
    .v5, .v6, .v2, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v7), (.add (.single
    .v3) .v3 .v5), (.add (.single .v4) .v4 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0,
    .v2), (.v0, .v7), (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v2, .v7), (.v2, .v3), (.v2, .v4),
    (.v2, .v8), (.v7, .v5), (.v7, .v4), (.v7, .v1), (.v3, .v4), (.v3, .v1), (.v4, .v1)⟩)
    (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v5) .v5 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v6, .v7), (.v6, .v8), (.v6, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3,
    .v5, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4,
    .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7),
    (.v5, .v0), (.v1, .v8)⟩))) (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v1), (.v4, .v6), (.v4, .v2),
    (.v4, .v7), (.v4, .v1), (.v6, .v2), (.v6, .v0), (.v6, .v8), (.v5, .v0), (.v5, .v8), (.v0,
    .v8)⟩) (.degLt4 .v6 .v1 .v3 .v5 .v7 .v8))) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))) (.branch
    .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v7), (.add (.add
    (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v8), (.v3, .v1),
    (.v3, .v2), (.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v5, .v8), (.v5, .v7), (.v5,
    .v0), (.v8, .v1), (.v8, .v0), (.v7, .v0)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v2, .v2, .v2, .v2,
    .v4, .v5, .v2, .v2, .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.add (.single
    .v4) .v4 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0,
    .v2), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v2, .v5), (.v2, .v4), (.v2, .v1),
    (.v2, .v3), (.v5, .v6), (.v5, .v7), (.v5, .v3), (.v4, .v1), (.v4, .v3), (.v1, .v3)⟩))
    (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5
    .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6
    .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8))
    (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v7), (.add (.add (.single .v0)
    .v0 .v6) .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v4,
    .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v5, .v8), (.v5, .v7), (.v5, .v0), (.v8, .v1),
    (.v8, .v0), (.v7, .v0)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩)
    (.branch .v6 .v8 (.kempe6 .v1 .v5 .v6 ⟨.v0, .v1, .v0, .v0, .v0, .v5, .v6, .v0, .v0⟩
    ⟨(.single .v0), (.single .v2), (.single .v3), (.single .v4), (.add (.single .v6) .v6
    .v8), (.add (.add (.single .v1) .v1 .v7) .v7 .v5)⟩ ⟨(.v0, .v2), (.v0, .v3), (.v0,
    .v4), (.v0, .v6), (.v0, .v5), (.v2, .v3), (.v2, .v4), (.v2, .v6), (.v2, .v5), (.v3, .v4),
    (.v3, .v8), (.v3, .v1), (.v4, .v6), (.v4, .v1), (.v8, .v1)⟩) (.degLt4 .v6 .v1 .v3 .v5
    .v7 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v6 .v8 (.clique4
    .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩
    ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single
    .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6,
    .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5
    .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8)))))) (.branch
    .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7,
    .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0
    .v5 .v6 .v7) (.kempe6 .v3 .v6 .v7 ⟨.v1, .v1, .v1, .v3, .v1, .v1, .v6, .v7, .v1⟩ ⟨(.single
    .v0), (.single .v1), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v4)
    .v4 .v7), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0, .v1), (.v0, .v5), (.v0, .v6), (.v0,
    .v7), (.v0, .v8), (.v1, .v5), (.v1, .v2), (.v1, .v4), (.v1, .v3), (.v5, .v2), (.v5, .v7),
    (.v5, .v3), (.v2, .v4), (.v2, .v3), (.v4, .v3)⟩))) (.branch .v5 .v8 (.branch .v6 .v7
    (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v6),
    (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2),
    (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1,
    .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single
    .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩))) (.branch .v6 .v8 (.clique4 .v0 .v5
    .v6 .v8) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v3, .v1),
    (.v6, .v7), (.v6, .v2), (.v6, .v0), (.v6, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2,
    .v5), (.v4, .v1), (.v0, .v8)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add
    (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2),
    (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1,
    .v8)⟩) (.degLt4 .v8 .v2 .v4 .v5 .v6 .v7))) (.branch .v6 .v8 (.kempe6 .v3 .v6 .v7 ⟨.v1,
    .v1, .v1, .v3, .v1, .v1, .v6, .v7, .v1⟩ ⟨(.single .v1), (.single .v2), (.single .v3),
    (.single .v5), (.add (.single .v6) .v6 .v8), (.add (.add (.single .v0) .v0 .v7) .v7 .v4)⟩
    ⟨(.v1, .v2), (.v1, .v3), (.v1, .v5), (.v1, .v8), (.v1, .v0), (.v2, .v3), (.v2, .v5),
    (.v2, .v6), (.v2, .v4), (.v3, .v5), (.v3, .v8), (.v3, .v4), (.v5, .v6), (.v5, .v0), (.v6,
    .v0)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8))))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v3, .v1),
    (.v6, .v7), (.v6, .v2), (.v6, .v0), (.v6, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2,
    .v5), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v1
    .v3 .v4 .v5 .v7)))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5
    .v6 .v7 .v8))))) (.branch .v4 .v5 (.clique4 .v2 .v3 .v4 .v5) (.branch .v4 .v6 (.branch
    .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v7),
    (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v4, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v3),
    (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v5,
    .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v3),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8),
    (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v8,
    .v1), (.v8, .v5), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v5, .v0)⟩) (.branch .v6 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4),
    (.single .v5), (.single .v6), (.single .v7), (.add (.single .v0) .v0 .v8), (.add (.add
    (.single .v1) .v1 .v3) .v3 .v2)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v7), (.v4, .v8),
    (.v4, .v1), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v5, .v2), (.v6, .v7), (.v6, .v0), (.v6,
    .v2), (.v7, .v0), (.v7, .v1), (.v8, .v1)⟩) (.branch .v7 .v8 (.clique4 .v1 .v4 .v7 .v8)
    (.degLt4 .v7 .v2 .v3 .v5 .v6 .v8))))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v7),
    (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v4, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v3),
    (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v5,
    .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v3),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8),
    (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v8,
    .v1), (.v8, .v5), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1
    .v4 .v6 .v7 .v8)))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4),
    (.single .v7), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4,
    .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v7, .v5), (.v7, .v0), (.v7, .v1), (.v2, .v6),
    (.v5, .v8), (.v0, .v8)⟩) (.kempe6 .v4 .v5 .v8 ⟨.v2, .v2, .v2, .v2, .v4, .v5, .v2,
    .v2, .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.single .v7), (.add (.single
    .v4) .v4 .v6), (.add (.add (.single .v1) .v1 .v3) .v1 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5),
    (.v0, .v7), (.v0, .v6), (.v0, .v8), (.v2, .v5), (.v2, .v7), (.v2, .v4), (.v2, .v1), (.v5,
    .v7), (.v5, .v6), (.v5, .v3), (.v7, .v4), (.v7, .v1), (.v4, .v1)⟩)) (.branch .v5 .v8
    (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v4), (.single
    .v6), (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8),
    (.v6, .v7), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v3,
    .v2), (.v1, .v8), (.v5, .v0)⟩) (.degLt4 .v8 .v2 .v3 .v4 .v6 .v7))) (.branch .v7 .v8
    (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v4), (.single .v7), (.single .v8), (.add (.single
    .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6)⟩ ⟨(.v4,
    .v7), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v6), (.v7, .v8), (.v7, .v1), (.v7, .v5),
    (.v7, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v3, .v2), (.v3, .v6), (.v2, .v6)⟩))
    (.degLt4 .v7 .v2 .v3 .v5 .v6 .v8))) (.branch .v6 .v8 (.kempe6 .v4 .v5 .v8 ⟨.v2, .v2,
    .v2, .v2, .v4, .v5, .v2, .v2, .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v6),
    (.add (.single .v3) .v3 .v5), (.add (.single .v4) .v4 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v0, .v2), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v2, .v6), (.v2, .v3),
    (.v2, .v4), (.v2, .v1), (.v6, .v5), (.v6, .v4), (.v6, .v8), (.v3, .v4), (.v3, .v1), (.v4,
    .v1)⟩) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v6)))) (.branch .v5 .v7 (.kempe6 .v1 .v5 .v6 ⟨.v2,
    .v1, .v2, .v2, .v2, .v5, .v6, .v2, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v7),
    (.add (.single .v3) .v3 .v5), (.add (.single .v4) .v4 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v0, .v2), (.v0, .v7), (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v2, .v7), (.v2, .v3),
    (.v2, .v4), (.v2, .v8), (.v7, .v5), (.v7, .v4), (.v7, .v1), (.v3, .v4), (.v3, .v1), (.v4,
    .v1)⟩) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v5) .v5 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v6), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v6, .v7), (.v6, .v8), (.v6, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3,
    .v5, .v4⟩ ⟨(.single .v4), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v3),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v6), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v7,
    .v1), (.v7, .v5), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v5, .v0)⟩) (.degLt4 .v8 .v2
    .v3 .v4 .v6 .v7))) (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3,
    .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3, .v1), (.v4, .v6), (.v4, .v2), (.v4, .v7),
    (.v4, .v1), (.v6, .v2), (.v6, .v0), (.v6, .v8), (.v5, .v0), (.v5, .v8), (.v0, .v8)⟩)
    (.degLt4 .v6 .v1 .v3 .v5 .v7 .v8))) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))) (.branch .v4
    .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0,
    .v7)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v7 .v8 (.branch .v6 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3,
    .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0),
    (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4,
    .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single
    .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1),
    (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩))
    (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)))) (.branch .v6 .v7 (.kempe6 .v4 .v5 .v7 ⟨.v2, .v2,
    .v2, .v2, .v4, .v5, .v2, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v6),
    (.add (.single .v3) .v3 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v4) .v4 .v8)⟩
    ⟨(.v0, .v2), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v2, .v6), (.v2, .v3),
    (.v2, .v1), (.v2, .v4), (.v6, .v5), (.v6, .v7), (.v6, .v4), (.v3, .v1), (.v3, .v4), (.v1,
    .v4)⟩) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1),
    (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2,
    .v6), (.v5, .v7), (.v0, .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single
    .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1),
    (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩)
    (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)) (.degLt4 .v6 .v1 .v3 .v5 .v7 .v8)))) (.branch .v5
    .v8 (.kempe6 .v1 .v5 .v6 ⟨.v2, .v1, .v2, .v2, .v2, .v5, .v6, .v2, .v2⟩ ⟨(.single
    .v0), (.single .v2), (.single .v8), (.add (.single .v3) .v3 .v5), (.add (.single .v4)
    .v4 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v0, .v2), (.v0, .v8), (.v0, .v5), (.v0,
    .v6), (.v0, .v7), (.v2, .v8), (.v2, .v3), (.v2, .v4), (.v2, .v7), (.v8, .v5), (.v8, .v4),
    (.v8, .v1), (.v3, .v4), (.v3, .v1), (.v4, .v1)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7 .v8))))
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5
    .v6 .v7) (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)))
    (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.isoH919
    ⟨.v7, .v0, .v8, .v5, .v1, .v2, .v4, .v6, .v3⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7))
    (.degLt4 .v8 .v2 .v3 .v4 .v5 .v6))) (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8
    (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.isoH919 ⟨.v3, .v2, .v4, .v5, .v1, .v0,
    .v7, .v6, .v8⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.degLt4 .v8 .v2 .v3 .v4
    .v5 .v6))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch
    .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩)
    (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v1),
    (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8,
    .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v6 .v1 .v3 .v5 .v7
    .v8))) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v6 .v7 .v8)
    (.kempe6 .v1 .v5 .v6 ⟨.v0, .v1, .v2, .v0, .v4, .v5, .v6, .v4, .v2⟩ ⟨(.single .v0),
    (.single .v7), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5),
    (.add (.single .v4) .v4 .v6)⟩ ⟨(.v0, .v7), (.v0, .v8), (.v0, .v3), (.v0, .v5), (.v0,
    .v6), (.v7, .v8), (.v7, .v1), (.v7, .v5), (.v7, .v4), (.v8, .v1), (.v8, .v2), (.v8, .v6),
    (.v3, .v2), (.v1, .v4), (.v2, .v4)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8
    .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v6
    .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v1 .v5 .v6 ⟨.v0, .v1, .v2, .v3, .v0, .v5,
    .v6, .v3, .v2⟩ ⟨(.single .v0), (.single .v7), (.single .v8), (.add (.single .v1)
    .v1 .v4), (.add (.single .v3) .v3 .v5), (.add (.single .v2) .v2 .v6)⟩ ⟨(.v0, .v7),
    (.v0, .v8), (.v0, .v4), (.v0, .v5), (.v0, .v6), (.v7, .v8), (.v7, .v1), (.v7, .v3), (.v7,
    .v6), (.v8, .v1), (.v8, .v5), (.v8, .v2), (.v1, .v3), (.v4, .v2), (.v3, .v2)⟩)) (.degLt4
    .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1 .v4 .v6
    .v7 .v8)))))) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single
    .v6), (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8),
    (.v6, .v7), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v3,
    .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v8), (.add
    (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v4, .v6), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v3),
    (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v5,
    .v0)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v3),
    (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v5, .v7), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v7,
    .v1), (.v7, .v6), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v6, .v0)⟩) (.branch .v6 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4),
    (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4,
    .v7), (.v5, .v8), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v8, .v1), (.v8, .v6), (.v8, .v0),
    (.v3, .v2), (.v1, .v7), (.v6, .v0)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8))))) (.branch
    .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v4), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single .v2)
    .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4,
    .v2), (.v4, .v8), (.v5, .v7), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6),
    (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v6, .v0)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7)))
    (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2),
    (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v8)⟩) (.branch .v6 .v8 (.kempe6 .v4 .v5 .v8 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0,
    .v0, .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v3), (.single .v5), (.add (.single
    .v4) .v4 .v7), (.add (.add (.single .v1) .v1 .v8) .v8 .v6)⟩ ⟨(.v0, .v2), (.v0, .v3),
    (.v0, .v5), (.v0, .v7), (.v0, .v1), (.v2, .v3), (.v2, .v5), (.v2, .v4), (.v2, .v6), (.v3,
    .v5), (.v3, .v4), (.v3, .v1), (.v5, .v7), (.v5, .v6), (.v4, .v1)⟩) (.degLt4 .v8 .v2
    .v3 .v4 .v5 .v6))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5
    .v6 .v8) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3,
    .v5, .v4⟩ ⟨(.single .v5), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v3),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v5, .v6), (.v5, .v7),
    (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v6, .v7), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v7,
    .v1), (.v7, .v4), (.v7, .v0), (.v1, .v4), (.v1, .v8), (.v4, .v8)⟩) (.degLt4 .v8 .v2
    .v3 .v4 .v6 .v7))) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v3 .v4
    .v7 .v8))) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v6 .v7 .v8)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v6, .v6, .v4⟩ ⟨(.single .v4),
    (.single .v7), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6)⟩ ⟨(.v4, .v7), (.v4, .v8), (.v4, .v1), (.v4, .v5), (.v4,
    .v2), (.v7, .v8), (.v7, .v1), (.v7, .v0), (.v7, .v6), (.v8, .v1), (.v8, .v0), (.v8, .v6),
    (.v3, .v5), (.v3, .v2), (.v0, .v6)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8
    .v2 .v3 .v4 .v5 .v6)))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6, .v7), (.v6, .v2),
    (.v6, .v0), (.v6, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v5), (.v4, .v1), (.v0,
    .v8)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7)))) (.branch
    .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2),
    (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v7)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3,
    .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0),
    (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)) (.degLt4 .v6
    .v1 .v3 .v4 .v7 .v8)))) (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8 (.kempe6 .v4
    .v5 .v7 ⟨.v0, .v0, .v0, .v0, .v4, .v5, .v0, .v7, .v0⟩ ⟨(.single .v0), (.single
    .v1), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v3) .v3 .v5), (.add
    (.single .v6) .v6 .v7)⟩ ⟨(.v0, .v1), (.v0, .v8), (.v0, .v2), (.v0, .v3), (.v0, .v6),
    (.v1, .v8), (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v8, .v4), (.v8, .v5), (.v8, .v7), (.v2,
    .v3), (.v2, .v6), (.v5, .v6)⟩) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v5, .v3, .v5, .v3⟩ ⟨(.single .v3), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8),
    (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4,
    .v1), (.v4, .v8), (.v1, .v8)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2
    .v3 .v4 .v5 .v6))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6, .v8), (.v6, .v2),
    (.v6, .v0), (.v6, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0,
    .v7)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7))) (.degLt4
    .v4 .v0 .v5 .v6 .v7 .v8)))))))) (.branch .v3 .v6 (.branch .v3 .v7 (.branch .v3 .v8 (.branch
    .v4 .v5 (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.clique4 .v1 .v3
    .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3),
    (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3,
    .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0),
    (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v8),
    (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v3, .v6), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4),
    (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5,
    .v0)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.single .v7), (.add (.single
    .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v4) .v4 .v2)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v7), (.v3, .v8), (.v3, .v1), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v5, .v2), (.v6,
    .v7), (.v6, .v0), (.v6, .v2), (.v7, .v0), (.v7, .v1), (.v8, .v1)⟩) (.branch .v7 .v8
    (.clique4 .v1 .v3 .v7 .v8) (.degLt4 .v7 .v2 .v4 .v5 .v6 .v8))))) (.branch .v5 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single
    .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8),
    (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4,
    .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add
    (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v3, .v6), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4),
    (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5,
    .v0)⟩) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8))))))) (.branch .v4 .v6 (.clique4 .v2 .v3 .v4
    .v6) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4
    .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.branch .v4 .v5 (.branch .v4 .v6 (.clique4
    .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8),
    (.add (.single .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v8), (.v4, .v1),
    (.v4, .v2), (.v5, .v8), (.v5, .v7), (.v5, .v0), (.v8, .v1), (.v8, .v0), (.v7, .v0)⟩)
    (.kempe6 .v3 .v5 .v8 ⟨.v1, .v1, .v1, .v3, .v1, .v5, .v1, .v1, .v8⟩ ⟨(.single .v1),
    (.single .v2), (.single .v3), (.single .v4), (.add (.single .v5) .v5 .v7), (.add (.add
    (.single .v0) .v0 .v6) .v0 .v8)⟩ ⟨(.v1, .v2), (.v1, .v3), (.v1, .v4), (.v1, .v7),
    (.v1, .v0), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v6), (.v3, .v4), (.v3, .v7), (.v3,
    .v6), (.v4, .v5), (.v4, .v8), (.v5, .v0)⟩)) (.branch .v5 .v8 (.branch .v6 .v7 (.branch
    .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩))) (.branch .v7 .v8 (.branch .v6 .v8
    (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4,
    .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8),
    (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8,
    .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0, .v7)⟩)) (.degLt4 .v7 .v2
    .v4 .v5 .v6 .v8))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v4, .v8), (.v4, .v5),
    (.v4, .v2), (.v4, .v1), (.v8, .v0), (.v8, .v6), (.v8, .v1), (.v0, .v6), (.v0, .v7), (.v6,
    .v7)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4,
    .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩) (.degLt4 .v8 .v2
    .v3 .v5 .v6 .v7))) (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v3 .v5 .v8 ⟨.v1, .v1,
    .v1, .v3, .v1, .v5, .v1, .v1, .v8⟩ ⟨(.single .v0), (.single .v1), (.single .v6),
    (.single .v8), (.add (.single .v4) .v4 .v5), (.add (.single .v3) .v3 .v7)⟩ ⟨(.v0,
    .v1), (.v0, .v6), (.v0, .v8), (.v0, .v5), (.v0, .v7), (.v1, .v6), (.v1, .v8), (.v1, .v4),
    (.v1, .v3), (.v6, .v8), (.v6, .v5), (.v6, .v3), (.v8, .v4), (.v8, .v7), (.v4, .v3)⟩)
    (.isoH919 ⟨.v7, .v1, .v8, .v3, .v0, .v2, .v5, .v4, .v6⟩)) (.degLt4 .v7 .v2 .v4 .v5
    .v6 .v8))))) (.branch .v5 .v7 (.kempe6 .v1 .v5 .v6 ⟨.v2, .v1, .v2, .v2, .v2, .v5, .v6,
    .v2, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v7), (.add (.single .v4) .v4 .v5),
    (.add (.single .v3) .v3 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v2), (.v0, .v7),
    (.v0, .v5), (.v0, .v6), (.v0, .v8), (.v2, .v7), (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v7,
    .v5), (.v7, .v3), (.v7, .v1), (.v4, .v3), (.v4, .v1), (.v3, .v1)⟩) (.branch .v5 .v8
    (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8), (.add
    (.single .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4),
    (.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v1), (.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4,
    .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v8, .v6), (.v8, .v0), (.v6, .v0)⟩) (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩))) (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v8), (.v3, .v2), (.v3, .v1), (.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v1), (.v5,
    .v8), (.v5, .v2), (.v5, .v0), (.v8, .v6), (.v8, .v0), (.v6, .v0)⟩) (.degLt4 .v6 .v1
    .v4 .v5 .v7 .v8))) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8)))) (.branch .v5 .v6 (.branch .v5
    .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7),
    (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v7,
    .v5), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v5, .v8), (.v0, .v8)⟩) (.kempe6 .v3 .v5
    .v8 ⟨.v2, .v2, .v2, .v3, .v2, .v5, .v2, .v2, .v8⟩ ⟨(.single .v0), (.single .v2),
    (.single .v5), (.single .v7), (.add (.single .v3) .v3 .v6), (.add (.add (.single .v1)
    .v1 .v4) .v1 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v7), (.v0, .v6), (.v0, .v8), (.v2,
    .v5), (.v2, .v7), (.v2, .v3), (.v2, .v1), (.v5, .v7), (.v5, .v6), (.v5, .v4), (.v7, .v3),
    (.v7, .v1), (.v3, .v1)⟩)) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4
    .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5,
    .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1)
    .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6),
    (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6,
    .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.degLt4
    .v8 .v2 .v3 .v4 .v6 .v7))) (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3),
    (.single .v7), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3,
    .v6), (.v7, .v8), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0),
    (.v4, .v2), (.v4, .v6), (.v2, .v6)⟩)) (.degLt4 .v7 .v2 .v4 .v5 .v6 .v8))) (.branch
    .v6 .v8 (.kempe6 .v3 .v5 .v8 ⟨.v2, .v2, .v2, .v3, .v2, .v5, .v2, .v2, .v8⟩ ⟨(.single
    .v0), (.single .v2), (.single .v6), (.add (.single .v4) .v4 .v5), (.add (.single .v3)
    .v3 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v2), (.v0, .v6), (.v0, .v5), (.v0,
    .v7), (.v0, .v8), (.v2, .v6), (.v2, .v4), (.v2, .v3), (.v2, .v1), (.v6, .v5), (.v6, .v3),
    (.v6, .v8), (.v4, .v3), (.v4, .v1), (.v3, .v1)⟩) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v6))))
    (.branch .v5 .v7 (.kempe6 .v1 .v5 .v6 ⟨.v2, .v1, .v2, .v2, .v2, .v5, .v6, .v2, .v2⟩
    ⟨(.single .v0), (.single .v2), (.single .v7), (.add (.single .v4) .v4 .v5), (.add (.single
    .v3) .v3 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v2), (.v0, .v7), (.v0, .v5),
    (.v0, .v6), (.v0, .v8), (.v2, .v7), (.v2, .v4), (.v2, .v3), (.v2, .v8), (.v7, .v5), (.v7,
    .v3), (.v7, .v1), (.v4, .v3), (.v4, .v1), (.v3, .v1)⟩) (.branch .v5 .v8 (.branch .v6
    .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8),
    (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v8,
    .v1), (.v8, .v6), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v7 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3),
    (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3,
    .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0),
    (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.degLt4 .v8 .v2 .v3 .v4 .v6 .v7))) (.branch .v6
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v3), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2)
    .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3,
    .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v8, .v1), (.v8, .v6),
    (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.degLt4 .v6 .v1 .v4 .v5 .v7 .v8)))
    (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8))))))) (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch
    .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2),
    (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8,
    .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.kempe6 .v3 .v5 .v8 ⟨.v1,
    .v1, .v1, .v3, .v1, .v5, .v1, .v1, .v8⟩ ⟨(.single .v1), (.single .v2), (.single .v3),
    (.single .v6), (.add (.single .v5) .v5 .v7), (.add (.add (.single .v0) .v0 .v8) .v8 .v4)⟩
    ⟨(.v1, .v2), (.v1, .v3), (.v1, .v6), (.v1, .v7), (.v1, .v0), (.v2, .v3), (.v2, .v6),
    (.v2, .v5), (.v2, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v4), (.v6, .v5), (.v6, .v0), (.v5,
    .v0)⟩)) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩
    ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single
    .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2),
    (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6,
    .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩))) (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1),
    (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2,
    .v6), (.v5, .v7), (.v0, .v7)⟩)) (.degLt4 .v7 .v2 .v4 .v5 .v6 .v8))) (.degLt4 .v5 .v1
    .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2),
    (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v7)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.degLt4
    .v4 .v0 .v5 .v6 .v7 .v8)))))) (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.clique4
    .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v7),
    (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7), (.v4, .v1),
    (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8),
    (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6,
    .v7), (.v6, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3,
    .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2)
    .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4),
    (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4,
    .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩)) (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7),
    (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.degLt4 .v8 .v2 .v4 .v5 .v6 .v7)))))
    (.branch .v5 .v8 (.kempe6 .v3 .v5 .v7 ⟨.v1, .v1, .v1, .v3, .v1, .v5, .v1, .v7, .v1⟩
    ⟨(.single .v1), (.single .v2), (.single .v3), (.single .v4), (.add (.single .v5) .v5
    .v8), (.add (.add (.single .v0) .v0 .v6) .v0 .v7)⟩ ⟨(.v1, .v2), (.v1, .v3), (.v1,
    .v4), (.v1, .v8), (.v1, .v0), (.v2, .v3), (.v2, .v4), (.v2, .v5), (.v2, .v6), (.v3, .v4),
    (.v3, .v8), (.v3, .v6), (.v4, .v5), (.v4, .v7), (.v5, .v0)⟩) (.branch .v6 .v7 (.kempe6
    .v3 .v5 .v7 ⟨.v1, .v1, .v1, .v3, .v1, .v5, .v1, .v7, .v1⟩ ⟨(.single .v0), (.single
    .v1), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v4) .v4 .v7), (.add
    (.single .v3) .v3 .v8)⟩ ⟨(.v0, .v1), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0, .v8),
    (.v1, .v6), (.v1, .v2), (.v1, .v4), (.v1, .v3), (.v6, .v2), (.v6, .v7), (.v6, .v3), (.v2,
    .v4), (.v2, .v3), (.v4, .v3)⟩) (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single
    .v8), (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1)
    .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v4, .v8),
    (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v8, .v0), (.v8, .v6), (.v8, .v1), (.v0, .v6), (.v0,
    .v7), (.v6, .v7)⟩) (.isoH919 ⟨.v6, .v2, .v5, .v3, .v0, .v1, .v7, .v4, .v8⟩)) (.degLt4
    .v7 .v2 .v3 .v5 .v6 .v8))))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v8) .v8 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v7), (.v3, .v2), (.v3, .v1), (.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v1), (.v5,
    .v7), (.v5, .v2), (.v5, .v0), (.v7, .v6), (.v7, .v0), (.v6, .v0)⟩) (.branch .v6 .v8
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩
    ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single
    .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2),
    (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5,
    .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1,
    .v8)⟩)) (.degLt4 .v6 .v1 .v4 .v5 .v7 .v8)))) (.branch .v5 .v8 (.kempe6 .v1 .v5 .v6
    ⟨.v2, .v1, .v2, .v2, .v2, .v5, .v6, .v2, .v2⟩ ⟨(.single .v0), (.single .v2), (.single
    .v8), (.add (.single .v4) .v4 .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v1)
    .v1 .v7)⟩ ⟨(.v0, .v2), (.v0, .v8), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v2, .v8),
    (.v2, .v4), (.v2, .v3), (.v2, .v7), (.v8, .v5), (.v8, .v3), (.v8, .v1), (.v4, .v3), (.v4,
    .v1), (.v3, .v1)⟩) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8))))) (.branch .v4 .v8 (.clique4
    .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v3), (.single .v4),
    (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4,
    .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6),
    (.v5, .v7), (.v0, .v7)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v7 .v8
    (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩
    ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single
    .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2),
    (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5,
    .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1,
    .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)))) (.branch .v6 .v7 (.kempe6 .v3 .v5 .v7
    ⟨.v2, .v2, .v2, .v3, .v2, .v5, .v2, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single
    .v6), (.add (.single .v4) .v4 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v3)
    .v3 .v8)⟩ ⟨(.v0, .v2), (.v0, .v6), (.v0, .v5), (.v0, .v7), (.v0, .v8), (.v2, .v6),
    (.v2, .v4), (.v2, .v1), (.v2, .v3), (.v6, .v5), (.v6, .v7), (.v6, .v3), (.v4, .v1), (.v4,
    .v3), (.v1, .v3)⟩) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v7 (.branch .v5
    .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.single .v0)
    .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3,
    .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0),
    (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0, .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v5,
    .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4, .v2),
    (.v1, .v8), (.v6, .v0)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1,
    .v8)⟩) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)) (.degLt4 .v6 .v1 .v4 .v5 .v7 .v8)))) (.branch
    .v5 .v8 (.kempe6 .v1 .v5 .v6 ⟨.v2, .v1, .v2, .v2, .v2, .v5, .v6, .v2, .v2⟩ ⟨(.single
    .v0), (.single .v2), (.single .v8), (.add (.single .v4) .v4 .v5), (.add (.single .v3)
    .v3 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v0, .v2), (.v0, .v8), (.v0, .v5), (.v0,
    .v6), (.v0, .v7), (.v2, .v8), (.v2, .v4), (.v2, .v3), (.v2, .v7), (.v8, .v5), (.v8, .v3),
    (.v8, .v1), (.v4, .v3), (.v4, .v1), (.v3, .v1)⟩) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8)))))))
    (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4
    .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5,
    .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6),
    (.v4, .v1), (.v0, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩
    ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single
    .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2),
    (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6,
    .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v6),
    (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2),
    (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1,
    .v8)⟩)) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6,
    .v6, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩) (.degLt4 .v8 .v2
    .v4 .v5 .v6 .v7))))) (.branch .v5 .v8 (.kempe6 .v3 .v5 .v7 ⟨.v1, .v1, .v1, .v3, .v1,
    .v5, .v1, .v7, .v1⟩ ⟨(.single .v1), (.single .v2), (.single .v3), (.single .v6),
    (.add (.single .v5) .v5 .v8), (.add (.add (.single .v0) .v0 .v7) .v7 .v4)⟩ ⟨(.v1,
    .v2), (.v1, .v3), (.v1, .v6), (.v1, .v8), (.v1, .v0), (.v2, .v3), (.v2, .v6), (.v2, .v5),
    (.v2, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v4), (.v6, .v5), (.v6, .v0), (.v5, .v0)⟩)
    (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5,
    .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6),
    (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4
    .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7
    .v8))))) (.branch .v4 .v5 (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch .v4 .v7
    (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v5), (.single .v6),
    (.single .v7), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v3) .v3 .v2)⟩
    ⟨(.v4, .v5), (.v4, .v6), (.v4, .v7), (.v4, .v8), (.v4, .v1), (.v5, .v6), (.v5, .v7),
    (.v5, .v0), (.v5, .v2), (.v6, .v7), (.v6, .v0), (.v6, .v2), (.v7, .v0), (.v7, .v1), (.v8,
    .v1)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.single .v8), (.add (.single
    .v0) .v0 .v7), (.add (.add (.single .v1) .v1 .v3) .v3 .v2)⟩ ⟨(.v4, .v5), (.v4, .v6),
    (.v4, .v8), (.v4, .v7), (.v4, .v1), (.v5, .v6), (.v5, .v8), (.v5, .v0), (.v5, .v2), (.v6,
    .v8), (.v6, .v0), (.v6, .v2), (.v8, .v0), (.v8, .v1), (.v7, .v1)⟩) (.branch .v6 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4,
    .v8), (.v5, .v7), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0),
    (.v3, .v2), (.v1, .v8), (.v6, .v0)⟩) (.branch .v7 .v8 (.clique4 .v1 .v4 .v7 .v8) (.degLt4
    .v7 .v2 .v3 .v5 .v6 .v8))))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.single
    .v7), (.add (.single .v0) .v0 .v8), (.add (.add (.single .v1) .v1 .v3) .v3 .v2)⟩ ⟨(.v4,
    .v5), (.v4, .v6), (.v4, .v7), (.v4, .v8), (.v4, .v1), (.v5, .v6), (.v5, .v7), (.v5, .v0),
    (.v5, .v2), (.v6, .v7), (.v6, .v0), (.v6, .v2), (.v7, .v0), (.v7, .v1), (.v8, .v1)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v4), (.single .v5), (.single .v6), (.single .v8), (.add (.single .v0) .v0
    .v7), (.add (.add (.single .v1) .v1 .v3) .v3 .v2)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4,
    .v8), (.v4, .v7), (.v4, .v1), (.v5, .v6), (.v5, .v8), (.v5, .v0), (.v5, .v2), (.v6, .v8),
    (.v6, .v0), (.v6, .v2), (.v8, .v0), (.v8, .v1), (.v7, .v1)⟩) (.degLt4 .v5 .v1 .v3 .v6
    .v7 .v8)))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v4),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4,
    .v8), (.v5, .v7), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0),
    (.v3, .v2), (.v1, .v8), (.v6, .v0)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8
    .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v8 (.kempe6 .v3 .v5 .v7 ⟨.v2, .v2, .v2, .v3, .v2,
    .v5, .v2, .v7, .v2⟩ ⟨(.single .v0), (.single .v2), (.single .v5), (.add (.single
    .v3) .v3 .v6), (.add (.single .v4) .v4 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0,
    .v2), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v2, .v5), (.v2, .v3), (.v2, .v4),
    (.v2, .v1), (.v5, .v6), (.v5, .v4), (.v5, .v8), (.v3, .v4), (.v3, .v1), (.v4, .v1)⟩)
    (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v6 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v4), (.single
    .v7), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v0) .v0 .v5), (.add
    (.single .v2) .v2 .v6)⟩ ⟨(.v4, .v7), (.v4, .v8), (.v4, .v1), (.v4, .v5), (.v4, .v2),
    (.v7, .v8), (.v7, .v1), (.v7, .v0), (.v7, .v6), (.v8, .v1), (.v8, .v0), (.v8, .v6), (.v3,
    .v5), (.v3, .v2), (.v0, .v6)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8 .v2
    .v3 .v4 .v5 .v6)))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v6 .v7 .v8)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v4),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4,
    .v8), (.v5, .v7), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0),
    (.v3, .v2), (.v1, .v8), (.v6, .v0)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8
    .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6 .v1 .v5 .v6 ⟨.v0,
    .v1, .v0, .v0, .v0, .v5, .v6, .v0, .v0⟩ ⟨(.single .v0), (.single .v2), (.single .v3),
    (.single .v4), (.add (.single .v6) .v6 .v7), (.add (.add (.single .v1) .v1 .v8) .v8 .v5)⟩
    ⟨(.v0, .v2), (.v0, .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v2, .v3), (.v2, .v4),
    (.v2, .v6), (.v2, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v4, .v7), (.v4, .v1), (.v7,
    .v1)⟩) (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v2), (.v3, .v7), (.v3, .v1), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v5,
    .v2), (.v5, .v0), (.v5, .v8), (.v6, .v0), (.v6, .v8), (.v0, .v8)⟩) (.degLt4 .v6 .v1
    .v4 .v5 .v7 .v8))) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8))))) (.branch .v4 .v8 (.branch .v5
    .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3,
    .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8),
    (.add (.single .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v8), (.v4, .v1),
    (.v4, .v2), (.v5, .v8), (.v5, .v7), (.v5, .v0), (.v8, .v1), (.v8, .v0), (.v7, .v0)⟩)
    (.kempe6 .v3 .v5 .v8 ⟨.v2, .v2, .v2, .v3, .v2, .v5, .v2, .v2, .v8⟩ ⟨(.single .v0),
    (.single .v2), (.single .v5), (.add (.single .v3) .v3 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0, .v2), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0,
    .v8), (.v2, .v5), (.v2, .v3), (.v2, .v1), (.v2, .v4), (.v5, .v6), (.v5, .v7), (.v5, .v4),
    (.v3, .v1), (.v3, .v4), (.v1, .v4)⟩)) (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v5
    .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add
    (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6))) (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8), (.add (.single
    .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v5,
    .v8), (.v5, .v7), (.v5, .v0), (.v8, .v1), (.v8, .v0), (.v7, .v0)⟩) (.branch .v6 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3,
    .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0),
    (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.branch .v6 .v8 (.kempe6 .v1 .v5 .v6 ⟨.v0,
    .v1, .v0, .v0, .v0, .v5, .v6, .v0, .v0⟩ ⟨(.single .v0), (.single .v2), (.single .v3),
    (.single .v4), (.add (.single .v6) .v6 .v8), (.add (.add (.single .v1) .v1 .v7) .v7 .v5)⟩
    ⟨(.v0, .v2), (.v0, .v3), (.v0, .v4), (.v0, .v6), (.v0, .v5), (.v2, .v3), (.v2, .v4),
    (.v2, .v6), (.v2, .v5), (.v3, .v4), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v1), (.v8,
    .v1)⟩) (.degLt4 .v6 .v1 .v4 .v5 .v7 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch
    .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6),
    (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1,
    .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4
    .v5 .v1 .v3 .v6 .v7 .v8)))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v7 .v8 (.clique4 .v0 .v5 .v7 .v8) (.degLt4
    .v7 .v2 .v3 .v4 .v6 .v8))) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4
    .v0 .v5 .v6 .v7) (.isoH919 ⟨.v7, .v0, .v8, .v5, .v1, .v2, .v3, .v6, .v4⟩)) (.degLt4
    .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v6))) (.branch .v6 .v7 (.branch
    .v7 .v8 (.branch .v5 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.isoH919 ⟨.v4,
    .v2, .v3, .v5, .v1, .v0, .v7, .v6, .v8⟩)) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8)
    (.degLt4 .v8 .v2 .v3 .v4 .v5 .v6))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2
    .v3 .v4 .v5 .v6))) (.branch .v5 .v7 (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v5,
    .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4, .v2),
    (.v1, .v8), (.v6, .v0)⟩) (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v2),
    (.v5, .v0), (.v8, .v1), (.v8, .v6), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩)
    (.degLt4 .v6 .v1 .v4 .v5 .v7 .v8))) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7
    (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v1 .v5 .v6 ⟨.v0, .v1, .v2, .v3, .v0, .v5, .v6,
    .v3, .v2⟩ ⟨(.single .v0), (.single .v7), (.single .v8), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v5), (.add (.single .v3) .v3 .v6)⟩ ⟨(.v0, .v7), (.v0, .v8),
    (.v0, .v4), (.v0, .v5), (.v0, .v6), (.v7, .v8), (.v7, .v1), (.v7, .v5), (.v7, .v3), (.v8,
    .v1), (.v8, .v2), (.v8, .v6), (.v4, .v2), (.v1, .v3), (.v2, .v3)⟩)) (.degLt4 .v8 .v2
    .v3 .v4 .v5 .v7)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v8 (.branch .v6 .v7
    (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6 .v1 .v5 .v6 ⟨.v0,
    .v1, .v2, .v0, .v4, .v5, .v6, .v4, .v2⟩ ⟨(.single .v0), (.single .v7), (.single .v8),
    (.add (.single .v1) .v1 .v3), (.add (.single .v4) .v4 .v5), (.add (.single .v2) .v2 .v6)⟩
    ⟨(.v0, .v7), (.v0, .v8), (.v0, .v3), (.v0, .v5), (.v0, .v6), (.v7, .v8), (.v7, .v1),
    (.v7, .v4), (.v7, .v6), (.v8, .v1), (.v8, .v5), (.v8, .v2), (.v1, .v4), (.v3, .v2), (.v4,
    .v2)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4
    .v5 .v1 .v3 .v6 .v7 .v8))))))) (.branch .v4 .v6 (.clique4 .v2 .v3 .v4 .v6) (.branch .v4
    .v7 (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v7),
    (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v4, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v3),
    (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v5,
    .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6,
    .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v3),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8),
    (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v8,
    .v1), (.v8, .v5), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1
    .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6,
    .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4,
    .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v3), (.v6, .v2),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v5, .v0)⟩)
    (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3,
    .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1),
    (.v2, .v6), (.v4, .v1), (.v0, .v8)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6
    .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3,
    .v6, .v6, .v4⟩ ⟨(.single .v5), (.single .v6), (.single .v7), (.add (.single .v1)
    .v1 .v3), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v5, .v6),
    (.v5, .v7), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v6, .v7), (.v6, .v3), (.v6, .v2), (.v6,
    .v0), (.v7, .v1), (.v7, .v4), (.v7, .v0), (.v1, .v4), (.v1, .v8), (.v4, .v8)⟩)) (.degLt4
    .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v6))) (.branch .v5 .v8 (.branch
    .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v4 .v6 .v8 ⟨.v0, .v0,
    .v0, .v0, .v4, .v0, .v6, .v0, .v8⟩ ⟨(.single .v0), (.single .v2), (.single .v3),
    (.single .v6), (.add (.single .v4) .v4 .v7), (.add (.add (.single .v1) .v1 .v8) .v8 .v5)⟩
    ⟨(.v0, .v2), (.v0, .v3), (.v0, .v6), (.v0, .v7), (.v0, .v1), (.v2, .v3), (.v2, .v6),
    (.v2, .v4), (.v2, .v5), (.v3, .v6), (.v3, .v4), (.v3, .v1), (.v6, .v7), (.v6, .v5), (.v4,
    .v1)⟩)) (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v5, .v4, .v5, .v4⟩ ⟨(.single .v4), (.single .v7),
    (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single
    .v0) .v0 .v6)⟩ ⟨(.v4, .v7), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v6), (.v7,
    .v8), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v3, .v2),
    (.v3, .v6), (.v2, .v6)⟩)) (.degLt4 .v7 .v2 .v3 .v5 .v6 .v8))) (.degLt4 .v5 .v1 .v3
    .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add
    (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2),
    (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v8)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7)))) (.branch
    .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2),
    (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v7)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v7 .v8 (.branch .v6 .v8
    (.kempe6 .v3 .v5 .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0, .v0, .v8⟩ ⟨(.single .v0),
    (.single .v1), (.single .v4), (.single .v8), (.add (.single .v3) .v3 .v6), (.add (.add
    (.single .v2) .v2 .v5) .v5 .v7)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v8), (.v0, .v6),
    (.v0, .v2), (.v1, .v4), (.v1, .v8), (.v1, .v3), (.v1, .v7), (.v4, .v8), (.v4, .v3), (.v4,
    .v2), (.v8, .v6), (.v8, .v7), (.v3, .v2)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single
    .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7),
    (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩))
    (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7 .v8
    (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1),
    (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩))
    (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1
    .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2),
    (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v7)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.degLt4
    .v4 .v0 .v5 .v6 .v7 .v8))))))) (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.branch
    .v4 .v6 (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3
    .v4 .v8) (.branch .v5 .v6 (.clique4 .v2 .v4 .v5 .v6) (.branch .v5 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6),
    (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6,
    .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2),
    (.v1, .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6,
    .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3,
    .v6), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v2),
    (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩)
    (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8)))))) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch
    .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6),
    (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6,
    .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2),
    (.v1, .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6,
    .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3,
    .v6), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v2),
    (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩)
    (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1),
    (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7,
    .v6), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩) (.branch .v6 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v5), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add
    (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7),
    (.v5, .v8), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v8, .v1), (.v8, .v6), (.v8, .v0), (.v4,
    .v2), (.v1, .v7), (.v6, .v0)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8))))) (.branch .v6 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3,
    .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0),
    (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7)))))) (.branch
    .v4 .v6 (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4 .v1 .v3
    .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6,
    .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v1),
    (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8,
    .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v7
    .v8))) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7),
    (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7,
    .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.degLt4 .v5 .v1
    .v3 .v4 .v6 .v7))))) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.clique4
    .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))) (.branch .v4 .v5 (.branch .v4
    .v6 (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.clique4
    .v2 .v4 .v5 .v6) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8,
    .v8, .v8, .v8⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v2)
    .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5),
    (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5,
    .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.branch
    .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single
    .v4), (.single .v5), (.single .v7), (.single .v8), (.add (.single .v0) .v0 .v6), (.add
    (.add (.single .v1) .v1 .v3) .v3 .v2)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v8), (.v4,
    .v6), (.v4, .v1), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v5, .v2), (.v7, .v8), (.v7, .v0),
    (.v7, .v1), (.v8, .v0), (.v8, .v1), (.v6, .v2)⟩) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8))))
    (.branch .v5 .v6 (.clique4 .v2 .v4 .v5 .v6) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v4), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v2),
    (.v5, .v0), (.v5, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0,
    .v7)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7),
    (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7,
    .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v8)⟩) (.degLt4 .v5 .v1
    .v3 .v6 .v7 .v8)))))) (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8),
    (.add (.single .v1) .v1 .v7), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v8), (.v4, .v1),
    (.v4, .v2), (.v5, .v8), (.v5, .v7), (.v5, .v0), (.v8, .v1), (.v8, .v0), (.v7, .v0)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v4 .v6 .v7 ⟨.v1, .v1, .v1, .v1,
    .v4, .v1, .v6, .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v5), (.add (.single
    .v2) .v2 .v6), (.add (.single .v3) .v3 .v7), (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0,
    .v1), (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v5), (.v1, .v2), (.v1, .v3),
    (.v1, .v4), (.v5, .v2), (.v5, .v7), (.v5, .v4), (.v2, .v3), (.v2, .v4), (.v3, .v4)⟩)))
    (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v1), (.v4, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v3, .v1), (.v3, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v4), (.single .v5), (.single .v6),
    (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v2),
    (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v3, .v1), (.v3, .v8), (.v1,
    .v8)⟩))) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))
    (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single .v0)
    .v0 .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4),
    (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v4,
    .v1), (.v8, .v0), (.v8, .v6), (.v8, .v1), (.v0, .v6), (.v0, .v7), (.v6, .v7)⟩) (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v1), (.v4, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v3, .v1), (.v3, .v8), (.v1, .v8)⟩) (.degLt4 .v8 .v2 .v3 .v5 .v6 .v7)))
    (.branch .v6 .v8 (.kempe6 .v4 .v6 .v7 ⟨.v1, .v1, .v1, .v1, .v4, .v1, .v6, .v7, .v1⟩
    ⟨(.single .v1), (.single .v2), (.single .v4), (.single .v5), (.add (.single .v6) .v6
    .v8), (.add (.add (.single .v0) .v0 .v7) .v7 .v3)⟩ ⟨(.v1, .v2), (.v1, .v4), (.v1,
    .v5), (.v1, .v8), (.v1, .v0), (.v2, .v4), (.v2, .v5), (.v2, .v6), (.v2, .v3), (.v4, .v5),
    (.v4, .v8), (.v4, .v3), (.v5, .v6), (.v5, .v0), (.v6, .v0)⟩) (.degLt4 .v6 .v1 .v3 .v4
    .v7 .v8))))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add
    (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v4, .v8), (.v4, .v5),
    (.v4, .v2), (.v4, .v1), (.v8, .v0), (.v8, .v6), (.v8, .v1), (.v0, .v6), (.v0, .v7), (.v6,
    .v7)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7))) (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4,
    .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4,
    .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0),
    (.v5, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v8)⟩)
    (.branch .v6 .v8 (.kempe6 .v3 .v5 .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0, .v0, .v8⟩
    ⟨(.single .v0), (.single .v2), (.single .v4), (.single .v5), (.add (.single .v3) .v3
    .v7), (.add (.add (.single .v1) .v1 .v8) .v8 .v6)⟩ ⟨(.v0, .v2), (.v0, .v4), (.v0,
    .v5), (.v0, .v7), (.v0, .v1), (.v2, .v4), (.v2, .v5), (.v2, .v3), (.v2, .v6), (.v4, .v5),
    (.v4, .v3), (.v4, .v1), (.v5, .v7), (.v5, .v6), (.v3, .v1)⟩) (.degLt4 .v8 .v2 .v3 .v4
    .v5 .v6))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩
    ⟨(.single .v5), (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.single
    .v1) .v1 .v4), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v5, .v6), (.v5, .v7), (.v5, .v2),
    (.v5, .v4), (.v5, .v0), (.v6, .v7), (.v6, .v2), (.v6, .v4), (.v6, .v0), (.v7, .v3), (.v7,
    .v1), (.v7, .v0), (.v2, .v4), (.v3, .v8), (.v1, .v8)⟩) (.degLt4 .v8 .v2 .v3 .v4 .v6
    .v7))) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))
    (.branch .v6 .v8 (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v6 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single
    .v7), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v2) .v2 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v1), (.v3, .v5), (.v3, .v2),
    (.v7, .v8), (.v7, .v1), (.v7, .v0), (.v7, .v6), (.v8, .v1), (.v8, .v0), (.v8, .v6), (.v4,
    .v5), (.v4, .v2), (.v0, .v6)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8 .v2
    .v3 .v4 .v5 .v6)))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v6), (.single .v7),
    (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v4, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v4, .v1), (.v6, .v7), (.v6, .v2),
    (.v6, .v0), (.v6, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2, .v5), (.v3, .v1), (.v0,
    .v8)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7)))))) (.branch
    .v4 .v6 (.branch .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6
    (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single .v2)
    .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4),
    (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4,
    .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0, .v7)⟩) (.branch
    .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v4), (.single .v5),
    (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5,
    .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v3, .v1),
    (.v3, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6,
    .v6, .v3⟩ ⟨(.single .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6),
    (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v3, .v1), (.v3, .v8), (.v1, .v8)⟩)) (.branch .v7 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v4),
    (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4,
    .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0),
    (.v3, .v1), (.v3, .v8), (.v1, .v8)⟩) (.degLt4 .v8 .v2 .v3 .v5 .v6 .v7))))) (.branch
    .v5 .v8 (.kempe6 .v4 .v5 .v7 ⟨.v1, .v1, .v1, .v1, .v4, .v5, .v1, .v7, .v1⟩ ⟨(.single
    .v1), (.single .v2), (.single .v4), (.single .v6), (.add (.single .v5) .v5 .v8), (.add
    (.add (.single .v0) .v0 .v7) .v7 .v3)⟩ ⟨(.v1, .v2), (.v1, .v4), (.v1, .v6), (.v1,
    .v8), (.v1, .v0), (.v2, .v4), (.v2, .v6), (.v2, .v5), (.v2, .v3), (.v4, .v6), (.v4, .v8),
    (.v4, .v3), (.v6, .v5), (.v6, .v0), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8)))
    (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single .v2)
    .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4),
    (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4,
    .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0, .v7)⟩) (.degLt4
    .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.branch .v5 .v6 (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7),
    (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7,
    .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v8)⟩) (.branch .v6 .v8
    (.branch .v7 .v8 (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v5), (.single .v6), (.single .v7),
    (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v5, .v6), (.v5, .v7), (.v5, .v2), (.v5, .v4), (.v5, .v0), (.v6, .v7), (.v6, .v2),
    (.v6, .v4), (.v6, .v0), (.v7, .v3), (.v7, .v1), (.v7, .v0), (.v2, .v4), (.v3, .v8), (.v1,
    .v8)⟩)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v7)) (.degLt4 .v8 .v2 .v3 .v4 .v5 .v6))) (.branch
    .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v3 .v6
    .v8 ⟨.v0, .v0, .v0, .v3, .v0, .v0, .v6, .v0, .v8⟩ ⟨(.single .v0), (.single .v2),
    (.single .v4), (.single .v6), (.add (.single .v3) .v3 .v7), (.add (.add (.single .v1)
    .v1 .v8) .v8 .v5)⟩ ⟨(.v0, .v2), (.v0, .v4), (.v0, .v6), (.v0, .v7), (.v0, .v1), (.v2,
    .v4), (.v2, .v6), (.v2, .v3), (.v2, .v5), (.v4, .v6), (.v4, .v3), (.v4, .v1), (.v6, .v7),
    (.v6, .v5), (.v3, .v1)⟩)) (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v5, .v3, .v5, .v3⟩ ⟨(.single .v3),
    (.single .v7), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3,
    .v6), (.v7, .v8), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0),
    (.v4, .v2), (.v4, .v6), (.v2, .v6)⟩)) (.degLt4 .v7 .v2 .v4 .v5 .v6 .v8))) (.degLt4
    .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v5), (.single .v7),
    (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2),
    (.v5, .v0), (.v5, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0,
    .v8)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))))) (.branch
    .v4 .v7 (.clique4 .v1 .v3 .v4 .v7) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2),
    (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8,
    .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.branch .v6 .v7 (.clique4 .v0
    .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.isoH919 ⟨.v5, .v0, .v6, .v7, .v2,
    .v1, .v4, .v8, .v3⟩) (.kempe6 .v2 .v7 .v8 ⟨.v0, .v1, .v2, .v0, .v4, .v4, .v1, .v7,
    .v8⟩ ⟨(.single .v0), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3),
    (.add (.single .v1) .v1 .v7), (.add (.single .v4) .v4 .v8)⟩ ⟨(.v0, .v5), (.v0, .v6),
    (.v0, .v3), (.v0, .v7), (.v0, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v4), (.v6,
    .v2), (.v6, .v1), (.v6, .v8), (.v3, .v1), (.v2, .v4), (.v1, .v4)⟩)) (.degLt4 .v6 .v1
    .v3 .v4 .v7 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0
    .v5 .v6 .v8) (.branch .v7 .v8 (.isoH919 ⟨.v3, .v1, .v4, .v7, .v2, .v0, .v5, .v8, .v6⟩)
    (.kempe6 .v2 .v7 .v8 ⟨.v0, .v1, .v2, .v3, .v0, .v3, .v1, .v7, .v8⟩ ⟨(.single .v0),
    (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v3) .v3 .v7),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v0, .v5), (.v0, .v6), (.v0, .v4), (.v0, .v7), (.v0,
    .v8), (.v5, .v6), (.v5, .v2), (.v5, .v3), (.v5, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v1),
    (.v2, .v3), (.v4, .v1), (.v3, .v1)⟩))) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8))) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5
    .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8),
    (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8,
    .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.degLt4 .v5 .v1
    .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))) (.degLt4 .v4 .v0 .v5 .v6 .v7 .v8))))))
    (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8
    (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.clique4 .v2 .v4 .v5 .v6) (.branch .v5 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v4),
    (.single .v5), (.single .v7), (.single .v8), (.add (.single .v0) .v0 .v6), (.add (.add
    (.single .v1) .v1 .v3) .v3 .v2)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v8), (.v4, .v6),
    (.v4, .v1), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v5, .v2), (.v7, .v8), (.v7, .v0), (.v7,
    .v1), (.v8, .v0), (.v8, .v1), (.v6, .v2)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v4), (.single .v5), (.single .v7),
    (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2),
    (.v5, .v0), (.v5, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0,
    .v8)⟩) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8))))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4
    .v8) (.branch .v5 .v6 (.clique4 .v2 .v4 .v5 .v6) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v4), (.single .v5), (.single
    .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1)
    .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8),
    (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3,
    .v1), (.v0, .v7)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7,
    .v7, .v7, .v7, .v7⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4,
    .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0),
    (.v5, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v8)⟩)
    (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8)))))) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1
    .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single
    .v5), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6)
    .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5),
    (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7,
    .v0), (.v8, .v0)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7),
    (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1,
    .v8)⟩)) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.kempe6
    .v3 .v5 .v7 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0, .v7, .v0⟩ ⟨(.single .v0), (.single
    .v1), (.single .v4), (.add (.single .v2) .v2 .v3), (.add (.single .v6) .v6 .v7), (.add
    (.single .v5) .v5 .v8)⟩ ⟨(.v0, .v1), (.v0, .v4), (.v0, .v2), (.v0, .v6), (.v0, .v5),
    (.v1, .v4), (.v1, .v3), (.v1, .v7), (.v1, .v8), (.v4, .v2), (.v4, .v7), (.v4, .v5), (.v2,
    .v6), (.v2, .v5), (.v6, .v5)⟩) (.kempe6 .v3 .v6 .v7 ⟨.v1, .v1, .v1, .v3, .v1, .v1,
    .v6, .v7, .v1⟩ ⟨(.single .v0), (.single .v1), (.single .v5), (.add (.single .v2)
    .v2 .v6), (.add (.single .v4) .v4 .v7), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v0, .v1),
    (.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8), (.v1, .v5), (.v1, .v2), (.v1, .v4), (.v1,
    .v3), (.v5, .v2), (.v5, .v4), (.v5, .v8), (.v2, .v4), (.v2, .v3), (.v4, .v3)⟩)) (.branch
    .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7),
    (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v7,
    .v0), (.v7, .v6), (.v7, .v1), (.v0, .v6), (.v0, .v8), (.v6, .v8)⟩) (.kempe6 .v4 .v6
    .v8 ⟨.v1, .v1, .v1, .v1, .v4, .v1, .v6, .v1, .v8⟩ ⟨(.single .v1), (.single .v2),
    (.single .v4), (.single .v5), (.add (.single .v6) .v6 .v7), (.add (.add (.single .v0)
    .v0 .v8) .v8 .v3)⟩ ⟨(.v1, .v2), (.v1, .v4), (.v1, .v5), (.v1, .v7), (.v1, .v0), (.v2,
    .v4), (.v2, .v5), (.v2, .v6), (.v2, .v3), (.v4, .v5), (.v4, .v7), (.v4, .v3), (.v5, .v6),
    (.v5, .v0), (.v6, .v0)⟩)) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v0) .v0 .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v4, .v8), (.v4, .v5),
    (.v4, .v2), (.v4, .v1), (.v8, .v0), (.v8, .v6), (.v8, .v1), (.v0, .v6), (.v0, .v7), (.v6,
    .v7)⟩) (.degLt4 .v7 .v2 .v3 .v5 .v6 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8))))) (.branch
    .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3,
    .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v0) .v0 .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7),
    (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v4, .v7), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v7,
    .v0), (.v7, .v6), (.v7, .v1), (.v0, .v6), (.v0, .v8), (.v6, .v8)⟩) (.degLt4 .v6 .v1
    .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7)))) (.branch .v4 .v8 (.clique4 .v1
    .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v5), (.single
    .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1)
    .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8),
    (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3,
    .v1), (.v0, .v7)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7),
    (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8))
    (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))) (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v5 .v8
    (.kempe6 .v3 .v5 .v7 ⟨.v0, .v0, .v0, .v3, .v0, .v5, .v0, .v7, .v0⟩ ⟨(.single .v0),
    (.single .v1), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v4) .v4 .v5),
    (.add (.single .v6) .v6 .v7)⟩ ⟨(.v0, .v1), (.v0, .v8), (.v0, .v2), (.v0, .v4), (.v0,
    .v6), (.v1, .v8), (.v1, .v3), (.v1, .v4), (.v1, .v7), (.v8, .v3), (.v8, .v5), (.v8, .v7),
    (.v2, .v4), (.v2, .v6), (.v5, .v6)⟩) (.branch .v6 .v8 (.clique4 .v0 .v6 .v7 .v8) (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v5, .v4, .v5, .v4⟩ ⟨(.single .v4), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8),
    (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v3,
    .v1), (.v3, .v8), (.v1, .v8)⟩))) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8)) (.degLt4 .v7 .v2
    .v3 .v4 .v5 .v6))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩ ⟨(.single .v4), (.single .v6), (.single .v8),
    (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v4, .v1), (.v6, .v8), (.v6, .v2),
    (.v6, .v0), (.v6, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v3, .v1), (.v0,
    .v7)⟩) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v8)) (.degLt4 .v6 .v1 .v3 .v4 .v5 .v7)))))) (.branch
    .v4 .v6 (.branch .v4 .v7 (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6
    (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3,
    .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7), (.add (.single .v2)
    .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4),
    (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4,
    .v1), (.v7, .v5), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v5, .v8), (.v0, .v8)⟩) (.kempe6
    .v4 .v5 .v8 ⟨.v1, .v1, .v1, .v1, .v4, .v5, .v1, .v1, .v8⟩ ⟨(.single .v1), (.single
    .v2), (.single .v4), (.single .v6), (.add (.single .v5) .v5 .v7), (.add (.add (.single
    .v0) .v0 .v8) .v8 .v3)⟩ ⟨(.v1, .v2), (.v1, .v4), (.v1, .v6), (.v1, .v7), (.v1, .v0),
    (.v2, .v4), (.v2, .v6), (.v2, .v5), (.v2, .v3), (.v4, .v6), (.v4, .v7), (.v4, .v3), (.v6,
    .v5), (.v6, .v0), (.v5, .v0)⟩)) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8
    (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single
    .v2) .v2 .v5), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1),
    (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3,
    .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v0),
    (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩))) (.branch .v7 .v8 (.branch .v6 .v8 (.clique4
    .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩
    ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2),
    (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8,
    .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0, .v7)⟩)) (.degLt4 .v7 .v2 .v3 .v5 .v6
    .v8))) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v7), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1),
    (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v7, .v5), (.v7, .v0), (.v7, .v1), (.v2,
    .v6), (.v5, .v8), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1
    .v3 .v4 .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch
    .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4,
    .v4⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8),
    (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8,
    .v3), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.branch .v6 .v7
    (.clique4 .v0 .v5 .v6 .v7) (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v3 .v6 .v7 ⟨.v0,
    .v0, .v0, .v3, .v0, .v0, .v6, .v7, .v0⟩ ⟨(.single .v0), (.single .v1), (.single .v8),
    (.add (.single .v2) .v2 .v3), (.add (.single .v4) .v4 .v6), (.add (.single .v5) .v5 .v7)⟩
    ⟨(.v0, .v1), (.v0, .v8), (.v0, .v2), (.v0, .v4), (.v0, .v5), (.v1, .v8), (.v1, .v3),
    (.v1, .v4), (.v1, .v7), (.v8, .v3), (.v8, .v6), (.v8, .v7), (.v2, .v4), (.v2, .v5), (.v6,
    .v5)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v6, .v6, .v4⟩ ⟨(.single
    .v4), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v3), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v6), (.v4, .v2), (.v4,
    .v1), (.v4, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v3, .v1), (.v3, .v8), (.v1, .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v6 .v8))))
    (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5
    .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩)) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v8))
    (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5 .v7
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v4, .v4, .v4, .v4⟩
    ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v3), (.v8,
    .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6
    .v8)) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v7))))) (.branch .v4 .v7 (.branch .v4 .v8 (.clique4
    .v1 .v3 .v4 .v8) (.branch .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5,
    .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6),
    (.v4, .v1), (.v0, .v8)⟩) (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8
    (.branch .v7 .v8 (.isoH919 ⟨.v5, .v0, .v6, .v7, .v2, .v1, .v3, .v8, .v4⟩) (.kempe6
    .v2 .v7 .v8 ⟨.v0, .v1, .v2, .v3, .v0, .v3, .v1, .v7, .v8⟩ ⟨(.single .v0), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add
    (.single .v3) .v3 .v8)⟩ ⟨(.v0, .v5), (.v0, .v6), (.v0, .v4), (.v0, .v7), (.v0, .v8),
    (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v3), (.v6, .v2), (.v6, .v1), (.v6, .v8), (.v4,
    .v1), (.v2, .v3), (.v1, .v3)⟩)) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))) (.branch .v5 .v8
    (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.isoH919
    ⟨.v4, .v1, .v3, .v7, .v2, .v0, .v5, .v8, .v6⟩) (.kempe6 .v2 .v7 .v8 ⟨.v0, .v1,
    .v2, .v0, .v4, .v4, .v1, .v7, .v8⟩ ⟨(.single .v0), (.single .v5), (.single .v6),
    (.add (.single .v2) .v2 .v3), (.add (.single .v4) .v4 .v7), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v0, .v5), (.v0, .v6), (.v0, .v3), (.v0, .v7), (.v0, .v8), (.v5, .v6), (.v5, .v2),
    (.v5, .v4), (.v5, .v8), (.v6, .v2), (.v6, .v7), (.v6, .v1), (.v2, .v4), (.v3, .v1), (.v4,
    .v1)⟩))) (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.degLt4 .v6 .v1 .v3 .v4 .v7 .v8)))
    (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v5),
    (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5,
    .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6),
    (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v6 .v8)) (.degLt4 .v5 .v1 .v3 .v4
    .v6 .v7)))) (.branch .v4 .v8 (.clique4 .v1 .v3 .v4 .v8) (.degLt4 .v4 .v0 .v5 .v6 .v7
    .v8))))) (.degLt4 .v3 .v0 .v5 .v6 .v7 .v8))))) (.branch .v3 .v5 (.branch .v3 .v6 (.branch
    .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7,
    .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2),
    (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩)
    (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1),
    (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7,
    .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v4 .v7 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1),
    (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2,
    .v6), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))) (.branch .v4 .v5
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3),
    (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3,
    .v7), (.v5, .v8), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v8, .v1), (.v8, .v6), (.v8, .v0),
    (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single .v6), (.single .v8),
    (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩
    ⟨(.v3, .v6), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4),
    (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5,
    .v0)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5,
    .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7),
    (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7,
    .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v4 .v0
    .v3 .v5 .v6 .v7))))) (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v5), (.single .v7),
    (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4),
    (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6,
    .v0)⟩) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7,
    .v7, .v7⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7),
    (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7,
    .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v4 .v7
    (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2),
    (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8,
    .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6
    .v8)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))) (.branch .v4 .v5 (.branch .v4 .v6 (.branch
    .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single
    .v4), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2)
    .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4,
    .v2), (.v4, .v7), (.v5, .v8), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v8, .v1), (.v8, .v6),
    (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v5,
    .v7), (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v3, .v2),
    (.v1, .v8), (.v6, .v0)⟩) (.branch .v5 .v6 (.clique4 .v2 .v3 .v5 .v6) (.branch .v5 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3),
    (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3,
    .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1),
    (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single .v6), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6, .v8), (.v6, .v2),
    (.v6, .v0), (.v6, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0,
    .v7)⟩) (.degLt4 .v7 .v2 .v3 .v4 .v5 .v6)))))) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v4), (.single .v5), (.single
    .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v6), (.add (.single .v0)
    .v0 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v5, .v8),
    (.v5, .v3), (.v5, .v2), (.v5, .v0), (.v8, .v1), (.v8, .v6), (.v8, .v0), (.v3, .v2), (.v1,
    .v7), (.v6, .v0)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7,
    .v7, .v7, .v7, .v7⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v1) .v1 .v3), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4,
    .v5), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v5, .v7), (.v5, .v3), (.v5, .v2),
    (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v6, .v0)⟩)
    (.degLt4 .v4 .v0 .v3 .v6 .v7 .v8)))) (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v4), (.single .v6),
    (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single
    .v0) .v0 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v4, .v7), (.v6,
    .v8), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v3, .v2),
    (.v1, .v7), (.v5, .v0)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7,
    .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v4), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4,
    .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v3), (.v6, .v2),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v5, .v0)⟩)
    (.degLt4 .v4 .v0 .v3 .v5 .v7 .v8))) (.branch .v4 .v7 (.branch .v4 .v8 (.branch .v5 .v6
    (.clique4 .v2 .v3 .v5 .v6) (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6,
    .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v3), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v4,
    .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v4, .v8), (.v6, .v7), (.v6, .v3), (.v6, .v2),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v3, .v2), (.v1, .v8), (.v5, .v0)⟩)
    (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v4), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v3), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v4, .v6), (.v4, .v8), (.v4, .v1),
    (.v4, .v2), (.v4, .v7), (.v6, .v8), (.v6, .v3), (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8,
    .v5), (.v8, .v0), (.v3, .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v4 .v6 .v7
    .v8)))) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))))) (.branch
    .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7,
    .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2),
    (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩)
    (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5,
    .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single .v2)
    .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5),
    (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5,
    .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v8)⟩) (.branch
    .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single
    .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v0)
    .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4,
    .v6), (.v4, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v3), (.v8, .v0),
    (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v7 .v8)))
    (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩
    ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v2),
    (.v3, .v5), (.v3, .v1), (.v6, .v7), (.v6, .v2), (.v6, .v0), (.v6, .v8), (.v7, .v4), (.v7,
    .v0), (.v7, .v1), (.v2, .v5), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6
    .v7)))) (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8,
    .v8⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8),
    (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v5, .v8), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v8,
    .v1), (.v8, .v6), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v6, .v0)⟩) (.branch .v4 .v6
    (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v3), (.v7,
    .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v8)⟩) (.branch .v4 .v8 (.branch .v5
    .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3,
    .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2), (.v4, .v6),
    (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0, .v7)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single
    .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8),
    (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4,
    .v2), (.v1, .v8), (.v6, .v0)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4,
    .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v1)
    .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5),
    (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5,
    .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩)) (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single
    .v3), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2)
    .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3,
    .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6),
    (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩) (.degLt4 .v8 .v2 .v3 .v5 .v6 .v7)))))
    (.branch .v5 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩
    ⟨(.single .v1), (.single .v2), (.single .v5), (.single .v6), (.add (.single .v4) .v4
    .v8), (.add (.add (.single .v0) .v0 .v7) .v7 .v3)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1,
    .v6), (.v1, .v4), (.v1, .v3), (.v2, .v5), (.v2, .v6), (.v2, .v4), (.v2, .v3), (.v5, .v6),
    (.v5, .v8), (.v5, .v0), (.v6, .v4), (.v6, .v0), (.v8, .v0)⟩) (.branch .v6 .v7 (.kempe6
    .v0 .v3 .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩ ⟨(.single .v1), (.single
    .v2), (.single .v5), (.single .v6), (.add (.single .v3) .v3 .v7), (.add (.add (.single
    .v0) .v0 .v8) .v8 .v4)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v1, .v4),
    (.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v4), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v6,
    .v7), (.v6, .v0), (.v7, .v0)⟩) (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v7), (.single
    .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v2)
    .v2 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v1), (.v3, .v5), (.v3, .v2), (.v7, .v8),
    (.v7, .v1), (.v7, .v0), (.v7, .v6), (.v8, .v1), (.v8, .v0), (.v8, .v6), (.v4, .v5), (.v4,
    .v2), (.v0, .v6)⟩) (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v2, .v3, .v4, .v1, .v6, .v6,
    .v2⟩ ⟨(.single .v1), (.single .v7), (.single .v8), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v5), (.add (.single .v4) .v4 .v6)⟩ ⟨(.v1, .v7), (.v1, .v8),
    (.v1, .v3), (.v1, .v5), (.v1, .v4), (.v7, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v6), (.v8,
    .v2), (.v8, .v0), (.v8, .v4), (.v2, .v5), (.v2, .v4), (.v0, .v6)⟩)) (.degLt4 .v7 .v2
    .v4 .v5 .v6 .v8))))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v8),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v4), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v8), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v8, .v5), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v5, .v7), (.v0,
    .v7)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩) (.branch .v6 .v8
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩
    ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1),
    (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7,
    .v6), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v4, .v6, .v6, .v3⟩ ⟨(.single .v3), (.single .v5), (.single .v7),
    (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4),
    (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7, .v6), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6,
    .v0)⟩)) (.degLt4 .v6 .v1 .v3 .v5 .v7 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch
    .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v5), (.add
    (.add (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v8), (.v3,
    .v2), (.v3, .v1), (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v1), (.v6, .v8), (.v6, .v2),
    (.v6, .v0), (.v8, .v5), (.v8, .v0), (.v5, .v0)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v3
    .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩ ⟨(.single .v1), (.single .v2),
    (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v3) .v3 .v7), (.add (.single
    .v4) .v4 .v8)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v1, .v4), (.v2,
    .v5), (.v2, .v6), (.v2, .v3), (.v2, .v4), (.v5, .v0), (.v5, .v3), (.v5, .v8), (.v0, .v7),
    (.v0, .v8), (.v7, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v5, .v3,
    .v5, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩))) (.branch .v6 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v5), (.add (.add
    (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v8), (.v3, .v2),
    (.v3, .v1), (.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v1), (.v6, .v8), (.v6, .v2), (.v6,
    .v0), (.v8, .v5), (.v8, .v0), (.v5, .v0)⟩) (.degLt4 .v6 .v1 .v3 .v5 .v7 .v8))) (.degLt4
    .v5 .v1 .v4 .v6 .v7 .v8)))) (.degLt4 .v4 .v0 .v3 .v5 .v7 .v8))) (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single
    .v6), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v2), (.v3, .v5), (.v3, .v1),
    (.v6, .v7), (.v6, .v2), (.v6, .v0), (.v6, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2,
    .v5), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))))) (.branch .v3 .v8
    (.branch .v4 .v5 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩
    ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v6), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v1),
    (.v3, .v2), (.v3, .v8), (.v5, .v7), (.v5, .v4), (.v5, .v2), (.v5, .v0), (.v7, .v1), (.v7,
    .v6), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v6, .v0)⟩) (.branch .v4 .v6 (.branch .v4
    .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8),
    (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8,
    .v3), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.branch .v5 .v6
    (.branch .v5 .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩
    ⟨(.single .v1), (.single .v2), (.single .v5), (.single .v6), (.add (.single .v4) .v4
    .v7), (.add (.add (.single .v0) .v0 .v8) .v8 .v3)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1,
    .v6), (.v1, .v4), (.v1, .v3), (.v2, .v5), (.v2, .v6), (.v2, .v4), (.v2, .v3), (.v5, .v6),
    (.v5, .v7), (.v5, .v0), (.v6, .v4), (.v6, .v0), (.v7, .v0)⟩) (.branch .v5 .v8 (.branch
    .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.branch .v7 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v5),
    (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add (.single
    .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5,
    .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1),
    (.v4, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3,
    .v5, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩))) (.branch .v7 .v8
    (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0),
    (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩))
    (.degLt4 .v7 .v2 .v3 .v5 .v6 .v8))) (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4),
    (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0)
    .v0 .v5) .v5 .v2)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4,
    .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v6, .v7), (.v6, .v8), (.v6, .v0), (.v7, .v1),
    (.v7, .v0), (.v8, .v0)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single
    .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7),
    (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩)
    (.degLt4 .v8 .v2 .v4 .v5 .v6 .v7))) (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v0 .v3
    .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩ ⟨(.single .v1), (.single .v2),
    (.single .v5), (.single .v6), (.add (.single .v3) .v3 .v8), (.add (.add (.single .v0)
    .v0 .v7) .v7 .v4)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v1, .v4), (.v2,
    .v5), (.v2, .v6), (.v2, .v3), (.v2, .v4), (.v5, .v6), (.v5, .v3), (.v5, .v0), (.v6, .v8),
    (.v6, .v0), (.v8, .v0)⟩) (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v1,
    .v5, .v2⟩ ⟨(.single .v1), (.single .v7), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v3) .v3 .v5), (.add (.single .v0) .v0 .v6)⟩ ⟨(.v1, .v7), (.v1, .v8),
    (.v1, .v4), (.v1, .v3), (.v1, .v6), (.v7, .v8), (.v7, .v4), (.v7, .v5), (.v7, .v0), (.v8,
    .v2), (.v8, .v3), (.v8, .v0), (.v2, .v3), (.v2, .v6), (.v5, .v0)⟩)) (.degLt4 .v7 .v2
    .v3 .v5 .v6 .v8))))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v7),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v4, .v7), (.v4, .v2),
    (.v4, .v6), (.v4, .v1), (.v7, .v5), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v5, .v8), (.v0,
    .v8)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.single .v7), (.add (.single
    .v2) .v2 .v5), (.add (.add (.single .v0) .v0 .v8) .v8 .v1)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v7), (.v3, .v2), (.v3, .v1), (.v4, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v1), (.v6,
    .v7), (.v6, .v2), (.v6, .v0), (.v7, .v5), (.v7, .v0), (.v5, .v0)⟩) (.branch .v6 .v8
    (.branch .v7 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩
    ⟨(.single .v1), (.single .v2), (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single
    .v4) .v4 .v7), (.add (.single .v3) .v3 .v8)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1, .v6),
    (.v1, .v4), (.v1, .v3), (.v2, .v5), (.v2, .v6), (.v2, .v4), (.v2, .v3), (.v5, .v0), (.v5,
    .v7), (.v5, .v3), (.v0, .v7), (.v0, .v8), (.v7, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v4, .v4, .v4, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1,
    .v8)⟩)) (.degLt4 .v6 .v1 .v3 .v5 .v7 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch
    .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v3), (.single .v4), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v8), (.add
    (.add (.single .v0) .v0 .v5) .v5 .v2)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v7), (.v3,
    .v1), (.v3, .v2), (.v4, .v6), (.v4, .v7), (.v4, .v1), (.v4, .v2), (.v6, .v7), (.v6, .v8),
    (.v6, .v0), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3, .v5, .v4⟩ ⟨(.single .v3), (.single .v5),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single
    .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5,
    .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6),
    (.v4, .v1), (.v0, .v7)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v3,
    .v5, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8),
    (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8,
    .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩))) (.branch .v6 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6), (.v3, .v2), (.v3, .v7), (.v3,
    .v1), (.v4, .v6), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v6, .v2), (.v6, .v0), (.v6, .v8),
    (.v5, .v0), (.v5, .v8), (.v0, .v8)⟩) (.degLt4 .v6 .v1 .v3 .v5 .v7 .v8))) (.degLt4 .v5
    .v1 .v4 .v6 .v7 .v8))))) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5,
    .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4,
    .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0),
    (.v5, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩)
    (.degLt4 .v4 .v0 .v3 .v5 .v7 .v8))) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6),
    (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single
    .v1) .v1 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6,
    .v8), (.v6, .v2), (.v6, .v0), (.v6, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v5),
    (.v4, .v1), (.v0, .v7)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v3 .v5
    .v6 .v7)))) (.degLt4 .v3 .v0 .v4 .v6 .v7 .v8)))) (.branch .v3 .v6 (.branch .v3 .v7 (.branch
    .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7,
    .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩)
    (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩
    ⟨(.single .v3), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2),
    (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7,
    .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single
    .v5), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1),
    (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2,
    .v6), (.v4, .v1), (.v0, .v7)⟩) (.degLt4 .v4 .v0 .v3 .v6 .v7 .v8)))) (.branch .v4 .v6
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3),
    (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3,
    .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0),
    (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v7),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2),
    (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v8)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))) (.branch .v4 .v5 (.branch .v4 .v6 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8, .v8⟩ ⟨(.single .v3), (.single
    .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add
    (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7),
    (.v6, .v8), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v4,
    .v2), (.v1, .v7), (.v5, .v0)⟩) (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v7), (.add
    (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩
    ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v7), (.v5, .v2),
    (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v4, .v1), (.v0,
    .v8)⟩) (.branch .v4 .v8 (.branch .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v3 .v4 ⟨.v0,
    .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩ ⟨(.single .v1), (.single .v2), (.single .v5),
    (.single .v6), (.add (.single .v3) .v3 .v7), (.add (.add (.single .v0) .v0 .v8) .v8 .v4)⟩
    ⟨(.v1, .v2), (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v1, .v4), (.v2, .v5), (.v2, .v6),
    (.v2, .v3), (.v2, .v4), (.v5, .v6), (.v5, .v7), (.v5, .v0), (.v6, .v3), (.v6, .v0), (.v7,
    .v0)⟩) (.branch .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8)
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩
    ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1),
    (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7,
    .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v7),
    (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4),
    (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5,
    .v0)⟩))) (.branch .v7 .v8 (.branch .v6 .v8 (.clique4 .v0 .v5 .v6 .v8) (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single
    .v7), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add
    (.single .v0) .v0 .v6)⟩ ⟨(.v3, .v7), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v6),
    (.v7, .v8), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v4,
    .v2), (.v4, .v6), (.v2, .v6)⟩)) (.degLt4 .v7 .v2 .v4 .v5 .v6 .v8))) (.branch .v6 .v7
    (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩
    ⟨(.single .v3), (.single .v4), (.single .v8), (.add (.single .v0) .v0 .v5), (.add (.single
    .v2) .v2 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v4), (.v3, .v8), (.v3, .v5),
    (.v3, .v2), (.v3, .v1), (.v4, .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v8, .v0), (.v8,
    .v6), (.v8, .v1), (.v0, .v6), (.v0, .v7), (.v6, .v7)⟩) (.branch .v7 .v8 (.kempe6 .v0
    .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single
    .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8),
    (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4,
    .v2), (.v1, .v8), (.v5, .v0)⟩) (.degLt4 .v8 .v2 .v3 .v5 .v6 .v7))) (.branch .v7 .v8
    (.branch .v6 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩
    ⟨(.single .v1), (.single .v2), (.single .v5), (.single .v6), (.add (.single .v4) .v4
    .v8), (.add (.add (.single .v0) .v0 .v7) .v7 .v3)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1,
    .v6), (.v1, .v4), (.v1, .v3), (.v2, .v5), (.v2, .v6), (.v2, .v4), (.v2, .v3), (.v5, .v6),
    (.v5, .v4), (.v5, .v0), (.v6, .v8), (.v6, .v0), (.v8, .v0)⟩) (.kempe6 .v0 .v3 .v4 ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v1, .v5, .v2⟩ ⟨(.single .v1), (.single .v7), (.single .v8),
    (.add (.single .v2) .v2 .v3), (.add (.single .v4) .v4 .v5), (.add (.single .v0) .v0 .v6)⟩
    ⟨(.v1, .v7), (.v1, .v8), (.v1, .v3), (.v1, .v4), (.v1, .v6), (.v7, .v8), (.v7, .v3),
    (.v7, .v5), (.v7, .v0), (.v8, .v2), (.v8, .v4), (.v8, .v0), (.v2, .v4), (.v2, .v6), (.v5,
    .v0)⟩)) (.degLt4 .v7 .v2 .v4 .v5 .v6 .v8))))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single
    .v4), (.single .v5), (.single .v8), (.add (.single .v1) .v1 .v7), (.add (.add (.single
    .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v8), (.v3, .v1), (.v3, .v2),
    (.v4, .v5), (.v4, .v8), (.v4, .v1), (.v4, .v2), (.v5, .v8), (.v5, .v7), (.v5, .v0), (.v8,
    .v1), (.v8, .v0), (.v7, .v0)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.add
    (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v5), (.v4, .v2),
    (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v7), (.v6, .v0), (.v1,
    .v8)⟩) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v1, .v3,
    .v4, .v1, .v1, .v1, .v1⟩ ⟨(.single .v1), (.single .v2), (.single .v5), (.add (.single
    .v0) .v0 .v6), (.add (.single .v3) .v3 .v7), (.add (.single .v4) .v4 .v8)⟩ ⟨(.v1,
    .v2), (.v1, .v5), (.v1, .v6), (.v1, .v3), (.v1, .v4), (.v2, .v5), (.v2, .v6), (.v2, .v3),
    (.v2, .v4), (.v5, .v0), (.v5, .v7), (.v5, .v4), (.v0, .v7), (.v0, .v8), (.v7, .v8)⟩)
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v6, .v6, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v1) .v1 .v7),
    (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v1), (.v3,
    .v8), (.v4, .v5), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v5, .v2), (.v5, .v7), (.v5, .v0),
    (.v6, .v7), (.v6, .v0), (.v1, .v8)⟩)) (.degLt4 .v6 .v1 .v4 .v5 .v7 .v8)))) (.branch
    .v5 .v8 (.branch .v6 .v7 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8),
    (.add (.single .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v8), (.v3, .v2), (.v3, .v1), (.v4, .v5), (.v4, .v8), (.v4, .v2),
    (.v4, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v8, .v6), (.v8, .v0), (.v6, .v0)⟩)
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩
    ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single
    .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1),
    (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7,
    .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v4, .v5, .v3⟩ ⟨(.single .v3), (.single .v6), (.single .v7),
    (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4),
    (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5,
    .v0)⟩))) (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v7) .v7 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v8), (.v3, .v2), (.v3, .v1), (.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v1), (.v5,
    .v8), (.v5, .v2), (.v5, .v0), (.v8, .v6), (.v8, .v0), (.v6, .v0)⟩) (.degLt4 .v6 .v1
    .v4 .v5 .v7 .v8))) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8)))) (.degLt4 .v4 .v0 .v3 .v6 .v7
    .v8)))) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v8, .v8, .v8, .v8, .v8,
    .v8⟩ ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8),
    (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v6, .v8), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v8,
    .v1), (.v8, .v5), (.v8, .v0), (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩) (.branch .v4 .v7
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3),
    (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v5), (.v3, .v7), (.v3, .v2), (.v3, .v6), (.v3,
    .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v1),
    (.v2, .v6), (.v4, .v1), (.v0, .v8)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))))) (.branch
    .v3 .v8 (.branch .v4 .v5 (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v7,
    .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single
    .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3,
    .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2),
    (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩)
    (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5,
    .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single .v2)
    .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v5),
    (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5,
    .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩) (.branch
    .v5 .v6 (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3,
    .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v7),
    (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩ ⟨(.v3,
    .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7), (.v4, .v1),
    (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8, .v0)⟩)
    (.branch .v6 .v7 (.clique4 .v0 .v5 .v6 .v7) (.branch .v6 .v8 (.branch .v7 .v8 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single
    .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1) .v1 .v7), (.add
    (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8),
    (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4,
    .v1), (.v4, .v8), (.v1, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3,
    .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v5), (.single .v6), (.add (.single .v2)
    .v2 .v4), (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5),
    (.v3, .v6), (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5,
    .v0), (.v6, .v2), (.v6, .v7), (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩)) (.branch
    .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single
    .v3), (.single .v5), (.single .v6), (.add (.single .v2) .v2 .v4), (.add (.single .v1)
    .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v5), (.v3, .v6), (.v3, .v2), (.v3,
    .v1), (.v3, .v8), (.v5, .v6), (.v5, .v2), (.v5, .v7), (.v5, .v0), (.v6, .v2), (.v6, .v7),
    (.v6, .v0), (.v4, .v1), (.v4, .v8), (.v1, .v8)⟩) (.degLt4 .v8 .v2 .v4 .v5 .v6 .v7)))))
    (.branch .v5 .v8 (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩
    ⟨(.single .v1), (.single .v2), (.single .v5), (.single .v6), (.add (.single .v3) .v3
    .v8), (.add (.add (.single .v0) .v0 .v7) .v7 .v4)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1,
    .v6), (.v1, .v3), (.v1, .v4), (.v2, .v5), (.v2, .v6), (.v2, .v3), (.v2, .v4), (.v5, .v6),
    (.v5, .v8), (.v5, .v0), (.v6, .v3), (.v6, .v0), (.v8, .v0)⟩) (.branch .v6 .v7 (.kempe6
    .v0 .v3 .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩ ⟨(.single .v1), (.single
    .v2), (.single .v5), (.single .v6), (.add (.single .v4) .v4 .v7), (.add (.add (.single
    .v0) .v0 .v8) .v8 .v3)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1, .v6), (.v1, .v4), (.v1, .v3),
    (.v2, .v5), (.v2, .v6), (.v2, .v4), (.v2, .v3), (.v5, .v6), (.v5, .v4), (.v5, .v0), (.v6,
    .v7), (.v6, .v0), (.v7, .v0)⟩) (.branch .v7 .v8 (.branch .v6 .v8 (.kempe6 .v0 .v1 .v2
    ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v6), (.single
    .v8), (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1)
    .v1 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6, .v8),
    (.v6, .v2), (.v6, .v0), (.v6, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4,
    .v1), (.v0, .v7)⟩) (.kempe6 .v0 .v3 .v4 ⟨.v0, .v1, .v2, .v3, .v4, .v1, .v6, .v6,
    .v2⟩ ⟨(.single .v1), (.single .v7), (.single .v8), (.add (.single .v2) .v2 .v4),
    (.add (.single .v0) .v0 .v5), (.add (.single .v3) .v3 .v6)⟩ ⟨(.v1, .v7), (.v1, .v8),
    (.v1, .v4), (.v1, .v5), (.v1, .v3), (.v7, .v8), (.v7, .v4), (.v7, .v0), (.v7, .v6), (.v8,
    .v2), (.v8, .v0), (.v8, .v3), (.v2, .v5), (.v2, .v3), (.v0, .v6)⟩)) (.degLt4 .v7 .v2
    .v3 .v5 .v6 .v8))))) (.branch .v5 .v7 (.branch .v5 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5),
    (.single .v7), (.add (.single .v1) .v1 .v8), (.add (.add (.single .v0) .v0 .v6) .v6 .v2)⟩
    ⟨(.v3, .v4), (.v3, .v5), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v4, .v5), (.v4, .v7),
    (.v4, .v1), (.v4, .v2), (.v5, .v7), (.v5, .v8), (.v5, .v0), (.v7, .v1), (.v7, .v0), (.v8,
    .v0)⟩) (.branch .v6 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3,
    .v3, .v3⟩ ⟨(.single .v3), (.single .v4), (.single .v5), (.single .v7), (.add (.single
    .v2) .v2 .v6), (.add (.add (.single .v0) .v0 .v8) .v8 .v1)⟩ ⟨(.v3, .v4), (.v3, .v5),
    (.v3, .v7), (.v3, .v2), (.v3, .v1), (.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v1), (.v5,
    .v7), (.v5, .v2), (.v5, .v0), (.v7, .v6), (.v7, .v0), (.v6, .v0)⟩) (.branch .v6 .v8
    (.branch .v7 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩
    ⟨(.single .v3), (.single .v6), (.single .v8), (.add (.single .v2) .v2 .v4), (.add (.single
    .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2),
    (.v3, .v5), (.v3, .v1), (.v6, .v8), (.v6, .v2), (.v6, .v0), (.v6, .v7), (.v8, .v4), (.v8,
    .v0), (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0, .v7)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0,
    .v1, .v2, .v3, .v4, .v3, .v6, .v6, .v4⟩ ⟨(.single .v3), (.single .v6), (.single .v8),
    (.add (.single .v2) .v2 .v4), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v3, .v6), (.v3, .v8), (.v3, .v2), (.v3, .v5), (.v3, .v1), (.v6, .v8), (.v6, .v2),
    (.v6, .v0), (.v6, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v4, .v1), (.v0,
    .v7)⟩)) (.degLt4 .v6 .v1 .v4 .v5 .v7 .v8)))) (.branch .v5 .v8 (.branch .v6 .v7 (.branch
    .v6 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single
    .v3), (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v0)
    .v0 .v7), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3,
    .v7), (.v3, .v1), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v5, .v2), (.v5, .v0),
    (.v5, .v8), (.v6, .v0), (.v6, .v8), (.v0, .v8)⟩) (.branch .v7 .v8 (.kempe6 .v0 .v3
    .v4 ⟨.v0, .v1, .v1, .v3, .v4, .v1, .v1, .v1, .v1⟩ ⟨(.single .v1), (.single .v2),
    (.single .v5), (.add (.single .v0) .v0 .v6), (.add (.single .v4) .v4 .v7), (.add (.single
    .v3) .v3 .v8)⟩ ⟨(.v1, .v2), (.v1, .v5), (.v1, .v6), (.v1, .v4), (.v1, .v3), (.v2,
    .v5), (.v2, .v6), (.v2, .v4), (.v2, .v3), (.v5, .v0), (.v5, .v4), (.v5, .v8), (.v0, .v7),
    (.v0, .v8), (.v7, .v8)⟩) (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v4, .v4, .v5, .v4,
    .v5, .v4⟩ ⟨(.single .v3), (.single .v4), (.single .v6), (.add (.single .v2) .v2 .v5),
    (.add (.single .v1) .v1 .v7), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v4), (.v3, .v6),
    (.v3, .v2), (.v3, .v1), (.v3, .v8), (.v4, .v6), (.v4, .v2), (.v4, .v1), (.v4, .v8), (.v6,
    .v2), (.v6, .v7), (.v6, .v0), (.v5, .v7), (.v5, .v0), (.v1, .v8)⟩))) (.branch .v6 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v3, .v3, .v3, .v3, .v3, .v3⟩ ⟨(.single .v3),
    (.single .v4), (.single .v5), (.add (.single .v2) .v2 .v6), (.add (.single .v0) .v0 .v7),
    (.add (.single .v1) .v1 .v8)⟩ ⟨(.v3, .v4), (.v3, .v5), (.v3, .v2), (.v3, .v7), (.v3,
    .v1), (.v4, .v5), (.v4, .v2), (.v4, .v7), (.v4, .v1), (.v5, .v2), (.v5, .v0), (.v5, .v8),
    (.v6, .v0), (.v6, .v8), (.v0, .v8)⟩) (.degLt4 .v6 .v1 .v4 .v5 .v7 .v8))) (.degLt4 .v5
    .v1 .v3 .v6 .v7 .v8))))) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5,
    .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0),
    (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩)
    (.degLt4 .v4 .v0 .v3 .v6 .v7 .v8)))) (.branch .v4 .v6 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1,
    .v2, .v7, .v7, .v7, .v7, .v7, .v7⟩ ⟨(.single .v3), (.single .v6), (.single .v7),
    (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩
    ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4),
    (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5,
    .v0)⟩) (.branch .v4 .v7 (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5,
    .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v3), (.single .v5), (.single .v8), (.add (.single
    .v2) .v2 .v4), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩ ⟨(.v3,
    .v5), (.v3, .v8), (.v3, .v2), (.v3, .v6), (.v3, .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0),
    (.v5, .v7), (.v8, .v4), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v4, .v1), (.v0, .v7)⟩)
    (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7)))) (.degLt4 .v3
    .v0 .v4 .v5 .v7 .v8))) (.branch .v3 .v7 (.branch .v3 .v8 (.branch .v4 .v5 (.branch .v4
    .v6 (.branch .v4 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5,
    .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v7), (.add (.single .v2) .v2 .v3),
    (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7),
    (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7,
    .v3), (.v7, .v0), (.v7, .v1), (.v2, .v6), (.v3, .v1), (.v0, .v8)⟩) (.branch .v4 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4),
    (.single .v5), (.single .v8), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6),
    (.add (.single .v1) .v1 .v7)⟩ ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4,
    .v1), (.v5, .v8), (.v5, .v2), (.v5, .v0), (.v5, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1),
    (.v2, .v6), (.v3, .v1), (.v0, .v7)⟩) (.branch .v5 .v6 (.clique4 .v2 .v4 .v5 .v6) (.branch
    .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single
    .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4), (.add (.single .v2)
    .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7), (.v3, .v1), (.v3,
    .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7, .v1), (.v7, .v5),
    (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v5 .v8 (.kempe6 .v0 .v1
    .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3), (.single .v6),
    (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5), (.add (.single
    .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3, .v7), (.v6,
    .v8), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0), (.v4, .v2),
    (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v3 .v6 .v7 .v8)))))) (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single
    .v6), (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v5), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v6), (.v4, .v7), (.v4, .v2), (.v4, .v5), (.v4, .v1),
    (.v6, .v7), (.v6, .v2), (.v6, .v0), (.v6, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2,
    .v5), (.v3, .v1), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v4), (.single .v6), (.single .v8), (.add
    (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v5), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v4, .v6), (.v4, .v8), (.v4, .v2), (.v4, .v5), (.v4, .v1), (.v6, .v8), (.v6, .v2),
    (.v6, .v0), (.v6, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v2, .v5), (.v3, .v1), (.v0,
    .v7)⟩) (.degLt4 .v4 .v0 .v3 .v6 .v7 .v8)))) (.branch .v4 .v6 (.branch .v4 .v7 (.kempe6
    .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single
    .v5), (.single .v7), (.add (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add
    (.single .v1) .v1 .v8)⟩ ⟨(.v4, .v5), (.v4, .v7), (.v4, .v2), (.v4, .v6), (.v4, .v1),
    (.v5, .v7), (.v5, .v2), (.v5, .v0), (.v5, .v8), (.v7, .v3), (.v7, .v0), (.v7, .v1), (.v2,
    .v6), (.v3, .v1), (.v0, .v8)⟩) (.branch .v4 .v8 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2,
    .v5, .v5, .v5, .v5, .v5, .v5⟩ ⟨(.single .v4), (.single .v5), (.single .v8), (.add
    (.single .v2) .v2 .v3), (.add (.single .v0) .v0 .v6), (.add (.single .v1) .v1 .v7)⟩
    ⟨(.v4, .v5), (.v4, .v8), (.v4, .v2), (.v4, .v6), (.v4, .v1), (.v5, .v8), (.v5, .v2),
    (.v5, .v0), (.v5, .v7), (.v8, .v3), (.v8, .v0), (.v8, .v1), (.v2, .v6), (.v3, .v1), (.v0,
    .v7)⟩) (.degLt4 .v4 .v0 .v3 .v5 .v7 .v8))) (.branch .v4 .v7 (.branch .v4 .v8 (.branch
    .v5 .v6 (.branch .v5 .v7 (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6,
    .v6⟩ ⟨(.single .v3), (.single .v6), (.single .v7), (.add (.single .v1) .v1 .v4),
    (.add (.single .v2) .v2 .v5), (.add (.single .v0) .v0 .v8)⟩ ⟨(.v3, .v6), (.v3, .v7),
    (.v3, .v1), (.v3, .v2), (.v3, .v8), (.v6, .v7), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v7,
    .v1), (.v7, .v5), (.v7, .v0), (.v4, .v2), (.v1, .v8), (.v5, .v0)⟩) (.branch .v5 .v8
    (.kempe6 .v0 .v1 .v2 ⟨.v0, .v1, .v2, .v6, .v6, .v6, .v6, .v6, .v6⟩ ⟨(.single .v3),
    (.single .v6), (.single .v8), (.add (.single .v1) .v1 .v4), (.add (.single .v2) .v2 .v5),
    (.add (.single .v0) .v0 .v7)⟩ ⟨(.v3, .v6), (.v3, .v8), (.v3, .v1), (.v3, .v2), (.v3,
    .v7), (.v6, .v8), (.v6, .v4), (.v6, .v2), (.v6, .v0), (.v8, .v1), (.v8, .v5), (.v8, .v0),
    (.v4, .v2), (.v1, .v7), (.v5, .v0)⟩) (.degLt4 .v5 .v1 .v3 .v4 .v7 .v8))) (.indep4 .v3
    .v4 .v5 .v6)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v8)) (.degLt4 .v4 .v0 .v3 .v5 .v6 .v7))))
    (.degLt4 .v3 .v0 .v4 .v5 .v6 .v8)) (.degLt4 .v3 .v0 .v4 .v5 .v6 .v7)))))

theorem canonTree_valid (t : Nat) (e1 e0 : List (V9 × V9))
    (h : canonSpec t = some (e1, e0)) :
    checkCoreCert (Mat9.empty.setList e1) (Mat9.empty.setList e0) (canonTree t) = true :=
    by
  match t with
  | 0 => cases h; rfl
  | 1 => cases h; rfl
  | 2 => cases h; rfl
  | 3 => cases h; rfl
  | 4 => cases h; rfl
  | 5 => cases h; rfl
  | 6 => cases h; rfl
  | 7 => cases h; rfl
  | 8 => cases h; rfl
  | 9 => cases h; rfl
  | 10 => cases h; rfl
  | 11 => cases h; rfl
  | 12 => cases h; rfl
  | 13 => cases h; rfl
  | 14 => cases h; rfl
  | 15 => cases h; rfl
  | 16 => cases h; rfl
  | 17 => cases h; rfl
  | 18 => cases h; rfl
  | 19 => cases h; rfl
  | 20 => cases h; rfl
  | 21 => cases h; rfl
  | 22 => cases h; rfl
  | 23 => cases h; rfl
  | 24 => cases h; rfl
  | n + 25 => simp [canonSpec] at h

def rootEdges1 : List (V9 × V9) := [(.v0, .v5), (.v0, .v6), (.v0, .v7), (.v0, .v8)]

def rootEdges0 : List (V9 × V9) :=
  [(.v0, .v1), (.v0, .v2), (.v1, .v2), (.v0, .v3), (.v0, .v4)]

def rootTopTree : TopCertTree :=
    (.topBranch .v1 .v3 (.topBranch .v1 .v4 (.topBranch .v1 .v5 (.topBranch .v1 .v6 (.topBranch
    .v1 .v7 (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v3, .v4, .v5, .v6, .v7, .v8⟩ 0) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v5, .v6,
    .v7⟩ 3)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩
    3) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v8, .v5, .v6⟩ 5))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩ 3) (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v8, .v5, .v7⟩ 5)) (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v6, .v7, .v5, .v8⟩ 5) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4,
    .v5, .v6, .v7, .v8⟩ 3) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v8, .v6, .v7⟩
    5)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v6, .v8⟩ 5)
    (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 5) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8))
    (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩
    1) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v5, .v6, .v7⟩ 4)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v5, .v6, .v8⟩ 4) (.degLt4 .v2 .v0 .v1 .v4
    .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3,
    .v6, .v5, .v7, .v8⟩ 4) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4
    .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩ 4) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4
    .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v6)))) (.topBranch .v2 .v4 (.topBranch
    .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 1) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8,
    .v5, .v6, .v7⟩ 4)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5,
    .v6, .v8⟩ 4) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩ 4) (.degLt4 .v2 .v0 .v1
    .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2
    .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 4)
    (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 2) (.degLt4 .v2 .v0
    .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v6))
    (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5)))) (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch
    .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v3, .v4, .v8, .v5, .v6, .v7⟩ 3) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8,
    .v5, .v6, .v7⟩ 12)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8,
    .v7, .v5, .v6⟩ 14) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v7, .v5, .v6⟩ 16)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v6,
    .v5, .v7⟩ 14) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v6, .v5, .v7⟩ 16)) (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v6, .v7, .v5⟩ 17) (.degLt4 .v2
    .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v5, .v6, .v7⟩ 14) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v8, .v5, .v6, .v7⟩ 16)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v8, .v5, .v7, .v6⟩ 17) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v5, .v6, .v7⟩ 17) (.degLt4
    .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3,
    .v8, .v5, .v6, .v7⟩ 7) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v5, .v6, .v7⟩
    13)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v7, .v5, .v6⟩
    15) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v6, .v5, .v7⟩ 15) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8))
    (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v5, .v6, .v7⟩ 15) (.degLt4 .v2
    .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5
    .v6)))) (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v5, .v6, .v7⟩ 7) (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v5, .v6, .v7⟩ 13)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v7, .v5, .v6⟩ 15) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v6,
    .v5, .v7⟩ 15) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7)))
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v3, .v4, .v8, .v5, .v6, .v7⟩ 15) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4,
    .v8, .v5, .v6, .v7⟩ 10) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3
    .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v6)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5))))) (.topBranch
    .v1 .v8 (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5,
    .v6, .v8⟩ 3) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v8, .v5, .v6⟩ 14)) (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩ 12) (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v7, .v8, .v5, .v6⟩ 16))) (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v6, .v5, .v8⟩ 14) (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v7, .v6, .v8, .v5⟩ 17)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v7, .v6, .v5, .v8⟩ 16) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4,
    .v7, .v5, .v6, .v8⟩ 14) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v8, .v6⟩
    17)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩
    16) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩ 17) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8))
    (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v7, .v5, .v6, .v8⟩
    7) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v8, .v5, .v6⟩ 15)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v5, .v6, .v8⟩ 13) (.degLt4 .v2 .v0 .v1
    .v4 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4,
    .v3, .v7, .v6, .v5, .v8⟩ 15) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1
    .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v5, .v6, .v8⟩ 15) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8))
    (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v6)))) (.topBranch .v2
    .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 7) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v7, .v8, .v5, .v6⟩ 15)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v7, .v5, .v6, .v8⟩ 13) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v6, .v5, .v8⟩ 15) (.degLt4
    .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩
    15) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2
    .v0 .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 10) (.degLt4 .v2
    .v0 .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4
    .v6)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5)))) (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch
    .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v3, .v4, .v7, .v8, .v5, .v6⟩ 5) (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8,
    .v7, .v5, .v6⟩ 16)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7,
    .v8, .v5, .v6⟩ 16) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v8, .v5, .v6⟩ 22)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v7,
    .v8, .v5⟩ 17) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v7, .v6, .v5⟩ 23)) (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v8, .v6, .v5⟩ 23) (.degLt4 .v2
    .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v7, .v8, .v6⟩ 17) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v8, .v7, .v5, .v6⟩ 23)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v7, .v8, .v5, .v6⟩ 23) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v8, .v5, .v6⟩ 24) (.degLt4
    .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3,
    .v7, .v8, .v5, .v6⟩ 9) (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v8, .v7, .v5, .v6⟩
    20)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v7, .v8, .v5, .v6⟩
    20) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v7, .v8, .v5⟩ 21) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8))
    (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v7, .v8, .v6⟩ 21) (.degLt4 .v2
    .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5
    .v6)))) (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v8, .v5, .v6⟩ 9) (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v7, .v5, .v6⟩ 20)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v8, .v5, .v6⟩ 20) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v7,
    .v8, .v5⟩ 21) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7)))
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v3, .v4, .v5, .v7, .v8, .v6⟩ 21) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4,
    .v7, .v8, .v5, .v6⟩ 11) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3
    .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v6)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5)))))) (.topBranch
    .v1 .v7 (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v3, .v4, .v6, .v5, .v7, .v8⟩ 3) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v8, .v5,
    .v7⟩ 14)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v5,
    .v8⟩ 14) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v8, .v5⟩ 17))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩
    12) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v8, .v5, .v7⟩ 16)) (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v5, .v8⟩ 16) (.degLt4 .v2 .v0
    .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩ 14) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v6, .v5, .v8, .v7⟩ 17)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v6, .v5, .v7, .v8⟩ 17) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩ 16) (.degLt4
    .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3,
    .v6, .v5, .v7, .v8⟩ 7) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v8, .v5, .v7⟩
    15)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v7, .v5, .v8⟩
    15) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v5, .v7, .v8⟩ 13) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8))
    (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v5, .v7, .v8⟩ 15) (.degLt4 .v2
    .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5
    .v6)))) (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v5, .v7, .v8⟩ 7) (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v8, .v5, .v7⟩ 15)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v5, .v8⟩ 15) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5,
    .v7, .v8⟩ 13) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7)))
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v3, .v4, .v6, .v5, .v7, .v8⟩ 15) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4,
    .v6, .v5, .v7, .v8⟩ 10) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3
    .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v6)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5)))) (.topBranch
    .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v8, .v5, .v7⟩ 5) (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v6, .v5, .v7⟩ 16)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v6, .v8, .v5⟩ 17) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v8, .v6, .v7, .v5⟩ 23))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v3, .v4, .v6, .v8, .v5, .v7⟩ 16) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6,
    .v8, .v5, .v7⟩ 22)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6,
    .v8, .v7, .v5⟩ 23) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v8, .v7⟩
    17) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v6, .v5, .v7⟩ 23)) (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v8, .v5, .v7⟩ 24) (.degLt4 .v2 .v0
    .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v3, .v4, .v6, .v8, .v5, .v7⟩ 23) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0
    .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v8, .v5, .v7⟩ 9) (.relabel ⟨.v0,
    .v2, .v1, .v4, .v3, .v8, .v6, .v5, .v7⟩ 20)) (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v4, .v3, .v7, .v6, .v8, .v5⟩ 21) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v8, .v5, .v7⟩
    20) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3,
    .v5, .v6, .v8, .v7⟩ 21) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4
    .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v6)))) (.topBranch .v2 .v4 (.topBranch .v2 .v5
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v3, .v4, .v6, .v8, .v5, .v7⟩ 9) (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v6, .v5,
    .v7⟩ 20)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v6, .v8,
    .v5⟩ 21) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v8, .v5, .v7⟩ 20) (.degLt4 .v2 .v0 .v1
    .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2
    .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v8, .v7⟩ 21)
    (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v8, .v5, .v7⟩ 11) (.degLt4 .v2
    .v0 .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4
    .v6)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5))))) (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch
    .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v7, .v5, .v8⟩ 5) (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v8, .v6, .v7, .v5⟩ 17)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v7, .v6, .v5, .v8⟩ 16) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v6,
    .v8, .v5⟩ 23))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v3, .v4, .v6, .v7, .v5, .v8⟩ 16) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v8,
    .v5⟩ 23)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v5,
    .v8⟩ 22) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩ 17) (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v5, .v8⟩ 24)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v6, .v5, .v8⟩ 23) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7,
    .v5, .v8⟩ 23) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7))))
    (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v7, .v5, .v8⟩ 9) (.relabel ⟨.v0, .v2, .v1, .v4,
    .v3, .v8, .v6, .v7, .v5⟩ 21)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4,
    .v3, .v7, .v6, .v5, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v7, .v5, .v8⟩ 20) (.degLt4
    .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v6, .v7, .v8⟩
    21) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2
    .v0 .v1 .v4 .v5 .v6)))) (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v7, .v5, .v8⟩
    9) (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v6, .v7, .v5⟩ 21)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v6, .v5, .v8⟩ 20) (.degLt4 .v2 .v0 .v1
    .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3,
    .v4, .v6, .v7, .v5, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1
    .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8))
    (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6))) (.topBranch .v2
    .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v6, .v7, .v5, .v8⟩ 11) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v8)) (.degLt4
    .v2 .v0 .v1 .v3 .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v6)) (.degLt4 .v2 .v0 .v1 .v3
    .v4 .v5)))) (.degLt4 .v1 .v0 .v2 .v6 .v7 .v8)))) (.topBranch .v1 .v6 (.topBranch .v1
    .v7 (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4,
    .v5, .v6, .v7, .v8⟩ 3) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v8, .v6, .v7⟩
    14)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v6, .v8⟩
    14) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v8, .v6⟩ 17))) (.topBranch .v2
    .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 14)
    (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v8, .v7⟩ 17)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 17) (.degLt4 .v2 .v0 .v1
    .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 12) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v8, .v6, .v7⟩ 16)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v7, .v6, .v8⟩ 16) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 16) (.degLt4
    .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3,
    .v5, .v6, .v7, .v8⟩ 7) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v8, .v6, .v7⟩
    15)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v7, .v6, .v8⟩
    15) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩ 15) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8))
    (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩ 13) (.degLt4 .v2
    .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5
    .v6)))) (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩ 7) (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v8, .v6, .v7⟩ 15)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v6, .v8⟩ 15) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6,
    .v7, .v8⟩ 15) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7)))
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v3, .v4, .v5, .v6, .v7, .v8⟩ 13) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4,
    .v5, .v6, .v7, .v8⟩ 10) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3
    .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v6)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5)))) (.topBranch
    .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v8, .v6, .v7⟩ 5) (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v5, .v6, .v7⟩ 16)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v8, .v6⟩ 17) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v8, .v5, .v7, .v6⟩ 23))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v3, .v4, .v6, .v5, .v8, .v7⟩ 17) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8,
    .v5, .v6, .v7⟩ 23)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5,
    .v8, .v6, .v7⟩ 24) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v8, .v6, .v7⟩
    16) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v8, .v6, .v7⟩ 22)) (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v8, .v7, .v6⟩ 23) (.degLt4 .v2 .v0
    .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v3, .v4, .v5, .v8, .v6, .v7⟩ 23) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0
    .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v8, .v6, .v7⟩ 9) (.relabel ⟨.v0,
    .v2, .v1, .v4, .v3, .v8, .v5, .v6, .v7⟩ 20)) (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v4, .v3, .v7, .v5, .v8, .v6⟩ 21) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v5, .v8, .v7⟩
    21) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3,
    .v5, .v8, .v6, .v7⟩ 20) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4
    .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v6)))) (.topBranch .v2 .v4 (.topBranch .v2 .v5
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v3, .v4, .v5, .v8, .v6, .v7⟩ 9) (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v5, .v6,
    .v7⟩ 20)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v8,
    .v6⟩ 21) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v5, .v8, .v7⟩ 21) (.degLt4 .v2 .v0 .v1
    .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2
    .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v8, .v6, .v7⟩ 20)
    (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v8, .v6, .v7⟩ 11) (.degLt4 .v2
    .v0 .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4
    .v6)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5))))) (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch
    .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v7, .v6, .v8⟩ 5) (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v8, .v5, .v7, .v6⟩ 17)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 16) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5,
    .v8, .v6⟩ 23))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v3, .v4, .v6, .v5, .v7, .v8⟩ 17) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v6,
    .v8⟩ 24)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v6,
    .v8⟩ 23) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v7, .v6, .v8⟩ 16) (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v8, .v6⟩ 23)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v6, .v8⟩ 22) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7,
    .v6, .v8⟩ 23) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7))))
    (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v7, .v6, .v8⟩ 9) (.relabel ⟨.v0, .v2, .v1, .v4,
    .v3, .v8, .v5, .v7, .v6⟩ 21)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4,
    .v3, .v7, .v5, .v6, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v5, .v7, .v8⟩ 21) (.degLt4
    .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v7, .v6, .v8⟩
    20) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2
    .v0 .v1 .v4 .v5 .v6)))) (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v7, .v6, .v8⟩
    9) (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v5, .v7, .v6⟩ 21)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 20) (.degLt4 .v2 .v0 .v1
    .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3,
    .v4, .v6, .v5, .v7, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1
    .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v7, .v6, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8))
    (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6))) (.topBranch .v2
    .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v5, .v7, .v6, .v8⟩ 11) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v8)) (.degLt4
    .v2 .v0 .v1 .v3 .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v6)) (.degLt4 .v2 .v0 .v1 .v3
    .v4 .v5)))) (.degLt4 .v1 .v0 .v2 .v5 .v7 .v8))) (.topBranch .v1 .v7 (.topBranch .v1 .v8
    (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩
    5) (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v5, .v6, .v7⟩ 17)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 17) (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 24))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v5, .v7, .v8⟩ 16) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v6, .v5, .v8, .v7⟩ 23)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v6, .v5, .v7, .v8⟩ 23) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6,
    .v7, .v8⟩ 16) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v8, .v7⟩ 23)) (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 23) (.degLt4 .v2
    .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 22) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4
    .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v6, .v7, .v8⟩ 9) (.relabel
    ⟨.v0, .v2, .v1, .v4, .v3, .v8, .v5, .v6, .v7⟩ 21)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v4, .v3, .v7, .v5, .v6, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v5,
    .v7, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7)))
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v4, .v3, .v5, .v6, .v7, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0
    .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v6)))) (.topBranch .v2 .v4 (.topBranch
    .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩ 9) (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8,
    .v5, .v6, .v7⟩ 21)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7,
    .v5, .v6, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v5, .v7, .v8⟩ 20) (.degLt4 .v2
    .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩
    20) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2
    .v0 .v1 .v3 .v5 .v6))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩ 11) (.degLt4 .v2
    .v0 .v1 .v3 .v4 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v4
    .v6)) (.degLt4 .v2 .v0 .v1 .v3 .v4 .v5)))) (.degLt4 .v1 .v0 .v2 .v5 .v6 .v8)) (.degLt4
    .v1 .v0 .v2 .v5 .v6 .v7)))) (.topBranch .v1 .v5 (.topBranch .v1 .v6 (.topBranch .v1 .v7
    (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3,
    .v5, .v6, .v7, .v8⟩ 1) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v5, .v6, .v7⟩
    7)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v5, .v6, .v8⟩ 7)
    (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v8, .v5, .v6⟩ 9))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v5, .v7, .v8⟩ 7) (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v8, .v5, .v7⟩ 9)) (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v1, .v2, .v4, .v3, .v6, .v7, .v5, .v8⟩ 9) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3,
    .v5, .v6, .v7, .v8⟩ 7) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v8, .v6, .v7⟩
    9)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v7, .v6, .v8⟩ 9)
    (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩ 9) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8))
    (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.indep4 .v0 .v1 .v2 .v4)) (.topBranch .v2 .v4 (.topBranch
    .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩ 6) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8,
    .v5, .v6, .v7⟩ 8)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v5,
    .v6, .v8⟩ 8) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v5, .v7, .v8⟩ 8) (.degLt4 .v2 .v0 .v1
    .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2
    .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩ 8)
    (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v6))) (.indep4 .v0 .v1 .v2 .v4))) (.topBranch .v2 .v3 (.topBranch .v2 .v4
    (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v4, .v3, .v8, .v5, .v6, .v7⟩ 4) (.relabel ⟨.v0, .v2, .v1, .v4,
    .v3, .v8, .v5, .v6, .v7⟩ 13)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4,
    .v3, .v7, .v8, .v5, .v6⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v7, .v5, .v6⟩
    20))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6,
    .v8, .v5, .v7⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v6, .v5, .v7⟩ 20))
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v6, .v7, .v5⟩ 21) (.degLt4
    .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v8, .v6, .v7⟩ 15) (.relabel ⟨.v0, .v1,
    .v2, .v4, .v3, .v8, .v5, .v6, .v7⟩ 20)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1,
    .v2, .v4, .v3, .v8, .v5, .v7, .v6⟩ 21) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v5, .v6, .v7⟩
    21) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.indep4
    .v0 .v1 .v2 .v4)) (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v5, .v6, .v7⟩
    8) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v5, .v6, .v7⟩ 18)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v7, .v5, .v6⟩ 19) (.degLt4 .v2 .v0 .v1
    .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4,
    .v3, .v8, .v6, .v5, .v7⟩ 19) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1
    .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v8, .v5, .v6, .v7⟩ 19) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8))
    (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6))) (.indep4 .v0 .v1
    .v2 .v4)))) (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2
    .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v4, .v3, .v7, .v5, .v6, .v8⟩ 4) (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v8, .v7,
    .v5, .v6⟩ 15)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v7, .v5,
    .v6, .v8⟩ 13) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v8, .v5, .v6⟩ 20))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v7, .v5, .v8⟩
    15) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v6, .v8, .v5⟩ 21)) (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v6, .v5, .v8⟩ 20) (.degLt4 .v2 .v0
    .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v7, .v6, .v8⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v4,
    .v3, .v7, .v5, .v8, .v6⟩ 21)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4,
    .v3, .v7, .v5, .v6, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v5, .v6, .v8⟩ 21) (.degLt4
    .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.indep4 .v0 .v1 .v2 .v4))
    (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 8) (.relabel ⟨.v0,
    .v1, .v2, .v4, .v3, .v7, .v8, .v5, .v6⟩ 19)) (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v1, .v2, .v4, .v3, .v7, .v5, .v6, .v8⟩ 18) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v7, .v6, .v5, .v8⟩
    19) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3,
    .v7, .v5, .v6, .v8⟩ 19) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3
    .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6))) (.indep4 .v0 .v1 .v2 .v4))) (.degLt4 .v1
    .v0 .v2 .v4 .v7 .v8))) (.topBranch .v1 .v7 (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch
    .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v5, .v7, .v8⟩ 4) (.relabel ⟨.v0, .v2,
    .v1, .v4, .v3, .v8, .v6, .v5, .v7⟩ 15)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v4, .v3, .v7, .v6, .v5, .v8⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v7,
    .v8, .v5⟩ 21))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v4, .v3, .v6, .v5, .v7, .v8⟩ 13) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v8, .v5,
    .v7⟩ 20)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v7, .v5,
    .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v6, .v7, .v8⟩ 15) (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v5, .v8, .v7⟩ 21)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v5, .v7, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v5,
    .v7, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7))))
    (.indep4 .v0 .v1 .v2 .v4)) (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v5,
    .v7, .v8⟩ 8) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v8, .v5, .v7⟩ 19)) (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v7, .v5, .v8⟩ 19) (.degLt4 .v2
    .v0 .v1 .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1,
    .v2, .v4, .v3, .v6, .v5, .v7, .v8⟩ 18) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v8)) (.degLt4
    .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v6, .v5, .v7, .v8⟩ 19) (.degLt4 .v2 .v0 .v1
    .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v6)))
    (.indep4 .v0 .v1 .v2 .v4))) (.degLt4 .v1 .v0 .v2 .v4 .v6 .v8)) (.degLt4 .v1 .v0 .v2 .v4
    .v6 .v7))) (.topBranch .v1 .v6 (.topBranch .v1 .v7 (.topBranch .v1 .v8 (.topBranch .v2
    .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v6, .v7, .v8⟩ 4) (.relabel ⟨.v0,
    .v2, .v1, .v4, .v3, .v8, .v5, .v6, .v7⟩ 15)) (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v4, .v3, .v7, .v5, .v6, .v8⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5,
    .v7, .v8, .v6⟩ 21))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v4, .v3, .v6, .v5, .v7, .v8⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6,
    .v8, .v7⟩ 21)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6,
    .v7, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v6, .v7, .v8⟩
    13) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v8, .v6, .v7⟩ 20)) (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v7, .v6, .v8⟩ 20) (.degLt4 .v2 .v0
    .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v4, .v3, .v5, .v6, .v7, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0
    .v1 .v5 .v6 .v7)))) (.indep4 .v0 .v1 .v2 .v4)) (.topBranch .v2 .v4 (.topBranch .v2 .v5
    (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v3, .v4, .v5, .v6, .v7, .v8⟩ 8) (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v8, .v6,
    .v7⟩ 19)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v7, .v6,
    .v8⟩ 19) (.degLt4 .v2 .v0 .v1 .v3 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩ 19) (.degLt4 .v2 .v0 .v1
    .v3 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2
    .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v4, .v3, .v5, .v6, .v7, .v8⟩ 18)
    (.degLt4 .v2 .v0 .v1 .v3 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v3 .v5 .v7)) (.degLt4 .v2 .v0
    .v1 .v3 .v5 .v6))) (.indep4 .v0 .v1 .v2 .v4))) (.degLt4 .v1 .v0 .v2 .v4 .v5 .v8)) (.degLt4
    .v1 .v0 .v2 .v4 .v5 .v7)) (.degLt4 .v1 .v0 .v2 .v4 .v5 .v6)))) (.topBranch .v1 .v4 (.topBranch
    .v1 .v5 (.topBranch .v1 .v6 (.topBranch .v1 .v7 (.topBranch .v1 .v8 (.topBranch .v2 .v3
    (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩ 1) (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v8, .v5, .v6, .v7⟩ 7)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩ 7) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v8,
    .v5, .v6⟩ 9))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v3, .v4, .v6, .v5, .v7, .v8⟩ 7) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v8, .v5,
    .v7⟩ 9)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v5, .v8⟩
    9) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 7) (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v8, .v6, .v7⟩ 9)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v7, .v6, .v8⟩ 9) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩
    9) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch
    .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 6) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8,
    .v5, .v6, .v7⟩ 8)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5,
    .v6, .v8⟩ 8) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩ 8) (.degLt4 .v2 .v0 .v1
    .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2
    .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 8)
    (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0
    .v1 .v4 .v5 .v6)))) (.indep4 .v0 .v1 .v2 .v3)) (.topBranch .v2 .v3 (.topBranch .v2 .v4
    (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v5, .v6, .v7⟩ 4) (.relabel ⟨.v0, .v2, .v1, .v3,
    .v4, .v8, .v5, .v6, .v7⟩ 13)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3,
    .v4, .v7, .v8, .v5, .v6⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v7, .v5, .v6⟩
    20))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6,
    .v8, .v5, .v7⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v6, .v5, .v7⟩ 20))
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v6, .v7, .v5⟩ 21) (.degLt4
    .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v8, .v6, .v7⟩ 15) (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v8, .v5, .v6, .v7⟩ 20)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v8, .v5, .v7, .v6⟩ 21) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v5, .v6, .v7⟩
    21) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch
    .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v4, .v3, .v8, .v5, .v6, .v7⟩ 8) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8,
    .v5, .v6, .v7⟩ 18)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8,
    .v7, .v5, .v6⟩ 19) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v6, .v5, .v7⟩ 19) (.degLt4 .v2
    .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v5, .v6, .v7⟩
    19) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2
    .v0 .v1 .v4 .v5 .v6)))) (.indep4 .v0 .v1 .v2 .v3))) (.topBranch .v1 .v8 (.topBranch .v2
    .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 4) (.relabel ⟨.v0,
    .v2, .v1, .v3, .v4, .v8, .v7, .v5, .v6⟩ 15)) (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v2, .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 13) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7,
    .v8, .v5, .v6⟩ 20))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v6, .v7, .v5, .v8⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v6,
    .v8, .v5⟩ 21)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v6,
    .v5, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v7, .v6, .v8⟩
    15) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v8, .v6⟩ 21)) (.topBranch .v2
    .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩ 20) (.degLt4 .v2 .v0
    .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2,
    .v3, .v4, .v7, .v5, .v6, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0
    .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v7, .v5, .v6, .v8⟩ 8) (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v7, .v8, .v5, .v6⟩ 19)) (.topBranch .v2 .v8 (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩ 18) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v6, .v5, .v8⟩
    19) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4,
    .v7, .v5, .v6, .v8⟩ 19) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4
    .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v6)))) (.indep4 .v0 .v1 .v2 .v3)) (.degLt4 .v1
    .v0 .v2 .v3 .v7 .v8))) (.topBranch .v1 .v7 (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch
    .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v5, .v7, .v8⟩ 4) (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v8, .v6, .v5, .v7⟩ 15)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2,
    .v1, .v3, .v4, .v7, .v6, .v5, .v8⟩ 15) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7,
    .v8, .v5⟩ 21))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1,
    .v3, .v4, .v6, .v5, .v7, .v8⟩ 13) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v8, .v5,
    .v7⟩ 20)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v5,
    .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6, .v7, .v8⟩ 15) (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v8, .v7⟩ 21)) (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8)))
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5,
    .v7, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7))))
    (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v2, .v1, .v4, .v3, .v6, .v5, .v7, .v8⟩ 8) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v6, .v8, .v5, .v7⟩ 19)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v6, .v7, .v5, .v8⟩ 19) (.degLt4 .v2 .v0 .v1 .v4 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩ 18) (.degLt4
    .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩
    19) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2
    .v0 .v1 .v4 .v5 .v6)))) (.indep4 .v0 .v1 .v2 .v3)) (.degLt4 .v1 .v0 .v2 .v3 .v6 .v8))
    (.degLt4 .v1 .v0 .v2 .v3 .v6 .v7))) (.topBranch .v1 .v6 (.topBranch .v1 .v7 (.topBranch
    .v1 .v8 (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch .v2 .v6
    (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v5, .v6,
    .v7, .v8⟩ 4) (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v8, .v5, .v6, .v7⟩ 15)) (.topBranch
    .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v7, .v5, .v6, .v8⟩ 15) (.relabel ⟨.v0,
    .v1, .v2, .v3, .v4, .v5, .v7, .v8, .v6⟩ 21))) (.topBranch .v2 .v7 (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v2, .v1, .v3, .v4, .v6, .v5, .v7, .v8⟩ 15) (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v6, .v8, .v7⟩ 21)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1,
    .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 21) (.degLt4 .v2 .v0 .v1 .v6 .v7 .v8)))) (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4,
    .v5, .v6, .v7, .v8⟩ 13) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v8, .v6, .v7⟩
    20)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v6, .v8⟩
    20) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 20) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v8))
    (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.topBranch .v2 .v5 (.topBranch .v2 .v6 (.topBranch
    .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v4, .v3, .v5, .v6, .v7, .v8⟩
    8) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v8, .v6, .v7⟩ 19)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v7, .v6, .v8⟩ 19) (.degLt4 .v2 .v0 .v1
    .v4 .v7 .v8))) (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v6, .v7, .v8⟩ 19) (.degLt4 .v2 .v0 .v1 .v4 .v6 .v8)) (.degLt4 .v2 .v0 .v1
    .v4 .v6 .v7))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 18) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v8))
    (.degLt4 .v2 .v0 .v1 .v4 .v5 .v7)) (.degLt4 .v2 .v0 .v1 .v4 .v5 .v6)))) (.indep4 .v0
    .v1 .v2 .v3)) (.degLt4 .v1 .v0 .v2 .v3 .v5 .v8)) (.degLt4 .v1 .v0 .v2 .v3 .v5 .v7)) (.degLt4
    .v1 .v0 .v2 .v3 .v5 .v6))) (.topBranch .v1 .v5 (.topBranch .v1 .v6 (.topBranch .v1 .v7
    (.topBranch .v1 .v8 (.topBranch .v2 .v3 (.topBranch .v2 .v4 (.topBranch .v2 .v5 (.topBranch
    .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v2, .v1, .v3, .v4,
    .v5, .v6, .v7, .v8⟩ 2) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v8, .v5, .v6, .v7⟩
    10)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v5, .v6, .v8⟩
    10) (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v7, .v8, .v5, .v6⟩ 11))) (.topBranch .v2
    .v7 (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v5, .v7, .v8⟩ 10)
    (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v8, .v5, .v7⟩ 11)) (.topBranch .v2 .v8
    (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v6, .v7, .v5, .v8⟩ 11) (.degLt4 .v2 .v0 .v1
    .v6 .v7 .v8)))) (.topBranch .v2 .v6 (.topBranch .v2 .v7 (.topBranch .v2 .v8 (.relabel
    ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 10) (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v8, .v6, .v7⟩ 11)) (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3,
    .v4, .v5, .v7, .v6, .v8⟩ 11) (.degLt4 .v2 .v0 .v1 .v5 .v7 .v8))) (.topBranch .v2 .v7
    (.topBranch .v2 .v8 (.relabel ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8⟩ 11) (.degLt4
    .v2 .v0 .v1 .v5 .v6 .v8)) (.degLt4 .v2 .v0 .v1 .v5 .v6 .v7)))) (.indep4 .v0 .v1 .v2 .v4))
    (.indep4 .v0 .v1 .v2 .v3)) (.degLt4 .v1 .v0 .v2 .v3 .v4 .v8)) (.degLt4 .v1 .v0 .v2 .v3
    .v4 .v7)) (.degLt4 .v1 .v0 .v2 .v3 .v4 .v6)) (.degLt4 .v1 .v0 .v2 .v3 .v4 .v5))))

theorem rootTopTree_valid :
    checkTopCert (Mat9.empty.setList rootEdges1) (Mat9.empty.setList rootEdges0) rootTopTree
    =
      true := rfl

end TruthMines.HadwigerK7.DeltaFourCert
