module

/-!
# Pure-Integer Simple-Polytope Certificate Data Structures and Kernel-Intrinsic Checker

Mathlib-free data definitions (`BTree`, `HalfspaceZ`, `VertexZ`, `VertexCertZ`,
`MetricBoundZ`, `PolyCertZ`) and pure `Bool` kernel checker (`PolyCertZ.check`)
for four-dimensional simple-polytope diameter certificates.

Every inner-loop operation in `PolyCertZ.check` reduces directly to Lean's C++
GMP `Nat` kernel primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
`Nat.mod`, `Nat.beq`, `Nat.ble`) without invoking `Int.subNatNat` or allocating
`Decidable` proof terms in `whnf`. Real-valued soundness is proved in
`SimplePolytopeCert`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.SimplePolytopeCert

inductive BTree (α : Type) where
  | empty : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α
  deriving Repr, DecidableEq

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .empty, _ => none
  | .leaf a, _ => some a
  | .node l r, n =>
      if Nat.beq (Nat.mod n 2) 0 then l.get? (Nat.div n 2) else r.get? (Nat.div n 2)

def BTree.toList {α : Type} : BTree α → List α
  | .empty => []
  | .leaf a => [a]
  | .node l r => l.toList ++ r.toList

def BTree.map {α β : Type} (f : α → β) : BTree α → BTree β
  | .empty => .empty
  | .leaf a => .leaf (f a)
  | .node l r => .node (l.map f) (r.map f)

def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .empty => true
  | .leaf a => p a
  | .node l r => l.all p && r.all p

def BTree.isNonempty {α : Type} : BTree α → Bool
  | .empty => false
  | .leaf _ => true
  | .node l r => l.isNonempty || r.isNonempty

structure HalfspaceZ where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  d : Int
  deriving Repr, DecidableEq

structure VertexZ where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  q : Nat
  deriving Repr, DecidableEq

def evalHS (h : HalfspaceZ) (v : VertexZ) : Int :=
  h.a0 * v.x0 + h.a1 * v.x1 + h.a2 * v.x2 + h.a3 * v.x3 - h.d * (v.q : Int)

def mulIntPos : Int → Int → Nat
  | .ofNat m, .ofNat n => Nat.mul m n
  | .negSucc m, .negSucc n => Nat.mul (Nat.succ m) (Nat.succ n)
  | _, _ => 0

def mulIntNeg : Int → Int → Nat
  | .ofNat m, .negSucc n => Nat.mul m (Nat.succ n)
  | .negSucc m, .ofNat n => Nat.mul (Nat.succ m) n
  | _, _ => 0

def evalHSPos (h : HalfspaceZ) (v : VertexZ) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add
    (mulIntPos h.a0 v.x0) (mulIntPos h.a1 v.x1))
    (mulIntPos h.a2 v.x2)) (mulIntPos h.a3 v.x3))
    (mulIntNeg h.d (.ofNat v.q))

def evalHSNeg (h : HalfspaceZ) (v : VertexZ) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add
    (mulIntNeg h.a0 v.x0) (mulIntNeg h.a1 v.x1))
    (mulIntNeg h.a2 v.x2)) (mulIntNeg h.a3 v.x3))
    (mulIntPos h.d (.ofNat v.q))

def evalHSIsZero (h : HalfspaceZ) (v : VertexZ) : Bool :=
  Nat.beq (evalHSPos h v) (evalHSNeg h v)

def evalHSIsNeg (h : HalfspaceZ) (v : VertexZ) : Bool :=
  Nat.ble (Nat.succ (evalHSPos h v)) (evalHSNeg h v)

def natAbsDiffNat (a b : Nat) : Nat :=
  Nat.add (Nat.sub a b) (Nat.sub b a)

def natAbsCrossDiff (ux : Int) (wq : Nat) (wx : Int) (uq : Nat) : Nat :=
  match ux, wx with
  | .ofNat a, .ofNat b => natAbsDiffNat (Nat.mul a wq) (Nat.mul b uq)
  | .negSucc a, .negSucc b =>
      natAbsDiffNat (Nat.mul (Nat.succ b) uq) (Nat.mul (Nat.succ a) wq)
  | .ofNat a, .negSucc b =>
      Nat.add (Nat.mul a wq) (Nat.mul (Nat.succ b) uq)
  | .negSucc a, .ofNat b =>
      Nat.add (Nat.mul (Nat.succ a) wq) (Nat.mul b uq)

structure VertexCertZ where
  v : VertexZ
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  deriving Repr, DecidableEq

structure MetricBoundZ where
  g0 : Nat
  g1 : Nat
  g2 : Nat
  g3 : Nat
  gDen : Nat
  dNum : Nat
  dDen : Nat
  deriving Repr, DecidableEq

def pairDistOkZ (m : MetricBoundZ) (u w : VertexZ) : Bool :=
  let dx0 : Nat := natAbsCrossDiff u.x0 w.q w.x0 u.q
  let dx1 : Nat := natAbsCrossDiff u.x1 w.q w.x1 u.q
  let dx2 : Nat := natAbsCrossDiff u.x2 w.q w.x2 u.q
  let dx3 : Nat := natAbsCrossDiff u.x3 w.q w.x3 u.q
  let lhs : Nat := Nat.mul m.dDen
    (Nat.add (Nat.add (Nat.add
      (Nat.mul m.g0 (Nat.mul dx0 dx0))
      (Nat.mul m.g1 (Nat.mul dx1 dx1)))
      (Nat.mul m.g2 (Nat.mul dx2 dx2)))
      (Nat.mul m.g3 (Nat.mul dx3 dx3)))
  let qprod : Nat := Nat.mul u.q w.q
  let rhs : Nat := Nat.mul (Nat.mul m.dNum m.gDen) (Nat.mul qprod qprod)
  Nat.ble lhs rhs

def checkVertexCertZ (ft : BTree HalfspaceZ) (vt : BTree VertexZ) (vc : VertexCertZ) : Bool :=
  if Nat.beq vc.v.q 0 then false else
  match ft.get? vc.f0, ft.get? vc.f1, ft.get? vc.f2, ft.get? vc.f3,
        vt.get? vc.n0, vt.get? vc.n1, vt.get? vc.n2, vt.get? vc.n3 with
  | some h0, some h1, some h2, some h3, some w0, some w1, some w2, some w3 =>
      (!(Nat.beq w0.q 0)) && (!(Nat.beq w1.q 0)) && (!(Nat.beq w2.q 0)) && (!(Nat.beq w3.q 0)) &&
      evalHSIsZero h0 vc.v && evalHSIsZero h1 vc.v &&
      evalHSIsZero h2 vc.v && evalHSIsZero h3 vc.v &&
      evalHSIsNeg h0 w0 && evalHSIsZero h0 w1 && evalHSIsZero h0 w2 && evalHSIsZero h0 w3 &&
      evalHSIsZero h1 w0 && evalHSIsNeg h1 w1 && evalHSIsZero h1 w2 && evalHSIsZero h1 w3 &&
      evalHSIsZero h2 w0 && evalHSIsZero h2 w1 && evalHSIsNeg h2 w2 && evalHSIsZero h2 w3 &&
      evalHSIsZero h3 w0 && evalHSIsZero h3 w1 && evalHSIsZero h3 w2 && evalHSIsNeg h3 w3
  | _, _, _, _, _, _, _, _ => false

def checkPairsWith (m : MetricBoundZ) (u : VertexZ) : List VertexZ → Bool
  | [] => true
  | w :: ws => pairDistOkZ m u w && checkPairsWith m u ws

def checkAllPairs (m : MetricBoundZ) : List VertexZ → Bool
  | [] => true
  | u :: us => (!(Nat.beq u.q 0)) && checkPairsWith m u us && checkAllPairs m us

structure PolyCertZ where
  facets : BTree HalfspaceZ
  certs : BTree VertexCertZ
  metric : MetricBoundZ
  deriving Repr

def PolyCertZ.check (C : PolyCertZ) : Bool :=
  let vt := C.certs.map (fun vc => vc.v)
  (!(Nat.beq C.metric.gDen 0)) && (!(Nat.beq C.metric.dDen 0)) &&
  C.certs.isNonempty &&
  C.certs.all (checkVertexCertZ C.facets vt) &&
  checkAllPairs C.metric vt.toList

end TruthMines.BorsukLowDimension.SimplePolytopeCert
