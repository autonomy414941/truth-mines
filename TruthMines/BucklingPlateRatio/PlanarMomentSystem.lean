
/-!
# Exact integer moment algebra and SDP-Farkas certificate verifier for planar plates

This module formalizes the moment algebra, kinematic integration-by-parts identities, weak
eigenfunction test equations, Rayleigh–Ritz cell matrices, pure-integer Cholesky + diagonal
dominance certificate verifier, and complete real-valued soundness theorem from Sections 4–6 of
`papers/buckling-plate-eigenvalue-ratio-bounds/main.tex`.

Everything executed by `decide +kernel` uses strict `Int` arithmetic and a direct 4-level
structural table (`MomentAccum`) indexed by `(DerivOrder, DerivOrder, degree-x, degree-y)` with
zero division, modulo, rational arithmetic, or `Array` updates inside the Lean kernel.
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

/-- The two fourth-order planar eigenvalue problems:
`buckling` (`Δ² u = -Λ Δ u`) and `plate` (`Δ² u = Γ u`), both posed on `H²₀(Ω)`. -/
inductive ProblemKind where
  | buckling
  | plate
  deriving DecidableEq, Repr

/-- Partial derivative orders up to second order in two variables `(x, y)`, ordered identically to
`ORDERS = ((0,0), (1,0), (0,1), (2,0), (1,1), (0,2))` in `moment_forms.py`. -/
inductive DerivOrder where
  | u
  | ux
  | uy
  | uxx
  | uxy
  | uyy
  deriving DecidableEq, Repr

namespace DerivOrder

/-- Canonical index in `0..5`. -/
def toIdx : DerivOrder → Nat
  | .u => 0
  | .ux => 1
  | .uy => 2
  | .uxx => 3
  | .uxy => 4
  | .uyy => 5

/-- All six derivative orders up to order two, in the canonical order of `ORDERS`. -/
def allOrders : List DerivOrder :=
  [.u, .ux, .uy, .uxx, .uxy, .uyy]

/-- Derivative orders of order at most one (`LOW_ORDERS`). -/
def lowOrders : List DerivOrder :=
  [.u, .ux, .uy]

/-- Boolean predicate for derivative orders of total order at most one. -/
def isLowOrder : DerivOrder → Bool
  | .u | .ux | .uy => true
  | .uxx | .uxy | .uyy => false

/-- Differentiate a derivative symbol of order at most one in direction `dir`
(`false` for `x`, `true` for `y`). -/
def raiseDir : DerivOrder → Bool → DerivOrder
  | .u, false => .ux
  | .u, true => .uy
  | .ux, false => .uxx
  | .ux, true => .uxy
  | .uy, false => .uxy
  | .uy, true => .uyy
  | d, _ => d

end DerivOrder

/-- A variable of the affine moment system: either the constant `1` (`one`) or the moment
`∫_Ω x^a y^b ∂^β u ∂^δ u` (`mom a b β δ`, stored canonically with `β.toIdx ≤ δ.toIdx`). -/
inductive MomentKey where
  | one
  | mom (a b : Nat) (β δ : DerivOrder)
  deriving DecidableEq, Repr

/-- Canonical constructor sorting the unordered derivative pair `(β, δ)` by `toIdx`. -/
def mkMomentKey (a b : Nat) (β δ : DerivOrder) : MomentKey :=
  if β.toIdx ≤ δ.toIdx then .mom a b β δ else .mom a b δ β

/-- Decidable check that `k` has polynomial exponents `a < 5` and `b < 5`. -/
def validKey : MomentKey → Bool
  | .one => true
  | .mom a b _ _ => decide (a < 5) && decide (b < 5)

/-! ### Symbolic bivariate polynomials, differential jet expressions, and moment forms -/

/-- Sparse bivariate polynomial with integer coefficients: list of `(a, b, c)` representing
`∑ c * x^a * y^b`. -/
abbrev BivarPoly := List (Nat × Nat × Int)

/-- Insert `c * x^a * y^b` into a sparse polynomial, merging matching `(a, b)` exponents. -/
def polyInsert (a b : Nat) (c : Int) : BivarPoly → BivarPoly
  | [] => if c == 0 then [] else [(a, b, c)]
  | (a', b', c') :: rest =>
    if a == a' && b == b' then
      let s := c' + c
      if s == 0 then rest else (a', b', s) :: rest
    else
      (a', b', c') :: polyInsert a b c rest

/-- Add `w * Q` to `P`. -/
def polyAdd : BivarPoly → BivarPoly → Int → BivarPoly
  | P, [], _ => P
  | P, (a, b, c) :: rest, w => polyAdd (polyInsert a b (w * c) P) rest w

/-- Multiply two sparse bivariate polynomials `P` and `Q`. -/
def polyMul (P Q : BivarPoly) : BivarPoly :=
  P.foldl (fun acc (a1, b1, c1) =>
    Q.foldl (fun acc2 (a2, b2, c2) =>
      polyInsert (a1 + a2) (b1 + b2) (c1 * c2) acc2) acc) []

/-- Formal partial derivative of `P` with respect to `x` (`dir = false`) or `y` (`dir = true`). -/
def polyDiff (P : BivarPoly) (dir : Bool) : BivarPoly :=
  P.foldl (fun acc (a, b, c) =>
    if !dir then
      if a == 0 then acc else polyInsert (a - 1) b (c * Int.ofNat a) acc
    else
      if b == 0 then acc else polyInsert a (b - 1) (c * Int.ofNat b) acc) []

def constPoly : BivarPoly := [(0, 0, 1)]
def xPoly : BivarPoly := [(1, 0, 1)]
def yPoly : BivarPoly := [(0, 1, 1)]
def x2MinusY2Poly : BivarPoly := [(2, 0, 1), (0, 2, -1)]
def r2Poly : BivarPoly := [(2, 0, 1), (0, 2, 1)]
def monoPoly (a b : Nat) : BivarPoly := [(a, b, 1)]

/-- Symbolic differential expression `∑_β Q_β(x, y) ∂^β u`. -/
abbrev JetExpr := List (DerivOrder × BivarPoly)

/-- Add `w * Q * ∂^β u` into a `JetExpr`. -/
def jetInsert (β : DerivOrder) (Q : BivarPoly) (w : Int) : JetExpr → JetExpr
  | [] =>
    let Q' := polyAdd [] Q w
    if Q'.isEmpty then [] else [(β, Q')]
  | (β', Q') :: rest =>
    if β == β' then
      let S := polyAdd Q' Q w
      if S.isEmpty then rest else (β', S) :: rest
    else
      (β', Q') :: jetInsert β Q w rest

/-- Add `w * G` to `F`. -/
def jetAdd : JetExpr → JetExpr → Int → JetExpr
  | F, [], _ => F
  | F, (β, Q) :: rest, w => jetAdd (jetInsert β Q w F) rest w

/-- The base function `u`. -/
def uExpr : JetExpr := [(.u, constPoly)]

/-- Multiply a jet expression `F` by a polynomial `P`. -/
def timesPoly (P : BivarPoly) (F : JetExpr) : JetExpr :=
  F.foldl (fun acc (β, Q) => jetInsert β (polyMul P Q) 1 acc) []

/-- Formal directional derivative of a first-order jet expression in direction `dir`
(`false` for `x`, `true` for `y`). -/
def gradExpr (F : JetExpr) (dir : Bool) : JetExpr :=
  F.foldl (fun acc (β, Q) =>
    let acc1 := jetInsert β (polyDiff Q dir) 1 acc
    jetInsert (β.raiseDir dir) Q 1 acc1) []

/-- Formal Laplacian `∂_xx F + ∂_yy F` of a zeroth-order jet expression `F = P u`. -/
def lapExpr (F : JetExpr) : JetExpr :=
  jetAdd (gradExpr (gradExpr F false) false) (gradExpr (gradExpr F true) true) 1

/-- Affine linear form in the moments: sparse list of `(key, coeff)` pairs. -/
abbrev MomentForm := List (MomentKey × Int)

/-- Insert `c * k` into a `MomentForm`, merging duplicate keys and dropping zeros. -/
def formInsert (k : MomentKey) (c : Int) : MomentForm → MomentForm
  | [] => if c == 0 then [] else [(k, c)]
  | (k', c') :: rest =>
    if k == k' then
      let s := c' + c
      if s == 0 then rest else (k', s) :: rest
    else
      (k', c') :: formInsert k c rest

/-- Add `w * G` to `F`. -/
def formAdd : MomentForm → MomentForm → Int → MomentForm
  | F, [], _ => F
  | F, (k, c) :: rest, w => formAdd (formInsert k (w * c) F) rest w

/-- Multiply a `MomentForm` by an integer scalar `w`. -/
def formScale (w : Int) (F : MomentForm) : MomentForm :=
  formAdd [] F w

/-- Formal `L²(Ω)` inner product `∫_Ω F G` of two `JetExpr`s as a `MomentForm`. -/
def innerForm (F G : JetExpr) : MomentForm :=
  F.foldl (fun acc (β, Q) =>
    G.foldl (fun acc2 (δ, R) =>
      (polyMul Q R).foldl (fun acc3 (a, b, c) =>
        formInsert (mkMomentKey a b β δ) c acc3) acc2) acc) []

/-- Formal Dirichlet bilinear form `∫_Ω ∇F · ∇G` as a `MomentForm`. -/
def dirichletForm (F G : JetExpr) : MomentForm :=
  formAdd (innerForm (gradExpr F false) (gradExpr G false))
    (innerForm (gradExpr F true) (gradExpr G true)) 1

/-- Formal biharmonic bilinear form `a(F, G) = ∫_Ω ΔF ΔG`. -/
def aForm (F G : JetExpr) : MomentForm :=
  innerForm (lapExpr F) (lapExpr G)

/-- Formal denominator bilinear form `b(F, G)` (`dirichletForm` for buckling, `innerForm` for plate). -/
def bForm (kind : ProblemKind) (F G : JetExpr) : MomentForm :=
  match kind with
  | .buckling => dirichletForm F G
  | .plate => innerForm F G

/-- Divergence identity `∫_Ω ∂_dir(P ∂^β u ∂^δ u) = 0` for `β, δ` of order at most one. -/
def divergenceIdentity (P : BivarPoly) (β δ : DerivOrder) (dir : Bool) : MomentForm :=
  let f : JetExpr := [(β, P)]
  let g : JetExpr := [(δ, constPoly)]
  formAdd (innerForm (gradExpr f dir) g) (innerForm f (gradExpr g dir)) 1

/-- Null identity `∫_Ω [∂_x(P ∂^w u u_yy) - ∂_y(P ∂^w u u_xy)] = 0` (`flipped = false`) or with
`x` and `y` exchanged (`flipped = true`), after pointwise cancellation of third derivatives. -/
def nullIdentity (P : BivarPoly) (w : DerivOrder) (flipped : Bool) : MomentForm :=
  let (firstDir, secondDir, pureOrder) :=
    if flipped then (true, false, DerivOrder.uxx) else (false, true, DerivOrder.uyy)
  let f : JetExpr := [(w, P)]
  formAdd (innerForm (gradExpr f firstDir) [(pureOrder, constPoly)])
    (innerForm (gradExpr f secondDir) [(.uxy, constPoly)]) (-1)

/-- `[d, d-1, ..., 0]` by structural recursion. -/
def countdown : Nat → List Nat
  | 0 => [0]
  | n + 1 => (n + 1) :: countdown n

/-- Monomials `(a, b)` of total degree at most `deg`, ordered identically to
`moment_forms.monomials(deg)`. -/
def monomialsUpTo (deg : Nat) : List (Nat × Nat) :=
  (List.range (deg + 1)).flatMap fun d =>
    (countdown d).map fun i => (i, d - i)

/-- Unordered pairs of low-order derivatives in the exact nested-loop order of
`moment_forms.kinematic_identities`. -/
def lowOrderPairs : List (DerivOrder × DerivOrder) :=
  [(.u, .u), (.u, .ux), (.u, .uy), (.ux, .ux), (.ux, .uy), (.uy, .uy)]

/-- All divergence and null identities for monomial weights up to total degree `deg`, in the exact
order of `moment_forms.kinematic_identities(deg)`. -/
def kinematicIdentities (deg : Nat) : List MomentForm :=
  (monomialsUpTo deg).flatMap fun (a, b) =>
    let P := monoPoly a b
    let divRows := lowOrderPairs.flatMap fun (β, δ) =>
      [divergenceIdentity P β δ false, divergenceIdentity P β δ true]
    let nullRows := DerivOrder.lowOrders.flatMap fun w =>
      [nullIdentity P w false, nullIdentity P w true]
    divRows ++ nullRows

/-! ### Strict evaluation combinators and direct 4-level structural moment accumulator -/

/-- Force an `Int` to WHNF constructor form before passing it to `k`. -/
def forceInt {α : Type} (v : Int) (k : Int → α) : α :=
  match v with
  | .ofNat n => k (.ofNat n)
  | .negSucc n => k (.negSucc n)

/-- Force the tail of a list before constructing `x :: xs`. -/
def forceCons {α : Type} (x : α) (xs : List α) : List α :=
  match xs with
  | [] => [x]
  | y :: ys => x :: y :: ys

/-- Force an integer and cons onto a forced integer list. -/
def forceIntCons (v : Int) (xs : List Int) : List Int :=
  forceInt v (fun v' => forceCons v' xs)

/-- 5-slot tuple for exponents `0, 1, 2, 3, 4` with zero division/modulo indexing. -/
structure DegVec (α : Type) where
  eZero : α
  eOne : α
  eTwo : α
  eThree : α
  eFour : α

namespace DegVec

def pureVal {α : Type} (z : α) : DegVec α :=
  ⟨z, z, z, z, z⟩

def get {α : Type} (v : DegVec α) : Nat → α
  | 0 => v.eZero
  | 1 => v.eOne
  | 2 => v.eTwo
  | 3 => v.eThree
  | _ => v.eFour



def allBool {α : Type} (p : α → Bool) (v : DegVec α) : Bool :=
  p v.eZero && p v.eOne && p v.eTwo && p v.eThree && p v.eFour

end DegVec

/-- 6-slot tuple for `DerivOrder` with 1-step constructor matching. -/
structure OrderVec (α : Type) where
  u : α
  ux : α
  uy : α
  uxx : α
  uxy : α
  uyy : α

namespace OrderVec

def pureVal {α : Type} (z : α) : OrderVec α :=
  ⟨z, z, z, z, z, z⟩

def get {α : Type} (v : OrderVec α) : DerivOrder → α
  | .u => v.u
  | .ux => v.ux
  | .uy => v.uy
  | .uxx => v.uxx
  | .uxy => v.uxy
  | .uyy => v.uyy

def modify {α : Type} (v : OrderVec α) (β : DerivOrder) (f : α → α) : OrderVec α :=
  match β with
  | .u => { v with u := f v.u }
  | .ux => { v with ux := f v.ux }
  | .uy => { v with uy := f v.uy }
  | .uxx => { v with uxx := f v.uxx }
  | .uxy => { v with uxy := f v.uxy }
  | .uyy => { v with uyy := f v.uyy }

def allBool {α : Type} (p : α → Bool) (v : OrderVec α) : Bool :=
  p v.u && p v.ux && p v.uy && p v.uxx && p v.uxy && p v.uyy

end OrderVec

/-- Strict leaf update on `DegVec Int`. -/
def addDegInt : DegVec Int → Nat → Int → DegVec Int
  | ⟨v0, v1, v2, v3, v4⟩, b, delta =>
    match b with
    | 0 => forceInt (v0 + delta) (fun s => ⟨s, v1, v2, v3, v4⟩)
    | 1 => forceInt (v1 + delta) (fun s => ⟨v0, s, v2, v3, v4⟩)
    | 2 => forceInt (v2 + delta) (fun s => ⟨v0, v1, s, v3, v4⟩)
    | 3 => forceInt (v3 + delta) (fun s => ⟨v0, v1, v2, s, v4⟩)
    | _ => forceInt (v4 + delta) (fun s => ⟨v0, v1, v2, v3, s⟩)

/-- Strict 2D exponent update on `DegVec (DegVec Int)`. -/
def addDegGrid : DegVec (DegVec Int) → Nat → Nat → Int → DegVec (DegVec Int)
  | ⟨r0, r1, r2, r3, r4⟩, a, b, delta =>
    match a with
    | 0 => match addDegInt r0 b delta with | ⟨x0, x1, x2, x3, x4⟩ => ⟨⟨x0, x1, x2, x3, x4⟩, r1, r2, r3, r4⟩
    | 1 => match addDegInt r1 b delta with | ⟨x0, x1, x2, x3, x4⟩ => ⟨r0, ⟨x0, x1, x2, x3, x4⟩, r2, r3, r4⟩
    | 2 => match addDegInt r2 b delta with | ⟨x0, x1, x2, x3, x4⟩ => ⟨r0, r1, ⟨x0, x1, x2, x3, x4⟩, r3, r4⟩
    | 3 => match addDegInt r3 b delta with | ⟨x0, x1, x2, x3, x4⟩ => ⟨r0, r1, r2, ⟨x0, x1, x2, x3, x4⟩, r4⟩
    | _ => match addDegInt r4 b delta with | ⟨x0, x1, x2, x3, x4⟩ => ⟨r0, r1, r2, r3, ⟨x0, x1, x2, x3, x4⟩⟩

/-- Strict update on `OrderVec (Option (DegVec (DegVec Int)))`. -/
def addOrderOpt : OrderVec (Option (DegVec (DegVec Int))) → DerivOrder → Nat → Nat → Int →
    OrderVec (Option (DegVec (DegVec Int)))
  | ⟨o0, o1, o2, o3, o4, o5⟩, δ, a, b, delta =>
    let upd (opt : Option (DegVec (DegVec Int))) : Option (DegVec (DegVec Int)) :=
      let base := match opt with | some g => g | none => DegVec.pureVal (DegVec.pureVal 0)
      match addDegGrid base a b delta with
      | ⟨g0, g1, g2, g3, g4⟩ => some ⟨g0, g1, g2, g3, g4⟩
    match δ with
    | .u => match upd o0 with | some g' => ⟨some g', o1, o2, o3, o4, o5⟩ | none => ⟨none, o1, o2, o3, o4, o5⟩
    | .ux => match upd o1 with | some g' => ⟨o0, some g', o2, o3, o4, o5⟩ | none => ⟨o0, none, o2, o3, o4, o5⟩
    | .uy => match upd o2 with | some g' => ⟨o0, o1, some g', o3, o4, o5⟩ | none => ⟨o0, o1, none, o3, o4, o5⟩
    | .uxx => match upd o3 with | some g' => ⟨o0, o1, o2, some g', o4, o5⟩ | none => ⟨o0, o1, o2, none, o4, o5⟩
    | .uxy => match upd o4 with | some g' => ⟨o0, o1, o2, o3, some g', o5⟩ | none => ⟨o0, o1, o2, o3, none, o5⟩
    | .uyy => match upd o5 with | some g' => ⟨o0, o1, o2, o3, o4, some g'⟩ | none => ⟨o0, o1, o2, o3, o4, none⟩

/-- Direct zero-division accumulator for affine moment combinations. -/
structure MomentAccum where
  constVal : Int
  table : OrderVec (OrderVec (Option (DegVec (DegVec Int))))

def isZeroInt : Int → Bool
  | .ofNat 0 => true
  | _ => false

namespace MomentAccum

def empty : MomentAccum :=
  { constVal := 0
    table := OrderVec.pureVal (OrderVec.pureVal none) }

def get (acc : MomentAccum) : MomentKey → Int
  | .one => acc.constVal
  | .mom a b β δ =>
    match (acc.table.get β).get δ with
    | none => 0
    | some g => (g.get a).get b

def add (acc : MomentAccum) (k : MomentKey) (delta : Int) : MomentAccum :=
  if isZeroInt delta then
    acc
  else
    match k with
    | .one =>
      forceInt (acc.constVal + delta) (fun s => { acc with constVal := s })
    | .mom a b β δ =>
      match acc with
      | ⟨cv, ⟨t0, t1, t2, t3, t4, t5⟩⟩ =>
        match β with
        | .u => match addOrderOpt t0 δ a b delta with | ⟨r0, r1, r2, r3, r4, r5⟩ => ⟨cv, ⟨⟨r0, r1, r2, r3, r4, r5⟩, t1, t2, t3, t4, t5⟩⟩
        | .ux => match addOrderOpt t1 δ a b delta with | ⟨r0, r1, r2, r3, r4, r5⟩ => ⟨cv, ⟨t0, ⟨r0, r1, r2, r3, r4, r5⟩, t2, t3, t4, t5⟩⟩
        | .uy => match addOrderOpt t2 δ a b delta with | ⟨r0, r1, r2, r3, r4, r5⟩ => ⟨cv, ⟨t0, t1, ⟨r0, r1, r2, r3, r4, r5⟩, t3, t4, t5⟩⟩
        | .uxx => match addOrderOpt t3 δ a b delta with | ⟨r0, r1, r2, r3, r4, r5⟩ => ⟨cv, ⟨t0, t1, t2, ⟨r0, r1, r2, r3, r4, r5⟩, t4, t5⟩⟩
        | .uxy => match addOrderOpt t4 δ a b delta with | ⟨r0, r1, r2, r3, r4, r5⟩ => ⟨cv, ⟨t0, t1, t2, t3, ⟨r0, r1, r2, r3, r4, r5⟩, t5⟩⟩
        | .uyy => match addOrderOpt t5 δ a b delta with | ⟨r0, r1, r2, r3, r4, r5⟩ => ⟨cv, ⟨t0, t1, t2, t3, t4, ⟨r0, r1, r2, r3, r4, r5⟩⟩⟩

def allMomentsZero (acc : MomentAccum) : Bool :=
  acc.table.allBool fun row =>
    row.allBool fun opt =>
      match opt with
      | none => true
      | some g => g.allBool (fun r => r.allBool isZeroInt)

def addForm : MomentAccum → Int → MomentForm → MomentAccum
  | acc, 0, _ => acc
  | acc, _, [] => acc
  | acc, w, (k, c) :: rest =>
    forceInt (w * c) (fun wc =>
      match acc.add k wc with
      | ⟨cv, tb⟩ => addForm ⟨cv, tb⟩ w rest)

def addWeightedForms : MomentAccum → List Int → List MomentForm → MomentAccum
  | acc, w :: ws, f :: fs =>
    match acc.addForm w f with
    | ⟨cv, tb⟩ => addWeightedForms ⟨cv, tb⟩ ws fs
  | acc, _, _ => acc

def addWeightedMatrix : MomentAccum → List (List Int) → List (List MomentForm) → MomentAccum
  | acc, wrow :: wrows, brow :: brows =>
    match acc.addWeightedForms wrow brow with
    | ⟨cv, tb⟩ => addWeightedMatrix ⟨cv, tb⟩ wrows brows
  | acc, _, _ => acc

def addWeightedKeysRow : MomentAccum → List Int → List MomentKey → MomentAccum
  | acc, w :: ws, k :: ks =>
    match acc.add k w with
    | ⟨cv, tb⟩ => addWeightedKeysRow ⟨cv, tb⟩ ws ks
  | acc, _, _ => acc

def addWeightedKeysMatrix : MomentAccum → List (List Int) → List (List MomentKey) → MomentAccum
  | acc, wrow :: wrows, krow :: krows =>
    match acc.addWeightedKeysRow wrow krow with
    | ⟨cv, tb⟩ => addWeightedKeysMatrix ⟨cv, tb⟩ wrows krows
  | acc, _, _ => acc

end MomentAccum

/-! ### Strict list and integer outer-product helpers -/

/-- Total structural `Option`-valued indexing on lists. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listGetOpt xs i

/-- Enumerate a list starting from index `start`. -/
def enumFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | idx, x :: xs => (idx, x) :: enumFrom (idx + 1) xs

/-- Add `delta` to entry `i` of an integer list strictly. -/
def addAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | x :: xs, 0, delta => forceIntCons (x + delta) xs
  | x :: xs, i + 1, delta => forceCons x (addAt xs i delta)

/-- Left-pad a lower-triangular column suffix to length `n` with leading zeros. -/
def padCol (n : Nat) (suf : List Int) : List Int :=
  List.replicate (n - suf.length) 0 ++ suf

/-- Add `c * col` into an integer row `mrow` strictly. -/
def addScaledRow (c : Int) : List Int → List Int → List Int
  | a :: as, m :: ms => forceIntCons (m + c * a) (addScaledRow c as ms)
  | _, ms => ms

/-- Add the outer product `(c :: cs) ⊗ fullCol` into the rows of `M` strictly. -/
def addOuterRows (fullCol : List Int) : List Int → List (List Int) → List (List Int)
  | c :: cs, row :: rows =>
    let row' := if c == 0 then row else addScaledRow c fullCol row
    forceCons row' (addOuterRows fullCol cs rows)
  | _, rows => rows

/-- Strict fold of outer products `∑_{col ∈ cols} col ⊗ colᵀ`. -/
def sumOuterColsAux : List (List Int) → List (List Int) → List (List Int)
  | M, [] => M
  | M, col :: cols =>
    match addOuterRows col col M with
    | [] => sumOuterColsAux [] cols
    | r :: rs => sumOuterColsAux (r :: rs) cols

/-- Build `∑_{col ∈ cols} col ⊗ colᵀ` as a strict `n × n` integer matrix. -/
def sumOuterCols (n : Nat) (cols : List (List Int)) : List (List Int) :=
  sumOuterColsAux (List.replicate n (List.replicate n 0)) cols

/-- Strict map multiplying a row of integers by `scaleFactor`. -/
def scaleIntRow (scaleFactor : Int) : List Int → List Int
  | [] => []
  | x :: xs => forceIntCons (scaleFactor * x) (scaleIntRow scaleFactor xs)

/-- Add a constant diagonal shift `diagShift` to an `n × n` integer matrix and multiply every
entry by `scaleFactor`. -/
def scaleAndShiftDiagAux (scaleFactor diagShift : Int) :
    Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, row :: rows =>
    let row' := addAt row i diagShift
    forceCons (scaleIntRow scaleFactor row')
      (scaleAndShiftDiagAux scaleFactor diagShift (i + 1) rows)

/-! ### Cell model and integer SDP-Farkas certificate checker -/

/-- Precomputed degree-dependent moment model (`gramDeg = 1` for end cells, `2` for two-sided cells). -/
structure ModelSpec where
  vectors : List ((Nat × Nat) × DerivOrder)
  gramKeys : List (List MomentKey)
  upperTriples : List (Nat × Nat × MomentKey)
  equations : List MomentForm
  kappaForm : MomentForm
  trialPolys : List BivarPoly
  aTrial : List (List MomentForm)
  bTrial : List (List MomentForm)

/-- Upper-triangle `(i, j, key)` list (`0 ≤ i ≤ j < n0`) in row-major order. -/
def buildUpperTriples (vectors : List ((Nat × Nat) × DerivOrder)) :
    List (Nat × Nat × MomentKey) :=
  let indexed := enumFrom 0 vectors
  indexed.flatMap fun (i, ((a1, b1), β1)) =>
    (indexed.drop i).map fun (j, ((a2, b2), β2)) =>
      (i, j, mkMomentKey (a1 + a2) (b1 + b2) β1 β2)

/-- Build the degree-`gramDeg` (`1` or `2`) moment system matching `ratio_system.Model`. -/
def buildModel (kind : ProblemKind) (lam1 : Int) (gramDeg : Nat) : ModelSpec :=
  let deg := 2 * gramDeg
  let vectors :=
    (monomialsUpTo gramDeg).flatMap fun (a, b) =>
      DerivOrder.allOrders.filterMap fun β =>
        if kind == .buckling && a + b == gramDeg && β == .u then none
        else some ((a, b), β)
  let gramKeys :=
    vectors.map fun ((a1, b1), β1) =>
      vectors.map fun ((a2, b2), β2) =>
        mkMomentKey (a1 + a2) (b1 + b2) β1 β2
  let kinEqs := kinematicIdentities deg
  let pdeEqs :=
    (monomialsUpTo deg).map fun (a, b) =>
      let Pu := timesPoly (monoPoly a b) uExpr
      formAdd (aForm uExpr Pu) (bForm kind uExpr Pu) (-lam1)
  let gaugePolys :=
    if gramDeg == 2 then [xPoly, yPoly, x2MinusY2Poly] else [xPoly, yPoly]
  let gaugeEqs := gaugePolys.map fun P => bForm kind (timesPoly P uExpr) uExpr
  let normEq := formInsert .one (-1) (bForm kind uExpr uExpr)
  let equations := kinEqs ++ pdeEqs ++ gaugeEqs ++ [normEq]
  let kappaForm := bForm kind (timesPoly r2Poly uExpr) uExpr
  let trialPolys :=
    if gramDeg == 2 then [xPoly, yPoly, x2MinusY2Poly, r2Poly, constPoly]
    else [xPoly, yPoly]
  let trialExprs := trialPolys.map fun P => timesPoly P uExpr
  let aTrial := trialExprs.map fun F => trialExprs.map fun G => aForm F G
  let bTrial := trialExprs.map fun F => trialExprs.map fun G => bForm kind F G
  { vectors := vectors
    gramKeys := gramKeys
    upperTriples := buildUpperTriples vectors
    equations := equations
    kappaForm := kappaForm
    trialPolys := trialPolys
    aTrial := aTrial
    bTrial := bTrial }

/-- Linear combination `∑_p weights[p] * forms[p]`. -/
def linearComboForms : List Int → List MomentForm → MomentForm
  | c :: cs, f :: fs =>
    if c == 0 then linearComboForms cs fs
    else formAdd (linearComboForms cs fs) f c
  | _, _ => []

/-- Bilinear combination `∑_{p,q} rowI[p] * rowJ[q] * mat[p][q]`. -/
def bilinearComboForm (rowI rowJ : List Int) (mat : List (List MomentForm)) : MomentForm :=
  linearComboForms rowI (mat.map (linearComboForms rowJ))

/-- Add `shift * ONE` to the bottom-right entry of a non-empty matrix of forms. -/
def addBottomRightOne (shift : Int) : List (List MomentForm) → List (List MomentForm)
  | [] => []
  | [lastRow] =>
    let rec addLast : List MomentForm → List MomentForm
      | [] => []
      | [f] => [formInsert .one shift f]
      | f :: fs => f :: addLast fs
    [addLast lastRow]
  | r :: rs => r :: addBottomRightOne shift rs

/-- Denominator `D = 200` of all cell endpoints `n / 200`. -/
def cellDenom : Int := 200

/-- Integer-scaled Ritz row coefficients (`2 * D = 400`). -/
def scaledRitzRows (loOpt hiOpt : Option Int) : List (List Int) :=
  let twoD : Int := 2 * cellDenom
  match loOpt, hiOpt with
  | some loN, some hiN =>
    [[twoD, 0, 0, 0, 0],
     [0, twoD, 0, 0, 0],
     [0, 0, twoD, 0, 0],
     [0, 0, 0, twoD, -(loN + hiN)]]
  | _, _ =>
    [[twoD, 0],
     [0, twoD]]

/-- Exact `Int`-scaled Rayleigh–Ritz matrix `S * R` where `S = 4 * D² * tDen * lam1`. -/
def scaledRitzMatrix (m : ModelSpec) (lam1 tNum tDen : Int) (loOpt hiOpt : Option Int) :
    List (List MomentForm) :=
  let rows := scaledRitzRows loOpt hiOpt
  let base :=
    rows.map fun rI =>
      rows.map fun rJ =>
        formAdd (formScale tDen (bilinearComboForm rI rJ m.aTrial))
          (bilinearComboForm rI rJ m.bTrial) (-tNum * lam1)
  match loOpt, hiOpt with
  | some loN, some hiN =>
    let diff := hiN - loN
    addBottomRightOne (lam1 * (tNum - tDen) * diff * diff) base
  | _, _ => base

/-- Exact `Int`-scaled lower cell inequality `S * (κ - loN / D)` where `S = 4 * D² * tDen * lam1`. -/
def scaledLowerIneq (m : ModelSpec) (lam1 tDen loN : Int) : MomentForm :=
  let D := cellDenom
  let S := 4 * D * D * tDen * lam1
  formInsert .one (-(4 * D * tDen * lam1 * loN)) (formScale S m.kappaForm)

/-- Exact `Int`-scaled upper cell inequality `S * (hiN / D - κ)` where `S = 4 * D² * tDen * lam1`. -/
def scaledUpperIneq (m : ModelSpec) (lam1 tDen hiN : Int) : MomentForm :=
  let D := cellDenom
  let S := 4 * D * D * tDen * lam1
  formInsert .one (4 * D * tDen * lam1 * hiN) (formScale (-S) m.kappaForm)

/-- Pure-integer SDP-Farkas certificate for one interval cell of `κ = b(r² u, u)`. -/
structure CellCertificate where
  lowerEnd : Option Int
  upperEnd : Option Int
  gramDiagShift : Int
  gramFactorCols : List (List Int)
  ritzFactorCols : List (List Int)
  lowerMultiplier : Int
  upperMultiplier : Int
  eqMultipliers : List Int
  deriving Repr

/-- Drain non-constant moment residuals from `rem` across the upper-triangle entries `(i, j, k)` of
the Gram matrix, updating twice the remaining diagonal Gram budget `budget2`. -/
def drainTriples :
    List (Nat × Nat × MomentKey) → MomentAccum → List Int → MomentAccum × List Int
  | [], rem, budget2 => (rem, budget2)
  | (i, j, k) :: rest, rem, budget2 =>
    let r := rem.get k
    let rem' := rem.add k (-r)
    let budget2' :=
      if i == j then
        addAt budget2 i (-2 * r)
      else
        let a : Int := Int.ofNat r.natAbs
        addAt (addAt budget2 i (-a)) j (-a)
    match rem', budget2' with
    | ⟨cv, tb⟩, b' => drainTriples rest ⟨cv, tb⟩ b'

/-- Validate that every key in `F` has a collision-free 10-bit slot. -/
def allFormKeysValid (F : MomentForm) : Bool :=
  F.all fun (k, _) => validKey k

/-- Validate a precomputed `ModelSpec` once so soundness needs no degree-tracking side lemmas. -/
def checkModelValid (m : ModelSpec) : Bool :=
  let n0 := m.vectors.length
  let gramValid :=
    decide (m.gramKeys.length = n0) &&
    m.gramKeys.all (fun row => decide (row.length = n0) && row.all validKey)
  let triplesValid :=
    m.upperTriples.all fun (i, j, k) =>
      match listGetOpt m.vectors i, listGetOpt m.vectors j with
      | some ((a1, b1), β1), some ((a2, b2), β2) =>
        validKey k && decide (k = mkMomentKey (a1 + a2) (b1 + b2) β1 β2)
      | _, _ => false
  let eqValid := m.equations.all allFormKeysValid
  let kappaValid := allFormKeysValid m.kappaForm
  let trialValid :=
    m.aTrial.all (fun r => r.all allFormKeysValid) &&
    m.bTrial.all (fun r => r.all allFormKeysValid)
  gramValid && triplesValid && eqValid && kappaValid && trialValid

/-- Check one cell's pure-integer Cholesky + diagonal-dominance certificate. -/
def checkCellInt (m1 m2 : ModelSpec) (lam1 tNum tDen : Int) (scaleBits : Nat)
    (cert : CellCertificate) : Bool :=
  let isTwoSided :=
    match cert.lowerEnd, cert.upperEnd with
    | some loN, some hiN => decide (loN < hiN)
    | none, some _ => false
    | some _, none => false
    | none, none => false
  let shapeEndsOk :=
    match cert.lowerEnd, cert.upperEnd with
    | some loN, some hiN => decide (loN < hiN)
    | none, some _ => true
    | some _, none => true
    | none, none => false
  if !shapeEndsOk then
    false
  else
    let m := if isTwoSided then m2 else m1
    let n0 := m.vectors.length
    let n1 := if isTwoSided then 4 else 2
    let cols0Ok := cert.gramFactorCols.all fun c => decide (c.length ≤ n0)
    let cols1Ok := cert.ritzFactorCols.all fun c => decide (c.length ≤ n1)
    let eqLenOk := decide (cert.eqMultipliers.length = m.equations.length)
    let nuOk := decide (0 ≤ cert.lowerMultiplier) && decide (0 ≤ cert.upperMultiplier)
    if !(cols0Ok && cols1Ok && eqLenOk && nuOk) then
      false
    else
      let D := cellDenom
      let S := 4 * D * D * tDen * lam1
      let scale : Int := Int.ofNat (1 <<< scaleBits)
      let ritz := scaledRitzMatrix m lam1 tNum tDen cert.lowerEnd cert.upperEnd
      let ritzValid := ritz.all (fun row => row.all allFormKeysValid)
      let cols0 := cert.gramFactorCols.map (padCol n0)
      let cols1 := cert.ritzFactorCols.map (padCol n1)
      let M0raw := sumOuterCols n0 cols0
      let M0scaled := scaleAndShiftDiagAux S cert.gramDiagShift 0 M0raw
      let M1 := sumOuterCols n1 cols1
      let t0 : MomentAccum := MomentAccum.empty
      let t1 := t0.addWeightedKeysMatrix M0scaled m.gramKeys
      let t2 := t1.addWeightedMatrix M1 ritz
      let t3 :=
        match cert.lowerEnd with
        | some loN =>
          let fLo := scaledLowerIneq m lam1 tDen loN
          if allFormKeysValid fLo then t2.addForm (scale * cert.lowerMultiplier) fLo else t2
        | none => t2
      let ineqLoValid :=
        match cert.lowerEnd with
        | some loN => allFormKeysValid (scaledLowerIneq m lam1 tDen loN)
        | none => true
      let t4 :=
        match cert.upperEnd with
        | some hiN =>
          let fHi := scaledUpperIneq m lam1 tDen hiN
          if allFormKeysValid fHi then t3.addForm (scale * cert.upperMultiplier) fHi else t3
        | none => t3
      let ineqHiValid :=
        match cert.upperEnd with
        | some hiN => allFormKeysValid (scaledUpperIneq m lam1 tDen hiN)
        | none => true
      let eqWeights := scaleIntRow (S * scale) cert.eqMultipliers
      let t5 := t4.addWeightedForms eqWeights m.equations
      let initBudget2 := List.replicate n0 (2 * S * cert.gramDiagShift)
      let (remFinal, budget2Final) := drainTriples m.upperTriples t5 initBudget2
      let diagDomOk := budget2Final.all (fun b => decide (0 ≤ b))
      let c0 := remFinal.constVal
      let constNeg := decide (c0 < 0)
      let restZero := remFinal.allMomentsZero
      ritzValid && ineqLoValid && ineqHiValid && diagDomOk && constNeg && restZero

/-- Verify that the remaining cells cover `(reach / 200, +∞)`. -/
def checkCoverFrom (reach : Int) : List CellCertificate → Bool
  | [] => false
  | c :: rest =>
    match c.lowerEnd, c.upperEnd with
    | some loN, some hiN =>
      decide (loN ≤ reach) && decide (loN < hiN) && checkCoverFrom (max reach hiN) rest
    | some loN, none => decide (loN ≤ reach)
    | none, _ => false

/-- Verify that `certs` form a closed interval cover of the entire real line `(-∞, +∞)`. -/
def checkCoverInt : List CellCertificate → Bool
  | [] => false
  | c :: rest =>
    match c.lowerEnd, c.upperEnd with
    | none, some hiN => checkCoverFrom hiN rest
    | _, _ => false

/-- Full pure-integer verification of all cell certificates and line coverage for a problem. -/
def checkAllCellsInt (kind : ProblemKind) (lam1 tNum tDen : Int) (scaleBits : Nat)
    (certs : List CellCertificate) : Bool :=
  let m1 := buildModel kind lam1 1
  let m2 := buildModel kind lam1 2
  checkModelValid m1 && checkModelValid m2 &&
    checkCoverInt certs &&
    certs.all (checkCellInt m1 m2 lam1 tNum tDen scaleBits)

/-! ### Zero-typeclass bounded-depth integer certificate literals -/

/-- Zero-typeclass nonnegative `Int` constructor for large certificates. -/
macro "p#" n:num : term => `(Int.ofNat (nat_lit $n))

/-- Zero-typeclass negative `Int` constructor (`-(n + 1) = Int.negSucc n`). -/
macro "n#" n:num : term => `(Int.negSucc (nat_lit $n))

/-- Concatenate small chunks of integers (`≤ 16` items each) without deep AST recursion. -/
def concatIntChunks : List (List Int) → List Int
  | [] => []
  | c :: cs => c ++ concatIntChunks cs

/-- Verify a batch of cell certificates against precomputed degree-1 and degree-2 models. -/
def checkCellsBatch (m1 m2 : ModelSpec) (lam1 tNum tDen : Int) (scaleBits : Nat) :
    List CellCertificate → Bool
  | [] => true
  | c :: cs => checkCellInt m1 m2 lam1 tNum tDen scaleBits c &&
      checkCellsBatch m1 m2 lam1 tNum tDen scaleBits cs

theorem checkCellsBatch_append (m1 m2 : ModelSpec) (lam1 tNum tDen : Int) (scaleBits : Nat)
    (xs ys : List CellCertificate)
    (hx : checkCellsBatch m1 m2 lam1 tNum tDen scaleBits xs = true)
    (hy : checkCellsBatch m1 m2 lam1 tNum tDen scaleBits ys = true) :
    checkCellsBatch m1 m2 lam1 tNum tDen scaleBits (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons c cs ih =>
    simp only [List.cons_append, checkCellsBatch, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem all_eq_of_checkCellsBatch (m1 m2 : ModelSpec) (lam1 tNum tDen : Int) (scaleBits : Nat)
    (xs : List CellCertificate)
    (hx : checkCellsBatch m1 m2 lam1 tNum tDen scaleBits xs = true) :
    xs.all (checkCellInt m1 m2 lam1 tNum tDen scaleBits) = true := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [checkCellsBatch, List.all_cons, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem assemble_checkAllCellsInt (kind : ProblemKind) (lam1 tNum tDen : Int) (scaleBits : Nat)
    (certs : List CellCertificate)
    (hm1 : checkModelValid (buildModel kind lam1 1) = true)
    (hm2 : checkModelValid (buildModel kind lam1 2) = true)
    (hcov : checkCoverInt certs = true)
    (hcells : checkCellsBatch (buildModel kind lam1 1) (buildModel kind lam1 2)
      lam1 tNum tDen scaleBits certs = true) :
    checkAllCellsInt kind lam1 tNum tDen scaleBits certs = true := by
  unfold checkAllCellsInt
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hm1, hm2⟩, hcov⟩, all_eq_of_checkCellsBatch _ _ _ _ _ _ _ hcells⟩

end TruthMines.BucklingPlateRatio