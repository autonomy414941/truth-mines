import TruthMines.BucklingPlateRatio.PlanarMomentSystem

/-!
# Exact Integer $O(n)$-Equivariant Moment Algebra and SDP-Farkas Certificate Verifier

This module formalizes the dimension-parametric $O(n)$-equivariant 31-moment algebra, the 20
divergence and null-Lagrangian integration-by-parts identities, the 3 radial polynomial weak PDE
equations ($P \in \{1, |x|^2, |x|^4\}$), the 4 $O(n)$-isotypic Gram blocks
(even scalars $S$ of size $6 \times 6$, odd vectors $V$ of size $6 \times 6$, antisymmetric
2-tensors $A_{\mathrm{anti}}$ of size $2 \times 2$, and $n$-scaled traceless symmetric 2-tensors
$n T$ of size $6 \times 6$), the shifted linear and radial-quadratic Rayleigh–Ritz cell forms, and
the pure-integer Cholesky + diagonal-dominance interval cover verifier `checkAllCellsNd`.

Everything executed by `decide +kernel` uses pure `Int` arithmetic over fixed-arity tuples (`Vec2`,
`Vec6`, `AffineForm31`) with zero division, zero floating-point arithmetic, and zero `Array`
mutation inside the Lean kernel.
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

/-- Fixed 2-tuple for $2 \times 2$ tensor blocks. -/
structure Vec2 (α : Type) where
  e0 : α
  e1 : α
  deriving DecidableEq, Repr

/-- Fixed 6-tuple for $6 \times 6$ scalar, vector, and symmetric 2-tensor blocks. -/
structure Vec6 (α : Type) where
  e0 : α
  e1 : α
  e2 : α
  e3 : α
  e4 : α
  e5 : α
  deriving DecidableEq, Repr

namespace Vec2

def get {α : Type} (v : Vec2 α) : Fin 2 → α
  | ⟨0, _⟩ => v.e0
  | ⟨1, _⟩ => v.e1

def ofFn {α : Type} (f : Fin 2 → α) : Vec2 α :=
  ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩⟩

end Vec2

namespace Vec6

def get {α : Type} (v : Vec6 α) : Fin 6 → α
  | ⟨0, _⟩ => v.e0
  | ⟨1, _⟩ => v.e1
  | ⟨2, _⟩ => v.e2
  | ⟨3, _⟩ => v.e3
  | ⟨4, _⟩ => v.e4
  | ⟨5, _⟩ => v.e5

def ofFn {α : Type} (f : Fin 6 → α) : Vec6 α :=
  ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩,
   f ⟨3, by decide⟩, f ⟨4, by decide⟩, f ⟨5, by decide⟩⟩

end Vec6

/-- Index tags for the 31 $O(n)$-invariant moments of $u \in H^2_0(\Omega)$ up to polynomial
degree 4 and derivative order $(2, 2)$. -/
inductive MomentIdxNd where
  | m0 | m2 | m4
  | ur1 | ur3
  | uL0 | uL2 | uH2 | uL4 | uH4
  | g0 | d2 | r2 | d4 | r4
  | rL1 | gHx1 | rL3 | gHx3 | rH3
  | a0 | f0 | a2 | f2 | b2a | b2b
  | a4 | f4 | b4a | b4b | b4c
  deriving DecidableEq, Repr

/-- Exact integer affine form `c0 + ∑ c_k * M_k` over the 31 $O(n)$-invariant moments. -/
structure AffineForm31 where
  c0 : Int := 0
  m0 : Int := 0
  m2 : Int := 0
  m4 : Int := 0
  ur1 : Int := 0
  ur3 : Int := 0
  uL0 : Int := 0
  uL2 : Int := 0
  uH2 : Int := 0
  uL4 : Int := 0
  uH4 : Int := 0
  g0 : Int := 0
  d2 : Int := 0
  r2 : Int := 0
  d4 : Int := 0
  r4 : Int := 0
  rL1 : Int := 0
  gHx1 : Int := 0
  rL3 : Int := 0
  gHx3 : Int := 0
  rH3 : Int := 0
  a0 : Int := 0
  f0 : Int := 0
  a2 : Int := 0
  f2 : Int := 0
  b2a : Int := 0
  b2b : Int := 0
  a4 : Int := 0
  f4 : Int := 0
  b4a : Int := 0
  b4b : Int := 0
  b4c : Int := 0
  deriving DecidableEq, Repr

namespace AffineForm31

def zero : AffineForm31 := {}

/-- Strict integer addition `a + w * b` forcing WHNF evaluation to prevent thunk buildup. -/
def mad (a w b : Int) : Int :=
  forceInt (a + w * b) id

/-- Add `w * f` into `acc` strictly across all 32 slots. -/
def addScaled (acc : AffineForm31) (w : Int) (f : AffineForm31) : AffineForm31 :=
  if isZeroInt w then acc else
  { c0 := mad acc.c0 w f.c0
    m0 := mad acc.m0 w f.m0
    m2 := mad acc.m2 w f.m2
    m4 := mad acc.m4 w f.m4
    ur1 := mad acc.ur1 w f.ur1
    ur3 := mad acc.ur3 w f.ur3
    uL0 := mad acc.uL0 w f.uL0
    uL2 := mad acc.uL2 w f.uL2
    uH2 := mad acc.uH2 w f.uH2
    uL4 := mad acc.uL4 w f.uL4
    uH4 := mad acc.uH4 w f.uH4
    g0 := mad acc.g0 w f.g0
    d2 := mad acc.d2 w f.d2
    r2 := mad acc.r2 w f.r2
    d4 := mad acc.d4 w f.d4
    r4 := mad acc.r4 w f.r4
    rL1 := mad acc.rL1 w f.rL1
    gHx1 := mad acc.gHx1 w f.gHx1
    rL3 := mad acc.rL3 w f.rL3
    gHx3 := mad acc.gHx3 w f.gHx3
    rH3 := mad acc.rH3 w f.rH3
    a0 := mad acc.a0 w f.a0
    f0 := mad acc.f0 w f.f0
    a2 := mad acc.a2 w f.a2
    f2 := mad acc.f2 w f.f2
    b2a := mad acc.b2a w f.b2a
    b2b := mad acc.b2b w f.b2b
    a4 := mad acc.a4 w f.a4
    f4 := mad acc.f4 w f.f4
    b4a := mad acc.b4a w f.b4a
    b4b := mad acc.b4b w f.b4b
    b4c := mad acc.b4c w f.b4c }

/-- Check that all 31 moment coefficients vanish. -/
def allMomentsZero (f : AffineForm31) : Bool :=
  isZeroInt f.m0 && isZeroInt f.m2 && isZeroInt f.m4 &&
  isZeroInt f.ur1 && isZeroInt f.ur3 &&
  isZeroInt f.uL0 && isZeroInt f.uL2 && isZeroInt f.uH2 && isZeroInt f.uL4 && isZeroInt f.uH4 &&
  isZeroInt f.g0 && isZeroInt f.d2 && isZeroInt f.r2 && isZeroInt f.d4 && isZeroInt f.r4 &&
  isZeroInt f.rL1 && isZeroInt f.gHx1 && isZeroInt f.rL3 && isZeroInt f.gHx3 && isZeroInt f.rH3 &&
  isZeroInt f.a0 && isZeroInt f.f0 && isZeroInt f.a2 && isZeroInt f.f2 &&
  isZeroInt f.b2a && isZeroInt f.b2b &&
  isZeroInt f.a4 && isZeroInt f.f4 && isZeroInt f.b4a && isZeroInt f.b4b && isZeroInt f.b4c

end AffineForm31

/-! ### The 20 kinematic identities and 4 normalization/PDE equations -/

/-- The 20 $O(n)$-invariant divergence and null-Lagrangian identities valid for all $u \in H^2_0(\Omega)$. -/
def kinematicFormsNd (n : Int) : List AffineForm31 :=
  [ { m0 := n, ur1 := 2 }
  , { m2 := n + 2, ur3 := 2 }
  , { g0 := 1, uL0 := 1 }
  , { ur1 := 2, d2 := 1, uL2 := 1 }
  , { ur3 := 4, d4 := 1, uL4 := 1 }
  , { ur1 := n + 1, r2 := 1, uH2 := 1 }
  , { ur3 := n + 3, r4 := 1, uH4 := 1 }
  , { g0 := n, gHx1 := 2 }
  , { d2 := n + 2, gHx3 := 2 }
  , { g0 := 1, gHx1 := 1, rL1 := 1 }
  , { r2 := 2, d2 := 1, gHx3 := 1, rL3 := 1 }
  , { r2 := n + 2, rH3 := 2 }
  , { a0 := 1, f0 := -1 }
  , { rL1 := 2, a2 := 1, gHx1 := -2, f2 := -1 }
  , { rL1 := n, b2a := 1, gHx1 := -1, b2b := -1 }
  , { uL2 := n + 1, rL3 := 1, uH2 := -2, gHx3 := -1 }
  , { rL3 := 4, a4 := 1, gHx3 := -4, f4 := -1 }
  , { rL3 := n + 2, b4a := 1, rH3 := -2, gHx3 := -1, b4b := -1 }
  , { gHx1 := n - 1, b2b := 1, b2a := -1 }
  , { gHx3 := n + 1, rH3 := -2, b4b := 1, b4a := -1 } ]

/-- The 4 normalization and radial-polynomial weak first-eigenfunction equations ($\lambda_1 = 1$). -/
def pdeNormFormsNd (kind : ProblemKind) (n : Int) : List AffineForm31 :=
  match kind with
  | .buckling =>
    [ { c0 := -1, g0 := 1 }
    , { a0 := 1, g0 := -1 }
    , { a2 := 1, rL1 := 4, uL0 := 2 * n, ur1 := -2, d2 := -1 }
    , { a4 := 1, rL3 := 8, uL2 := 4 * (n + 2), ur3 := -4, d4 := -1 } ]
  | .plate =>
    [ { c0 := -1, m0 := 1 }
    , { a0 := 1, m0 := -1 }
    , { a2 := 1, rL1 := 4, uL0 := 2 * n, m2 := -1 }
    , { a4 := 1, rL3 := 8, uL2 := 4 * (n + 2), m4 := -1 } ]

/-- All 24 equality forms in canonical order. -/
def eqFormsNd (kind : ProblemKind) (n : Int) : List AffineForm31 :=
  kinematicFormsNd n ++ pdeNormFormsNd kind n

/-! ### The 4 $O(n)$-equivariant Gram blocks: `S` ($6\times 6$), `V` ($6\times 6$), `A` ($2\times 2$), `nT` ($6\times 6$) -/

/-- Block 0: Even scalar Gram matrix $S$ on $[u, \Delta u, x\cdot\nabla u, |x|^2 u, |x|^2 \Delta u, x^T \nabla^2 u\, x]$. -/
def gramBlockS : Vec6 (Vec6 AffineForm31) :=
  ⟨ ⟨{ m0 := 1 }, { uL0 := 1 }, { ur1 := 1 }, { m2 := 1 }, { uL2 := 1 }, { uH2 := 1 }⟩
  , ⟨{ uL0 := 1 }, { a0 := 1 }, { rL1 := 1 }, { uL2 := 1 }, { a2 := 1 }, { b2a := 1 }⟩
  , ⟨{ ur1 := 1 }, { rL1 := 1 }, { r2 := 1 }, { ur3 := 1 }, { rL3 := 1 }, { rH3 := 1 }⟩
  , ⟨{ m2 := 1 }, { uL2 := 1 }, { ur3 := 1 }, { m4 := 1 }, { uL4 := 1 }, { uH4 := 1 }⟩
  , ⟨{ uL2 := 1 }, { a2 := 1 }, { rL3 := 1 }, { uL4 := 1 }, { a4 := 1 }, { b4a := 1 }⟩
  , ⟨{ uH2 := 1 }, { b2a := 1 }, { rH3 := 1 }, { uH4 := 1 }, { b4a := 1 }, { b4c := 1 }⟩ ⟩

/-- Block 1: Odd vector Gram matrix $V$ on $[\nabla u, x u, x \Delta u, \nabla^2 u\, x, |x|^2 \nabla u, x (x\cdot\nabla u)]$. -/
def gramBlockV : Vec6 (Vec6 AffineForm31) :=
  ⟨ ⟨{ g0 := 1 }, { ur1 := 1 }, { rL1 := 1 }, { gHx1 := 1 }, { d2 := 1 }, { r2 := 1 }⟩
  , ⟨{ ur1 := 1 }, { m2 := 1 }, { uL2 := 1 }, { uH2 := 1 }, { ur3 := 1 }, { ur3 := 1 }⟩
  , ⟨{ rL1 := 1 }, { uL2 := 1 }, { a2 := 1 }, { b2a := 1 }, { rL3 := 1 }, { rL3 := 1 }⟩
  , ⟨{ gHx1 := 1 }, { uH2 := 1 }, { b2a := 1 }, { b2b := 1 }, { gHx3 := 1 }, { rH3 := 1 }⟩
  , ⟨{ d2 := 1 }, { ur3 := 1 }, { rL3 := 1 }, { gHx3 := 1 }, { d4 := 1 }, { r4 := 1 }⟩
  , ⟨{ r2 := 1 }, { ur3 := 1 }, { rL3 := 1 }, { rH3 := 1 }, { r4 := 1 }, { r4 := 1 }⟩ ⟩

/-- Block 2: Even antisymmetric 2-tensor Gram matrix $A_{\mathrm{anti}}$ on
$[x_i u_j - x_j u_i,\; x_i (\nabla^2 u\, x)_j - x_j (\nabla^2 u\, x)_i]$ with inner product
$\frac{1}{2}\sum_{i,j} \int A_{ij} B_{ij}$. -/
def gramBlockA : Vec2 (Vec2 AffineForm31) :=
  ⟨ ⟨{ d2 := 1, r2 := -1 }, { gHx3 := 1, rH3 := -1 }⟩
  , ⟨{ gHx3 := 1, rH3 := -1 }, { b4b := 1, b4c := -1 }⟩ ⟩

/-- Block 3: $n$-scaled traceless symmetric 2-tensor Gram matrix $n T$ on
$[u_{ij},\; x_i u_j + x_j u_i,\; x_i x_j u,\; |x|^2 u_{ij},\; x_i x_j \Delta u,\; x_i(\nabla^2 u\, x)_j + x_j(\nabla^2 u\, x)_i]$,
with entry $n \langle M^{(a)}, M^{(b)} \rangle_F - \int (\mathrm{tr}\, M^{(a)})(\mathrm{tr}\, M^{(b)})$. -/
def gramBlockNT (n : Int) : Vec6 (Vec6 AffineForm31) :=
  ⟨ ⟨ { f0 := n, a0 := -1 }
    , { gHx1 := 2 * n, rL1 := -2 }
    , { uH2 := n, uL2 := -1 }
    , { f2 := n, a2 := -1 }
    , { b2a := n, a2 := -1 }
    , { b2b := 2 * n, b2a := -2 } ⟩
  , ⟨ { gHx1 := 2 * n, rL1 := -2 }
    , { d2 := 2 * n, r2 := 2 * n - 4 }
    , { ur3 := 2 * n - 2 }
    , { gHx3 := 2 * n, rL3 := -2 }
    , { rL3 := 2 * n - 2 }
    , { gHx3 := 2 * n, rH3 := 2 * n - 4 } ⟩
  , ⟨ { uH2 := n, uL2 := -1 }
    , { ur3 := 2 * n - 2 }
    , { m4 := n - 1 }
    , { uH4 := n, uL4 := -1 }
    , { uL4 := n - 1 }
    , { uH4 := 2 * n - 2 } ⟩
  , ⟨ { f2 := n, a2 := -1 }
    , { gHx3 := 2 * n, rL3 := -2 }
    , { uH4 := n, uL4 := -1 }
    , { f4 := n, a4 := -1 }
    , { b4a := n, a4 := -1 }
    , { b4b := 2 * n, b4a := -2 } ⟩
  , ⟨ { b2a := n, a2 := -1 }
    , { rL3 := 2 * n - 2 }
    , { uL4 := n - 1 }
    , { b4a := n, a4 := -1 }
    , { a4 := n - 1 }
    , { b4a := 2 * n - 2 } ⟩
  , ⟨ { b2b := 2 * n, b2a := -2 }
    , { gHx3 := 2 * n, rH3 := 2 * n - 4 }
    , { uH4 := 2 * n - 2 }
    , { b4b := 2 * n, b4a := -2 }
    , { b4a := 2 * n - 2 }
    , { b4b := 2 * n, b4c := 2 * n - 4 } ⟩ ⟩

/-! ### Cell parameter $\kappa$ and Rayleigh–Ritz inequality forms -/

/-- The radial overlap form $\kappa = b(|x|^2 u, u)$. -/
def kappaFormNd : ProblemKind → AffineForm31
  | .buckling => { ur1 := 2, d2 := 1 }
  | .plate => { m2 := 1 }

/-- Summed linear-trial numerator $\sum_{i=1}^n a(x_i u, x_i u)$. -/
def aLinFormNd : AffineForm31 :=
  { g0 := 4, rL1 := 4, a2 := 1 }

/-- Summed linear-trial denominator $\sum_{i=1}^n b(x_i u, x_i u)$. -/
def bLinFormNd (kind : ProblemKind) (n : Int) : AffineForm31 :=
  match kind with
  | .buckling => { m0 := n, ur1 := 2, d2 := 1 }
  | .plate => { m2 := 1 }

/-- Radial quadratic numerator $a(|x|^2 u, |x|^2 u)$. -/
def aRadFormNd (n : Int) : AffineForm31 :=
  { a4 := 1, r2 := 16, m0 := 4 * n * n, rL3 := 8, uL2 := 4 * n, ur1 := 16 * n }

/-- Radial quadratic denominator $b(|x|^2 u, |x|^2 u)$. -/
def bRadFormNd : ProblemKind → AffineForm31
  | .buckling => { m2 := 4, ur3 := 4, d4 := 1 }
  | .plate => { m4 := 1 }

/-- Integer-cleared linear Rayleigh–Ritz form $t_{\mathrm{den}} a_{\mathrm{lin}} - t_{\mathrm{num}} b_{\mathrm{lin}} \ge 0$. -/
def ritzLinFormNd (kind : ProblemKind) (n tNum tDen : Int) : AffineForm31 :=
  (AffineForm31.zero.addScaled tDen aLinFormNd).addScaled (-tNum) (bLinFormNd kind n)

/-- Lower cell form $q_{\mathrm{cell}} \kappa - lo_{\mathrm{num}} \ge 0$. -/
def cellLoFormNd (kind : ProblemKind) (qCell : Int) : Option Int → AffineForm31
  | none => AffineForm31.zero
  | some loNum => ({ c0 := -loNum } : AffineForm31).addScaled qCell (kappaFormNd kind)

/-- Upper cell form $hi_{\mathrm{num}} - q_{\mathrm{cell}} \kappa \ge 0$. -/
def cellHiFormNd (kind : ProblemKind) (qCell : Int) : Option Int → AffineForm31
  | none => AffineForm31.zero
  | some hiNum => ({ c0 := hiNum } : AffineForm31).addScaled (-qCell) (kappaFormNd kind)

/-- Integer-cleared secant radial Rayleigh–Ritz form on an interior cell $[lo_{\mathrm{num}}/q, hi_{\mathrm{num}}/q]$:
$q^2 (t_{\mathrm{den}} a_{\mathrm{rad}} - t_{\mathrm{num}} b_{\mathrm{rad}}) +
 (t_{\mathrm{num}} - t_{\mathrm{den}})(q (lo_{\mathrm{num}} + hi_{\mathrm{num}})\kappa - lo_{\mathrm{num}} hi_{\mathrm{num}}) \ge 0$. -/
def ritzRadFormNd (kind : ProblemKind) (n tNum tDen qCell : Int) :
    Option Int → Option Int → AffineForm31
  | some loNum, some hiNum =>
    let q2 := qCell * qCell
    let dt := tNum - tDen
    let f0 : AffineForm31 := { c0 := -dt * loNum * hiNum }
    let f1 := f0.addScaled (q2 * tDen) (aRadFormNd n)
    let f2 := f1.addScaled (-q2 * tNum) (bRadFormNd kind)
    f2.addScaled (dt * qCell * (loNum + hiNum)) (kappaFormNd kind)
  | _, _ => AffineForm31.zero

/-! ### Cholesky + diagonal-dominance PSD verification on `Vec2` and `Vec6` -/

def intAbs (x : Int) : Int :=
  if x < 0 then -x else x

def dot2 (u v : Vec2 Int) : Int :=
  u.e0 * v.e0 + u.e1 * v.e1

def dot6 (u v : Vec6 Int) : Int :=
  u.e0 * v.e0 + u.e1 * v.e1 + u.e2 * v.e2 + u.e3 * v.e3 + u.e4 * v.e4 + u.e5 * v.e5

def isSym2 (Z : Vec2 (Vec2 Int)) : Bool :=
  decide (Z.e0.e1 = Z.e1.e0)

def isDiagDom2 (s : Int) (Z L : Vec2 (Vec2 Int)) : Bool :=
  let r00 := s * Z.e0.e0 - dot2 L.e0 L.e0
  let r01 := s * Z.e0.e1 - dot2 L.e0 L.e1
  let r10 := s * Z.e1.e0 - dot2 L.e1 L.e0
  let r11 := s * Z.e1.e1 - dot2 L.e1 L.e1
  decide (intAbs r01 ≤ r00) && decide (intAbs r10 ≤ r11)

def isSym6 (Z : Vec6 (Vec6 Int)) : Bool :=
  let idx : List (Fin 6) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
                             ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
  idx.all fun i => idx.all fun j => decide ((Z.get i).get j = (Z.get j).get i)

def isDiagDom6 (s : Int) (Z L : Vec6 (Vec6 Int)) : Bool :=
  let idx : List (Fin 6) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
                             ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
  idx.all fun i =>
    let zi := Z.get i
    let li := L.get i
    let rii := s * zi.get i - dot6 li li
    let off := idx.foldl (fun acc j =>
      if i == j then acc else acc + intAbs (s * zi.get j - dot6 li (L.get j))) 0
    decide (off ≤ rii)

/-! ### Matrix inner product accumulation and cell/cover certificate verifiers -/

def addMat2 (acc : AffineForm31) (Z : Vec2 (Vec2 Int)) (M : Vec2 (Vec2 AffineForm31)) : AffineForm31 :=
  let acc := acc.addScaled Z.e0.e0 M.e0.e0
  let acc := acc.addScaled Z.e0.e1 M.e0.e1
  let acc := acc.addScaled Z.e1.e0 M.e1.e0
  acc.addScaled Z.e1.e1 M.e1.e1

def addRow6 (acc : AffineForm31) (zr : Vec6 Int) (mr : Vec6 AffineForm31) : AffineForm31 :=
  let acc := acc.addScaled zr.e0 mr.e0
  let acc := acc.addScaled zr.e1 mr.e1
  let acc := acc.addScaled zr.e2 mr.e2
  let acc := acc.addScaled zr.e3 mr.e3
  let acc := acc.addScaled zr.e4 mr.e4
  acc.addScaled zr.e5 mr.e5

def addMat6 (acc : AffineForm31) (Z : Vec6 (Vec6 Int)) (M : Vec6 (Vec6 AffineForm31)) : AffineForm31 :=
  let acc := addRow6 acc Z.e0 M.e0
  let acc := addRow6 acc Z.e1 M.e1
  let acc := addRow6 acc Z.e2 M.e2
  let acc := addRow6 acc Z.e3 M.e3
  let acc := addRow6 acc Z.e4 M.e4
  addRow6 acc Z.e5 M.e5

def addEqList : AffineForm31 → List Int → List AffineForm31 → Option AffineForm31
  | acc, [], [] => some acc
  | acc, w :: ws, f :: fs => addEqList (acc.addScaled w f) ws fs
  | _, _, _ => none

/-- Dual SDP-Farkas certificate for one interval cell $[lo_{\mathrm{num}}/q, hi_{\mathrm{num}}/q]$. -/
structure CellCertNd where
  loNum : Option Int
  hiNum : Option Int
  scale : Int
  zS : Vec6 (Vec6 Int)
  zV : Vec6 (Vec6 Int)
  zA : Vec2 (Vec2 Int)
  zNT : Vec6 (Vec6 Int)
  lS : Vec6 (Vec6 Int)
  lV : Vec6 (Vec6 Int)
  lA : Vec2 (Vec2 Int)
  lNT : Vec6 (Vec6 Int)
  nuLin : Int
  nuLo : Int
  nuHi : Int
  nuRad : Int
  mu : List Int
  deriving DecidableEq, Repr

/-- Verify a single cell certificate in pure `Int` arithmetic. -/
def checkCellNd (kind : ProblemKind) (n tNum tDen qCell : Int) (c : CellCertNd) : Bool :=
  let endsOk : Bool :=
    match c.loNum, c.hiNum with
    | none, none => false
    | some lo, some hi => decide (lo < hi)
    | some _, none => decide (c.nuHi = 0) && decide (c.nuRad = 0)
    | none, some _ => decide (c.nuLo = 0) && decide (c.nuRad = 0)
  if !endsOk then false else
  if !decide (0 < c.scale) then false else
  if !decide (0 ≤ c.nuLin && 0 ≤ c.nuLo && 0 ≤ c.nuHi && 0 ≤ c.nuRad) then false else
  if !(isSym6 c.zS && isDiagDom6 c.scale c.zS c.lS) then false else
  if !(isSym6 c.zV && isDiagDom6 c.scale c.zV c.lV) then false else
  if !(isSym2 c.zA && isDiagDom2 c.scale c.zA c.lA) then false else
  if !(isSym6 c.zNT && isDiagDom6 c.scale c.zNT c.lNT) then false else
  let acc := AffineForm31.zero
  let acc := addMat6 acc c.zS gramBlockS
  let acc := addMat6 acc c.zV gramBlockV
  let acc := addMat2 acc c.zA gramBlockA
  let acc := addMat6 acc c.zNT (gramBlockNT n)
  let acc := acc.addScaled c.nuLin (ritzLinFormNd kind n tNum tDen)
  let acc := acc.addScaled c.nuLo (cellLoFormNd kind qCell c.loNum)
  let acc := acc.addScaled c.nuHi (cellHiFormNd kind qCell c.hiNum)
  let acc := acc.addScaled c.nuRad (ritzRadFormNd kind n tNum tDen qCell c.loNum c.hiNum)
  match addEqList acc c.mu (eqFormsNd kind n) with
  | none => false
  | some tot => tot.allMomentsZero && decide (tot.c0 < 0)

/-- Verify that the remaining cells chain from `prevHi` to `+∞` and each passes `checkCellNd`. -/
def checkChainNd (kind : ProblemKind) (n tNum tDen qCell prevHi : Int) :
    List CellCertNd → Bool
  | [] => false
  | [last] =>
    decide (last.loNum = some prevHi) && decide (last.hiNum = none) &&
      checkCellNd kind n tNum tDen qCell last
  | mid :: rest =>
    match mid.loNum, mid.hiNum with
    | some lo, some hi =>
      decide (lo = prevHi) && decide (lo < hi) &&
        checkCellNd kind n tNum tDen qCell mid &&
        checkChainNd kind n tNum tDen qCell hi rest
    | _, _ => false

/-- Verify a complete interval cover of $(-\infty, +\infty)$ for dimension `n`, ratio
`tNum / tDen > 1`, and cell denominator `qCell > 0`. -/
def checkAllCellsNd (kind : ProblemKind) (n tNum tDen qCell : Int) :
    List CellCertNd → Bool
  | [] => false
  | first :: rest =>
    decide (2 ≤ n) && decide (0 < tDen) && decide (tDen < tNum) && decide (0 < qCell) &&
    match first.loNum, first.hiNum with
    | none, some hi0 =>
      checkCellNd kind n tNum tDen qCell first &&
        checkChainNd kind n tNum tDen qCell hi0 rest
    | _, _ => false

/-- Check only the chain interval endpoints (lightweight, zero matrix arithmetic). -/
def checkChainEndpointsNd : Int → List CellCertNd → Bool
  | _, [] => false
  | prevHi, [last] => decide (last.loNum = some prevHi) && decide (last.hiNum = none)
  | prevHi, mid :: rest =>
    match mid.loNum, mid.hiNum with
    | some lo, some hi => decide (lo = prevHi) && decide (lo < hi) && checkChainEndpointsNd hi rest
    | _, _ => false

/-- Check only the header & interval cover endpoints (lightweight, zero matrix arithmetic). -/
def checkCoverNd (n tNum tDen qCell : Int) : List CellCertNd → Bool
  | [] => false
  | first :: rest =>
    decide (2 ≤ n) && decide (0 < tDen) && decide (tDen < tNum) && decide (0 < qCell) &&
    match first.loNum, first.hiNum with
    | none, some hi0 => checkChainEndpointsNd hi0 rest
    | _, _ => false

theorem checkChainNd_of_parts (kind : ProblemKind) (n tNum tDen qCell : Int) :
    ∀ (prevHi : Int) (certs : List CellCertNd),
      checkChainEndpointsNd prevHi certs = true →
      (∀ c ∈ certs, checkCellNd kind n tNum tDen qCell c = true) →
      checkChainNd kind n tNum tDen qCell prevHi certs = true
  | _, [], hCov, _ => by simp [checkChainEndpointsNd] at hCov
  | prevHi, [last], hCov, hAll => by
    simp only [checkChainEndpointsNd] at hCov
    simp only [checkChainNd, hCov, Bool.true_and]
    exact hAll last (by simp)
  | prevHi, mid :: next :: rest, hCov, hAll => by
    simp only [checkChainEndpointsNd] at hCov
    cases hlo : mid.loNum with
    | none => simp [hlo] at hCov
    | some lo =>
      cases hhi : mid.hiNum with
      | none => simp [hlo, hhi] at hCov
      | some hi =>
        rw [hlo, hhi] at hCov
        simp only [Bool.and_eq_true] at hCov
        rcases hCov with ⟨⟨h1, h2⟩, hRest⟩
        have hMid : checkCellNd kind n tNum tDen qCell mid = true := hAll mid (by simp)
        have hTail : checkChainNd kind n tNum tDen qCell hi (next :: rest) = true :=
          checkChainNd_of_parts kind n tNum tDen qCell hi (next :: rest) hRest
            (fun c hc => hAll c (List.mem_cons_of_mem mid hc))
        simp [checkChainNd, hlo, hhi, h1, h2, hMid, hTail]

theorem assemble_checkAllCellsNd (kind : ProblemKind) (n tNum tDen qCell : Int)
    (certs : List CellCertNd)
    (hCover : checkCoverNd n tNum tDen qCell certs = true)
    (hAll : certs.all (checkCellNd kind n tNum tDen qCell) = true) :
    checkAllCellsNd kind n tNum tDen qCell certs = true := by
  cases certs with
  | nil => simp [checkCoverNd] at hCover
  | cons first rest =>
    simp only [checkCoverNd, Bool.and_eq_true] at hCover
    rcases hCover with ⟨⟨⟨⟨hn, htDen⟩, htGt⟩, hq⟩, hEnds⟩
    cases hlo0 : first.loNum with
    | some _ => simp [hlo0] at hEnds
    | none =>
      cases hhi0 : first.hiNum with
      | none => simp [hlo0, hhi0] at hEnds
      | some hi0 =>
        rw [hlo0, hhi0] at hEnds
        have hAllMem : ∀ c ∈ first :: rest, checkCellNd kind n tNum tDen qCell c = true :=
          List.all_eq_true.mp hAll
        have hFirst : checkCellNd kind n tNum tDen qCell first = true := hAllMem first (by simp)
        have hRest : checkChainNd kind n tNum tDen qCell hi0 rest = true :=
          checkChainNd_of_parts kind n tNum tDen qCell hi0 rest hEnds
            (fun c hc => hAllMem c (List.mem_cons_of_mem first hc))
        simp [checkAllCellsNd, hn, htDen, htGt, hq, hlo0, hhi0, hFirst, hRest]

end TruthMines.BucklingPlateRatio
