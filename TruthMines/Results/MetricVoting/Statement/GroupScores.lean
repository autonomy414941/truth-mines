module

public import TruthMines.Results.MetricVoting.Statement.Model
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-!
# Definitions for the group-score metric distortion reduction

Pure definitions extracted verbatim from `GroupScores/*.lean` so that
`GroupScores.distortion` can be stated inside
`TruthMines.Results.MetricVoting.Statement`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset

section ClassicalDefs
open scoped Classical

-- From GroupScores/Intervals.lean
variable {ι C : Type}

/-- Total length of a finite collection of intervals. -/
def mass (p : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, p i

/-- Earlier intervals in the packing order. Larger ordinal numbers come first. -/
def prior (P : ι → ℕ) (S : Finset ι) (i : ι) : Finset ι :=
  S.filter fun j => P i < P j

def offset (p : ι → ℝ) (P : ι → ℕ) (S : Finset ι) (i : ι) : ℝ :=
  mass p (prior P S i)

-- From GroupScores/Certificate.lean
/-- Single lottery chosen from the ordinal profile, simultaneous over every
weakly consistent pseudometric and every comparison candidate. -/
def Universal (D : ℝ) : Prop :=
  ∀ (C V : Type) [Fintype C] [Fintype V] [Nonempty C] [Nonempty V]
    (P : V → C → ℕ), Valid P →
    ∃ p : Lottery C, ∀ d : PseudoMetricSpace (V ⊕ C),
      (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
      ∀ a : C, ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
        D * ∑ v, d.dist (.inl v) (.inr a)

/-- Rank tables and primitives. Extend the densities constantly and the
primitives linearly outside the unit interval. -/
structure Tables where
  L : ℝ
  D : ℝ
  A : ℝ → ℝ
  W : ℝ → ℝ
  T : ℝ → ℝ
  Q : ℝ → ℝ
  J : ℝ → ℝ
  e : ℝ → ℝ
  d : ℝ → ℝ
  c : ℝ → ℝ
  t : ℝ → ℝ
  h : ℝ → ℝ

def cap : ℝ := 5/52

/-- The baseline is the primitive `-J`. Subtract the charge K times Q. -/
def Tables.net (f : Tables) (K : ℝ) (x : ℝ) : ℝ := -f.J x - K * f.Q x

-- From GroupScores/Rounding.lean
structure Mesh where
  step : ℝ
  pos : 0 < step
  unit : ∃ n : ℤ, 1 = n * step

namespace Mesh

variable (m : Mesh)

def knot (x : ℝ) : Prop := ∃ i : ℤ, x = i * m.step

/-- A grid value in the same closed elementary interval as `x`, fixed
whenever `x` itself is a grid point. -/
def near (m : Mesh) (x a : ℝ) : Prop := m.knot a ∧ x - m.step < a ∧ a < x + m.step

end Mesh
end ClassicalDefs

-- From GroupScores/Variations.lean
namespace Mesh

variable (m : Mesh) (F : ℝ → ℝ)

def variation (x : ℝ) :=
  max |F x - F (max 0 (x-m.step))| |F x - F (min 1 (x+m.step))|

def back (x : ℝ) := F x - F (x-m.step)

/-- Decreasing backward differences on grid points. -/
def Concave : Prop :=
  ∀ x y, m.knot x → m.knot y → m.step ≤ x → x ≤ y → y ≤ 1 →
    m.back F y ≤ m.back F x

def rise (x : ℝ) := max 0 (m.back F (max m.step x))
def fall (x : ℝ) := max 0 (-m.back F (min 1 (x+m.step)))

end Mesh

-- From GroupScores/Interpolation.lean
namespace Mesh

variable (m : Mesh)

/-- The line through the endpoints of the elementary interval also
contains the given value. Outside the table use linear extensions. -/
def LinearOn (F : ℝ → ℝ) : Prop :=
  ∀ x, ∃ d, ∀ y, m.near x y → F y = F x + d * (y-x)

/-- The exact trapezoid identity for a primitive `F` with derivative `X`
on a single linear piece of `X`. -/
def Primitive (F X : ℝ → ℝ) : Prop :=
  ∀ x y, m.near x y → F y = F x + (y-x) * (X y + X x) / 2

def polar (F X : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (F x + F y)/2 - (x-y)*(X x-X y)/4

/-- Two points in the closed unit interval on the same grid edge.
This includes the case of two identical points. -/
structure Edge (a b : ℝ) : Prop where
  left0 : 0 ≤ a
  left1 : a ≤ 1
  left : m.knot a
  right0 : 0 ≤ b
  right1 : b ≤ 1
  right : m.knot b
  backward : a - b ≤ m.step
  forward : b - a ≤ m.step

/-- The rise over a chord is at most one eighth of the step times the
derivative drop. For each endpoint use both adjacent edges. -/
def Lift (F X U : ℝ → ℝ) : Prop :=
  ∀ a b c, m.Edge a b → m.Edge a c → m.Edge b c →
    m.step * (X b - X c) ≤ 8 * (U a - F a)

end Mesh

-- From GroupScores/Slopes.lean
namespace Mesh

variable (m : Mesh) (F : ℝ → ℝ)

/-- The convention on the exterior knots of the table. -/
def ConstantEnds : Prop :=
  ∀ x, m.knot x → (x ≤ 0 → F x = F 0) ∧ (1 ≤ x → F x = F 1)

/-- The only comparisons needed are between successive knots in `[0,1]`. -/
def Steps : Prop := ∀ x, m.knot x → 0 ≤ x → x+m.step ≤ 1 → F x ≤ F (x+m.step)

end Mesh

-- From GroupScores/ScalarGrid.lean
section ScalarGridDefs
open scoped Classical

structure Point where
  q : ℝ
  b : ℝ
  z : ℝ

namespace Point

def y (p : Point) := p.q + p.z - p.b
def s (p : Point) := 1 - p.b

def Legal (p : Point) : Prop := 0 ≤ p.q ∧ p.q ≤ p.b ∧ p.b ≤ p.z ∧ p.z ≤ 1

structure Pair (m : Mesh) (a b : Point) : Prop where
  fst : a.Legal
  snd : b.Legal
  bottom : m.Edge a.q b.q
  outside : m.Edge a.b b.b
  top : m.Edge a.z b.z
  endpt : m.Edge a.y b.y

end Point

/-- All the local interpolation facts used for the scalar tests. The
auxiliary table `H` is the linear interpolant of the positive part. -/
structure Pieces (f : Tables) (m : Mesh) (X H : ℝ → ℝ) : Prop where
  quarter : m.knot (1/4)
  A : m.LinearOn f.A
  W : m.LinearOn f.W
  T : m.LinearOn f.T
  e : m.LinearOn f.e
  d : m.LinearOn f.d
  c : m.LinearOn f.c
  t : m.LinearOn f.t
  h : m.LinearOn f.h
  pos : m.LinearOn H
  major : ∀ a, 0 ≤ a → a ≤ 1 → m.knot a → H a = max (f.A a) 0
  Q : m.Primitive f.Q X
  J : m.Primitive f.J (fun a => -f.A a)

namespace Tables

open Mesh

def packedMix (f : Tables) (X : ℝ → ℝ) (a b : Point) : ℝ :=
  (f.A a.q + f.A b.q)/2 + f.L - (f.T a.z + f.T b.z)/2 -
    polar f.Q X a.z b.z + polar f.Q X a.y b.y - polar f.Q X a.q b.q

def areaMix (f : Tables) (a b : Point) : ℝ :=
  polar f.J (fun x => -f.A x) a.q b.q - polar f.J (fun x => -f.A x) a.y b.y +
    polar f.J (fun x => -f.A x) a.z b.z - f.J 1

end Tables
end ScalarGridDefs

-- From GroupScores/Shape.lean
structure Ends (f : Tables) (m : Mesh) (X : ℝ → ℝ) : Prop where
  A : m.ConstantEnds f.A
  W : m.ConstantEnds f.W
  T : m.ConstantEnds f.T
  e : m.ConstantEnds f.e
  h : m.ConstantEnds f.h
  density : m.ConstantEnds X

structure Shape (f : Tables) (m : Mesh) (X : ℝ → ℝ) : Prop where
  half : m.knot (1/2)
  fifth : m.knot (1/5)
  A : m.Steps f.A
  W : m.Steps f.W
  T : m.Steps f.T
  h : m.Steps f.h
  density : m.Steps X
  net : m.Steps (fun x => f.A x - cap*X x)
  low : m.Steps (fun x => f.e x - (-(7/50))*f.A x)
  high : m.Steps (fun x => f.A x - 4*f.e x)
  sign : f.A 1 - cap*X 1 ≤ 0
  W0 : f.W 0 = 0
  T0 : f.T 0 = 0
  T1 : f.T 1 = f.L - f.Q 1
  Q0 : f.Q 0 = 0
  J0 : f.J 0 = 0
  h0 : f.h 0 = 0
  h_le : f.h (1/4) ≤ cap * f.T 1
  D0 : 0 ≤ f.D
  D1 : f.D ≤ 7/50
  e : ∀ x, m.Edge x x → 0 ≤ f.e x ∧ (x ≤ 1/2 → f.e x ≤ f.D * (-f.A x)) ∧
    (1/2 ≤ x → f.e x = 0)
  mult : ∀ x, m.Edge x x →
    0 < f.d x ∧ 0 ≤ f.c x ∧ -f.d x ≤ f.t x ∧ f.t x ≤ f.d x ∧
    -(7/50)*f.t x ≤ f.c x ∧ f.t x/4 ≤ f.c x
  t : ∀ x y, m.Edge x y → 0 ≤ f.A y → 0 ≤ f.t x
  large : ∀ q, m.knot q → 0 ≤ q → q ≤ 1/5 → cap * (f.A q + f.L - f.Q q) ≤ f.J q

-- From GroupScores/QuadraticTests.lean
namespace Tables

variable (f : Tables)

def firstTerm (H : ℝ → ℝ) (b : ℝ) (p : Point) : ℝ :=
  f.c b * f.A p.q - f.t b * f.e p.q - f.d b * (p.q + f.W p.q - f.L) -
    f.D * (f.d b - f.t b) * H p.q

def secondTerm (b : ℝ) (p : Point) : ℝ :=
  f.c b * f.A p.z - f.t b * f.e p.z - f.d b * (p.q + f.W p.q - f.W p.z)

def pairValue (X : ℝ → ℝ) (g : ℝ → Point → ℝ) (a b : Point) :=
  f.packedMix X a b + (g a.b b + g b.b a)/2

structure QuadraticTests (m : Mesh) (X H : ℝ → ℝ) : Prop where
  first : ∀ a b, Point.Pair m a b → a.z = 1 → b.z = 1 →
    0 ≤ f.pairValue X (f.firstTerm H) a b
  second : ∀ a b, Point.Pair m a b → 0 ≤ f.pairValue X f.secondTerm a b

end Tables

-- From GroupScores/CubicTests.lean
namespace Tables

variable (f : Tables)

def cubicTerm (X fee : ℝ → ℝ) (a b c : Point) : ℝ :=
  100 * a.s * f.packedMix X b c -
    (100 + 891 * a.s) * (f.areaMix b c + (fee b.s + fee c.s)/2)

def triple (X fee : ℝ → ℝ) (a b c : Point) : ℝ :=
  f.cubicTerm X fee a b c + f.cubicTerm X fee b a c + f.cubicTerm X fee c a b

def CubicTests (m : Mesh) (X : ℝ → ℝ) : Prop :=
  ∀ a b c, Point.Pair m a b → Point.Pair m a c → Point.Pair m b c →
    a.s ≤ 1/4 → b.s ≤ 1/4 → c.s ≤ 1/4 →
    f.triple X f.h a b c ≤ 0 ∧
      (a.z = 1 → b.z = 1 → c.z = 1 → f.triple X (fun _ => 0) a b c ≤ 0)

end Tables

-- From GroupScores/Slot.lean
section SlotDefs
open scoped Classical

structure Slot where
  q : ℝ
  z : ℝ
  p : ℝ
  l : ℝ

namespace Slot

variable (a : Slot)

def size := a.l + (1 - a.z)
def e := a.p + a.l
def y := a.q + a.l
def x := max a.q a.p

structure valid : Prop where
  q0 : 0 ≤ a.q
  p0 : 0 ≤ a.p
  l0 : 0 ≤ a.l
  yz : a.y ≤ a.z
  z1 : a.z ≤ 1
  e1 : a.e ≤ 1

end Slot
end SlotDefs

-- From GroupScores/Layout.lean
section LayoutDefs
open scoped Classical

variable {ι : Type} {I : Finset ι} {key : ι → ℕ} {a : ι → Slot}

structure Layout (I : Finset ι) (key : ι → ℕ) (a : ι → Slot) : Prop where
  legal : ∀ i ∈ I, (a i).valid
  start : ∀ i ∈ I, (a i).p = offset (fun j => (a j).l) key I i
  total : mass (fun j => (a j).size) I ≤ 1

end LayoutDefs

-- From GroupScores/BoxInterpolation.lean
section BoxInterpolationDefs
open scoped Classical

structure Majorants where
  m : Mesh
  K : ℝ
  R : ℝ → ℝ
  U : ℝ → ℝ

namespace Majorants

variable (b : Majorants) (f : Tables)

/-- The tables are piecewise linear or primitives at this resolution.
The remaining tests involve only values on the grid. -/
structure Tests (X : ℝ → ℝ) : Prop where
  lo : 0 ≤ b.K
  hi : b.K ≤ cap
  A : b.m.LinearOn f.A
  T : b.m.LinearOn f.T
  Q : b.m.Primitive f.Q X
  J : b.m.Primitive f.J (fun a => -f.A a)
  R : b.m.Lift (fun x => -f.Q x) (fun x => -X x) b.R
  U : b.m.Lift (fun x => f.J x + b.K*f.Q x) (fun x => -f.A x + b.K*X x) b.U
  concave : b.m.Concave b.R

def modified (w : ℝ) (a : Slot) : ℝ :=
  w * (f.A a.q + f.L - f.T a.z) + f.J 1 + f.net w a.z +
    (b.K-w) * (f.Q a.q + b.R a.y) + f.net b.K a.x + b.U (a.x+a.l)

def fee (lead : Prop) (a : Slot) : ℝ :=
  b.m.variation (fun q => f.A q - f.Q q) a.q +
    if lead then b.m.variation (fun z => f.T z + f.Q z) a.z +
      b.m.rise b.R a.q + b.m.fall b.R a.z
    else b.m.variation b.R a.y

def corrected (lead : Prop) (w L : ℝ) (a : Slot) : ℝ :=
  b.modified f w a + L * b.fee f lead a / 4

end Majorants
end BoxInterpolationDefs

-- From GroupScores/SizeBox.lean
section SizeBoxDefs
open scoped Classical

variable {ι : Type} {I : Finset ι} {f : Tables} {s : ι → ℝ} {M : Mesh}

/-- An affine function of the sizes in `I`. -/
structure Form (ι : Type) where
  base : ℝ
  slope : ι → ℝ

def Form.val (g : Form ι) (I : Finset ι) (s : ι → ℝ) :=
  g.base + ∑ j ∈ I, g.slope j * s j

inductive Extra (ι : Type) where
  | flat (c : ℝ)
  | chord (i : ι) (c d : ℝ)

def Extra.val (s : ι → ℝ) : Extra ι → ℝ
  | .flat c => c
  | .chord i c d => c + d * s i

structure SizeBox (ι : Type) where
  b : Majorants
  lo : ι → ℝ
  w : ι → Form ι
  L : ι → ℝ
  fee : Extra ι

namespace SizeBox

variable (B : SizeBox ι)

def hi (i : ι) := B.lo i + B.b.m.step

def Corner (I : Finset ι) (s : ι → ℝ) : Prop :=
  ∀ i ∈ I, s i = B.lo i ∨ s i = B.hi i

/-- Only one-dimensional values at fine knots are used in a chord check. -/
def FeeTest (I : Finset ι) (f : Tables) (M : Mesh) : Prop :=
  match B.fee with
  | .flat c => (I.card < 3 ∧ f.h 0 ≤ c) ∨ f.h (1-mass B.lo I) ≤ c
  | .chord i c d => i ∈ I ∧
      ∀ x, M.knot x → B.lo i ≤ x → x ≤ B.hi i → f.h x ≤ c + d*x

def extra (I : Finset ι) (lead : ι → Prop) (s : ι → ℝ) : ℝ :=
  if ∃ i ∈ I, lead i then 0 else B.fee.val s

/-- The order and possible leader stay fixed throughout a draw. A marked
leader is allowed to have zero top length at a corner. -/
def CornerTests (I : Finset ι) (f : Tables) : Prop :=
  ∀ (key : ι → ℕ) (a : ι → Slot) (lead : ι → Prop), Set.InjOn key I →
    Layout I key a → B.Corner I (fun i => (a i).size) →
    (∀ i ∈ I, B.b.m.knot (a i).q ∧ B.b.m.knot (a i).z) →
    (∀ i ∈ I, ∀ j ∈ I, lead i → lead j → i = j) → (∀ i ∈ I, ¬lead i → (a i).z = 1) →
    let S := fun i => (a i).size;
    -f.J 1 + (∑ i ∈ I, B.b.corrected f (lead i) ((B.w i).val I S) (B.L i) (a i)) +
      B.extra I lead S < 0

structure Tests (I : Finset ι) (f : Tables) (M : Mesh) (X : ℝ → ℝ) : Prop where
  cover : B.b.Tests f X
  grid : ∀ i ∈ I, B.b.m.knot (B.lo i) ∧ M.knot (B.lo i) ∧ M.knot (B.hi i)
  weights : ∀ i ∈ I, ∀ S, B.Corner I S → 0 ≤ (B.w i).val I S ∧ (B.w i).val I S ≤ B.b.K
  range : ∀ i ∈ I, ∀ S T, B.Corner I S → B.Corner I T →
    (B.w i).val I S - (B.w i).val I T ≤ B.L i
  fee : B.FeeTest I f M
  corners : B.CornerTests I f

end SizeBox
end SizeBoxDefs

-- From GroupScores/PartitionGrid.lean
section PartitionGridDefs
open scoped Classical

variable {ι : Type} {I : Finset ι} {f : Tables} {s : ι → ℝ} {M : Mesh} {X : ℝ → ℝ}

/-- Coverage is needed only for vectors of lower endpoints on a finite mesh.
The sizes can be sorted and padded with zeros when testing coverage. -/
def Tables.BoxTests (f : Tables) (M : Mesh) (X : ℝ → ℝ) : Prop :=
  ∀ {ι : Type} (I : Finset ι) (r : ι → ℝ), I.card ≤ 3 →
    (∀ i ∈ I, M.knot (r i) ∧ 0 ≤ r i ∧ r i < 4/5) → mass r I ≤ 1 →
    ∃ B : SizeBox ι, B.Tests I f M X ∧
      ∀ i ∈ I, B.lo i ≤ r i ∧ r i + M.step ≤ B.hi i

end PartitionGridDefs

-- From GroupScores/GridChecks.lean
namespace Tables

structure GridChecks (f : Tables) (m M : Mesh) (X H : ℝ → ℝ) : Prop where
  pieces : Pieces f m X H
  density : m.LinearOn X
  fine : M.LinearOn f.h
  ends : Ends f m X
  shape : Shape f m X
  pairs : f.QuadraticTests m X H
  triples : f.CubicTests m X
  boxes : f.BoxTests M X

end Tables

end TruthMines.MetricVoting.GroupScores
