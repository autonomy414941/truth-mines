module

public import TruthMines.Results.WeylBlackLens.Statement.Fields
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Boundary charts on the regular vacuum Weyl half-plane
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open Matrix
open TruthMines.Results.VacuumLens

/-- The two directions of travel on the Weyl axis. -/
inductive End where
  | left
  | right

namespace End
def sign : End → ℝ
  | left => -1
  | right => 1

def germ : End → ℝ → Filter ℝ
  | left, i => 𝓝[<] i
  | right, i => 𝓝[>] i

end End

/-- Approach to a direction (u,v) on the closed unit semicircle
while the scale R tends to infinity. The physical point is (R a,R b)
for (a,b) tending to (u,v) from the closed half-plane. -/
def sector (u v : ℝ) : Filter (ℝ × Plane) :=
  atTop ×ˢ 𝓝[{p : Plane | 0 ≤ p.1}] (u,v)

def location (q : ℝ × Plane) : Plane := (q.1*q.2.1,q.1*q.2.2)

/-- Angular diagonal entries grow linearly in R. -/
def metricScale (R : ℝ) (g : Mat) : Mat := fun i j =>
  if i = j ∧ j ≠ 0 then g i j / R else g i j

/-- The off-diagonal entries in angular columns of a current
are o(1/R). Only convergence is used for the remaining entries. -/
def currentScale (R : ℝ) (M : Mat) : Mat := fun i j =>
  if i ≠ j ∧ j ≠ 0 then R * M i j else M i j

/-- Leading terms of differentiated five-dimensional asymptotic flatness.
Compare Lucietti–Tomlinson, arXiv:2008.12761v2 (199)–(200).
The angular circles agree with the indicated Euclidean polar planes.
No mass, angular momentum or gauge coefficient is prescribed. -/
def Weyl.Asymptotic (w : Weyl) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u^2+v^2 = 1 →
    Tendsto (fun q => metricScale q.1 (w.g (location q))) (sector u v)
      (𝓝 (diagonal ![-1,(1-v)/2,(1+v)/2])) ∧
    Tendsto (fun q => currentScale q.1 (w.U (location q))) (sector u v)
      (𝓝 (diagonal ![0,1+v,1-v])) ∧
    Tendsto (fun q => currentScale q.1 (w.V (location q))) (sector u v)
      (𝓝 (diagonal ![0,-u,u]))

/-! ## Metric boundary data for a pair of finite chains of axes -/

namespace End

/-- x increases away from the horizon. In the common height chart
the left and right horizon endpoints are 0 and h respectively. -/
def height (d : End) (h x : ℝ) :=
  match d with
  | left => h-x
  | right => x

def standard : End → ℤ × ℤ
  | left => (0,1)
  | right => (1,0)

end End

def rotation (v : ℤ × ℤ) : Vec := ![0,(v.1:ℝ),(v.2:ℝ)]
def time : Vec := ![1,0,0]

/-- At a torus fixed point only the stationary direction survives.
No derivatives, vanishing orders or potential values are specified. -/
structure Corner (w : Weyl) (i r : ℝ) : Prop where
  positive : 0 < r
  metric : w.g (0,i) = -(r^2) • vecMulVec time time
  continuous : ContinuousAt (fun z => w.g (0,z)) i

def dualVector (n : Vec) := (n ⬝ᵥ n)⁻¹ • n

def adjacent (T : Finset ℝ) (i j : ℝ) : Prop :=
  i < j ∧ ∀ u ∈ T, u ≤ i ∨ j ≤ u

/-- The sites are measured from the opposite horizon endpoint.
The direction listed at a site generates the axis OUTWARD from it.
The final site, called tip, is the maximum of the sites. -/
structure Chain where
  sites : Finset ℝ
  rod : ℝ → ℤ × ℤ
  tip : ℝ

/-- A single horizon of doubled length h. Its generator is corotating
time, the stationary field plus a combination of the rotations. -/
structure Pattern where
  h : ℝ
  left : Chain
  right : Chain
  generator : Vec
  angles : End → Angles

def Pattern.chain (e : Pattern) : End → Chain
  | .left => e.left
  | .right => e.right

def Pattern.endpoints (e : Pattern) :=
  e.right.sites ∪ e.left.sites.image (fun i => e.h-i)

/-- Largest site strictly below X. The inserted h is already eligible
on every open axis, where X>h. -/
def Chain.previous (A : Chain) (h X : ℝ) :=
  (insert h (A.sites.filter (· < X))).max' (by simp)

def Chain.direction (A : Chain) (h X : ℝ) := rotation (A.rod (A.previous h X))

/-- The kernel generator at every open point is fixed by the lists. -/
def Pattern.n (e : Pattern) (x : ℝ) : Vec :=
  if x < 0 then e.left.direction e.h (e.h-x)
  else if e.h < x then e.right.direction e.h x
  else e.generator

def Pattern.face (e : Pattern) (d : End) (x : ℝ) :=
  limUnder (d.germ x) e.n

/-- Ordered primitive axes and the absolute determinant of the
generators at the two ends of the horizon (HY, Proposition 2). -/
def Pattern.diagram (e : Pattern) :=
  ((e.left.sites.sort (· ≥ ·)).map e.left.rod, e.right.sites.sort.map e.right.rod,
    index (e.left.rod e.h) (e.right.rod e.h))

/-- Exactly one vanishing direction at an open rod. The determinant
test fills the missing line with a unit dyad in a dual frame. -/
structure SimpleKernel (w : Weyl) (n : Vec) (x : ℝ) : Prop where
  nonzero : n ≠ 0
  continuous : ContinuousAt w.g (0,x)
  ker : w.g (0,x) *ᵥ n = 0
  rank : (w.g (0,x) + vecMulVec (dualVector n) (dualVector n)).det ≠ 0

end

end TruthMines.Results.WeylBlackLens
