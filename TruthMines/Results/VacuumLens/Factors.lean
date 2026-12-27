module

public import TruthMines.Results.VacuumLens.Statement
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Coordinates after factoring the principal parts
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.VacuumLens

open Finset Filter Topology

/-- A side of the horizon including the corresponding horizon endpoint.
The three primary entries describe the factor of the signed rank-one
residue observed from this end. `axis` is the component along the
collapsing generator at infinity, `free` the other angular component.
The opposite end has zero time entry on the corners of this side. -/
structure Chain extends Side where
  lead : Test
  time : ℝ → ℝ
  axis : ℝ → ℝ
  free : ℝ → ℝ
  oppAxis : ℝ → ℝ
  oppFree : ℝ → ℝ
  jump : ℝ
  angles : Angles := .smooth

namespace Chain

variable (A : Chain)

def r := A.lapse A.tip
def α := A.angles.first
def δ := A.angles.next

theorem α_pos : 0 < A.α := A.angles.first_pos
theorem α_le : A.α ≤ 1 := A.angles.first_le
theorem δ_pos : 0 < A.δ := A.angles.next_pos
theorem δ_le : A.δ ≤ 1 := A.angles.next_le
def corners (h : ℝ) := A.sites.erase h
def inside := A.sites.erase A.tip

end Chain

/-- A real scalar entry in partial fractions. Use the outward coordinate
X = h-w on the left, X = w on the right. The near poles are at i, the
opposite poles at h-j. Regular parts at finite poles omit the singular
term, as implemented by division in the real field. -/
structure Entry where
  slope : ℝ
  base : ℝ
  extra : ℝ
  near : ℝ → ℝ
  far : ℝ → ℝ

def Entry.eval (u : Entry) (s t : Finset ℝ) (h X : ℝ) :=
  u.slope*X+u.base+
    (∑ i ∈ s, u.near i/(X-i)) + (∑ j ∈ t, u.far j/(X-(h-j))) + u.extra/(X*(X-h))

namespace Chain
open Test

variable (A : Chain)

def own (P : Test) (i : ℝ) := P.t*A.time i + P.f*A.free i + P.a*A.axis i

def opp (h : ℝ) (P : Test) (i : ℝ) :=
  P.t*(if i=h then A.jump else 0) + P.f*A.oppFree i + P.a*A.oppAxis i

def puncture (P : Test) := P.t*A.lead.t + P.f*A.lead.f + P.a*A.lead.a

/-- When h = 0 the central endpoints coincide. Their two signed
slots encode a double pole with leading term u uᵀ and simple term
u vᵀ + v uᵀ, using the factors v+u/2 and v-u/2. For h > 0 the
two terms are separate simple poles. -/
def central (h : ℝ) (B : Chain) : Prop :=
  A.lead = if h = 0 then
    ⟨A.time h-B.jump, A.free h-B.oppFree h, A.axis h-B.oppAxis h⟩ else ⟨0,0,0⟩

/-- Signed pole expansion of an exterior matrix, tested on two columns.
In the outward coordinate the negative slot is the opposite end
of the horizon. The affine part is fixed up to one angular constant. -/
def entry (h : ℝ) (B : Chain) (P Q : Test) : Entry where
  slope := -(P.f*Q.f)
  base := P.t*Q.t + A.offset*(P.f*Q.f)
  extra := A.puncture P*A.puncture Q
  near i := A.own P i*A.own Q i
  far j := (if j=h then -1 else 1)*B.opp h P j*B.opp h Q j

def form (h : ℝ) (B : Chain) (P Q : Test) :=
  (A.entry h B P Q).eval A.sites B.sites h

/-- The two constant rows of the outer junction matrix in the case
of a left corner. The local ordering gives the same rows on the right. -/
def rowT : Test := ⟨-1,0,A.p⟩
def rowF : Test := ⟨0,-1,A.f⟩

/-- Matrix of the signed rational form in the local order. -/
def matrix (h : ℝ) (B : Chain) (X : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let m := fun P Q => A.form h B P Q X
  !![m clock clock, m clock Test.free, m clock Test.axis;
     m clock Test.free, m Test.free Test.free, m Test.free Test.axis;
     m clock Test.axis, m Test.free Test.axis, m Test.axis Test.axis]

/-- Spectral boundary data at one infinite axis. The finite time
entry is evaluated by omitting its zero-residue term. At an outer
corner the two regular rows have the values of minus the surviving
metric. The last limit reads the angle on the neighbouring finite axis. -/
structure Boundary (h : ℝ) (B : Chain) (jFree jAxis : ℝ) : Prop where
  pole : A.central h B
  tip_mem : A.tip ∈ A.sites
  horizon_mem : h ∈ A.sites
  bounds : ∀ i ∈ A.sites, h ≤ i ∧ i ≤ A.tip
  positive : ∀ i ∈ A.corners h, 0 < A.lapse i
  lapse : ∀ i ∈ A.corners h,
    B.form h A clock clock (h-i) = 1/A.lapse i^2
  time : h < A.tip → Tendsto (A.form h B A.rowT A.rowT) (𝓝[≠] A.tip) (𝓝 (A.r^2))
  mixed : h < A.tip → Tendsto (A.form h B A.rowT A.rowF) (𝓝[≠] A.tip) (𝓝 0)
  angle : h < A.tip → Tendsto (A.form h B A.rowF A.rowF) (𝓝[≠] A.tip) (𝓝 0)
  period : h < A.tip → Tendsto (fun X => (X-A.tip)*A.form h B Test.axis Test.axis X)
    (𝓝[≠] A.tip) (𝓝 (1/(A.α*A.r)))
  mass : Tendsto (fun X => X*(A.form h B clock clock X-1)) atTop (𝓝 (-1))
  spin_free : Tendsto (fun X => X*A.form h B clock Test.free X) atTop (𝓝 jFree)
  spin_axis : Tendsto (fun X => X^2*A.form h B clock Test.axis X) atTop (𝓝 jAxis)
  axis : Tendsto (fun X => X*A.form h B Test.axis Test.axis X) atTop (𝓝 1)

end Chain

/-- If there are any corners, orient the diagram with an outer corner
on the left. With corners on both sides, put the larger lapse there. The rod
immediately inside that corner has primitive direction (1,n) by unimodularity. -/
structure Exterior where
  h : ℝ
  A : Chain
  B : Chain
  n : ℤ

namespace Exterior
open Test

variable (e : Exterior)

abbrev inverseFrame := toInverse

/-- Vacuum monodromy equations away from the finite set of poles.
For determinant −1 the inverse is the negative adjugate. -/
def paired (X : ℝ) : Prop :=
  let F := e.A.matrix e.h e.B X
  let G := e.B.matrix e.h e.A (e.h-X)
  F.det = -1 ∧ inverseFrame G = -F.adjugate

/-- Asymptotic conditions in the two angular orders and the exact
matrix relation in a common spectral coordinate. -/
structure Source (J₁ J₂ : ℝ) : Prop where
  length : 0 ≤ e.h
  left : e.A.Boundary e.h e.B J₁ J₂
  right : e.B.Boundary e.h e.A J₂ (-J₁)
  orientation : e.h < e.B.tip → e.h < e.A.tip ∧ e.B.r ≤ e.A.r
  matrices : ∀ X, X ∉ e.A.sites → e.h-X ∉ e.B.sites → e.paired X

/-- Contraction with the adjacent primitive vector (1,n) after the
outer transfer at L. The signed coordinate w-L is A.tip-X. -/
def neighbour (X : ℝ) : ℝ :=
  let v := angular (-1) (e.A.f+e.n*(e.A.tip-X))
  e.A.form e.h e.B v v X

/-- Relative angle tests at the two ends of the first finite axis.
The second test applies only when that endpoint is also a corner. -/
structure Balance : Prop where
  first : Tendsto (fun X => e.neighbour X/(e.A.tip-X)) (𝓝[≠] e.A.tip) (𝓝 (e.A.α/e.A.r))
  next : ∀ t ∈ e.A.inside, (∀ i ∈ e.A.inside, i ≤ t) → e.h < t →
    Tendsto (fun X => (X-t)*e.neighbour X) (𝓝[≠] t) (𝓝 (e.A.α*(e.A.tip-t)^2/(e.A.δ*e.A.lapse t)))

end Exterior

abbrev Chain.lattice (A : Chain) := A.toSide.lattice

def Exterior.rods (e : Exterior) : Rods := ⟨e.h,e.A.toSide,e.B.toSide,e.n⟩

def Exterior.Admissible (e : Exterior) : Prop :=
  e.A.lattice (0,1) ∧ e.B.lattice (1,0) ∧
  (∀ t ∈ e.A.inside, (∀ i ∈ e.A.inside, i ≤ t) → (e.A.rod t).2 = e.n) ∧
  (∃ J₁ J₂, e.Source J₁ J₂) ∧ (e.h < e.A.tip → e.Balance)

/-- Both complete rod lists and the absolute horizon determinant. -/
def Exterior.diagram (e : Exterior) :=
  ((e.A.sites.sort (· ≥ ·)).map e.A.rod, e.B.sites.sort.map e.B.rod,
    index (e.A.rod e.h) (e.B.rod e.h))

end TruthMines.Results.VacuumLens
