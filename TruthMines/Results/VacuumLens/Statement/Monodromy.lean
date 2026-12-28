module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerScale
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Exterior pole coordinates for one connected vacuum horizon

The conventions are those of Lucietti–Tomlinson, arXiv:2008.12761v2,
(98), (116)–(131), (202)–(204). Translate the horizon to [0,h] in w=2k,
and set 8M/(3π)=1. A left endpoint at w=h−i has distance i to the right
end of the horizon. A right endpoint at w=j has distance j to the left end.
At a degenerate horizon the two endpoints coalesce at h=0. The
puncture convention is that of Figueras–Lucietti (arXiv:0906.5565v4)
and Armas (arXiv:2612.22142v1, §S7.1). We use necessary equations only.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.VacuumLens

open Finset Filter Topology
open scoped Matrix

/-- Test column in local order (time, free angle, collapsing angle).
The two infinite axes have opposite angular order. -/
structure Test where
  t : ℝ
  f : ℝ
  a : ℝ

namespace Test

def clock : Test := ⟨1,0,0⟩
def free : Test := ⟨0,1,0⟩
def axis : Test := ⟨0,0,1⟩
def angular (a b : ℝ) : Test := ⟨0,a,b⟩

end Test

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- A bilinear test in an end's local frame. -/
def test (F : Mat) (P Q : Test) : ℝ :=
  P.t*(Q.t*F 0 0 + Q.f*F 0 1 + Q.a*F 0 2) +
  P.f*(Q.t*F 1 0 + Q.f*F 1 1 + Q.a*F 1 2) +
  P.a*(Q.t*F 2 0 + Q.f*F 2 1 + Q.a*F 2 2)

/-- A chain of axes, including the site at the horizon. The lapse is
the positive square root of minus the stationary norm at an axis junction.
The outer Ernst potentials at the first such junction are p, f. -/
structure Side where
  sites : Finset ℝ
  rod : ℝ → ℤ × ℤ
  tip : ℝ
  lapse : ℝ → ℝ
  p : ℝ
  f : ℝ
  offset : ℝ

/-- Each site uses the outward spectral coordinate. The pole sets
of the two ends are exchanged by X ↦ h-X. -/
def Side.poles (A : Side) (h : ℝ) (B : Side) : Finset ℝ :=
  A.sites ∪ B.sites.image (fun i => h-i)

/-- Multiplying by the endpoint divisor clears all finite denominators.
Only the puncture gets multiplicity two, at zero when h = 0. -/
def Clears (S : Finset ℝ) (h : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ x ∉ S,
    (if h = 0 then x else 1) * (∏ i ∈ S, (x-i)) * f x = p.eval x

/-- At a simple pole the sign is positive except at the opposite
horizon endpoint. At a puncture the leading coefficient is positive.
Only the trace is tested. -/
def poleSign (h a : ℝ) (F : ℝ → Mat) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Tendsto (fun x => (if a = 0 then (if h = 0 then x^2 else -x) else x-a) *
      (F x).trace) (𝓝[≠] a) (𝓝 c)

/-- The affine part read off from the asymptotically flat end. -/
def affine (offset x : ℝ) : Mat := !![1,0,0; 0,offset-x,0; 0,0,0]

/-- Axis data in one of the two outward frames. The simple and double
pole coefficients are unrestricted apart from the trace signs. The
last four conditions use the constant rows of the junction matrix
and the period of the collapsing generator (LT (28)–(30)).
The optional parameter α is the angle on the first finite
axis in units of 2π. The original claim uses α = 1. -/
structure EndData (A : Side) (h : ℝ) (B : Side)
    (F G : ℝ → Mat) (jFree jAxis : ℝ) (α : ℝ := 1) : Prop where
  tip_mem : A.tip ∈ A.sites
  horizon_mem : h ∈ A.sites
  bounds : ∀ i ∈ A.sites, h ≤ i ∧ i ≤ A.tip
  positive : ∀ i ∈ A.sites.erase h, 0 < A.lapse i
  symmetric : ∀ x ∉ A.poles h B, (F x)ᵀ = F x
  rational : ∀ i j, Clears (A.poles h B) h (fun x => F x i j)
  signs : ∀ a ∈ A.poles h B, poleSign h a F
  infinity : ∀ i j, Tendsto (fun x => F x i j - affine A.offset x i j) atTop (𝓝 0)
  mass : Tendsto (fun x => x*(F x 0 0 - 1)) atTop (𝓝 (-1))
  spin_free : Tendsto (fun x => x*F x 0 1) atTop (𝓝 jFree)
  spin_axis : Tendsto (fun x => x^2*F x 0 2) atTop (𝓝 jAxis)
  axis : Tendsto (fun x => x*F x 2 2) atTop (𝓝 1)
  lapse : ∀ i ∈ A.sites.erase h,
    Tendsto (fun x => G (h-x) 0 0) (𝓝[≠] i) (𝓝 (1/A.lapse i^2))
  time : h < A.tip → Tendsto (fun x => test (F x) ⟨-1,0,A.p⟩ ⟨-1,0,A.p⟩)
    (𝓝[≠] A.tip) (𝓝 (A.lapse A.tip ^ 2))
  mixed : h < A.tip → Tendsto (fun x => test (F x) ⟨-1,0,A.p⟩ ⟨0,-1,A.f⟩)
    (𝓝[≠] A.tip) (𝓝 0)
  angle : h < A.tip → Tendsto (fun x => test (F x) ⟨0,-1,A.f⟩ ⟨0,-1,A.f⟩)
    (𝓝[≠] A.tip) (𝓝 0)
  period : h < A.tip → Tendsto (fun x => (x-A.tip)*F x 2 2)
    (𝓝[≠] A.tip) (𝓝 (1/(α*A.lapse A.tip)))

/-- Swap the two angular positions and conjugate by diag(-1,1,-1).
This puts the matrix of the right end in the inverse frame of the left. -/
def toInverse (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![G 0 0, -G 0 2, G 0 1; -G 2 0, G 2 2, -G 2 1; G 1 0, -G 1 2, G 1 1]

/-- Orient with a corner on the left whenever there is one. The
primitive rod immediately inside that corner is (1,n) by unimodularity. -/
structure Rods where
  h : ℝ
  A : Side
  B : Side
  n : ℤ

namespace Rods
variable (e : Rods)

/-- The two end matrices are paired in the same spectral coordinate.
For determinant −1 the inverse is the negative adjugate. -/
structure System (F G : ℝ → Mat) (J₁ J₂ : ℝ) (α : ℝ := 1) (γ : ℝ := 1) : Prop where
  length : 0 ≤ e.h
  left : EndData e.A e.h e.B F G J₁ J₂ α
  right : EndData e.B e.h e.A G F J₂ (-J₁) γ
  orientation : e.h < e.B.tip → e.h < e.A.tip ∧ e.B.lapse e.B.tip ≤ e.A.lapse e.A.tip
  matrices : ∀ x ∉ e.A.poles e.h e.B, (F x).det = -1 ∧
    toInverse (G (e.h-x)) = -(F x).adjugate

/-- Scalar obtained by applying the outer transfer to the primitive
generator (1,n). The signed coordinate w-L is A.tip-x. -/
def neighbour (F : ℝ → Mat) (x : ℝ) : ℝ :=
  let v := Test.angular (-1) (e.A.f + e.n*(e.A.tip-x))
  test (F x) v v

/-- Elementary flatness at the two ends of the first finite axis.
The second test applies only when that endpoint is also a corner.
The defaults prescribe smooth axes. In the conical variant α and β
are the first and second angle fractions from this end. -/
structure Balance (F : ℝ → Mat) (α : ℝ := 1) (β : ℝ := 1) : Prop where
  first : Tendsto (fun x => e.neighbour F x/(e.A.tip-x))
    (𝓝[≠] e.A.tip) (𝓝 (α/e.A.lapse e.A.tip))
  next : ∀ t ∈ e.A.sites.erase e.A.tip, (∀ i ∈ e.A.sites.erase e.A.tip, i ≤ t) → e.h < t →
    Tendsto (fun x => (x-t)*e.neighbour F x) (𝓝[≠] t) (𝓝 (α*(e.A.tip-t)^2/(β*e.A.lapse t)))

end Rods

end TruthMines.Results.VacuumLens
