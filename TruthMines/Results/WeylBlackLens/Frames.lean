module

public import TruthMines.Results.WeylBlackLens.Statement.Boundary

/-!
# Half arcs and frames at the two ends
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace End

def other : End → End
  | left => right
  | right => left

def far : End → Filter ℝ
  | left => atBot
  | right => atTop

/-- In the chosen basis the left axis kills the second rotation. -/
def index : End → Fin 3
  | left => 2
  | right => 1

def unit (d : End) : Vec := Pi.single d.index 1
def axis (d : End) : Mat := vecMulVec d.unit d.unit
def free (d : End) : Mat := d.other.axis

end End

def Weyl.AxisBound (w : Weyl) : Prop :=
  ∀ C : ℝ, ∃ M : ℝ, ∀ x : ℝ, |x| ≤ C → ‖w.U (0,x)‖ ≤ M

theorem Weyl.PolarBounds.axisBound {w : Weyl} {K : ℝ → Vec} {n : Vec}
    (h : w.PolarBounds n K) : w.AxisBound := by
  intro C
  obtain ⟨M,hM⟩ := h.bounded |C|
  refine ⟨M,fun x hx => ?_⟩
  simpa using! (hM (0,x) le_rfl (abs_nonneg C) (hx.trans (le_abs_self _))).1

/-- The stereographic coordinate on either half of a semicircle.
Its speed vanishes at the axis. -/
def halfTan (s : ℝ) := (1-s)^2

/-- Half arcs of doubled radius r about the regular boundary point k.
The left sign is −1 and the right sign is +1. The equator is at s = 0. -/
def arc (k σ r s : ℝ) : Plane :=
  (2*r*halfTan s/(1+(halfTan s)^2),
    k + σ*r*(1-(halfTan s)^2)/(1+(halfTan s)^2))

/-- Scale a distinguished one-dimensional direction, with projection P. -/
def dilate (P : Mat) (d : ℝ) : Mat := 1 + (d-1) • P

def scaled (P : Mat) (r : ℝ) (M : Mat) : Mat :=
  dilate P r⁻¹ * M * dilate P r

/-- Uniform leading currents on a half arc in a frame with one rescaled row.
In this definition the two separate currents are tested before taking
any linear combinations of them. -/
def Weyl.leading (w : Weyl) (k σ : ℝ) (l : Filter ℝ) (P : Mat)
    (U₀ V₀ : ℝ → Mat) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1,
    Tendsto (fun q : Plane => scaled P q.1 (w.U (arc k σ q.1 q.2)))
      (l ×ˢ 𝓝[Icc 0 1] s) (𝓝 (U₀ (halfTan s))) ∧
    Tendsto (fun q : Plane => scaled P q.1 (w.V (arc k σ q.1 q.2)))
      (l ×ˢ 𝓝[Icc 0 1] s) (𝓝 (V₀ (halfTan s)))

/-! ## Bounds used by the corrected transport -/

section

/-- The leading angular primitive of half the dual current at an extremal end.
For an ordinary horizon all four fields are zero. -/
structure Collar where
  W : Plane → Mat
  Wy : Plane → Mat
  Wx : Plane → Mat
  difference : Mat

/-- The nilpotent part in the corotating time column is the only
allowed singular current. Its primitive has constant axis traces.
Only bounds on fields in physical coordinates occur here. -/
structure Collar.Regular (m : Collar) (w : Weyl) : Prop where
  axisBound : w.AxisBound
  form : ∃ a n : Vec, n ⬝ᵥ a = 0 ∧ m.difference = Matrix.vecMulVec a n
  axis : ∀ x : ℝ, m.W (0,x) = if 0 < x then m.difference else 0
  square : ∀ q, 0 ≤ q.1 → m.W q * m.W q = 0
  cont : ∀ q, 0 ≤ q.1 → q ≠ (0,0) → ContinuousAt m.W q
  interior : ∀ q, 0 < q.1 → HasFDerivAt m.W (jet (m.Wy q) (m.Wx q)) q ∧
    ContinuousAt m.Wy q ∧ ContinuousAt m.Wx q ∧
    m.Wy q * m.W q = 0 ∧ m.Wx q * m.W q = 0
  bounded : ∀ C : ℝ, ∃ M : ℝ, ∀ q, 0 ≤ q.1 → q.1 ≤ C → |q.2| ≤ C →
    ‖m.W q‖ ≤ M ∧ ‖w.U q - (2:ℝ) • m.Wx q‖ ≤ M ∧ ‖w.V q + (2:ℝ) • m.Wy q‖ ≤ M ∧
    ‖q.1 • m.Wx q‖ ≤ M ∧ ‖q.2 • m.Wy q‖ ≤ M

end

/-! ## Regular boundary charts constructed from the exterior fields -/

/-- Rod frame in the fixed Killing basis. The Killing generator n is
in the kernel of the Gram matrix. The covector c is dual to n in
an adapted frame. The column b collects the two Ernst potentials
(or horizon twists) and the constant 1 in this frame. The quantity
scale is the leading coefficient of the norm of n divided by ρ². -/
structure Rod where
  n : Vec
  c : Vec
  b : ℝ → Vec
  db : ℝ → Vec
  scale : ℝ → ℝ

def Rod.proj (j : Rod) : Mat := vecMulVec j.c j.n

def Rod.frame (j : Rod) (x : ℝ) : Prop :=
  j.n ⬝ᵥ j.c = 1 ∧ j.n ⬝ᵥ j.b x = 1

/-- The metric and scaled currents at an open rod. These are the
regular even expansion transverse to the rod and the defining
first derivative of the potentials in doubled height. -/
structure Rod.Regular (j : Rod) (w : Weyl) (x : ℝ) : Prop where
  dual : j.frame x
  ker : w.g (0,x) *ᵥ j.n = 0
  potential : HasDerivAt j.b (j.db x) x
  twist : w.U (0,x) = (2:ℝ) • vecMulVec (j.c - j.db x) j.n
  transverse : Tendsto (fun r => dilate j.proj r⁻¹ * w.g (r,x) * (dilate j.proj r⁻¹)ᵀ)
    (𝓝[>] 0) (𝓝 (w.g (0,x) + (j.scale x / 4) • vecMulVec j.c j.c))
  currents : ∀ d : End, w.leading x d.sign (𝓝[>] 0) j.proj
    (fun _ => (2:ℝ) • j.proj) (fun _ => 0)

/-- A chart on the complement of finitely many endpoints together
with its one-sided charts. All three are in the same Killing basis. -/
structure Line where
  atRod : ℝ → Rod
  beside : End → ℝ → Rod
  outer : End → Rod
  collar : Collar
  angles : End → Angles

/-- Local field data and endpoint matching. No transfer matrices or
meromorphic data are part of the geometric inputs. -/
structure Line.Raw (c : Line) (w : Weyl) (S : Finset ℝ) : Prop where
  vac : w.Vacuum S
  origin : 0 ∈ S
  control : c.collar.Regular w
  flat : w.Asymptotic
  rod : ∀ x ∉ S, (c.atRod x).Regular w x
  constant : ∀ x ∉ S, ∀ᶠ z in 𝓝 x, c.atRod z = c.atRod x
  side : ∀ d i, i ∈ S → ∀ᶠ z in End.germ d i, c.atRod z = c.beside d i
  junction : ∀ d i, i ∈ S → (c.beside d i).frame i ∧ ContinuousAt (c.beside d i).b i
  endRod : ∀ d, ∀ᶠ z in End.far d, c.atRod z = c.outer d
  endFrame : ∀ d, (c.outer d).n = End.unit d ∧ (c.outer d).c = End.unit d

def Line.atEnd (c : Line) (k : ℝ) (d : End) (r : ℝ) :=
  (c.outer d).b (k+d.sign*r)

/-- Only the difference of the two angular primitives occurs. -/
structure Line.Drift (c : Line) (k p q f : ℝ) : Prop where
  left : Tendsto (fun r => c.atEnd k .left r 0) atTop (𝓝 p)
  right : Tendsto (fun r => c.atEnd k .right r 0) atTop (𝓝 q)
  angle : Tendsto (fun r => c.atEnd k .left r 1 - c.atEnd k .right r 2) atTop (𝓝 f)

structure Line.Regular (c : Line) (w : Weyl) (S : Finset ℝ) : Prop extends c.Raw w S where
  gauge : ∀ k, c.Drift k 0 0 0

end

end TruthMines.Results.WeylBlackLens
