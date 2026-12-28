module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import TruthMines.Results.VacuumLens.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Block

/-!
# The five-dimensional vacuum Einstein equation in a Weyl chart
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens

open TruthMines.Core.Geometry.Lorentzian

/-- Both Weyl coordinates are doubled in arbitrary units.
The entries are (2ρ, 2z), and the Gram indices are (time, φ₁, φ₂). -/
abbrev Plane := ℝ × ℝ

abbrev Vec := Fin 3 → ℝ

/-- The differential with specified partial derivatives in the two Weyl coordinates. -/
def jet (Y X : Mat) : Plane →L[ℝ] Mat :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Y + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X

/-- Killing Gram field and the right logarithmic currents
U = ρ g_ρ g⁻¹, V = ρ g_z g⁻¹. The four derivative fields refer to doubled coordinates. -/
structure Weyl where
  g : Plane → Mat
  U : Plane → Mat
  V : Plane → Mat
  Uy : Plane → Mat
  Ux : Plane → Mat
  Vy : Plane → Mat
  Vx : Plane → Mat

def smoothPoint (S : Finset ℝ) (q : Plane) : Prop :=
  0 ≤ q.1 ∧ (q.1 = 0 → q.2 ∉ S)

/-- Base first, then the three symmetry coordinates. -/
abbrev Slot := Fin 2 ⊕ Fin 3

def dir (a : Fin 2) : Plane := ![(1,0),(0,1)] a

/-- Coordinate derivatives of invariant scalar functions. Their derivatives
along the stationary and both axial directions vanish identically. -/
def rate : Slot → (Plane → ℝ) → Plane → ℝ
  | .inl a, f, p => fderiv ℝ f p (dir a)
  | .inr _, _, _ => 0

/-- The full circular metric A(dy²+dx²) + gᵢⱼ dφⁱ dφʲ, with φ⁰ = time. -/
def Weyl.metric (w : Weyl) (A : Plane → ℝ) (p : Plane) : Matrix Slot Slot ℝ :=
  Matrix.fromBlocks (A p • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 (w.g p)

/-- Ricci in the five-dimensional chart, with indices covariant. -/
def Weyl.ricci (w : Weyl) (A : Plane → ℝ) :=
  Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (w.metric A)))

/-- The area coordinate, first metric derivatives, and differentiable
right currents. Extensions in the transverse variable at open rods
are allowed. There is no differentiability condition at a turning point. -/
structure Weyl.Chart (w : Weyl) (S : Finset ℝ) : Prop where
  symmetry : ∀ q, 0 ≤ q.1 → (w.g q)ᵀ = w.g q
  area : ∀ q, 0 < q.1 → (w.g q).det = -q.1^2/4
  gram : ∀ q, 0 < q.1 → HasFDerivAt w.g
    (jet (q.1⁻¹ • (w.U q * w.g q)) (q.1⁻¹ • (w.V q * w.g q))) q
  Ujet : ∀ q, smoothPoint S q → HasFDerivAt w.U (jet (w.Uy q) (w.Ux q)) q
  Vjet : ∀ q, smoothPoint S q → HasFDerivAt w.V (jet (w.Vy q) (w.Vx q)) q
  regular : ∀ q, smoothPoint S q → ContinuousAt w.Uy q ∧ ContinuousAt w.Ux q ∧
    ContinuousAt w.Vy q ∧ ContinuousAt w.Vx q

/-- Vacuum in canonical coordinates. All 25 components of the Ricci
tensor vanish. Neither a reduced equation nor a Lax pair is assumed. -/
structure Weyl.Vacuum (w : Weyl) (S : Finset ℝ) : Prop extends w.Chart S where
  einstein : ∃ A : Plane → ℝ, ∀ p, 0 < p.1 →
    0 < A p ∧ ContDiffAt ℝ 2 A p ∧ ∀ i j : Slot, w.ricci A p i j = 0

/-- Polar radius, cosine and sine about an axis point. -/
def rad (i : ℝ) (p : Plane) := Real.sqrt (p.1^2+(p.2-i)^2)
def cs (i : ℝ) (p : Plane) := (p.2-i)/rad i p
def sn (i : ℝ) (p : Plane) := p.1/rad i p

/-- The only possible unbounded term of the physical currents
at a puncture is in the time column of the corotating frame.
In the stationary frame its row factor is the horizon generator.
K is an arbitrary continuous angular profile. For a segment take K=0. -/
structure Weyl.PolarBounds (w : Weyl) (n : Vec) (K : ℝ → Vec) : Prop where
  regular : Continuous K
  transverse : ∀ t, n ⬝ᵥ K t = 0
  bounded : ∀ C : ℝ, ∃ M : ℝ, ∀ p, 0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C →
    let P := Matrix.vecMulVec (K (cs 0 p)) n
    ‖w.U p - (2 * p.1^2 / rad 0 p^3) • P‖ ≤ M ∧
    ‖w.V p - (2 * p.2*p.1 / rad 0 p^3) • P‖ ≤ M

end

end TruthMines.Results.WeylBlackLens
