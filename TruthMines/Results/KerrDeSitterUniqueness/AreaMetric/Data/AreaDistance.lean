module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Data.AreaGeometry
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

/-! # Intrinsic area distances with the axes collapsed

Lengths are taken in the closed orbit rectangle, not in the background
Euclidean metric. The signed smooth axial radius is allowed to vanish;
the length density is the absolute value of its continuous extension.
The extended nonnegative infimum assigns infinity to an unreachable set.
-/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

def areaSpeed (μ : ℝ) (F : Fields) (p v : OrbitPlane) : ℝ :=
  |completionDensity F p| * Real.sqrt ((μ*v.1)^2+v.2^2)

def areaArcLength (μ : ℝ) (F : Fields) (γ : ℝ→OrbitPlane) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (areaSpeed μ F (γ t) (deriv γ t))

/-- Finite chains of genuine smooth arcs, traversable in either orientation.
Using C¹ arcs with extensions on the endpoints avoids any endpoint derivative
convention. Concatenation itself need not be differentiable at the seams. -/
inductive HasAreaChain (μ : ℝ) (F : Fields) (D : Set OrbitPlane) :
    OrbitPlane → OrbitPlane → ℝ≥0∞ → Prop where
  | stationary {p} (hp : p∈D) : HasAreaChain μ F D p p 0
  | arc (γ : ℝ→OrbitPlane) (h : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
      (hD : MapsTo γ (Icc 0 1) D) :
      HasAreaChain μ F D (γ 0) (γ 1) (areaArcLength μ F γ)
  | reverse {p q l} (h : HasAreaChain μ F D p q l) : HasAreaChain μ F D q p l
  | join {p q r l m} (h : HasAreaChain μ F D p q l) (h' : HasAreaChain μ F D q r m) :
      HasAreaChain μ F D p r (l+m)

def areaDistance (μ : ℝ) (F : Fields) (D : Set OrbitPlane) (p q : OrbitPlane) : ℝ≥0∞ :=
  ⨅ l : {l : ℝ≥0∞ // HasAreaChain μ F D p q l}, l.val

def areaDistanceTo (μ : ℝ) (F : Fields) (D : Set OrbitPlane) (p : OrbitPlane)
    (S : Set OrbitPlane) : ℝ≥0∞ := ⨅ q : S, areaDistance μ F D p q.val

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
