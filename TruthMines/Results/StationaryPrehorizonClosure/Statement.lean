module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.Statement

/-! # Relative closedness of local Killing prehorizons

Use an arbitrary stationary chart with coordinates (t,x,y,z) in which
the Killing field is ∂t. At a null point one of g₀₁, g₀₂, g₀₃ is
nonzero by nondegeneracy. Label and orient that coordinate as z so
that g₀₃ > 0 there. A local null hypersurface tangent to ∂t then has
a spatial section given by a graph z = h(x,y). The three equations
below say that ∂t is null and normal to both graph tangents.
The Lorentzian signature, Ricci tensor and Killing equation use the
existing four-dimensional vacuum vocabulary only. There is no exterior,
nontrapping, additional symmetry or horizon boundary-data assumption.
-/

@[expose] public section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-- The stationary vector in adapted coordinates. -/
def timeField : VecField4 := fun _ => basisVec4 0

/-- The planar projection at fixed stationary time. -/
def xy (p : Vec4) : ℝ × ℝ := (p 1, p 2)

/-- Embed a graph of transverse coordinate z in the slice through p. -/
def graph (p : Vec4) (h : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : Vec4 :=
  mkVec4 (p 0) a.1 a.2 (h a)

/-- A germ of a local stationary Killing prehorizon. Its time saturation
is implicit because the metric coefficients are independent of t locally. -/
def PrehorizonAt (g : Sym2Field4) (U : Set Vec4) (p : Vec4) : Prop :=
  ∃ h : ℝ × ℝ → ℝ, h (xy p) = p 3 ∧
    ∀ᶠ a in 𝓝 (xy p), ContDiffAt ℝ ∞ h a ∧ graph p h a ∈ U ∧
      g (graph p h a) 0 0 = 0 ∧
      g (graph p h a) 0 1 + g (graph p h a) 0 3 * fderiv ℝ h a (1, 0) = 0 ∧
      g (graph p h a) 0 2 + g (graph p h a) 0 3 * fderiv ℝ h a (0, 1) = 0

/-- The union of local prehorizon germs is relatively closed in every
stationary vacuum chart where z is transverse. Surface gravity may vanish
or vary along the approximating family. -/
def Claim.local_prehorizon_closed : Prop :=
  ∀ (g : Sym2Field4) (U : Set Vec4), SatisfiesEinsteinVacuum4 g U →
    IsKillingField4 timeField g U →
    ∀ p ∈ U, 0 < g p 0 3 → p ∈ closure {q | PrehorizonAt g U q} →
      PrehorizonAt g U p

end TruthMines.Results.StationaryPrehorizonClosure
