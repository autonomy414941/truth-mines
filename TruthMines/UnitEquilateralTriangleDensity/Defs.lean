import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Unit-Equilateral-Triangle-Avoiding Sets and Upper Banach Density

Formalizes the definitions underlying Optimization Constant `C₁₀₀`: the supremum of the upper
Banach density `d*(E)` over all Lebesgue-measurable subsets `E ⊆ ℝ²` containing no three points
at pairwise Euclidean distance `1`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

open MeasureTheory

/-- The Euclidean plane `ℝ²` equipped with its standard `L²` metric and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y) ∈ Plane = ℝ²`. -/
def mkPlane (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

/-- Three points in `ℝ²` form a unit equilateral triangle when all three pairwise Euclidean
distances equal `1`. -/
def IsUnitEquilateralTriangle (x y z : Plane) : Prop :=
  dist x y = 1 ∧ dist y z = 1 ∧ dist z x = 1

/-- A subset `E ⊆ ℝ²` avoids unit equilateral triangles if no three points of `E` form a unit
equilateral triangle. -/
def AvoidsUnitEquilateralTriangle (E : Set Plane) : Prop :=
  ∀ ⦃x y z : Plane⦄, x ∈ E → y ∈ E → z ∈ E → ¬ IsUnitEquilateralTriangle x y z

/-- Axis-aligned closed square `u + [0, L]²` in `ℝ²` with lower-left corner `u` and side `L`. -/
def squareAt (u : Plane) (L : ℝ) : Set Plane :=
  {p : Plane | ∀ i : Fin 2, u i ≤ p i ∧ p i ≤ u i + L}

/-- Relative Lebesgue area `|E ∩ (u + [0, L]²)| / L²` of `E` inside `squareAt u L`. -/
noncomputable def squareDensityAt (E : Set Plane) (u : Plane) (L : ℝ) : ℝ :=
  (volume (E ∩ squareAt u L)).toReal / (L ^ 2)

/-- Upper Banach density `d*(E) = limsup_{L → ∞} sup_{u ∈ ℝ²} |E ∩ (u + [0, L]²)| / L²`. -/
noncomputable def upperBanachDensity (E : Set Plane) : ℝ :=
  Filter.limsup (fun L : ℝ => ⨆ u : Plane, squareDensityAt E u L) Filter.atTop

/-- Optimization Constant `C₁₀₀`: the supremum of `upperBanachDensity E` over all
Lebesgue-measurable subsets `E ⊆ ℝ²` avoiding unit equilateral triangles. -/
noncomputable def unitEquilateralSupremeDensity : ℝ :=
  sSup {d : ℝ | ∃ E : Set Plane,
    MeasurableSet E ∧ AvoidsUnitEquilateralTriangle E ∧ d = upperBanachDensity E}

theorem avoidsUnitEquilateralTriangle_mono {E F : Set Plane} (hsub : E ⊆ F)
    (hF : AvoidsUnitEquilateralTriangle F) : AvoidsUnitEquilateralTriangle E :=
  fun _ _ _ hx hy hz => hF (hsub hx) (hsub hy) (hsub hz)

theorem isUnitEquilateralTriangle_perm₁₂ {x y z : Plane}
    (h : IsUnitEquilateralTriangle x y z) : IsUnitEquilateralTriangle y x z :=
  ⟨by rw [dist_comm]; exact h.1, by rw [dist_comm]; exact h.2.2, by rw [dist_comm]; exact h.2.1⟩

theorem isUnitEquilateralTriangle_perm₂₃ {x y z : Plane}
    (h : IsUnitEquilateralTriangle x y z) : IsUnitEquilateralTriangle x z y :=
  ⟨by rw [dist_comm]; exact h.2.2, by rw [dist_comm]; exact h.2.1, by rw [dist_comm]; exact h.1⟩

end TruthMines.UnitEquilateralTriangleDensity
