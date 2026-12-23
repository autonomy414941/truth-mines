module

public import TruthMines.VacuumTrappedSurfaces.AbstractInitialData
public import TruthMines.VacuumTrappedSurfaces.SpacetimeProductAtlas
public import TruthMines.VacuumTrappedSurfaces.CommonCauchyDevelopment

/-!
# Smooth vacuum development from an entire abstract set of initial data

The closed zero section belongs to the ordinary product of time with the
given three-manifold, with its usual topology and genuine four-dimensional
atlas. The formulation uses exactly the same tangent, Ricci and Cauchy
types as the common-development theorem. Maximality is a separate result.
-/
@[expose] public section
noncomputable section
open Set Bundle
open scoped Topology Manifold ContDiff
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable (S : Type*) [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]

/-- The existence clause of the smooth vacuum Cauchy-development theorem.
No spacetime, uniform lifespan, or local solutions are supplied as inputs. -/
def WholeInitialDataVacuumCauchyGoal : Prop :=
  ∀ (h : PseudoRiemannianMetric I₃ S)
    (k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ),
    SmoothVacuumData h k →
    ∃ (U : TopologicalSpace.Opens (ℝ × S)) (G : LorentzianMetric I₄ U)
      (m : SpacelikeMarking G Vec3 S) (T : TimeOrientation G),
      IsConnected (U : Set (ℝ × S)) ∧ (∀ s, (m.map s).val = ((0:ℝ),s)) ∧
      G.IsVacuum ∧ (∀ s, G.form (m.map s) (T.field (m.map s)) (m.normal s) < 0) ∧
      (∀ s (v w : TangentSpace I₃ s), G.sliceFlat I₃ m.map s v w = h.form s v w) ∧
      m.HasSecondForm k ∧ T.IsCauchyOn (range m.map) univ

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
