module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AreaHessian
import Mathlib.Tactic

/-! # Curvature of the area metric with its actual circular density -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Manifold Topology ContDiff Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

/-- Components of j = V⁻² dY, in the actual orbit coordinates. -/
def rotationComponent (F : Fields) (p : OrbitPlane) (i : OrbitSlot) := orbitD i F.twist p/(F.axial p)^2

/-- Flat conformal norm squared of the rotation one-form V⁻² dY. -/
private def rotationSq (μ : ℝ) (F : Fields) (p : OrbitPlane) :=
  conformalDot μ F.twist F.twist p/(F.axial p)^4

private theorem star_complement {μ : ℝ} (hm : μ≠0) (F : Fields) {y : OrbitPlane}
    (hv : F.axial y≠0) (i j : OrbitSlot) :
    flatBaseEntry μ i j*rotationSq μ F y-starRotation μ F.axial F.twist y i*starRotation μ F.axial F.twist y j =
      rotationComponent F y i * rotationComponent F y j := by
  change flatBaseEntry μ i j*((μ⁻¹^2*(orbitD 0 F.twist y*orbitD 0 F.twist y)+orbitD 1 F.twist y*orbitD 1 F.twist y)/
      (F.axial y)^4)-_=_
  fin_cases i <;> fin_cases j <;> simp [starRotation,flatBaseEntry,rotationComponent] <;> field_simp [hm,hv] <;> ring

theorem conformalBase_entry (μ : ℝ) (a : OrbitPlane→ℝ) (y : OrbitPlane) (i j : OrbitSlot) :
    conformalBase μ a y j i = flatBaseEntry μ i j*Real.exp (2*a y) := by
  fin_cases i <;> fin_cases j <;> simp [conformalBase,flatBaseEntry,CircularNative.sym2]

/-- The horizontal Bakry--Emery tensor with one warped circle direction.
It is computed from the native spacetime Einstein tensor, the twist, and
the scalar field equations; the curvature lower bound is not an input. -/
theorem horizontal_area_Ricci {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (solve : F.Solves μ Λ Ω) (twist : ∀ i, orbitD i shift (proj (c p)) =
      F.lapse (proj (c p))/F.axial (proj (c p))*starRotation μ F.axial F.twist (proj (c p)) i) (i j : OrbitSlot) :
    let y:=proj (c p)
    horizontalRic (conformalBase μ F.k) y i j-orbitHess (conformalBase μ F.k) (orbitRadius F) i j y/orbitRadius F y =
      2*orbitD i (logRadius F) y*orbitD j (logRadius F) y+rotationComponent F y i*rotationComponent F y j/2+
      2*Λ/(F.axial y)^2*(conformalBase μ F.k y j i) := by
  let y:=proj (c p)
  obtain ⟨u,v⟩:=solve.positive _ P.interior
  have e:=horizontalEinstein_constraint P twist i j
  have W:=logRadius_drift P.regular.isOpen solve P.interior
  have A:=areaRic_transformation hm.ne' u v
    (solve.Ureg.contDiffAt (P.regular.isOpen.mem_nhds P.interior))
    (solve.Vreg.contDiffAt (P.regular.isOpen.mem_nhds P.interior))
    (solve.Areg.contDiffAt (P.regular.isOpen.mem_nhds P.interior)) i j
  dsimp only at e ⊢
  rw [A,e,W,conformalBase_entry,conformalBase_entry]
  have he : Real.exp (2*F.k y)=Real.exp (2*F.conformal y)*F.axial y^2 := areaScale_eq F v
  rw [he,←star_complement hm.ne' F v.ne' i j]
  change 0<F.axial y at v
  change Λ*(flatBaseEntry μ i j*Real.exp (2*F.conformal y))-_+_-flatBaseEntry μ i j*
    (-Λ*Real.exp (2*F.conformal y)-conformalDot μ F.twist F.twist y/(2*F.axial y^4))=_
  unfold rotationSq
  dsimp only [y] at v ⊢
  field_simp [v.ne']
  ring

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
