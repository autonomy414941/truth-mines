module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.CurveConnection
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Affine parameter changes of genuine geodesics

The chain rule for the actual tangent velocity and the bilinear
connection symbol give the covariant affine reparameterization
law for every smooth affine connection. No metric is required.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

private theorem affine_hasDerivAt (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a*s+b) a t := by
  simpa using ((hasDerivAt_id t).const_mul a).add_const b

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The genuine tangent derivative transforms by the affine slope. -/
theorem curveVelocity_affine_comp {γ : ℝ → M} {a b t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ,ℝ) I₀ γ (a*t+b)) :
    (curveVelocity (I := I₀) (γ ∘ fun s : ℝ => a*s+b) t : E) =
      a • (curveVelocity (I := I₀) γ (a*t+b) : E) := by
  unfold curveVelocity
  have da := affine_hasDerivAt a b t
  rw [mfderiv_comp_apply t h da.differentiableAt.mdifferentiableAt]
  have eq : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => a*s+b) t (1:ℝ) = (a:ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact da.deriv
  rw [eq]
  simpa only [smul_eq_mul,mul_one] using (mfderiv 𝓘(ℝ,ℝ) I₀ γ (a*t+b)).map_smul a (1:ℝ)

namespace GeodesicExponential

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The chart projection of the native tangent velocity follows the same affine law. -/
theorem chartVelocity_affine_comp (c : OpenPartialHomeomorph M E)
    {γ : ℝ → M} {a b t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ,ℝ) I₀ γ (a*t+b)) :
    chartVelocity c (γ ∘ fun s : ℝ => a*s+b) t = a • chartVelocity c γ (a*t+b) := by
  unfold chartVelocity
  change mvfderiv I₀ c (γ (a*t+b))
    (curveVelocity (I := I₀) (γ ∘ fun s : ℝ => a*s+b) t) = _
  rw [curveVelocity_affine_comp h,map_smul]

/-- Affine reparameterization preserves the actual covariant geodesic
equation on the whole parameter domain. -/
theorem IsGeodesicOn.affine_comp {γ : ℝ → M} {J K : Set ℝ}
    (geo : IsGeodesicOn D γ J) (oJ : IsOpen J) (oK : IsOpen K)
    (a b : ℝ) (inside : MapsTo (fun s : ℝ => a*s+b) K J) :
    IsGeodesicOn D (γ ∘ fun s : ℝ => a*s+b) K := by
  let φ : ℝ → ℝ := fun s => a*s+b
  let basis := Module.finBasis ℝ E
  have sm : ContDiff ℝ ∞ φ := (contDiff_const.mul contDiff_id).add contDiff_const
  refine ⟨geo.1.comp sm.contMDiff.contMDiffOn inside,?_⟩
  intro c cAtlas t ht hchart
  have hφ : φ t ∈ J := inside ht
  have dg := (geo.1.contMDiffAt (oJ.mem_nhds hφ)).mdifferentiableAt (by simp)
  have hchart' : γ (φ t) ∈ c.source := hchart
  have hrate := geo.2 c cAtlas (φ t) hφ hchart'
  rw [←AtlasChart.connectionSymbol_apply basis c cAtlas D hchart'] at hrate
  have hd := ((hrate.scomp t (affine_hasDerivAt a b t)).const_smul a)
  have ev : chartVelocity c (γ ∘ φ) =ᶠ[𝓝 t] fun s => a • chartVelocity c γ (φ s) := by
    filter_upwards [oK.mem_nhds ht] with s hs
    exact chartVelocity_affine_comp c ((geo.1.contMDiffAt
      (oJ.mem_nhds (inside hs))).mdifferentiableAt (by simp))
  have h := hd.congr_of_eventuallyEq ev
  rw [←AtlasChart.connectionSymbol_apply basis c cAtlas D hchart,
    chartVelocity_affine_comp c dg]
  simp only [map_smul,smul_apply,smul_neg] at h ⊢
  exact h

end GeodesicExponential

end TruthMines.Core.Geometry.Lorentzian
