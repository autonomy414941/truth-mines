module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.NativeSpray
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Correspondence between genuine geodesics and spray trajectories

The first and second components in an actual tangent chart prove
respectively that the fiber of a spray trajectory is precisely the
velocity of its base curve, and that the base curve obeys the
original covariant geodesic equation in all smooth atlas charts.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)

/-- Every geodesic lift is a native integral curve of the spray. -/
theorem tangentLift_integral {γ : ℝ → M} {J : Set ℝ}
    (geo : IsGeodesicOn D γ J) (oJ : IsOpen J) :
    IsMIntegralCurveOn (I := I₁) (tangentLift (E := E) γ) (nativeSpray D) J := by
  intro t ht
  have hγ := tangentLift_smoothAt (geo.1.contMDiffAt (oJ.mem_nhds ht))
  have hv := tangentLift_velocity D geo oJ ht
  have dm := (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
  apply HasMFDerivAt.hasMFDerivWithinAt
  convert dm using 1
  apply ContinuousLinearMap.ext
  intro a
  have eq : (a:ℝ) = a • (1:ℝ) := by simp
  conv_rhs => rw [eq,map_smul]
  change a • nativeSpray D (tangentLift (E := E) γ t) = a • (curveVelocity (I := I₁) (tangentLift (E := E) γ) t)
  rw [hv]

omit [CompleteSpace E] in
/-- At each time in an open integral-curve domain its native velocity
is the specified tangent vector field, in actual tangent spaces. -/
theorem integral_velocity {α : ℝ → TM} {J : Set ℝ}
    (h : IsMIntegralCurveOn (I := I₁) α (nativeSpray D) J) (oJ : IsOpen J)
    {t : ℝ} (ht : t ∈ J) :
    (curveVelocity (I := I₁) α t : E × E) = nativeSpray D (α t) := by
  have d := (h t ht).hasMFDerivAt (oJ.mem_nhds ht)
  change mfderiv 𝓘(ℝ,ℝ) I₁ α t (1:ℝ) = nativeSpray D (α t)
  rw [d.mfderiv]
  change (1:ℝ) • nativeSpray D (α t) = _
  rw [one_smul]

include hreg

theorem integral_chart_rate (u : TM) {α : ℝ → TM} {J : Set ℝ}
    (h : IsMIntegralCurveOn (I := I₁) α (nativeSpray D) J) (oJ : IsOpen J)
    (sm : ContMDiffOn 𝓘(ℝ,ℝ) I₁ ∞ α J)
    {t : ℝ} (ht : t ∈ J) (hp : α t ∈ (chartAt (E × E) u).source) :
    HasDerivAt (fun s => chartAt (E × E) u (α s))
      (coordinateSpray D u (chartAt (E × E) u (α t))) t := by
  have hc : chartAt (E × E) u ∈ IsManifold.maximalAtlas I₁ ∞ TM :=
    IsManifold.chart_mem_maximalAtlas u
  have rate := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp)
    (sm.contMDiffAt (oJ.mem_nhds ht))
  rw [integral_velocity D h oJ ht,nativeSpray_chart D hreg u (α t) hp] at rate
  exact rate

/-- The projection of a smooth spray trajectory has the current
fiber vector as its actual tangent velocity. -/
theorem integral_base_velocity {α : ℝ → TM} {J : Set ℝ}
    (h : IsMIntegralCurveOn (I := I₁) α (nativeSpray D) J) (oJ : IsOpen J)
    (sm : ContMDiffOn 𝓘(ℝ,ℝ) I₁ ∞ α J) {t : ℝ} (ht : t ∈ J) :
    (curveVelocity (I := I₀) (fun s => (α s).1) t : E) = (α t).2 := by
  let u := α t
  let c := chartAt (E × E) u
  let d := chartAt E u.1
  let γ : ℝ → M := fun s => (α s).1
  have hu : u ∈ c.source := mem_chart_source (E × E) u
  have hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas u.1
  have hp : γ t ∈ d.source := mem_chart_source E u.1
  have hγ : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J :=
    tangent_proj_smooth.comp_contMDiffOn sm
  have rate := integral_chart_rate D hreg u h oJ sm ht hu
  have first := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t rate
  have first' : HasDerivAt (fun s => d (γ s)) (c u).2 t := by
    change HasDerivAt (fun s => (c (α s)).1) (c u).2 t
    exact first
  have hdγ := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hd hp)
    (hγ.contMDiffAt (oJ.mem_nhds ht))
  have eq := hdγ.unique first'
  apply (AtlasConnection.mvfderiv_chart_isInvertible d hd hp).injective
  change mvfderiv I₀ d (γ t) (curveVelocity (I := I₀) γ t) =
    mvfderiv I₀ d (γ t) (α t).2
  change mvfderiv I₀ d (γ t) (curveVelocity (I := I₀) γ t) = (c u).2 at eq
  rw [tangent_chart_formula u u hp] at eq
  exact eq

/-- The actual base projection of every smooth integral curve of the
native geodesic spray is a genuine affine geodesic. The tangent lift
of that geodesic agrees with the original trajectory on its domain. -/
theorem integral_projection {α : ℝ → TM} {J : Set ℝ}
    (h : IsMIntegralCurveOn (I := I₁) α (nativeSpray D) J) (oJ : IsOpen J)
    (sm : ContMDiffOn 𝓘(ℝ,ℝ) I₁ ∞ α J) :
    IsGeodesicOn D (fun s => (α s).1) J ∧
      EqOn (tangentLift (E := E) (fun s => (α s).1)) α J := by
  let γ : ℝ → M := fun s => (α s).1
  have hγ : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J := tangent_proj_smooth.comp_contMDiffOn sm
  have vel := fun t (ht : t ∈ J) => integral_base_velocity D hreg h oJ sm ht
  refine ⟨⟨hγ,?_⟩,?_⟩
  · intro d hd t ht hp
    let u := α t
    let c := chartAt (E × E) u
    let b := chartAt E u.1
    have hb : b ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas u.1
    have hu : u ∈ c.source := mem_chart_source (E × E) u
    have hbase : γ t ∈ b.source := mem_chart_source E u.1
    have rate := integral_chart_rate D hreg u h oJ sm ht hu
    have second := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t rate
    have second' : HasDerivAt (fun s => (c (α s)).2)
        (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) b D
          (b.symm (c u).1) (c u).2 (c u).2) t := by
      exact second
    have eq : chartVelocity b γ =ᶠ[𝓝 t] fun s => (c (α s)).2 := by
      filter_upwards [oJ.mem_nhds ht,
        (sm.contMDiffAt (oJ.mem_nhds ht)).continuousAt.preimage_mem_nhds
          (c.open_source.mem_nhds hu)] with s hs hsrc
      have hbs := (tangent_chart_source u (α s)).1 hsrc
      rw [tangent_chart_formula u (α s) hbs]
      change mvfderiv I₀ b (γ s) (curveVelocity (I := I₀) γ s) =
        mvfderiv I₀ b (γ s) (α s).2
      rw [vel s hs]
    have rate' := second'.congr_of_eventuallyEq eq
    rw [tangent_chart_formula u u hbase] at rate'
    have hv : mvfderiv I₀ b (γ t) (α t).2 = chartVelocity b γ t := by
      unfold chartVelocity
      rw [vel t ht]
    change HasDerivAt (chartVelocity b γ)
      (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) b D
        (b.symm (b (γ t))) (mvfderiv I₀ b (γ t) (α t).2) (mvfderiv I₀ b (γ t) (α t).2)) t at rate'
    rw [b.left_inv hbase,hv] at rate'
    have result := chart_rate_transfer (Module.finBasis ℝ E) b d hb hd D γ t
      (hγ.contMDiffAt (oJ.mem_nhds ht)) hbase hp rate'
    rwa [AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) d hd D hp] at result
  · intro t ht
    refine TotalSpace.ext rfl ?_
    exact heq_of_eq (vel t ht)

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
