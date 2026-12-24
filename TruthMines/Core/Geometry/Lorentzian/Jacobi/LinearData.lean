module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Restriction
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Conjugate

/-! # The vector space of genuine Jacobi fields and its initial-data coordinates

The space consists of native dependent tangent sections along the
given affine geodesic satisfying its curvature equation. Fields are
normalized to zero outside their actual open interval, solely to
avoid arbitrary irrelevant values outside the domain. No boundary
condition at the endpoints is imposed. The two initial tangent
vectors give a linear equivalence with the model tangent space product,
so the space has exactly twice the manifold dimension.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.Jacobi
open GeodesicExponential GeodesicFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)
variable {γ : ℝ → M} {V W : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)}
  {t : ℝ} {J : Set ℝ}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem chartField_add (c : OpenPartialHomeomorph M E) :
    chartField c γ (V+W) = chartField c γ V + chartField c γ W := by
  funext s
  simp [chartField]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem chartField_smul (c : OpenPartialHomeomorph M E) (a : ℝ) :
    chartField c γ (a • V) = a • chartField c γ V := by
  funext s
  simp [chartField]

/-- Sum of smooth native fields along one smooth curve is smooth. -/
theorem smoothAt_add (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hV : SmoothAt γ V t) (hW : SmoothAt γ W t) : SmoothAt γ (V+W) t := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source E _
  apply smoothAt_of_chartField hg
  rw [chartField_add]
  exact (chartField_smoothAt c hc hp hV).add (chartField_smoothAt c hc hp hW)

/-- Constant scalar multiplication of smooth native fields preserves
smoothness. -/
theorem smoothAt_smul (a : ℝ) (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hV : SmoothAt γ V t) : SmoothAt γ (a • V) t := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source E _
  apply smoothAt_of_chartField hg
  rw [chartField_smul]
  exact contDiffAt_const.smul (chartField_smoothAt c hc hp hV)

omit [CompleteSpace E] in
/-- Linearity of the actual covariant time derivative on smooth fields. -/
theorem alongRate_add (hV : SmoothAt γ V t) (hW : SmoothAt γ W t) :
    alongRate D γ (V+W) t = alongRate D γ V t + alongRate D γ W t := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source E _
  have dV := (chartField_smoothAt c hc hp hV).differentiableAt (by simp)
  have dW := (chartField_smoothAt c hc hp hW).differentiableAt (by simp)
  unfold alongRate
  dsimp only
  rw [chartField_add]
  change AtlasChart.field c (deriv (chartField c γ V + chartField c γ W) t +
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
      (chartField c γ V t + chartField c γ W t) (chartVelocity c γ t)) (γ t) = _
  rw [deriv_add dV dW]
  simp only [map_add,add_apply,AtlasChart.field,VectorField.mpullback,Function.const_apply]
  dsimp [c]
  abel

omit [CompleteSpace E] in
theorem alongRate_smul (a : ℝ) (hV : SmoothAt γ V t) :
    alongRate D γ (a • V) t = a • alongRate D γ V t := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source E _
  have dv := (chartField_smoothAt c hc hp hV).differentiableAt (by simp)
  have rate : HasDerivAt (a • chartField c γ V) (a • deriv (chartField c γ V) t) t :=
    dv.hasDerivAt.const_smul a
  unfold alongRate
  dsimp only
  rw [chartField_smul]
  change AtlasChart.field c (deriv (a • chartField c γ V) t +
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
      (a • chartField c γ V t) (chartVelocity c γ t)) (γ t) = _
  rw [rate.deriv]
  simp only [map_smul,smul_apply,←smul_add,AtlasChart.field,VectorField.mpullback,Function.const_apply]
  dsimp [c]

/-- The genuine Jacobi equation is closed under field addition. -/
theorem IsJacobiOn.add (oJ : IsOpen J) (hg : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J)
    (hV : IsJacobiOn D hreg htor γ V J) (hW : IsJacobiOn D hreg htor γ W J) :
    IsJacobiOn D hreg htor γ (V+W) J := by
  have hDV := alongRate_smoothOn D hreg oJ hg hV.1
  have hDW := alongRate_smoothOn D hreg oJ hg hW.1
  refine ⟨fun s hs => (smoothAt_add (hg.contMDiffAt (oJ.mem_nhds hs))
    (hV.1.contMDiffAt (oJ.mem_nhds hs)) (hW.1.contMDiffAt (oJ.mem_nhds hs))).contMDiffWithinAt,?_⟩
  intro s hs
  have ev : ∀ᶠ r in 𝓝 s, (alongRate D γ (V+W) r : E) =
      (alongRate D γ V + alongRate D γ W) r := by
    filter_upwards [oJ.mem_nhds hs] with r hr
    exact alongRate_add D (hV.1.contMDiffAt (oJ.mem_nhds hr)) (hW.1.contMDiffAt (oJ.mem_nhds hr))
  have eq := alongRate_congr_germ D (Filter.EventuallyEq.rfl : γ =ᶠ[𝓝 s] γ) ev
  have eq' := alongRate_add D (hDV.contMDiffAt (oJ.mem_nhds hs)) (hDW.contMDiffAt (oJ.mem_nhds hs))
  have fV := hV.2 s hs
  have fW := hW.2 s hs
  unfold jacobiForce at fV fW ⊢
  rw [eq,eq']
  simp only [Pi.add_apply,map_add,add_apply]
  rw [add_add_add_comm,fV,fW,add_zero]

/-- The genuine Jacobi equation is homogeneous under real scalar
multiplication of the actual field. -/
theorem IsJacobiOn.smul (oJ : IsOpen J) (hg : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J)
    (a : ℝ) (hV : IsJacobiOn D hreg htor γ V J) :
    IsJacobiOn D hreg htor γ (a • V) J := by
  have hDV := alongRate_smoothOn D hreg oJ hg hV.1
  refine ⟨fun s hs => (smoothAt_smul a (hg.contMDiffAt (oJ.mem_nhds hs))
    (hV.1.contMDiffAt (oJ.mem_nhds hs))).contMDiffWithinAt,?_⟩
  intro s hs
  have ev : ∀ᶠ r in 𝓝 s, (alongRate D γ (a • V) r : E) =
      (a • alongRate D γ V) r := by
    filter_upwards [oJ.mem_nhds hs] with r hr
    exact alongRate_smul D a (hV.1.contMDiffAt (oJ.mem_nhds hr))
  have eq := alongRate_congr_germ D (Filter.EventuallyEq.rfl : γ =ᶠ[𝓝 s] γ) ev
  have eq' := alongRate_smul D a (hDV.contMDiffAt (oJ.mem_nhds hs))
  have fV := hV.2 s hs
  unfold jacobiForce at fV ⊢
  rw [eq,eq']
  simp only [Pi.smul_apply,map_smul,smul_apply,←smul_add,fV,smul_zero]

variable [T2Space M]

/-- The actual vector space of Jacobi fields on the specified interval,
represented by sections extended by zero outside that interval. -/
def jacobiSpace (oJ : IsOpen J) (geo : IsGeodesicOn D γ J) :
    Submodule ℝ ((t : ℝ) → TangentSpace I₀ (γ t)) where
  carrier := {V | IsJacobiOn D hreg htor γ V J ∧ ∀ s ∉ J, V s = 0}
  zero_mem' := ⟨zero_isJacobi D hreg htor oJ geo.1,fun _ _ => rfl⟩
  add_mem' := fun hV hW => ⟨hV.1.add D hreg htor oJ geo.1 hW.1,fun s hs => by
    simp only [Pi.add_apply,hV.2 s hs,hW.2 s hs,add_zero]⟩
  smul_mem' := fun a V hV => ⟨hV.1.smul D hreg htor oJ geo.1 a,fun s hs => by
    simp only [Pi.smul_apply,hV.2 s hs,smul_zero]⟩

/-- The linear initial data map into the two true model tangent vectors. -/
def jacobiInitialData (oJ : IsOpen J) (geo : IsGeodesicOn D γ J) (hz : 0 ∈ J) :
    jacobiSpace D hreg htor oJ geo →ₗ[ℝ] (E × E) where
  toFun L := ((L.1 0 : E),(alongRate D γ L.1 0 : E))
  map_add' := by
    intro V W
    exact Prod.ext rfl (alongRate_add D
      (V.2.1.1.contMDiffAt (oJ.mem_nhds hz)) (W.2.1.1.contMDiffAt (oJ.mem_nhds hz)))
  map_smul' := by
    intro a V
    exact Prod.ext rfl (alongRate_smul D a (V.2.1.1.contMDiffAt (oJ.mem_nhds hz)))

/-- The initial-value theorem as a linear equivalence: the entire
native Jacobi field is uniquely parametrized by its two initial
tangent vectors. -/
def jacobiInitialEquiv (oJ : IsOpen J) (ord : J.OrdConnected) (geo : IsGeodesicOn D γ J)
    (hz : 0 ∈ J) : jacobiSpace D hreg htor oJ geo ≃ₗ[ℝ] (E × E) :=
  LinearEquiv.ofBijective (jacobiInitialData D hreg htor oJ geo hz) (by
    constructor
    · intro V W e
      have all := jacobi_unique D hreg htor oJ ord geo V.2.1 W.2.1 hz
        ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
      apply Subtype.ext
      funext r
      by_cases hr : r ∈ J
      · exact (all r hr).1
      · rw [V.2.2 r hr,W.2.2 r hr]
    · rintro ⟨a,b⟩
      obtain ⟨V,hV,v0,vd,_⟩ := exists_jacobi_on D hreg htor oJ ord hz geo a b
      let W : (r : ℝ) → TangentSpace I₀ (γ r) := fun r => by classical exact if r ∈ J then V r else 0
      have e (r : ℝ) (hr : r ∈ J) : (V r : E) = W r := by simp [W,hr]
      have hW := isJacobiOn_congr D hreg htor oJ (fun _ _ => rfl) e hV
      refine ⟨⟨W,hW,fun r hr => by simp [W,hr]⟩,Prod.ext ((e 0 hz).symm.trans v0) ?_⟩
      change (alongRate D γ W 0 : E) = b
      exact (alongRate_congr_germ D (Filter.EventuallyEq.rfl : γ =ᶠ[𝓝 (0:ℝ)] γ)
        (eventually_of_mem (oJ.mem_nhds hz) (fun r hr => e r hr))).symm.trans vd)

/-- The native Jacobi field space has twice the dimension of the
manifold, over the entire geodesic interval. -/
theorem finrank_jacobiSpace (oJ : IsOpen J) (ord : J.OrdConnected)
    (geo : IsGeodesicOn D γ J) (hz : 0 ∈ J) :
    Module.finrank ℝ (jacobiSpace D hreg htor oJ geo) = 2 * Module.finrank ℝ E := by
  rw [(jacobiInitialEquiv D hreg htor oJ ord geo hz).finrank_eq,Module.finrank_prod,two_mul]

end TruthMines.Core.Geometry.Lorentzian.Jacobi
