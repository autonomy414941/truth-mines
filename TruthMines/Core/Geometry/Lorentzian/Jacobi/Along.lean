module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.TangentCharts
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalMetricChart
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Native covariant differentiation along a curve

Unlike a vector field on an ambient open set, a field along a curve can
take different values at different parameters visiting the same point.
It is represented as an actual dependent tangent field along the curve.
The covariant derivative is constructed using the actual connection and
proved independent of the chosen atlas chart.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.Jacobi
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

/-- The actual tangent-bundle-valued map of a field along a curve. -/
def fieldLift (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I₀ (γ t)) (t : ℝ) : TM :=
  TotalSpace.mk' E (γ t) (V t)

def SmoothAt (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I₀ (γ t)) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ,ℝ) (𝓘(ℝ,E)).tangent ∞ (fieldLift γ V) t

def SmoothOn (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I₀ (γ t)) (J : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ,ℝ) (𝓘(ℝ,E)).tangent ∞ (fieldLift γ V) J

variable {γ : ℝ → M} {V : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)} {t : ℝ}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem chartField_smoothAt (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hp : γ t ∈ c.source)
    (hV : SmoothAt γ V t) : ContDiffAt ℝ ∞ (chartField c γ V) t := by
  have hT : ContMDiffAt (𝓘(ℝ,E)).tangent (𝓘(ℝ,E)).tangent ∞
      (tangentMap I₀ I₀ c) (fieldLift γ V t) :=
    (contMDiffAt_of_mem_maximalAtlas hc hp).contMDiffAt_tangentMap (by simp)
  have h2 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E I₀).contMDiffAt
    (x := tangentMap I₀ I₀ c (fieldLift γ V t))
  exact (h2.comp t (hT.comp t hV)).contDiffAt

theorem smoothAt_of_chartField (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hw : ContDiffAt ℝ ∞ (chartField (chartAt E (γ t)) γ V) t) :
    SmoothAt γ V t := by
  unfold SmoothAt
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hg,?_⟩
  apply hw.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E (γ t)))] with s hs
  have e := AtlasConnection.mvfderiv_chart_trivialization (γ t) (γ s) hs
  change (trivializationAt E (TangentSpace I₀) (γ t) (fieldLift γ V s)).2 =
    mvfderiv I₀ (chartAt E (γ t)) (γ s) (V s)
  rw [e]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (TangentSpace I₀) (γ t)) hs (V s)).symm

variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))

/-- Covariant time derivative on the actual tangent spaces. The choice of
preferred chart in this definition is eliminated by the next theorem. -/
def alongRate (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I₀ (γ t))
    (t : ℝ) : TangentSpace I₀ (γ t) :=
  let c := chartAt E (γ t)
  AtlasChart.field c
    (deriv (chartField c γ V) t +
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
        (chartField c γ V t) (chartVelocity c γ t)) (γ t)

/-- Every genuine smooth atlas chart gives the same native covariant
time derivative (not just the chart centered at this parameter). -/
theorem alongRate_chart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hp : γ t ∈ c.source)
    (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t) (hV : SmoothAt γ V t) :
    chartField c γ (alongRate D γ V) t =
      deriv (chartField c γ V) t +
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
          (chartField c γ V t) (chartVelocity c γ t) := by
  let d := chartAt E (γ t)
  have hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hq : γ t ∈ d.source := mem_chart_source E _
  have sm := chartField_smoothAt d hd hq hV
  have h := chart_field_rate_transfer (Module.finBasis ℝ E) d c hd hc D γ V t hg hq hp
    _ (sm.differentiableAt (by simp)).hasDerivAt
  let C := deriv (chartField d γ V) t +
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) d D (γ t)
      (chartField d γ V t) (chartVelocity d γ t)
  change mvfderiv I₀ c (γ t) (AtlasChart.field d C (γ t)) = _
  rw [← transition_velocity d c hd hq]
  have push : mvfderiv I₀ d (γ t) (AtlasChart.field d C (γ t)) = C :=
    AtlasChart.push_field d hd C hq
  rw [push,h.deriv]
  change _ = _ - _ + _
  abel

/-- Smoothness of the actual connection derivative on smooth fields
along an open curve interval. -/
theorem alongRate_smoothOn
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {J : Set ℝ} (oJ : IsOpen J)
    (hg : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ J) (hV : SmoothOn γ V J) :
    SmoothOn γ (alongRate D γ V) J := by
  intro s hs
  let c := chartAt E (γ s)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ s ∈ c.source := mem_chart_source E _
  have hγ := hg.contMDiffAt (oJ.mem_nhds hs)
  have hV' := hV.contMDiffAt (oJ.mem_nhds hs)
  have hW := chartField_smoothAt c hc hp hV'
  have hvel := chartField_smoothAt (V := curveVelocity (I := I₀) γ) c hc hp
    (by
      unfold SmoothAt fieldLift
      have h := GeodesicFlow.tangentLift_smoothAt hγ
      rw [modelWithCornersSelf_prod] at h
      exact h)
  let Γ := fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
  have hΓ : ContDiffAt ℝ ∞ Γ (c (γ s)) :=
    (chartSymbol_smooth (Module.finBasis ℝ E) c hc D hreg).contDiffAt (c.open_target.mem_nhds (c.map_source hp))
  have hγc := ((contMDiffAt_of_mem_maximalAtlas hc hp).comp s hγ).contDiffAt
  change ContDiffAt ℝ ∞ (chartVelocity c γ) s at hvel
  have hΓc : ContDiffAt ℝ ∞ (fun r => Γ (c (γ r))) s := ContDiffAt.comp (f := fun r => c (γ r)) (g := Γ) s hΓ hγc
  have rate : ContDiffAt ℝ ∞ (fun r => deriv (chartField c γ V) r +
      Γ (c (γ r)) (chartField c γ V r) (chartVelocity c γ r)) s :=
    (hW.derivWithin (by simp)).add ((hΓc.clm_apply hW).clm_apply hvel)
  apply ContMDiffAt.contMDiffWithinAt
  apply smoothAt_of_chartField hγ
  apply rate.congr_of_eventuallyEq
  filter_upwards [oJ.mem_nhds hs,
    hγ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with r hr hsrc
  rw [alongRate_chart D c hc hsrc (hg.contMDiffAt (oJ.mem_nhds hr))
    (hV.contMDiffAt (oJ.mem_nhds hr))]
  dsimp [Γ]
  rw [c.left_inv hsrc]

end TruthMines.Core.Geometry.Lorentzian.Jacobi
