module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Uniqueness
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Exponential

/-! # Global Jacobi initial data from the actual maximal phase flow

The true maximal geodesic flow varies both initial event and initial
velocity. A straight curve in an actual tangent-bundle chart realizes
arbitrary initial Jacobi position and covariant derivative. This
constructs the variational field over the entire maximal geodesic
interval, rather than over one common small coordinate neighborhood.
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
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "I₂" => 𝓘(ℝ,ℝ × ℝ)
local notation "Iₚ" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E × E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)

/-- Actual open time/parameter domain of a family of maximal affine
geodesics with a smooth curve of initial tangent vectors. -/
def phaseVariationDomain (β : ℝ → TM) (S : Set ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 ∈ S ∧ z.1 ∈ geodesicTimeDomain D hreg (β z.2)}

def phaseVariation (β : ℝ → TM) (z : ℝ × ℝ) : M :=
  maximalGeodesic D hreg (β z.2) z.1

/-- A smooth native curve in the actual initial tangent bundle produces
a true family of maximal affine geodesics. -/
theorem phaseVariation_isVariation
    (β : ℝ → TM) {S : Set ℝ} (oS : IsOpen S)
    (sm : ContMDiffOn 𝓘(ℝ,ℝ) I₁ ∞ β S) :
    IsVariation D (phaseVariation D hreg β) (phaseVariationDomain D hreg β S) := by
  let F := maximalGeodesicFlow D hreg
  let U := phaseVariationDomain D hreg β S
  let Q := fun z : ℝ × ℝ => (z.1,β z.2)
  have hs (z : ℝ × ℝ) (hz : z ∈ U) : ContMDiffAt I₂ Iₚ ∞ Q z := by
    have h1 : ContMDiffAt I₂ 𝓘(ℝ,ℝ) ∞ (fun r : ℝ × ℝ => r.1) z :=
      contDiff_fst.contDiffAt.contMDiffAt
    have h2 : ContMDiffAt I₂ 𝓘(ℝ,ℝ) ∞ (fun r : ℝ × ℝ => r.2) z :=
      contDiff_snd.contDiffAt.contMDiffAt
    have hb := (sm.contMDiffAt (oS.mem_nhds hz.1)).comp z h2
    exact h1.prodMk hb
  have oU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (continuous_snd.continuousAt.preimage_mem_nhds (oS.mem_nhds hz.1))
      ((hs z hz).continuousAt.preimage_mem_nhds (F.open_domain.mem_nhds hz.2))
  refine ⟨oU,?_,?_⟩
  · intro z hz
    have rate := tangent_proj_smooth.contMDiffAt.comp z
      ((F.smooth.contMDiffAt (F.open_domain.mem_nhds hz.2)).comp z (hs z hz))
    exact rate.contMDiffWithinAt
  · intro s
    have geo := (maximalGeodesic_spec D hreg (β s)).1
    exact ⟨geo.1.mono (fun t ht => ht.2),fun c hc t ht h => geo.2 c hc t ht.2 h⟩

/-- The central slice is the entire true maximal geodesic when the
initial parameter zero gives the prescribed native initial vector. -/
theorem phaseVariation_center (u : TM) (β : ℝ → TM) {S : Set ℝ}
    (hβ : β 0 = u) (hS : 0 ∈ S) :
    centerCurve (phaseVariation D hreg β) = maximalGeodesic D hreg u ∧
      {t : ℝ | (t,0) ∈ phaseVariationDomain D hreg β S} = geodesicTimeDomain D hreg u := by
  constructor
  · funext t
    change maximalGeodesic D hreg (β 0) t = _
    rw [hβ]
  · ext t
    change (0 ∈ S ∧ t ∈ geodesicTimeDomain D hreg (β 0)) ↔ _
    rw [hβ]
    exact and_iff_right hS

/-- The variation's phase components at time zero are the derivative
of the actual initial phase curve in the actual preferred tangent
chart. This identifies position and covariant initial velocity. -/
theorem phaseVariation_initial_chart (u : TM) (β : ℝ → TM)
    {S : Set ℝ} (oS : IsOpen S) (hS : 0 ∈ S) (hβ : β 0 = u)
    (sm : ContMDiffOn 𝓘(ℝ,ℝ) I₁ ∞ β S) :
    chartPhase (chartAt E u.1) (centerCurve (phaseVariation D hreg β))
      (variationField (phaseVariation D hreg β)) 0 =
      deriv (fun s => chartAt (E × E) u (β s)) 0 := by
  let α := phaseVariation D hreg β
  let U := phaseVariationDomain D hreg β S
  let d := chartAt (E × E) u
  let c := chartAt E u.1
  let Z := fun z => d (timeLift α z)
  have var := phaseVariation_isVariation D hreg β oS sm
  have ht : ((0:ℝ),(0:ℝ)) ∈ U := ⟨hS,geodesicTimeDomain_zero D hreg _⟩
  have hp : α (0,0) ∈ c.source := by
    change ((maximalGeodesicFlow D hreg).flow 0 (β 0)).1 ∈ c.source
    rw [(maximalGeodesicFlow D hreg).initial,hβ]
    exact mem_chart_source E _
  have e1 := variation_phase_first D var u ht hp
  have e2 := variation_phase_second D hreg var u ht hp
  have eq : fderiv ℝ Z (0,0) (0,1) =
      chartPhase c (centerCurve α) (variationField α) 0 :=
    Prod.ext e1 e2
  have hZ : ContDiffAt ℝ ∞ Z (0,0) := by
    have smZ := timeLift_smoothAt α (0,0) (var.2.1.contMDiffAt (var.1.mem_nhds ht))
    have ds : timeLift α (0,0) ∈ d.source := (tangent_chart_source u _).2 hp
    exact ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas u) ds).comp (0,0) smZ).contDiffAt
  have line : HasDerivAt (fun s : ℝ => ((0:ℝ),s)) ((0:ℝ),(1:ℝ)) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
  have rate := (hZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 line
  have ev : (fun s => Z (0,s)) =ᶠ[𝓝 0] fun s => d (β s) := by
    filter_upwards [oS.mem_nhds hS] with s hs
    have hh : ((0:ℝ),s) ∈ U := ⟨hs,geodesicTimeDomain_zero D hreg _⟩
    change d (timeLift α (0,s)) = d (β s)
    rw [timeLift_eq α 0 s (var.2.1.contMDiffAt (var.1.mem_nhds hh))]
    exact congrArg d (maximalGeodesic_initial D hreg (β s))
  exact eq.symm.trans ((rate.congr_of_eventuallyEq ev.symm).deriv).symm

/-- Prescribing the desired native initial position and covariant
derivative amounts to prescribing the actual tangent-chart derivative
of the initial phase curve. -/
theorem phaseVariation_initial_data (u : TM) (β : ℝ → TM) (a b : E)
    {S : Set ℝ} (oS : IsOpen S) (hS : 0 ∈ S) (hβ : β 0 = u)
    (sm : ContMDiffOn 𝓘(ℝ,ℝ) I₁ ∞ β S)
    (rate : let c := chartAt E u.1
      let x := mvfderiv I₀ c u.1 a
      HasDerivAt (fun s => chartAt (E × E) u (β s))
        (x,mvfderiv I₀ c u.1 b -
          AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D u.1 x
            (mvfderiv I₀ c u.1 u.2)) 0) :
    let α := phaseVariation D hreg β
    (variationField α 0 : E) = a ∧
      (alongRate D (centerCurve α) (variationField α) 0 : E) = b := by
  let α := phaseVariation D hreg β
  let c := chartAt E u.1
  let U := phaseVariationDomain D hreg β S
  have var := phaseVariation_isVariation D hreg β oS sm
  have ht : ((0:ℝ),(0:ℝ)) ∈ U := ⟨hS,geodesicTimeDomain_zero D hreg _⟩
  have h0 : centerCurve α 0 = u.1 := by
    change ((maximalGeodesicFlow D hreg).flow 0 (β 0)).1 = u.1
    rw [(maximalGeodesicFlow D hreg).initial,hβ]
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : centerCurve α 0 ∈ c.source := h0 ▸ mem_chart_source E _
  have oJ : IsOpen {t : ℝ | (t,0) ∈ U} :=
    var.1.preimage (continuous_id.prodMk continuous_const)
  have hγ := (var.2.2 0).1.contMDiffAt (oJ.mem_nhds ht)
  have hV := variationField_smoothAt α 0 (var.2.1.contMDiffAt (var.1.mem_nhds ht))
  have init := phaseVariation_initial_chart D hreg u β oS hS hβ sm
  rw [rate.deriv] at init
  have first : chartField c (centerCurve α) (variationField α) 0 = mvfderiv I₀ c u.1 a :=
    congrArg Prod.fst init
  have second : deriv (chartField c (centerCurve α) (variationField α)) 0 =
      mvfderiv I₀ c u.1 b -
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D u.1 (mvfderiv I₀ c u.1 a)
          (mvfderiv I₀ c u.1 u.2) := congrArg Prod.snd init
  have vel : chartVelocity c (centerCurve α) 0 = mvfderiv I₀ c u.1 u.2 := by
    have lift : tangentLift (E := E) (centerCurve α) 0 = u := by
      rw [(phaseVariation_center D hreg u β hβ hS).1]
      exact maximalGeodesic_initial D hreg u
    exact congrArg (fun q : TM => mvfderiv I₀ c q.1 q.2) lift
  constructor
  · have hh : mvfderiv I₀ c (centerCurve α 0) (variationField α 0) =
        mvfderiv I₀ c (centerCurve α 0) a := first.trans (by rw [h0])
    exact (AtlasChart.deriv_invertible c hc hp).injective hh
  · have hh := alongRate_chart D c hc hp hγ hV
    rw [first,second,vel,h0,sub_add_cancel] at hh
    have e : mvfderiv I₀ c (centerCurve α 0) (alongRate D (centerCurve α) (variationField α) 0) =
        mvfderiv I₀ c (centerCurve α 0) b := hh.trans (by rw [h0])
    exact (AtlasChart.deriv_invertible c hc hp).injective e

/-- A variation of the true maximal phase flow realizes arbitrary
Jacobi initial position and covariant derivative. The open central
slice is exactly the full maximal geodesic domain. -/
theorem exists_maximal_variation (u : TM) (a b : E) :
    ∃ (α : ℝ × ℝ → M) (U : Set (ℝ × ℝ)), IsVariation D α U ∧
      centerCurve α = maximalGeodesic D hreg u ∧
      {t : ℝ | (t,0) ∈ U} = geodesicTimeDomain D hreg u ∧
      (variationField α 0 : E) = a ∧
      (alongRate D (centerCurve α) (variationField α) 0 : E) = b := by
  let c := chartAt E u.1
  let d := chartAt (E × E) u
  let ξ := (mvfderiv I₀ c u.1 a,mvfderiv I₀ c u.1 b -
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D u.1 (mvfderiv I₀ c u.1 a)
      (mvfderiv I₀ c u.1 u.2))
  let line := fun s : ℝ => d u + s • ξ
  let S := line ⁻¹' d.target
  let β := fun s => d.symm (line s)
  have hline : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have oS : IsOpen S := d.open_target.preimage hline.continuous
  have hS : 0 ∈ S := by
    change d u + (0:ℝ) • ξ ∈ d.target
    simpa only [zero_smul,add_zero] using d.map_source (mem_chart_source _ u)
  have hβ : β 0 = u := by
    dsimp [β,line]
    rw [zero_smul,add_zero,d.left_inv (mem_chart_source _ u)]
  have hd : d ∈ IsManifold.maximalAtlas I₁ ∞ TM := IsManifold.chart_mem_maximalAtlas u
  have sm : ContMDiffOn 𝓘(ℝ,ℝ) I₁ ∞ β S := by
    intro s hs
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hd hs).comp s
      hline.contMDiff.contMDiffAt).contMDiffWithinAt
  have er : line =ᶠ[𝓝 0] fun s => d (β s) := by
    filter_upwards [oS.mem_nhds hS] with s hs
    exact (d.right_inv hs).symm
  have hline' : HasDerivAt line ξ 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const ξ
    change HasDerivAt (fun s : ℝ => d u + s • ξ) ξ 0
    simpa only [one_smul,id_eq] using h.const_add (d u)
  have rate := hline'.congr_of_eventuallyEq er.symm
  have cent := phaseVariation_center D hreg u β hβ hS
  exact ⟨_,_,phaseVariation_isVariation D hreg β oS sm,cent.1,cent.2,
    phaseVariation_initial_data D hreg u β a b oS hS hβ sm rate⟩

/-- Every initial pair determines a (native) Jacobi field on the entire
maximal geodesic, and the previous theorem realizes it by a variation. -/
theorem exists_maximal_jacobi (u : TM) (a b : E) :
    ∃ V : (t : ℝ) → TangentSpace I₀ (maximalGeodesic D hreg u t),
      IsJacobiOn D hreg htor (maximalGeodesic D hreg u) V (geodesicTimeDomain D hreg u) ∧
        (V 0 : E) = a ∧ (alongRate D (maximalGeodesic D hreg u) V 0 : E) = b := by
  obtain ⟨α,U,var,cent,dom,ha,hb⟩ := exists_maximal_variation D hreg u a b
  have jac := variation_isJacobi D hreg htor var
  refine ⟨fun t => variationField α t,?_,ha,?_⟩
  · rw [←cent,←dom]
    exact jac
  · rw [←cent]
    exact hb

end TruthMines.Core.Geometry.Lorentzian.Jacobi
