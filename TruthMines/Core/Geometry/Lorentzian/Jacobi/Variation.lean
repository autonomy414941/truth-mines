module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Equation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Jacobi fields from genuine geodesic variations

A variation is a smooth map on an open subset of the time/parameter
plane. The domain can narrow as time approaches an endpoint of a
maximal geodesic. Its slices are actual affine geodesics. Its
variational field is the actual parameter derivative into the tangent
space at the base event.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.Jacobi
open GeodesicExponential GeodesicFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Linearization

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Differentiating a smooth ODE family in its parameter solves the
actual linearized ODE, by equality of mixed second differentials. -/
theorem linearized_family (F : ℝ × ℝ → B) (X : B → B) (t s : ℝ)
    (hF : ContDiffAt ℝ ∞ F (t,s)) (hX : DifferentiableAt ℝ X (F (t,s)))
    (eq : (fun z => fderiv ℝ F z (1,0)) =ᶠ[𝓝 (t,s)] X ∘ F) :
    HasDerivAt (fun r => fderiv ℝ F (r,s) (0,1))
      (fderiv ℝ X (F (t,s)) (fderiv ℝ F (t,s) (0,1))) t := by
  have hL := (hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have ev (a : ℝ × ℝ) : HasFDerivAt (fun z => fderiv ℝ F z a)
      ((ContinuousLinearMap.apply ℝ B a).comp (fderiv ℝ (fderiv ℝ F) (t,s))) (t,s) :=
    (ContinuousLinearMap.apply ℝ B a).hasFDerivAt.comp (t,s) hL.hasFDerivAt
  have h := hX.hasFDerivAt.comp (t,s) (hF.differentiableAt (by simp)).hasFDerivAt
  have e := congrArg (fun L : (ℝ × ℝ) →L[ℝ] B => L (0,1)) eq.fderiv_eq
  rw [(ev (1,0)).fderiv,h.fderiv] at e
  change fderiv ℝ (fderiv ℝ F) (t,s) (0,1) (1,0) =
    fderiv ℝ X (F (t,s)) (fderiv ℝ F (t,s) (0,1)) at e
  have sym := (hF.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)
  have line : HasDerivAt (fun r : ℝ => (r,s)) ((1:ℝ),(0:ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have result := (ev (0,1)).comp_hasDerivAt t line
  change HasDerivAt (fun r => fderiv ℝ F (r,s) (0,1))
    (fderiv ℝ (fderiv ℝ F) (t,s) (1,0) (0,1)) t at result
  rw [sym,e] at result
  exact result

end Linearization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "I₂" => 𝓘(ℝ,ℝ × ℝ)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold

def centerCurve (α : ℝ × ℝ → M) (t : ℝ) : M := α (t,0)

/-- The actual parameter tangent vector of the variation. -/
def variationField (α : ℝ × ℝ → M) (t : ℝ) : TangentSpace I₀ (centerCurve α t) :=
  mfderiv I₂ I₀ α (t,0) ((0:ℝ),(1:ℝ))

/-- The actual tangent lift in the time direction. -/
def timeLift (α : ℝ × ℝ → M) (z : ℝ × ℝ) : TM :=
  tangentMap I₂ I₀ α (TotalSpace.mk' (ℝ × ℝ) z ((1:ℝ),(0:ℝ)))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem directionLift_smoothAt (α : ℝ × ℝ → M) (z a : ℝ × ℝ)
    (h : ContMDiffAt I₂ I₀ ∞ α z) :
    ContMDiffAt I₂ (𝓘(ℝ,E)).tangent ∞
      (fun p => tangentMap I₂ I₀ α (TotalSpace.mk' (ℝ × ℝ) p a)) z := by
  let k : (ℝ × ℝ) → TangentBundle I₂ (ℝ × ℝ) := fun p => TotalSpace.mk' (ℝ × ℝ) p a
  have hk : ContMDiffAt I₂ (𝓘(ℝ,ℝ × ℝ)).tangent ∞ k z :=
    contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  exact (h.contMDiffAt_tangentMap (by simp)).comp z hk

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem variationField_smoothAt (α : ℝ × ℝ → M) (t : ℝ)
    (h : ContMDiffAt I₂ I₀ ∞ α (t,0)) :
    SmoothAt (E := E) (centerCurve α) (variationField (E := E) α) t := by
  have line : ContMDiffAt 𝓘(ℝ,ℝ) I₂ ∞ (fun r : ℝ => (r,(0:ℝ))) t :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  exact (directionLift_smoothAt α (t,0) (0,1) h).comp t line

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem timeLift_smoothAt (α : ℝ × ℝ → M) (z : ℝ × ℝ)
    (h : ContMDiffAt I₂ I₀ ∞ α z) : ContMDiffAt I₂ I₁ ∞ (timeLift (E := E) α) z := by
  rw [modelWithCornersSelf_prod]
  exact directionLift_smoothAt α z (1,0) h

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem timeLift_eq (α : ℝ × ℝ → M) (t s : ℝ)
    (h : ContMDiffAt I₂ I₀ ∞ α (t,s)) :
    timeLift α (t,s) = tangentLift (E := E) (fun r => α (r,s)) t := by
  have line : HasDerivAt (fun r : ℝ => (r,s)) ((1:ℝ),(0:ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have v : curveVelocity (I := I₀) (fun r => α (r,s)) t =
      mfderiv I₂ I₀ α (t,s) ((1:ℝ),(0:ℝ)) := by
    unfold curveVelocity
    have e := mfderiv_comp t (h.mdifferentiableAt (by simp))
      line.differentiableAt.mdifferentiableAt
    change mfderiv 𝓘(ℝ,ℝ) I₀ (α ∘ fun r => (r,s)) t (1:ℝ) = _
    rw [e, mfderiv_eq_fderiv,line.hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply]
    rfl
  exact TotalSpace.ext rfl (heq_of_eq v.symm)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem chart_variationField (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (α : ℝ × ℝ → M) (t : ℝ)
    (h : ContMDiffAt I₂ I₀ ∞ α (t,0)) (hp : α (t,0) ∈ c.source) :
    fderiv ℝ (fun z => c (α z)) (t,0) ((0:ℝ),(1:ℝ)) =
      chartField c (centerCurve α) (variationField α) t := by
  have e := mfderiv_comp (t,0)
    ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp))
    (h.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at e
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] E => L (0,1)) e

variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)

/-- The variation domain and the genuine geodesic slices. No bound on
the common parameter range is assumed. -/
def IsVariation (α : ℝ × ℝ → M) (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ContMDiffOn I₂ I₀ ∞ α U ∧
    ∀ s : ℝ, IsGeodesicOn D (fun t => α (t,s)) {t | (t,s) ∈ U}

variable {α : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}

private theorem variation_spray_family (var : IsVariation D α U) (u : TM)
    {t s : ℝ} (ht : (t,s) ∈ U) (hp : α (t,s) ∈ (chartAt E u.1).source) :
    let Z := fun z => chartAt (E × E) u (timeLift α z)
    ContDiffAt ℝ ∞ Z (t,s) ∧
      (fun z => fderiv ℝ Z z (1,0)) =ᶠ[𝓝 (t,s)] coordinateSpray D u ∘ Z := by
  let Z := fun z => chartAt (E × E) u (timeLift α z)
  let c := chartAt E u.1
  let d := chartAt (E × E) u
  have hd : d ∈ IsManifold.maximalAtlas I₁ ∞ TM := IsManifold.chart_mem_maximalAtlas u
  have sm (z : ℝ × ℝ) (hz : z ∈ U) (hsrc : α z ∈ c.source) :
      ContDiffAt ℝ ∞ Z z := by
    have hh := timeLift_smoothAt α z (var.2.1.contMDiffAt (var.1.mem_nhds hz))
    have h := (tangent_chart_source u (timeLift α z)).2 hsrc
    exact ((contMDiffAt_of_mem_maximalAtlas hd h).comp z hh).contDiffAt
  refine ⟨sm _ ht hp,?_⟩
  have hα := var.2.1.contMDiffAt (var.1.mem_nhds ht)
  filter_upwards [var.1.mem_nhds ht,hα.continuousAt.preimage_mem_nhds
    (c.open_source.mem_nhds hp)] with z hz hsrc
  have o : IsOpen {r : ℝ | (r,z.2) ∈ U} :=
    var.1.preimage (continuous_id.prodMk continuous_const)
  have eq : (fun r => Z (r,z.2)) =ᶠ[𝓝 z.1]
      fun r => d (tangentLift (E := E) (fun q => α (q,z.2)) r) := by
    filter_upwards [o.mem_nhds (show z.1 ∈ {r : ℝ | (r,z.2) ∈ U} from hz)] with r hr
    exact congrArg d (timeLift_eq α r z.2 (var.2.1.contMDiffAt (var.1.mem_nhds hr)))
  have rate := lift_chart_rate D u (var.2.2 z.2) o hz hsrc
  have rate' := rate.congr_of_eventuallyEq eq
  have et := timeLift_eq α z.1 z.2 (var.2.1.contMDiffAt (var.1.mem_nhds hz))
  change HasDerivAt (fun r => Z (r,z.2))
    (coordinateSpray D u (d (tangentLift (E := E) (fun q => α (q,z.2)) z.1))) z.1 at rate'
  rw [←et] at rate'
  have line : HasDerivAt (fun r : ℝ => (r,z.2)) ((1:ℝ),(0:ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have dl := ((sm z hz hsrc).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1 line
  exact dl.unique rate'

theorem variation_phase_first (var : IsVariation D α U) (u : TM)
    {t : ℝ} (ht : (t,0) ∈ U) (hp : α (t,0) ∈ (chartAt E u.1).source) :
    let Z := fun z => chartAt (E × E) u (timeLift α z)
    (fderiv ℝ Z (t,0) (0,1)).1 =
      chartField (chartAt E u.1) (centerCurve α) (variationField α) t := by
  let Z := fun z => chartAt (E × E) u (timeLift α z)
  let c := chartAt E u.1
  have hα := var.2.1.contMDiffAt (var.1.mem_nhds ht)
  have hZ := (variation_spray_family D var u ht hp).1
  have e : (fun z => (Z z).1) =ᶠ[𝓝 (t,0)] fun z => c (α z) := by
    filter_upwards [hα.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with z hz
    exact congrArg Prod.fst (tangent_chart_formula u (timeLift α z) hz)
  have hf := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp (t,0)
    (hZ.differentiableAt (by simp)).hasFDerivAt
  have ee := congrArg (fun L : (ℝ × ℝ) →L[ℝ] E => L (0,1)) e.fderiv_eq
  change HasFDerivAt (fun z => (Z z).1) _ (t,0) at hf
  rw [hf.fderiv,chart_variationField c (IsManifold.chart_mem_maximalAtlas _) α t hα hp] at ee
  exact ee

include hreg in
private theorem variation_phase_rate (var : IsVariation D α U) (u : TM)
    {t : ℝ} (ht : (t,0) ∈ U) (hp : α (t,0) ∈ (chartAt E u.1).source) :
    let Z := fun z => chartAt (E × E) u (timeLift α z)
    let δ := fun r => fderiv ℝ Z (r,0) (0,1)
    HasDerivAt δ (fderiv ℝ (coordinateSpray D u) (Z (t,0)) (δ t)) t := by
  let Z := fun z => chartAt (E × E) u (timeLift α z)
  let c := chartAt E u.1
  have eq := tangent_chart_formula u (timeLift α (t,0)) hp
  have hbase : (Z (t,0)).1 ∈ c.target := by
    change (chartAt (E × E) u (timeLift α (t,0))).1 ∈ c.target
    rw [eq]
    exact c.map_source hp
  have hX := ((chartSpray_smooth (Module.finBasis ℝ E) c
    (IsManifold.chart_mem_maximalAtlas _) D hreg).contDiffAt
      ((c.open_target.prod isOpen_univ).mem_nhds ⟨hbase,mem_univ _⟩)).differentiableAt (by simp)
  have z := variation_spray_family D var u ht hp
  exact linearized_family Z (coordinateSpray D u) t 0 z.1 hX z.2

include hreg in
theorem variation_phase_second (var : IsVariation D α U) (u : TM)
    {t : ℝ} (ht : (t,0) ∈ U) (hp : α (t,0) ∈ (chartAt E u.1).source) :
    let Z := fun z => chartAt (E × E) u (timeLift α z)
    (fderiv ℝ Z (t,0) (0,1)).2 =
      deriv (chartField (chartAt E u.1) (centerCurve α) (variationField α)) t := by
  let Z := fun z => chartAt (E × E) u (timeLift α z)
  let δ := fun r => fderiv ℝ Z (r,0) (0,1)
  let c := chartAt E u.1
  have line : Continuous (fun r : ℝ => (r,(0:ℝ))) := continuous_id.prodMk continuous_const
  have ho : IsOpen {r : ℝ | (r,0) ∈ U} := var.1.preimage line
  have hγ := (var.2.2 0).1.contMDiffAt (ho.mem_nhds ht)
  have e : (fun r => (δ r).1) =ᶠ[𝓝 t] chartField c (centerCurve α) (variationField α) := by
    filter_upwards [ho.mem_nhds ht,hγ.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hp)] with r hr hsrc
    exact variation_phase_first D var u hr hsrc
  have rate := variation_phase_rate D hreg var u ht hp
  have first := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t rate
  have hΓ := ((chartSymbol_smooth (Module.finBasis ℝ E) c
    (IsManifold.chart_mem_maximalAtlas _) D hreg).contDiffAt
      (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have zform := tangent_chart_formula u (timeLift α (t,0)) hp
  change HasDerivAt (fun r => (δ r).1)
    (fderiv ℝ (coordinateSpray D u) (Z (t,0)) (δ t)).1 t at first
  unfold coordinateSpray at first
  change HasDerivAt (fun r => (δ r).1) (fderiv ℝ
    (spray (fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)))
    (chartAt (E × E) u (timeLift α (t,0))) (δ t)).1 t at first
  rw [zform] at first
  change HasDerivAt (fun r => (δ r).1) (fderiv ℝ
    (spray (fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)))
    (c (α (t,0)),_) ((δ t).1,(δ t).2)).1 t at first
  rw [spray_fderiv _ _ _ _ _ hΓ] at first
  exact ((first.congr_of_eventuallyEq e.symm).deriv).symm

/-- Every jointly smooth genuine affine-geodesic variation gives a
true native Jacobi field on its central open slice. -/
theorem variation_isJacobi (var : IsVariation D α U) :
    IsJacobiOn D hreg htor (centerCurve α) (variationField α) {t | (t,0) ∈ U} := by
  let J : Set ℝ := {t | (t,0) ∈ U}
  have ho : IsOpen J := var.1.preimage (continuous_id.prodMk continuous_const)
  have geo : IsGeodesicOn D (centerCurve α) J := var.2.2 0
  have sm : SmoothOn (centerCurve α) (variationField α) J :=
    fun t ht => (variationField_smoothAt α t (var.2.1.contMDiffAt
      (var.1.mem_nhds ht))).contMDiffWithinAt
  refine ⟨sm,?_⟩
  intro t ht
  let u : TM := timeLift α (t,0)
  let c := chartAt E u.1
  let Z := fun z => chartAt (E × E) u (timeLift α z)
  let δ := fun r => fderiv ℝ Z (r,0) (0,1)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : α (t,0) ∈ c.source := mem_chart_source E _
  have hγ := geo.1.contMDiffAt (ho.mem_nhds ht)
  have e : δ =ᶠ[𝓝 t] chartPhase c (centerCurve α) (variationField α) := by
    filter_upwards [ho.mem_nhds ht,hγ.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hp)] with r hr hsrc
    exact Prod.ext (variation_phase_first D var u hr hsrc)
      (variation_phase_second D hreg var u hr hsrc)
  have rate := variation_phase_rate D hreg var u ht hp
  have rate' := rate.congr_of_eventuallyEq e.symm
  have ef : δ t = chartPhase c (centerCurve α) (variationField α) t := e.eq_of_nhds
  have base := timeLift_eq α t 0 (var.2.1.contMDiffAt (var.1.mem_nhds ht))
  have ep : Z (t,0) = (c (centerCurve α t),chartVelocity c (centerCurve α) t) := by
    dsimp [Z]
    rw [tangent_chart_formula u (timeLift α (t,0)) hp,base]
    rfl
  change HasDerivAt (chartPhase c (centerCurve α) (variationField α))
    (fderiv ℝ (coordinateSpray D u) (Z (t,0)) (δ t)) t at rate'
  rw [ef,ep] at rate'
  exact (jacobi_iff_linearized D hreg htor c hc geo ho sm ht hp).2 rate'

end TruthMines.Core.Geometry.Lorentzian.Jacobi
