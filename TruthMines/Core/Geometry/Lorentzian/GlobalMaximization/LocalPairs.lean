module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AllCenterChart
public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone

/-! # The closed causal relation and continuous proper time of a joint
normal region

Use the true logarithmic tangent vector (the inverse of the common
Whitehead endpoint map transported through the native chart derivative).
Continuity of this actual tangent-bundle map gives a closed causal
relation and a continuous radial time on the region's pair space.
-/

@[expose] public noncomputable section
open Set Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- A genuine joint Whitehead normal region for the shared connection. -/
structure ConvexNormalRegion (D : Conn) where
  chart : OpenPartialHomeomorph M E
  domain : Set E
  atlas : chart ∈ IsManifold.maximalAtlas I₀ ∞ M
  open_domain : IsOpen domain
  domain_subset : domain ⊆ chart.target
  family : ConvexNormalFamily D chart domain

namespace ConvexNormalRegion

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
variable (R : ConvexNormalRegion D)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} (T : TimeOrientation G)

/-- The common normal target in the actual manifold. -/
def region : Set M := R.chart.symm '' R.domain

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem isOpen_region : IsOpen R.region :=
  R.chart.symm.isOpen_image_of_subset_source R.open_domain R.domain_subset

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem chart_mem {x : M} (hx : x ∈ R.region) : x ∈ R.chart.source := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact R.chart.map_target (R.domain_subset hy)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem coordinates_mem {x : M} (hx : x ∈ R.region) : R.chart x ∈ R.domain := by
  obtain ⟨y,hy,rfl⟩ := hx
  rwa [R.chart.right_inv (R.domain_subset hy)]

/-- The actual normal logarithm in the ordinary chart coordinates. -/
def chartLog (z : R.region × R.region) : E :=
  (R.family.endpoints.symm (R.chart z.1.1,R.chart z.2.1)).2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem chart_continuous : Continuous (fun p : R.region => R.chart p.1) :=
  continuous_iff_continuousAt.2 fun p =>
    (R.chart.continuousAt (R.chart_mem p.2)).comp continuous_subtype_val.continuousAt

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem chartLog_continuous : Continuous R.chartLog := by
  let p : R.region × R.region → E × E := fun z => (R.chart z.1.1,R.chart z.2.1)
  have pc : Continuous p := (R.chart_continuous.comp continuous_fst).prodMk
    (R.chart_continuous.comp continuous_snd)
  refine continuous_iff_continuousAt.2 fun z => ?_
  have h : p z ∈ R.family.endpoints.target :=
    R.family.target_eq ▸ ⟨R.coordinates_mem z.1.2,R.coordinates_mem z.2.2⟩
  have e := R.family.endpoints.symm.continuousAt h
  exact continuous_snd.continuousAt.comp (e.comp pc.continuousAt)

def chartLift (z : R.region × R.region) : TangentBundle I₀ E :=
  TotalSpace.mk' E (R.chart z.1.1) (R.chartLog z)

/-- The logarithm as an actual tangent vector in the tangent bundle of
the manifold, with base point the original first endpoint. -/
def normalVector (z : R.region × R.region) : TangentBundle I₀ M :=
  tangentMap I₀ I₀ R.chart.symm (R.chartLift z)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem normalVector_continuous : Continuous R.normalVector := by
  have lift_c : Continuous R.chartLift :=
    (tangentBundleModelSpaceHomeomorph I₀).symm.continuous.comp
      ((R.chart_continuous.comp continuous_fst).prodMk R.chartLog_continuous)
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hp := R.domain_subset (R.coordinates_mem z.1.2)
  have csm := contMDiffAt_symm_of_mem_maximalAtlas R.atlas hp
  exact ((csm.continuousAt_tangentMap (x₀ := R.chartLift z) (by simp)).comp lift_c.continuousAt)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem normalVector_base (z : R.region × R.region) : (R.normalVector z).1 = z.1.1 :=
  R.chart.left_inv (R.chart_mem z.1.2)

/-- The closed cone test on the genuine normal logarithm. -/
def causalPairs : Set (R.region × R.region) :=
  {z | G.FutureCausalAt (T.field (R.normalVector z).1) (R.normalVector z).2}

/-- The time of the genuine radial curve, with zero for a spacelike
logarithmic vector. Restricted to causal pairs it is the proper time. -/
def radialTime (z : R.region × R.region) : ℝ :=
  Real.sqrt (-G.form (R.normalVector z).1 (R.normalVector z).2 (R.normalVector z).2)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem isClosed_causalPairs : IsClosed (R.causalPairs T) :=
  T.isClosed_future_cone.preimage R.normalVector_continuous

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem radialTime_continuous : Continuous (R.radialTime (G := G)) :=
  Real.continuous_sqrt.comp
    ((G.toPseudoRiemannianMetric.continuous_pair
      ((FiberBundle.continuous_proj E (TangentSpace I₀ : M → Type _)).comp R.normalVector_continuous)
      R.normalVector_continuous R.normalVector_continuous).neg)

/-- Identify the bundle logarithm with the genuine normal chart's
intrinsic logarithm, using the actual chart inverse differential. -/
theorem normalChart_vector (met : G.toPseudoRiemannianMetric.Compatible D)
    (tor : D.torsion = 0) (x : R.region) :
    ∃ N : NormalChartAt G x.1, N.connection = D ∧ N.exp.target = R.region ∧
      ∀ y : R.region, (R.normalVector (x,y)).2 = (N.exp.symm y.1 : E) := by
  obtain ⟨N,hD,ht,hl⟩ := R.family.normalChart G met tor R.atlas R.open_domain
    R.domain_subset x.2
  refine ⟨N,hD,ht,?_⟩
  intro y
  change mfderiv I₀ I₀ R.chart.symm (R.chart x.1) (R.chartLog (x,y)) = _
  have h := hl y.1 y.2
  change mfderiv I₀ I₀ R.chart x.1 (N.exp.symm y.1) = R.chartLog (x,y) at h
  rw [←h]
  have cMD : R.chart.MDifferentiable I₀ I₀ :=
    ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas R.atlas hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
      fun q hq => (contMDiffAt_symm_of_mem_maximalAtlas R.atlas hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  exact (cMD.mfderiv (R.chart_mem x.2)).left_inv _

/-- The closed logarithmic test is exactly the original relative causal
relation on the common normal region, for every pair of endpoints. -/
theorem causalPairs_iff (met : G.toPseudoRiemannianMetric.Compatible D)
    (tor : D.torsion = 0) (z : R.region × R.region) :
    z ∈ R.causalPairs T ↔ T.CausalWithin R.region z.1.1 z.2.1 := by
  obtain ⟨N,_,ht,hv⟩ := R.normalChart_vector met tor z.1
  have qmem : z.2.1 ∈ N.exp.target := ht.symm ▸ z.2.2
  have h := N.causal_iff T (N.exp.map_target qmem)
  rw [N.exp.right_inv qmem,ht] at h
  change G.FutureCausalAt (T.field (R.normalVector z).1) (R.normalVector z).2 ↔ _
  rcases z with ⟨x,y⟩
  rw [R.normalVector_base,hv y]
  exact h.symm

private def transportChain {U V : Set M} (e : U = V) {x y : M}
    (P : T.CausalChainWithin U x y) : T.CausalChainWithin V x y := e ▸ P

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem transportChain_length {U V : Set M} (e : U = V) {x y : M}
    (P : T.CausalChainWithin U x y) : (transportChain T e P).length = P.length := by
  subst V
  rfl

/-- Every chain wholly inside the region is bounded by the continuous
radial time, with no endpoint coordinate hypotheses. -/
theorem chain_bound (met : G.toPseudoRiemannianMetric.Compatible D)
    (tor : D.torsion = 0) (x y : R.region)
    (P : T.CausalChainWithin R.region x.1 y.1) :
    P.length ≤ R.radialTime (G := G) (x,y) := by
  obtain ⟨N,_,ht,hv⟩ := R.normalChart_vector met tor x
  let P' := transportChain T ht.symm P
  have h := N.chain_bound T P'
  have pe : P'.length = P.length := transportChain_length T _ _
  rw [pe] at h
  unfold radialTime
  rw [R.normalVector_base,hv y]
  exact h

end ConvexNormalRegion
end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
