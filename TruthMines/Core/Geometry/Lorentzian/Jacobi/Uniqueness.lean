module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Variation

/-! # Initial-value uniqueness of native Jacobi fields

The chart linearized system is the ordinary first-order linear ODE
on the actual chart phase variables. Equality of covariant initial
data and chart phase data is proved in every chart. Local uniqueness
then propagates through the entire connected geodesic interval.
-/

@[expose] public noncomputable section
open Set Filter Bundle Metric
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.Jacobi
open GeodesicExponential GeodesicFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)
variable {γ : ℝ → M} {V W : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)}
  {J : Set ℝ} {t : ℝ}

/-- Equality of native position and covariant time derivative is exactly
equality of the chart's first-order initial data. -/
theorem chartPhase_eq_iff (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hp : γ t ∈ c.source)
    (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hV : SmoothAt γ V t) (hW : SmoothAt γ W t) :
    chartPhase c γ V t = chartPhase c γ W t ↔
      V t = W t ∧ alongRate D γ V t = alongRate D γ W t := by
  have inject (L K : (s : ℝ) → TangentSpace I₀ (γ s))
      (e : chartField c γ L t = chartField c γ K t) : L t = K t :=
    (AtlasChart.deriv_invertible c hc hp).injective e
  constructor
  · intro h
    have h1 : chartField c γ V t = chartField c γ W t := congrArg Prod.fst h
    have h2 : deriv (chartField c γ V) t = deriv (chartField c γ W) t := congrArg Prod.snd h
    refine ⟨inject V W h1,inject _ _ ?_⟩
    rw [alongRate_chart D c hc hp hg hV,alongRate_chart D c hc hp hg hW,h1,h2]
  · rintro ⟨h1,h2⟩
    have e1 : chartField c γ V t = chartField c γ W t := congrArg (mvfderiv I₀ c (γ t)) h1
    have e2 : chartField c γ (alongRate D γ V) t =
        chartField c γ (alongRate D γ W) t := congrArg (mvfderiv I₀ c (γ t)) h2
    rw [alongRate_chart D c hc hp hg hV,alongRate_chart D c hc hp hg hW,e1] at e2
    exact Prod.ext e1 (add_right_cancel e2)

include hreg in
/-- Smoothness of the existing linearized chart spray along any smooth
central curve, on each actual chart interval. -/
theorem linearized_chart_smooth (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {a b : ℝ} (hg : ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ γ (Ioo a b))
    (src : MapsTo γ (Ioo a b) c.source) :
    ContDiffOn ℝ 1 (fun q : ℝ × (E × E) =>
      fderiv ℝ (spray (fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)))
        (c (γ q.1),chartVelocity c γ q.1) q.2) (Ioo a b ×ˢ (univ : Set (E × E))) := by
  let Γ := fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
  intro q hq
  have hγ := hg.contMDiffAt (isOpen_Ioo.mem_nhds hq.1)
  have hp := src hq.1
  have hpos := ((contMDiffAt_of_mem_maximalAtlas hc hp).comp q.1 hγ).contDiffAt
  have hV : SmoothAt γ (curveVelocity (I := I₀) γ) q.1 := by
    unfold SmoothAt fieldLift
    have h := tangentLift_smoothAt hγ
    rw [modelWithCornersSelf_prod] at h
    exact h
  have hvel : ContDiffAt ℝ ∞ (chartVelocity c γ) q.1 := chartField_smoothAt c hc hp hV
  have hφ : ContDiffAt ℝ ∞ (fun s => (c (γ s),chartVelocity c γ s)) q.1 :=
    hpos.prodMk hvel
  have sm : ContDiffAt ℝ ∞ (spray Γ) (c (γ q.1),chartVelocity c γ q.1) :=
    (chartSpray_smooth (Module.finBasis ℝ E) c hc D hreg).contDiffAt
      ((c.open_target.prod isOpen_univ).mem_nhds ⟨c.map_source hp,mem_univ _⟩)
  have d := sm.fderiv_right (m := 1) (by simp)
  have hφ' : ContDiffAt ℝ 1 (fun z : ℝ × (E × E) => (c (γ z.1),chartVelocity c γ z.1)) q :=
    (hφ.of_le (by simp)).comp q contDiff_fst.contDiffAt
  exact ((d.comp q hφ').clm_apply contDiff_snd.contDiffAt).contDiffWithinAt

private theorem jacobi_local_unique
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {a b t₀ : ℝ} (sub : Ioo a b ⊆ J) (oJ : IsOpen J)
    (geo : IsGeodesicOn D γ J) (hV : IsJacobiOn D hreg htor γ V J)
    (hW : IsJacobiOn D hreg htor γ W J)
    (src : MapsTo γ (Ioo a b) c.source) (ht₀ : t₀ ∈ Ioo a b)
    (e : V t₀ = W t₀ ∧ alongRate D γ V t₀ = alongRate D γ W t₀) :
    ∀ t ∈ Ioo a b, V t = W t ∧ alongRate D γ V t = alongRate D γ W t := by
  let X := fun q : ℝ × (E × E) =>
    fderiv ℝ (spray (fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)))
      (c (γ q.1),chartVelocity c γ q.1) q.2
  let Ω := Ioo a b ×ˢ (univ : Set (E × E))
  have hX : ContDiffOn ℝ 1 X Ω := linearized_chart_smooth D hreg c hc (geo.1.mono sub) src
  have data (L K : (s : ℝ) → TangentSpace I₀ (γ s)) (hL : SmoothOn γ L J)
      (hK : SmoothOn γ K J) (t : ℝ) (ht : t ∈ Ioo a b) :=
    chartPhase_eq_iff D c hc (src ht) (geo.1.contMDiffAt (oJ.mem_nhds (sub ht)))
      (hL.contMDiffAt (oJ.mem_nhds (sub ht))) (hK.contMDiffAt (oJ.mem_nhds (sub ht)))
  have solve (L : (s : ℝ) → TangentSpace I₀ (γ s)) (hL : IsJacobiOn D hreg htor γ L J)
      (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (chartPhase c γ L) (X (t,chartPhase c γ L t)) t ∧
        (t,chartPhase c γ L t) ∈ Ω :=
    ⟨(jacobi_iff_linearized D hreg htor c hc geo oJ hL.1 (sub ht) (src ht)).1 (hL.2 t (sub ht)),
      ⟨ht,mem_univ _⟩⟩
  have eq := TruthMines.Core.Analysis.ODE.eqOn_of_hasDerivAt_Ioo
    (isOpen_Ioo.prod isOpen_univ) hX ht₀ (solve V hV) (solve W hW)
      ((data V W hV.1 hW.1 t₀ ht₀).2 e)
  exact fun t ht => (data V W hV.1 hW.1 t ht).1 (eq ht)

variable [T2Space M]
attribute [local instance] tangentProductT2

/-- Native Jacobi fields with the same two initial tangent vectors agree
on the entire open connected geodesic interval. This includes intervals
that cross arbitrarily many coordinate charts. -/
theorem jacobi_unique (oJ : IsOpen J) (ord : J.OrdConnected) (geo : IsGeodesicOn D γ J)
    (hV : IsJacobiOn D hreg htor γ V J) (hW : IsJacobiOn D hreg htor γ W J)
    (ht : t ∈ J) (init : V t = W t ∧ alongRate D γ V t = alongRate D γ W t) :
    ∀ s ∈ J, V s = W s ∧ alongRate D γ V s = alongRate D γ W s := by
  let A (L : (s : ℝ) → TangentSpace I₀ (γ s)) (s : J) : TM × TM :=
    (fieldLift γ L s.1,fieldLift γ (alongRate D γ L) s.1)
  let S : Set J := {s | A V s = A W s}
  have iffData (s : J) : s ∈ S ↔
      V s.1 = W s.1 ∧ alongRate D γ V s.1 = alongRate D γ W s.1 := by
    constructor
    · intro h
      have e := congrArg (fun q : TM × TM => ((q.1.2 : E),(q.2.2 : E))) h
      exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
    · rintro ⟨h1,h2⟩
      exact Prod.ext (TotalSpace.ext rfl (heq_of_eq h1)) (TotalSpace.ext rfl (heq_of_eq h2))
  have cont (L : (s : ℝ) → TangentSpace I₀ (γ s)) (hL : SmoothOn γ L J) :
      Continuous (A L) := by
    have hL' := alongRate_smoothOn D hreg oJ geo.1 hL
    exact (hL.continuousOn.domRestrict).prodMk (hL'.continuousOn.domRestrict)
  have cls : IsClosed S := isClosed_eq (cont V hV.1) (cont W hW.1)
  have opn : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    let c := chartAt E (γ s.1)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hp : γ s.1 ∈ c.source := mem_chart_source E _
    have hγ := geo.1.contMDiffAt (oJ.mem_nhds s.2)
    have hn : J ∩ γ ⁻¹' c.source ∈ 𝓝 s.1 :=
      inter_mem (oJ.mem_nhds s.2) (hγ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp))
    obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.1 hn
    rw [Real.ball_eq_Ioo] at sub
    have ht₀ : s.1 ∈ Ioo (s.1-ε) (s.1+ε) := ⟨by linarith,by linarith⟩
    have e := jacobi_local_unique D hreg htor c hc (fun r hr => (sub hr).1) oJ geo hV hW
      (fun r hr => (sub hr).2) ht₀ ((iffData s).1 hs)
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds ht₀)) ?_
    exact fun r hr => (iffData r).2 (e r.1 hr)
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp ord.isPreconnected
  have ne : S.Nonempty := ⟨⟨t,ht⟩,(iffData ⟨t,ht⟩).2 init⟩
  have all : S = univ := (isClopen_iff.mp ⟨cls,opn⟩).resolve_left ne.ne_empty
  exact fun s hs => (iffData ⟨s,hs⟩).1 (by rw [all]; trivial)

end TruthMines.Core.Geometry.Lorentzian.Jacobi
