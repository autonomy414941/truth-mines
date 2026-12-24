module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.FundamentalTheorem
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.CauchyTime
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A native smooth future timelike vector field

The given time orientation need only be continuous. The actual future
timelike cone is convex in every genuine tangent fiber; smooth constant
chart fields give local selections. Mathlib's smooth convex bundle
selection produces a smooth global field without changing the cones.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CauchySplitting
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} (T : TimeOrientation G)

/-- The open future timelike cone in the actual tangent fiber. -/
def timelikeCone (p : M) : Set (TangentSpace I₀ p) :=
  {v | G.form p v v < 0 ∧ G.form p (T.field p) v < 0}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- The future timelike cone is convex; the mixed metric pairing of
future vectors is nonpositive and at least one convex coefficient is
positive. -/
theorem timelikeCone_convex (p : M) : Convex ℝ (timelikeCone T p) := by
  intro u hu v hv a b ha hb hab
  change G.form p u u < 0 ∧ G.form p (T.field p) u < 0 at hu
  change G.form p v v < 0 ∧ G.form p (T.field p) v < 0 at hv
  by_cases az : a = 0
  · have bz : b = 1 := by linarith
    subst a; subst b
    simpa only [zero_smul,one_smul,zero_add,timelikeCone,mem_ofPred_eq] using hv
  have ap : 0 < a := lt_of_le_of_ne ha (Ne.symm az)
  have mix := G.future_pair_nonpos (T.timelike p) ⟨hu.1.le,hu.2.le⟩ ⟨hv.1.le,hv.2.le⟩
  change G.form p (a • u+b • v) (a • u+b • v) < 0 ∧
    G.form p (T.field p) (a • u+b • v) < 0
  have eq : G.form p (a • u+b • v) (a • u+b • v) =
      a^2*G.form p u u+b^2*G.form p v v+2*a*b*G.form p u v := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,G.symmetric p v u]
    ring
  constructor
  · rw [eq]
    have h₁ := mul_neg_of_pos_of_neg (sq_pos_of_pos ap) hu.1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hv.1.le
    have h₃ := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*a*b) mix
    linarith only [h₁,h₂,h₃]
  · simp only [map_add,map_smul,smul_eq_mul]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ap hu.2)
      (mul_nonpos_of_nonneg_of_nonpos hb hv.2.le)

omit [T2Space M] in
theorem local_timelike_section (p : M) :
    ∃ U ∈ 𝓝 p, ∃ X : (q : M) → TangentSpace I₀ q,
      ContMDiffOn I₀ (𝓘(ℝ,E)).tangent ∞ (fun q => TotalSpace.mk' E q (X q)) U ∧
        ∀ q ∈ U, X q ∈ timelikeCone T q := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  obtain ⟨C⟩ := CausalRelations.exists_futureChartControl T c hc (c.map_source hp)
  let U := c.source ∩ c ⁻¹' Metric.ball (c p) C.radius
  have oU : IsOpen U := c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have pU : p ∈ U := ⟨hp,Metric.mem_ball_self C.radius_pos⟩
  refine ⟨U,oU.mem_nhds pU,AtlasChart.field c C.axis,?_,?_⟩
  · intro q hq
    exact (AtlasChart.field_smooth c hc C.axis hq.1).contMDiffWithinAt
  · intro q hq
    have h := C.axis_future (c q) hq.2
    rw [←AtlasChart.field_eq_inverse_derivative c hc (c.map_source hq.1) C.axis,c.left_inv hq.1] at h
    exact h

/-- Smooth future timelike sections exist for the original continuous
time orientation, by genuine convex smooth section selection. -/
theorem exists_smooth_timelike_field [SigmaCompactSpace M] :
    ∃ X : (p : M) → TangentSpace I₀ p,
      ContMDiff I₀ (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (X p)) ∧
        ∀ p, X p ∈ timelikeCone T p := by
  obtain ⟨X,hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (n := (⊤ : ℕ∞)) I₀ (TangentSpace I₀ : M → Type _) (timelikeCone T)
    (timelikeCone_convex T) (local_timelike_section T)
  exact ⟨fun p => X p,X.contMDiff,hX⟩

/-- A genuine maximal flow whose actual native tangent field is future
timelike everywhere. Completeness of the parameter interval is not
assumed. -/
structure TimelikeMaximalFlow where
  field : (p : M) → TangentSpace I₀ p
  future : ∀ p, field p ∈ timelikeCone T p
  native : ManifoldFlow.NativeMaximalFlow field

theorem exists_timelike_maximal_flow [SigmaCompactSpace M] : Nonempty (TimelikeMaximalFlow T) := by
  obtain ⟨X,hX,hfuture⟩ := exists_smooth_timelike_field T
  exact ⟨⟨X,hfuture,ManifoldFlow.fundamental_theorem_on_flows hX⟩⟩

end TruthMines.Core.Geometry.Lorentzian.CauchySplitting
