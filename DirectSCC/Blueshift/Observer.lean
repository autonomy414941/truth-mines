module

public import DirectSCC.Blueshift.Vertical

/-! # Every label produces a timelike observer escaping to the graph -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M]
  [IsManifold 𝓘(ℝ,Vec4) ∞ M] [T2Space M]
local notation "TM" => TangentBundle 𝓘(ℝ,Vec4) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {G : LorentzianMetric 𝓘(ℝ,Vec4) M} {T : TimeOrientation G}
  {g : Geometry Vec4 M} {F : Vec3 → M} {x : ℝ → M} {p : M} {z w : Vec3} {k n : Vec4}
  {s t b : ℝ}

open TruthMines.StrongCosmicCensorship (joinTimeSpatial4 underGraphCollar4 closedUnderGraphCollar4
  isOpen_underGraphCollar4 isCompact_closedUnderGraphCollar4 underGraphCollar4_subset_closed
  minkowskiInvMat4 spatialProj4_joinTimeSpatial4 continuous_joinTimeSpatial4)
open BlackHoleCauchyHorizonInextendibility (metricInChart4)

variable (C : Collar G T)

omit [T2Space M] in
lemma velocity (hz : z ∈ labels C) (ht : t ∈ Ioo (0:ℝ) 1) :
    curveVelocity (I := I₄) (observer C z) t =
      C.depth • AtlasChart.field C.c (basisVec4 0) (C.c.symm (rise C z t)) := by
  have hh := C.inside (rise_mem C hz ht)
  have hc := contMDiffAt_symm_of_mem_maximalAtlas C.atlas hh
  have hd := mfderiv_comp t (hc.mdifferentiableAt (by simp))
    ((rise_smooth C z t).mdifferentiableAt (by simp))
  have he := rise_velocity C z t
  unfold curveVelocity at *
  rw [observer,hd,AtlasChart.field_eq_inverse_derivative _ C.atlas hh]
  let H : Vec4 →L[ℝ] Vec4 := mfderiv I₄ I₄ C.c.symm (rise C z t)
  exact (congrArg H he).trans (map_smul H _ _)

omit [T2Space M] in
lemma timelike (hz : z ∈ labels C) :
    T.IsFutureTimelikeCurveOn (Ioo 0 1) (observer C z) := by
  constructor
  · intro t ht
    have hh := C.inside (rise_mem C hz ht)
    exact ((contMDiffAt_symm_of_mem_maximalAtlas C.atlas hh).comp _
      (rise_smooth C z t)).contMDiffWithinAt
  intro t ht
  have hh := rise_mem C hz ht
  have hp := C.pinched _ (underGraphCollar4_subset_closed _ _ _ hh) 0 0
  rw [C.agrees hh,show minkowskiInvMat4 0 0 = -1 from rfl] at hp
  let v := AtlasChart.field C.c (basisVec4 0) (C.c.symm (rise C z t))
  have hv : G.form (observer C z t) v v < 0 := by
    have hi := le_trans (le_abs_self _) hp
    change G.form (observer C z t) v v - -1 ≤ 1/500 at hi
    linarith
  rw [velocity C hz ht]
  let L : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (observer C z t)
  let w : Vec4 := T.field (observer C z t)
  change L (C.depth • v) (C.depth • v) < 0 ∧ L w (C.depth • v) < 0
  have hl (r : ℝ) (y : Vec4) : L (r • y) (r • y) = r * (r * L y y) := by
    rw [map_smul (L (r • y)) r y,map_smul L,smul_apply,smul_eq_mul,smul_eq_mul]
  rw [hl,map_smul,smul_eq_mul]
  exact ⟨mul_neg_of_pos_of_neg C.length (mul_neg_of_pos_of_neg C.length hv),
    mul_neg_of_pos_of_neg C.length (C.future _ hh)⟩

omit [T2Space M] in
lemma escapes (hz : z ∈ labels C) : Tendsto (observer C z) (𝓝[<] 1) (cocompact M) := by
  have hc := C.escaping z (Metric.ball_subset_closedBall hz)
  apply hc.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,interval.mono fun _ ht => rise_mem C hz ht⟩
  have he : joinTimeSpatial4 (C.f z) z = rise C z 1 := by simp [rise]
  rw [he]
  exact (rise_smooth C z 1).continuousAt.continuousWithinAt.tendsto

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
