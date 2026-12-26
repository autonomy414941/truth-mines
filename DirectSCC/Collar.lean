module

public import DirectSCC.Graph
public import DirectSCC.Trace
public import TruthMines.Results.NullFaceAttachment.NativeWeak

/-! # Necessary geometry confined to a chart on the smooth spacetime -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

open TruthMines.StrongCosmicCensorship (joinTimeSpatial4 underGraphCollar4 closedUnderGraphCollar4
  isOpen_underGraphCollar4 isCompact_closedUnderGraphCollar4 underGraphCollar4_subset_closed
  minkowskiInvMat4)
open BlackHoleCauchyHorizonInextendibility (metricInChart4)
open NullFaceAttachment.Atlas (entry pull_eq chart_smooth entry_mem)
open AsymptoticallyKasnerInextendibility (pullbackChart4 pullbackChart4_mem_maximalAtlas
  pullbackChart4_symm_ι mfderiv_ι_field_pullbackChart4 cMetricInChart4_continuousOn)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
  [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {G : LorentzianMetric I₄ M} {T : TimeOrientation G}
  {G' : ContinuousLorentzianMetric4 N} {ι : M → N} {γ : ℝ → N}

/-- An intrinsic obstruction test on a smooth development. The top of
the graph escapes in every direction, even along noncausal sequences.
The entries are classical derivatives of the original smooth metric. -/
structure Collar (G : LorentzianMetric I₄ M) (T : TimeOrientation G) where
  f : Vec3 → ℝ
  radius : ℝ
  depth : ℝ
  lip : LipschitzWith 2 f
  center : f 0 = 0
  width : 0 < radius
  length : 0 < depth
  c : OpenPartialHomeomorph M Vec4
  atlas : c ∈ IsManifold.maximalAtlas I₄ ∞ M
  inside : underGraphCollar4 f radius depth ⊆ c.target
  escaping : ∀ x ∈ Metric.closedBall (0:Vec3) radius,
    Tendsto c.symm (𝓝[underGraphCollar4 f radius depth] (joinTimeSpatial4 (f x) x)) (cocompact M)
  future : ∀ y ∈ underGraphCollar4 f radius depth,
    G.form (c.symm y) (T.field (c.symm y)) (AtlasChart.field c (basisVec4 0) (c.symm y)) < 0
  b : Vec4 → Matrix (Fin 4) (Fin 4) ℝ
  agrees : EqOn b (metricInChart4 G.toPseudoRiemannianMetric c) (underGraphCollar4 f radius depth)
  continuous : ∀ i j, ContinuousOn (fun z => b z i j) (closedUnderGraphCollar4 f radius depth)
  normal : b 0 = minkowskiInvMat4
  pinched : ∀ y ∈ closedUnderGraphCollar4 f radius depth, ∀ i j,
    |b y i j - minkowskiInvMat4 i j| ≤ 1 / 500
  finite : ∀ i j a, MemLp (entry (metricInChart4 G.toPseudoRiemannianMetric c) i j a)
    2 (volume.restrict (underGraphCollar4 f radius depth))

lemma escape_top (h : IsProperC0W12LocExtension4 G G' ι)
    (c : OpenPartialHomeomorph N Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ N) (p : M)
    {U : Set Vec4} (hU : U ⊆ (pullbackChart4 (proper h) c hc p).target)
    {y : Vec4} (hy : y ∈ c.target) (ho : c.symm y ∉ range ι) :
    Tendsto (pullbackChart4 (proper h) c hc p).symm (𝓝[U] y) (cocompact M) := by
  intro A hA
  obtain ⟨K,hK,hKA⟩ := mem_cocompact.mp hA
  have hn : c.symm y ∉ ι '' K := fun h => ho (image_subset_range _ _ h)
  have ht : Tendsto c.symm (𝓝[U] y) (𝓝 (c.symm y)) :=
    (c.continuousAt_symm hy).continuousWithinAt
  change ∀ᶠ w in 𝓝[U] y, (pullbackChart4 (proper h) c hc p).symm w ∈ A
  filter_upwards [eventually_mem_nhdsWithin,
    ht.eventually ((hK.image h.smooth_emb.continuous).isClosed.isOpen_compl.eventually_mem hn)]
    with w hw hw'
  exact hKA (fun hk => hw' ⟨_, hk, pullbackChart4_symm_ι (proper h) c hc p (hU hw)⟩)

lemma from_graph (h : IsProperC0W12LocExtension4 G G' ι)
    {z : N} (F : Graph G T G' ι z) : Nonempty (Collar G T) := by
  let c := pullbackChart4 (proper h) F.c F.hc_atlas F.x_def
  let U := underGraphCollar4 F.f F.r (2 * F.τ₀)
  let K := closedUnderGraphCollar4 F.f F.r (2 * F.τ₀)
  let b := AsymptoticallyKasnerInextendibility.cMetricInChart4 (readForm G') F.c
  have hK : IsCompact K := isCompact_closedUnderGraphCollar4 F.hf_lip.continuous _ _
  have hK' : K ⊆ F.c.target := F.hK_ball.trans F.hball_target
  have hu : U ⊆ K := underGraphCollar4_subset_closed _ _ _
  have hop : IsOpen U := isOpen_underGraphCollar4 F.hf_lip.continuous _ _
  have hs : U ⊆ c.target := fun _ hy => ⟨hK' (hu hy),F.hU_range hy⟩
  have eq : EqOn b (metricInChart4 G.toPseudoRiemannianMetric c) U :=
    fun _ hy => pull_eq (proper h) F.hc_atlas F.x_def (hs hy)
  refine ⟨F.f,F.r,2 * F.τ₀,F.hf_lip,F.hf_zero,F.hr_pos,mul_pos (by norm_num) F.hτ₀_pos,c,
    pullbackChart4_mem_maximalAtlas (proper h) F.c F.hc_atlas F.x_def, hs,
    ?_, ?_, b, eq, ?_, F.hmetric_zero, fun y hy => F.hM_near y (F.hK_ball hy), ?_⟩
  · intro x hx
    exact escape_top h F.c F.hc_atlas F.x_def hs (F.hball_target (F.hgraph_exit x hx).1)
      (F.hgraph_exit x hx).2
  · intro y hy
    have hsrc : c.symm y ∈ c.source := c.map_target (hs hy)
    have he : F.c (ι (c.symm y)) = y := c.right_inv (hs hy)
    rw [← h.isometry, mfderiv_ι_field_pullbackChart4 (proper h) F.c F.hc_atlas F.x_def hsrc]
    exact F.hT_collar (c.symm y) hsrc (he.symm ▸ hy)
  · intro i j
    exact (cMetricInChart4_continuousOn (readForm G') F.c F.hc_atlas i j).mono hK'
  intro i j a
  have hc := entry_mem hK hK' hop hu
    (fun _ hy => chart_smooth (proper h) F.hc_atlas F.x_def (hs hy))
    (weak h) F.hc_atlas i j a
  apply hc.ae_eq
  apply (ae_restrict_iff' hop.measurableSet).mpr
  apply Eventually.of_forall
  intro y hy
  have he : (fun t => b t i j) =ᶠ[𝓝 y] fun t => metricInChart4 G.toPseudoRiemannianMetric c t i j :=
    (hop.eventually_mem hy).mono (fun t ht =>
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) (eq ht))
  exact congrArg (fun A : Vec4 →L[ℝ] ℝ => A (basisVec4 a)) he.fderiv_eq

theorem collar [T2Space M] (h : ∀ x y, IsCompact (T.causalDiamond x y))
    (he : IsFutureC0W12LocExtendible4 G T) : Nonempty (Collar G T) := by
  obtain ⟨N,t,hN,hs,hc,c,hm,g,ι,hi,z,hz⟩ := he
  exact from_graph hi (Classical.choice (graph h hi hz))

end Direct
end TruthMines.Results.StrongCosmicCensorship
