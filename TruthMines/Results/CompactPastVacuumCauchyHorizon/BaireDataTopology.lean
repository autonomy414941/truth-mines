module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.Statement
public import TruthMines.Results.CompactPastVacuumCauchyHorizon.AutomaticCompleteness
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ChartData
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondTensor
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Complete Metrizability and Baire Category of All-Order Weighted Smooth Vacuum Initial Data

This module proves that for any smooth Hausdorff asymptotically flat 3-manifold `(S, E)`, the
all-order symbol-bounded Einstein vacuum initial data space
`(AsymptoticallyFlatVacuumData3 E, weightedSmoothTopology3 E)` from `Statement.lean` is completely
metrizable (`TopologicalSpace.IsCompletelyMetrizableSpace`) and therefore a `BaireSpace`—without
assuming separability (as weighted symbol spaces `O(‖x‖^{-1-m})` are non-separable Fréchet-type
manifolds). Moreover, for every subset `C ⊆ S`, the protected initial-data fiber
`protectedFiber3 E C D₀ = {D | D|_C = D₀|_C}` is closed in `weightedSmoothTopology3 E`, hence
itself completely metrizable and a `BaireSpace`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

open Set Filter Topology Bundle
open scoped Manifold ContDiff BigOperators Matrix

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

open TruthMines.Core.Geometry.Lorentzian

local notation "I₃" => 𝓘(ℝ, Vec3)
local notation "Bilin3" => (Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)
local notation "Jet3" => fun m =>
  ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec3) (Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ)

/-! ### 1. Basic Chart Identities, Extensionality, and Finite Core Cover -/

/-- Extensionality of `AsymptoticallyFlatVacuumData3 E` from equality of the metric bilinear form
and second fundamental form at every point of `S`. -/
theorem asymptoticallyFlatVacuumData3_ext
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S}
    {D₁ D₂ : AsymptoticallyFlatVacuumData3 E}
    (hform : ∀ s : S, D₁.toVacuumInitialData.metric.form s = D₂.toVacuumInitialData.metric.form s)
    (hsec : ∀ s : S, D₁.toVacuumInitialData.second s = D₂.toVacuumInitialData.second s) :
    D₁ = D₂ := by
  rcases D₁ with ⟨⟨⟨f₁, sf₁, sym₁, nd₁⟩, pos₁, k₁, sk₁, symk₁, con₁⟩, comp₁, dec₁⟩
  rcases D₂ with ⟨⟨⟨f₂, sf₂, sym₂, nd₂⟩, pos₂, k₂, sk₂, symk₂, con₂⟩, comp₂, dec₂⟩
  have hf : f₁ = f₂ := funext hform
  subst hf
  have hk : k₁ = k₂ := funext hsec
  subst hk
  rfl

/-- Openness of `coreSeminormBall3` in `weightedSmoothTopology3 E`. -/
theorem isOpen_coreSeminormBall3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    {c : OpenPartialHomeomorph S Vec3} (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {K : Set Vec3} (hK : IsCompact K) (hKt : K ⊆ c.target)
    (m : ℕ) (D₀ : AsymptoticallyFlatVacuumData3 E) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen (AsymptoticallyFlatVacuumData3 E) (weightedSmoothTopology3 E)
      (coreSeminormBall3 E c K m D₀ ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    (Or.inl ⟨c, K, m, D₀, ε, hc, hK, hKt, hε, rfl⟩)

/-- Openness of `endSeminormBall3` in `weightedSmoothTopology3 E`. -/
theorem isOpen_endSeminormBall3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (a : Fin E.numEnds) (m : ℕ)
    (D₀ : AsymptoticallyFlatVacuumData3 E) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen (AsymptoticallyFlatVacuumData3 E) (weightedSmoothTopology3 E)
      (endSeminormBall3 E a m D₀ ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    (Or.inr ⟨a, m, D₀, ε, hε, rfl⟩)

/-- On `c.target` for any maximal-atlas chart `c`, `chartBilin3 c g.form` coincides with
`AtlasChart.metricInChart g c`. -/
lemma chartBilin3_eq_metricInChart
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g : PseudoRiemannianMetric I₃ S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) {y : Vec3} (hy : y ∈ c.target) :
    chartBilin3 c g.form y = AtlasChart.metricInChart g c y := by
  ext u v
  unfold chartBilin3 AtlasChart.metricInChart
  have h1 := AtlasChart.field_eq_inverse_derivative c hc hy u
  have h2 := AtlasChart.field_eq_inverse_derivative c hc hy v
  change g.form (c.symm y) (mfderiv I₃ I₃ c.symm y u) (mfderiv I₃ I₃ c.symm y v) =
    g.form (c.symm y) (AtlasChart.field c u (c.symm y)) (AtlasChart.field c v (c.symm y))
  rw [h1, h2]

/-- On `c.target` for any maximal-atlas chart `c`, `chartBilin3 c K` coincides with
`SpacelikeMarking.bilinearInChart c K`. -/
lemma chartBilin3_eq_bilinearInChart
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (K : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) {y : Vec3} (hy : y ∈ c.target) :
    chartBilin3 c K y = SpacelikeMarking.bilinearInChart c K y := by
  ext u v
  unfold chartBilin3 SpacelikeMarking.bilinearInChart
  have h1 := AtlasChart.field_eq_inverse_derivative c hc hy u
  have h2 := AtlasChart.field_eq_inverse_derivative c hc hy v
  change K (c.symm y) (mfderiv I₃ I₃ c.symm y u) (mfderiv I₃ I₃ c.symm y v) =
    K (c.symm y) (AtlasChart.field c u (c.symm y)) (AtlasChart.field c v (c.symm y))
  rw [h1, h2]

/-- Smoothness of `chartBilin3 c D.metric.form` on `c.target` for `c ∈ maximalAtlas`. -/
lemma contDiffOn_chartBilin3_metric
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (D : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) :
    ContDiffOn ℝ ∞ (chartBilin3 c D.metric.form) c.target :=
  (AtlasChart.metricInChart_smooth D.metric c hc).congr fun _ hy =>
    chartBilin3_eq_metricInChart D.metric c hc hy

/-- Smoothness of `chartBilin3 c D.second` on `c.target` for `c ∈ maximalAtlas`. -/
lemma contDiffOn_chartBilin3_second
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (D : VacuumInitialData Vec3 S) (c : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) :
    ContDiffOn ℝ ∞ (chartBilin3 c D.second) c.target :=
  (SpacelikeMarking.bilinearInChart_smooth c hc D.second D.second_smooth).congr fun _ hy =>
    chartBilin3_eq_bilinearInChart D.second c hc hy

/-- Recovery of `B (c.symm y)` from `chartBilin3 c B y` at any `y ∈ c.target`. -/
lemma recover_from_chartBilin3_symm
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (B : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    {y : Vec3} (hy : y ∈ c.target)
    (u v : TangentSpace I₃ (c.symm y)) :
    B (c.symm y) u v =
      chartBilin3 c B y (mfderiv I₃ I₃ c (c.symm y) u) (mfderiv I₃ I₃ c (c.symm y) v) := by
  unfold chartBilin3
  let u_vec : Vec3 := mfderiv I₃ I₃ c (c.symm y) u
  let v_vec : Vec3 := mfderiv I₃ I₃ c (c.symm y) v
  have hu : mfderiv I₃ I₃ c.symm y u_vec = u :=
    (AtlasChart.field_eq_inverse_derivative c hc hy u_vec).symm.trans
      ((AtlasChart.deriv_invertible c hc (c.map_target hy)).inverse_apply_self u)
  have hv : mfderiv I₃ I₃ c.symm y v_vec = v :=
    (AtlasChart.field_eq_inverse_derivative c hc hy v_vec).symm.trans
      ((AtlasChart.deriv_invertible c hc (c.map_target hy)).inverse_apply_self v)
  change B (c.symm y) u v =
    B (c.symm y) (mfderiv I₃ I₃ c.symm y u_vec) (mfderiv I₃ I₃ c.symm y v_vec)
  rw [hu, hv]

/-- Pointwise equality `B₁ s = B₂ s` at `s ∈ c.source` from equality of `chartBilin3` at `c s`. -/
lemma eq_at_of_chartBilin3_eq
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {B₁ B₂ : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ}
    {s : S} (hs : s ∈ c.source)
    (heq : chartBilin3 c B₁ (c s) = chartBilin3 c B₂ (c s)) :
    B₁ s = B₂ s := by
  have hy : c s ∈ c.target := c.map_source hs
  have hsymm : B₁ (c.symm (c s)) = B₂ (c.symm (c s)) := by
    ext u v
    rw [recover_from_chartBilin3_symm c hc B₁ hy u v,
      recover_from_chartBilin3_symm c hc B₂ hy u v, heq]
  exact Eq.mp (congrArg (fun p : S => B₁ p = B₂ p) (c.left_inv hs)) hsymm

/-- Transition formula relating `chartBilin3 c B x` to `chartBilin3 d B (d (c.symm x))` on the
overlap `x ∈ c.target` with `c.symm x ∈ d.source`. -/
lemma chartBilin3_transition_apply
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c d : OpenPartialHomeomorph S Vec3)
    (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) (hd : d ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (B : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    {x : Vec3} (hxc : x ∈ c.target) (hxd : c.symm x ∈ d.source) :
    chartBilin3 c B x =
      (chartBilin3 d B (d (c.symm x))).bilinearComp
        (fderiv ℝ (d ∘ c.symm) x) (fderiv ℝ (d ∘ c.symm) x) := by
  have hO : c.target ∩ c.symm ⁻¹' d.source ∈ 𝓝 x :=
    Filter.inter_mem (c.open_target.mem_nhds hxc)
      ((c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hxc)).preimage_mem_nhds
        (d.open_source.mem_nhds hxd))
  have hev : Filter.EventuallyEq (𝓝 x) (c.symm : Vec3 → S) (d.symm ∘ (d ∘ c.symm)) := by
    filter_upwards [hO] with z hz
    exact (d.left_inv hz.2).symm
  have hpt : d.symm (d (c.symm x)) = c.symm x := d.left_inv hxd
  have hsm_cs : ContMDiffAt I₃ I₃ ∞ c.symm x :=
    contMDiffAt_symm_of_mem_maximalAtlas hc hxc
  have hsm_d : ContMDiffAt I₃ I₃ ∞ d (c.symm x) :=
    contMDiffAt_of_mem_maximalAtlas hd hxd
  have hsm_ds : ContMDiffAt I₃ I₃ ∞ d.symm (d (c.symm x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hd (d.map_source hxd)
  have hmf : mfderiv I₃ I₃ c.symm x =
      (mfderiv I₃ I₃ d.symm (d (c.symm x))).comp (fderiv ℝ (d ∘ c.symm) x) := by
    rw [hev.mfderiv_eq,
      mfderiv_comp x (hsm_ds.mdifferentiableAt (by simp))
        ((hsm_d.comp x hsm_cs).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    ext w
    rfl
  ext u v
  unfold chartBilin3
  change B (c.symm x) (mfderiv I₃ I₃ c.symm x u) (mfderiv I₃ I₃ c.symm x v) =
    B (d.symm (d (c.symm x)))
      (mfderiv I₃ I₃ d.symm (d (c.symm x)) (fderiv ℝ (d ∘ c.symm) x u))
      (mfderiv I₃ I₃ d.symm (d (c.symm x)) (fderiv ℝ (d ∘ c.symm) x v))
  rw [hpt, hmf]
  rfl

/-- Finite maximal-atlas chart-ball cover of `E.core`: each `closedBall (y j) (2 * r j)` sits
inside `(c j).target`, while the half-radius open balls `ball (y j) (r j)` cover `E.core`. -/
structure CoreCover3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) where
  L : ℕ
  c : Fin L → OpenPartialHomeomorph S Vec3
  y : Fin L → Vec3
  r : Fin L → ℝ
  hc : ∀ j : Fin L, c j ∈ IsManifold.maximalAtlas I₃ ∞ S
  hr : ∀ j : Fin L, 0 < r j
  hball_sub : ∀ j : Fin L, Metric.closedBall (y j) (2 * r j) ⊆ (c j).target
  hcore_sub : E.core ⊆ ⋃ j : Fin L, (c j).source ∩ (c j) ⁻¹' Metric.ball (y j) (r j)

/-- Existence of a finite smooth chart-ball cover of `E.core`. -/
lemma exists_coreCover3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) : Nonempty (CoreCover3 E) := by
  classical
  have hpoint : ∀ s : S, ∃ (c : OpenPartialHomeomorph S Vec3) (ρ : ℝ),
      c ∈ IsManifold.maximalAtlas I₃ ∞ S ∧ s ∈ c.source ∧ 0 < ρ ∧
      Metric.closedBall (c s) (2 * ρ) ⊆ c.target := by
    intro s
    let c := chartAt Vec3 s
    have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas s
    have hs : s ∈ c.source := mem_chart_source Vec3 s
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp c.open_target (c s) (c.map_source hs)
    refine ⟨c, δ / 3, hc, hs, by linarith, fun z hz => hball ?_⟩
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    linarith
  choose c_pt ρ_pt hc_pt hs_pt hρ_pt hsub_pt using hpoint
  let V : S → Set S := fun s => (c_pt s).source ∩ (c_pt s) ⁻¹' Metric.ball (c_pt s s) (ρ_pt s)
  have hV_open : ∀ s : S, IsOpen (V s) := fun s =>
    (c_pt s).continuousOn.isOpen_inter_preimage (c_pt s).open_source Metric.isOpen_ball
  have hV_mem : ∀ s ∈ E.core, s ∈ V s := fun s _ =>
    ⟨hs_pt s, Metric.mem_ball_self (hρ_pt s)⟩
  obtain ⟨F, hF_sub⟩ := E.isCompact_core.elim_finite_subcover V hV_open
    (fun s hs => Set.mem_iUnion.mpr ⟨s, hV_mem s hs⟩)
  let ev := F.equivFin
  let efinv : Fin F.card → {x // x ∈ F} := F.equivFin.symm
  refine ⟨{
    L := F.card
    c := fun j => c_pt (efinv j).1
    y := fun j => c_pt (efinv j).1 (efinv j).1
    r := fun j => ρ_pt (efinv j).1
    hc := fun j => hc_pt (efinv j).1
    hr := fun j => hρ_pt (efinv j).1
    hball_sub := fun j => hsub_pt (efinv j).1
    hcore_sub := fun s hs => by
      have hm := hF_sub hs
      simp only [Set.mem_iUnion] at hm ⊢
      rcases hm with ⟨p, hpF, hsp⟩
      exact ⟨ev ⟨p, hpF⟩, by simpa [V, efinv, ev, Equiv.symm_apply_apply] using hsp⟩
  }⟩

/-- Every point `s ∈ S` lies either in an inner core chart ball `ball (y j) (r j)` or in an open
end chart domain `{E.R₀ + 1 < ‖x‖}`. -/
lemma coverPoint3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) (s : S) :
    (∃ j : Fin cov.L, s ∈ (cov.c j).source ∧ cov.c j s ∈ Metric.ball (cov.y j) (cov.r j)) ∨
    (∃ a : Fin E.numEnds, s ∈ (E.endChart a).source ∧ E.R₀ + 1 < ‖E.endChart a s‖) := by
  by_cases hs : s ∈ E.core
  · left
    have hm := cov.hcore_sub hs
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage] at hm
    exact hm
  · right
    have hm := E.compl_core_subset hs
    simp only [Set.mem_iUnion, Set.mem_image] at hm
    rcases hm with ⟨a, x, hx_gt, rfl⟩
    change E.R₀ + 1 < ‖x‖ at hx_gt
    have hxt : x ∈ (E.endChart a).target := by
      rw [E.endChart_target a]
      change E.R₀ < ‖x‖
      linarith
    refine ⟨a, (E.endChart a).map_target hxt, ?_⟩
    rw [(E.endChart a).right_inv hxt]
    exact hx_gt

/-! ### 2. Ambient Banach-Jet Product Space, Rayleigh Gauges, and `jetEmbed3` -/

/-- Compact `2 r_j`-ball `K_j ⊆ (cov.c j).target`. -/
def coreBallSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) (j : Fin cov.L) : Set Vec3 :=
  Metric.closedBall (cov.y j) (2 * cov.r j)

/-- Closed exterior end domain `{x ∈ Vec3 : E.R₀ + 1 ≤ ‖x‖}`. -/
def endDomainSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) : Set Vec3 :=
  {x : Vec3 | E.R₀ + 1 ≤ ‖x‖}

/-- Compact exterior end annulus `{x ∈ Vec3 : E.R₀ + 1 ≤ ‖x‖ ≤ E.R₀ + 2 + N}`. -/
def endAnnulusSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (N : ℕ) : Set Vec3 :=
  {x : Vec3 | E.R₀ + 1 ≤ ‖x‖ ∧ ‖x‖ ≤ E.R₀ + 2 + (N : ℝ)}

lemma isCompact_coreBallSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) (j : Fin cov.L) :
    IsCompact (coreBallSet3 cov j) :=
  isCompact_closedBall _ _

lemma nonempty_coreBallSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) (j : Fin cov.L) :
    (coreBallSet3 cov j).Nonempty :=
  ⟨cov.y j, Metric.mem_closedBall_self (by linarith [cov.hr j])⟩

lemma endDomainSet3_subset_target {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (a : Fin E.numEnds) :
    endDomainSet3 E ⊆ (E.endChart a).target := by
  intro x hx
  rw [E.endChart_target a]
  change E.R₀ < ‖x‖
  change E.R₀ + 1 ≤ ‖x‖ at hx
  linarith

private def unitVec3_zero : Vec3 := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_unitVec3_zero : ‖unitVec3_zero‖ = 1 := by
  simp [unitVec3_zero]

lemma nonempty_endDomainSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) :
    (endDomainSet3 E).Nonempty := by
  refine ⟨(E.R₀ + 1) • unitVec3_zero, ?_⟩
  change E.R₀ + 1 ≤ ‖(E.R₀ + 1) • unitVec3_zero‖
  rw [norm_smul, norm_unitVec3_zero, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith [E.hR₀_pos])]

lemma isCompact_endAnnulusSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (N : ℕ) :
    IsCompact (endAnnulusSet3 E N) := by
  refine (isCompact_closedBall (0 : Vec3) (E.R₀ + 2 + (N : ℝ))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2

lemma nonempty_endAnnulusSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (N : ℕ) :
    (endAnnulusSet3 E N).Nonempty := by
  refine ⟨(E.R₀ + 1) • unitVec3_zero, ?_⟩
  have hn : ‖(E.R₀ + 1) • unitVec3_zero‖ = E.R₀ + 1 := by
    rw [norm_smul, norm_unitVec3_zero, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [E.hR₀_pos])]
  exact ⟨by rw [hn], by rw [hn]; linarith [Nat.cast_nonneg (α := ℝ) N]⟩

/-- Ambient countable product of Banach jet spaces and real Rayleigh-gauge factors. -/
abbrev AmbientJetSpace3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) : Type :=
  ((j : Fin cov.L) → (m : ℕ) → BoundedContinuousFunction (coreBallSet3 cov j) (Jet3 m × Jet3 m)) ×
  ((a : Fin E.numEnds) → (m : ℕ) → BoundedContinuousFunction (endDomainSet3 E) (Jet3 m × Jet3 m)) ×
  (Fin cov.L → ℝ) ×
  (Fin E.numEnds → ℕ → ℝ)

private lemma isCompletelyMetrizableSpace_bcf_jet_prod
    {α E₀ F₀ : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] (m : ℕ) :
    TopologicalSpace.IsCompletelyMetrizableSpace
      (BoundedContinuousFunction α
        (ContinuousMultilinearMap ℝ (fun _ : Fin m => E₀) F₀ ×
         ContinuousMultilinearMap ℝ (fun _ : Fin m => E₀) F₀)) :=
  inferInstance

instance instIsCompletelyMetrizableSpaceAmbientJetSpace3
    {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) :
    TopologicalSpace.IsCompletelyMetrizableSpace (AmbientJetSpace3 cov) :=
  @TopologicalSpace.IsCompletelyMetrizableSpace.prod _ _ _
    (@TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable _ _ _ _ fun _ =>
      @TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable _ _ _ _ fun m =>
        isCompletelyMetrizableSpace_bcf_jet_prod m)
    _
    (@TopologicalSpace.IsCompletelyMetrizableSpace.prod _ _ _
      (@TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable _ _ _ _ fun _ =>
        @TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable _ _ _ _ fun m =>
          isCompletelyMetrizableSpace_bcf_jet_prod m)
      _ inferInstance)

/-- Bounded continuous `m`-jet pair of `D` on compact core ball `coreBallSet3 cov j`. -/
def coreJetBCF {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (j : Fin cov.L) (m : ℕ) (D : AsymptoticallyFlatVacuumData3 E) :
    BoundedContinuousFunction (coreBallSet3 cov j) (Jet3 m × Jet3 m) :=
  letI : CompactSpace (coreBallSet3 cov j) :=
    isCompact_iff_compactSpace.mp (isCompact_coreBallSet3 cov j)
  BoundedContinuousFunction.mkOfCompact
    { toFun := fun x =>
        (iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) x.1,
         iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.second) x.1)
      continuous_toFun := by
        have hopen : IsOpen (cov.c j).target := (cov.c j).open_target
        have hsub : coreBallSet3 cov j ⊆ (cov.c j).target := cov.hball_sub j
        have hcg : ContinuousOn
            (fun y => iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) y)
            (coreBallSet3 cov j) :=
          (((contDiffOn_chartBilin3_metric D.toVacuumInitialData (cov.c j) (cov.hc j)).of_le
            (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
            le_rfl hopen.uniqueDiffOn).mono hsub |>.congr fun y hy =>
              (iteratedFDerivWithin_of_isOpen m hopen (hsub hy)).symm
        have hck : ContinuousOn
            (fun y => iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.second) y)
            (coreBallSet3 cov j) :=
          (((contDiffOn_chartBilin3_second D.toVacuumInitialData (cov.c j) (cov.hc j)).of_le
            (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
            le_rfl hopen.uniqueDiffOn).mono hsub |>.congr fun y hy =>
              (iteratedFDerivWithin_of_isOpen m hopen (hsub hy)).symm
        exact (ContinuousOn.comp_continuous hcg continuous_subtype_val fun x => x.2).prodMk
          (ContinuousOn.comp_continuous hck continuous_subtype_val fun x => x.2) }

/-- Weighted bounded continuous `m`-jet pair `(‖x‖^{m+1} D^m(g_a - δ), ‖x‖^{m+2} D^m K_a)` of `D`
on `endDomainSet3 E = {E.R₀ + 1 ≤ ‖x‖}`. -/
def endJetBCF {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (a : Fin E.numEnds) (m : ℕ) (D : AsymptoticallyFlatVacuumData3 E) :
    BoundedContinuousFunction (endDomainSet3 E) (Jet3 m × Jet3 m) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x =>
      (‖(x : Vec3)‖ ^ (m + 1) •
        iteratedFDeriv ℝ m
          (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y - euclidBilin3)
          x.1,
       ‖(x : Vec3)‖ ^ (m + 2) •
        iteratedFDeriv ℝ m
          (chartBilin3 (E.endChart a) D.toVacuumInitialData.second)
          x.1))
    (by
      have hopen : IsOpen (E.endChart a).target := (E.endChart a).open_target
      have hsub : endDomainSet3 E ⊆ (E.endChart a).target := endDomainSet3_subset_target E a
      have hg_diff_sm : ContDiffOn ℝ ∞
          (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y - euclidBilin3)
          (E.endChart a).target :=
        (contDiffOn_chartBilin3_metric D.toVacuumInitialData (E.endChart a) (E.endChart_mem a)).sub
          contDiffOn_const
      have hcg : ContinuousOn
          (fun y => iteratedFDeriv ℝ m
            (fun z => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form z - euclidBilin3) y)
          (endDomainSet3 E) :=
        ((hg_diff_sm.of_le (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
          le_rfl hopen.uniqueDiffOn).mono hsub |>.congr fun y hy =>
            (iteratedFDerivWithin_of_isOpen m hopen (hsub hy)).symm
      have hck : ContinuousOn
          (fun y => iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) D.toVacuumInitialData.second) y)
          (endDomainSet3 E) :=
        (((contDiffOn_chartBilin3_second D.toVacuumInitialData (E.endChart a) (E.endChart_mem a)).of_le
          (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
          le_rfl hopen.uniqueDiffOn).mono hsub |>.congr fun y hy =>
            (iteratedFDerivWithin_of_isOpen m hopen (hsub hy)).symm
      have hc_w1 : Continuous (fun x : endDomainSet3 E => ‖(x : Vec3)‖ ^ (m + 1)) :=
        (continuous_norm.comp continuous_subtype_val).pow (m + 1)
      have hc_w2 : Continuous (fun x : endDomainSet3 E => ‖(x : Vec3)‖ ^ (m + 2)) :=
        (continuous_norm.comp continuous_subtype_val).pow (m + 2)
      exact (hc_w1.smul (ContinuousOn.comp_continuous hcg continuous_subtype_val fun x => x.2)).prodMk
        (hc_w2.smul (ContinuousOn.comp_continuous hck continuous_subtype_val fun x => x.2)))
    (D.end_decay a m).choose
    (fun x => by
      have hC := (D.end_decay a m).choose_spec.2 x.1 x.2
      rw [Prod.norm_def, max_le_iff]
      simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_norm]
      exact hC)

lemma coreJetBCF_fst {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (j : Fin cov.L) (m : ℕ) (D : AsymptoticallyFlatVacuumData3 E)
    (x : coreBallSet3 cov j) :
    ((coreJetBCF cov j m D) x).1 =
      iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) x.1 := rfl

lemma coreJetBCF_snd {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (j : Fin cov.L) (m : ℕ) (D : AsymptoticallyFlatVacuumData3 E)
    (x : coreBallSet3 cov j) :
    ((coreJetBCF cov j m D) x).2 =
      iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.second) x.1 := rfl

lemma endJetBCF_fst {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (a : Fin E.numEnds) (m : ℕ) (D : AsymptoticallyFlatVacuumData3 E)
    (x : endDomainSet3 E) :
    ((endJetBCF E a m D) x).1 =
      ‖(x : Vec3)‖ ^ (m + 1) •
        iteratedFDeriv ℝ m
          (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y - euclidBilin3)
          x.1 := rfl

lemma endJetBCF_snd {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (a : Fin E.numEnds) (m : ℕ) (D : AsymptoticallyFlatVacuumData3 E)
    (x : endDomainSet3 E) :
    ((endJetBCF E a m D) x).2 =
      ‖(x : Vec3)‖ ^ (m + 2) •
        iteratedFDeriv ℝ m
          (chartBilin3 (E.endChart a) D.toVacuumInitialData.second)
          x.1 := rfl

/-- Minimum Rayleigh quotient of `chartBilin3 c B` over a compact nonempty subset `K ⊆ c.target`
and the unit sphere `S² ⊆ Vec3`. -/
def compactRayleighMin3
    (B : Vec3 → Bilin3) (K : Set Vec3) : ℝ :=
  sInf ((fun p : Vec3 × Vec3 => B p.1 p.2 p.2) '' (K ×ˢ Metric.sphere (0 : Vec3) 1))

lemma compactRayleighMin3_spec {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (D : VacuumInitialData Vec3 S)
    {c : OpenPartialHomeomorph S Vec3} (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {K : Set Vec3} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_sub : K ⊆ c.target) :
    0 < compactRayleighMin3 (chartBilin3 c D.metric.form) K ∧
      ∀ x ∈ K, ∀ v : Vec3,
        compactRayleighMin3 (chartBilin3 c D.metric.form) K * ‖v‖ ^ 2 ≤
          chartBilin3 c D.metric.form x v v := by
  let S2 : Set Vec3 := Metric.sphere (0 : Vec3) 1
  have hS2_comp : IsCompact S2 := isCompact_sphere (0 : Vec3) 1
  have hS2_ne : S2.Nonempty := ⟨unitVec3_zero, by simp [S2, norm_unitVec3_zero]⟩
  let Q : Vec3 × Vec3 → ℝ := fun p => chartBilin3 c D.metric.form p.1 p.2 p.2
  have hB_cont : ContinuousOn (chartBilin3 c D.metric.form) K :=
    ((contDiffOn_chartBilin3_metric D c hc).continuousOn).mono hK_sub
  have hQ_cont : ContinuousOn Q (K ×ˢ S2) := by
    intro p hp
    have h1 : ContinuousWithinAt (fun q : Vec3 × Vec3 => chartBilin3 c D.metric.form q.1) (K ×ˢ S2) p :=
      (hB_cont p.1 hp.1).comp continuous_fst.continuousWithinAt (fun q hq => hq.1)
    exact ((h1.clm_apply continuous_snd.continuousWithinAt).clm_apply continuous_snd.continuousWithinAt)
  have hKS_comp : IsCompact (K ×ˢ S2) := hK_comp.prod hS2_comp
  have hKS_ne : (K ×ˢ S2).Nonempty := hK_ne.prod hS2_ne
  have himg_comp : IsCompact (Q '' (K ×ˢ S2)) := hKS_comp.image_of_continuousOn hQ_cont
  have himg_ne : (Q '' (K ×ˢ S2)).Nonempty := hKS_ne.image Q
  have hmin_mem : compactRayleighMin3 (chartBilin3 c D.metric.form) K ∈ Q '' (K ×ˢ S2) :=
    himg_comp.sInf_mem himg_ne
  rcases hmin_mem with ⟨⟨x₀, v₀⟩, ⟨hx₀, hv₀⟩, hQ_eq⟩
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [S2] using hv₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by simp [h0] at hv₀_norm
  have hpos : 0 < Q (x₀, v₀) := by
    dsimp [Q, chartBilin3]
    have hw_ne : mfderiv I₃ I₃ c.symm x₀ v₀ ≠ 0 := by
      intro hw0
      apply hv₀_ne
      have h1 : AtlasChart.field c v₀ (c.symm x₀) = 0 :=
        (AtlasChart.field_eq_inverse_derivative c hc (hK_sub hx₀) v₀).trans hw0
      have h2 : mfderiv I₃ I₃ c (c.symm x₀) (AtlasChart.field c v₀ (c.symm x₀)) = v₀ :=
        AtlasChart.push_field c hc v₀ (c.map_target (hK_sub hx₀))
      rw [h1, map_zero] at h2
      exact h2.symm
    exact D.positive (c.symm x₀) _ hw_ne
  rw [hQ_eq] at hpos
  refine ⟨hpos, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · let u : Vec3 := (‖v‖)⁻¹ • v
    have hu_S2 : u ∈ S2 := by
      simp [S2, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hle : compactRayleighMin3 (chartBilin3 c D.metric.form) K ≤ Q (x, u) :=
      csInf_le himg_comp.bddBelow ⟨(x, u), ⟨hx, hu_S2⟩, rfl⟩
    have hQu : Q (x, u) = (‖v‖)⁻¹ ^ 2 * chartBilin3 c D.metric.form x v v := by
      dsimp [Q, u]
      rw [map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
      ring
    have hn_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hmul := mul_le_mul_of_nonneg_right hle hn_pos.le
    rw [hQu] at hmul
    have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hrhs : (‖v‖)⁻¹ ^ 2 * chartBilin3 c D.metric.form x v v * ‖v‖ ^ 2 =
        chartBilin3 c D.metric.form x v v := by
      field_simp [hne]
    rwa [hrhs] at hmul

lemma compactRayleighMin3_abs_sub_le
    {B₁ B₂ : Vec3 → Bilin3} {K : Set Vec3}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hB₁ : ContinuousOn B₁ K) (hB₂ : ContinuousOn B₂ K)
    {M : ℝ} (_hM : 0 ≤ M) (hdiff : ∀ x ∈ K, ‖B₁ x - B₂ x‖ ≤ M) :
    |compactRayleighMin3 B₁ K - compactRayleighMin3 B₂ K| ≤ M := by
  let S2 : Set Vec3 := Metric.sphere (0 : Vec3) 1
  have hS2_comp : IsCompact S2 := isCompact_sphere (0 : Vec3) 1
  have hS2_ne : S2.Nonempty := ⟨unitVec3_zero, by simp [S2, norm_unitVec3_zero]⟩
  have hKS_comp : IsCompact (K ×ˢ S2) := hK_comp.prod hS2_comp
  have hKS_ne : (K ×ˢ S2).Nonempty := hK_ne.prod hS2_ne
  let Q₁ : Vec3 × Vec3 → ℝ := fun p => B₁ p.1 p.2 p.2
  let Q₂ : Vec3 × Vec3 → ℝ := fun p => B₂ p.1 p.2 p.2
  have hQ₁_cont : ContinuousOn Q₁ (K ×ˢ S2) := fun p hp =>
    (((hB₁ p.1 hp.1).comp continuous_fst.continuousWithinAt fun q hq => hq.1).clm_apply
      continuous_snd.continuousWithinAt).clm_apply continuous_snd.continuousWithinAt
  have hQ₂_cont : ContinuousOn Q₂ (K ×ˢ S2) := fun p hp =>
    (((hB₂ p.1 hp.1).comp continuous_fst.continuousWithinAt fun q hq => hq.1).clm_apply
      continuous_snd.continuousWithinAt).clm_apply continuous_snd.continuousWithinAt
  have hpt : ∀ p ∈ K ×ˢ S2, |Q₁ p - Q₂ p| ≤ M := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    have hv1 : ‖v‖ = 1 := by simpa [S2] using hv
    have h1 : |B₁ x v v - B₂ x v v| = ‖(B₁ x - B₂ x) v v‖ := by
      simp [Real.norm_eq_abs]
    rw [h1]
    calc ‖(B₁ x - B₂ x) v v‖
        ≤ ‖(B₁ x - B₂ x) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖B₁ x - B₂ x‖ * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖B₁ x - B₂ x‖ := by rw [hv1]; ring
      _ ≤ M := hdiff x hx
  rw [abs_sub_le_iff]
  constructor
  · have hbdd₁ := (hKS_comp.image_of_continuousOn hQ₁_cont).bddBelow
    have hmem₂ := (hKS_comp.image_of_continuousOn hQ₂_cont).sInf_mem (hKS_ne.image Q₂)
    rcases hmem₂ with ⟨p, hp, hp_eq⟩
    change Q₂ p = compactRayleighMin3 B₂ K at hp_eq
    have hle₁ : compactRayleighMin3 B₁ K ≤ Q₁ p := csInf_le hbdd₁ ⟨p, hp, rfl⟩
    have hbp := (abs_le.mp (hpt p hp)).2
    linarith
  · have hbdd₂ := (hKS_comp.image_of_continuousOn hQ₂_cont).bddBelow
    have hmem₁ := (hKS_comp.image_of_continuousOn hQ₁_cont).sInf_mem (hKS_ne.image Q₁)
    rcases hmem₁ with ⟨p, hp, hp_eq⟩
    change Q₁ p = compactRayleighMin3 B₁ K at hp_eq
    have hle₂ : compactRayleighMin3 B₂ K ≤ Q₂ p := csInf_le hbdd₂ ⟨p, hp, rfl⟩
    have hbp := (abs_le.mp (hpt p hp)).1
    linarith

/-- Core Rayleigh minimum `λ_j(D) > 0` on `coreBallSet3 cov j`. -/
def coreRayleighMin3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (j : Fin cov.L) (D : AsymptoticallyFlatVacuumData3 E) : ℝ :=
  compactRayleighMin3 (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) (coreBallSet3 cov j)

/-- End-annulus Rayleigh minimum `μ_{a, N}(D) > 0` on `endAnnulusSet3 E N`. -/
def endRayleighMin3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (a : Fin E.numEnds) (N : ℕ) (D : AsymptoticallyFlatVacuumData3 E) : ℝ :=
  compactRayleighMin3 (chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form)
    (endAnnulusSet3 E N)

/-- Canonical embedding `jetEmbed3 cov` into the countable product of Banach jet spaces and
reciprocal Rayleigh gauges. -/
def jetEmbed3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D : AsymptoticallyFlatVacuumData3 E) : AmbientJetSpace3 cov :=
  (fun j m => coreJetBCF cov j m D,
   fun a m => endJetBCF E a m D,
   fun j => (coreRayleighMin3 cov j D)⁻¹,
   fun a N => (endRayleighMin3 E a N D)⁻¹)

private lemma jet0_eq_apply (A B : Bilin3)
    (h : iteratedFDeriv ℝ 0 (fun _ : Vec3 => A) (0 : Vec3) =
      iteratedFDeriv ℝ 0 (fun _ : Vec3 => B) (0 : Vec3)) : A = B := by
  have h1 := congrArg (fun M : Jet3 0 => M Fin.elim0) h
  simpa using h1

/-- Injectivity of `jetEmbed3 cov`. -/
lemma jetEmbed3_injective {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) :
    Function.Injective (jetEmbed3 cov) := by
  intro D₁ D₂ hEq
  have hcore := congrArg Prod.fst hEq
  have hend := congrArg (fun p => p.2.1) hEq
  apply asymptoticallyFlatVacuumData3_ext
  · intro s
    rcases coverPoint3 cov s with ⟨j, hs_src, hs_ball⟩ | ⟨a, hs_src, hs_gt⟩
    · have hmem : cov.c j s ∈ coreBallSet3 cov j := by
        rw [coreBallSet3, Metric.mem_closedBall]
        rw [Metric.mem_ball] at hs_ball
        linarith [cov.hr j]
      have hval := congrArg (fun f => (f ⟨cov.c j s, hmem⟩).1 Fin.elim0)
        (congrFun (congrFun hcore j) 0)
      change chartBilin3 (cov.c j) D₁.toVacuumInitialData.metric.form (cov.c j s) =
        chartBilin3 (cov.c j) D₂.toVacuumInitialData.metric.form (cov.c j s) at hval
      exact eq_at_of_chartBilin3_eq (cov.c j) (cov.hc j) hs_src hval
    · have hmem : E.endChart a s ∈ endDomainSet3 E := by
        change E.R₀ + 1 ≤ ‖E.endChart a s‖
        linarith
      have hval := congrArg (fun f => (f ⟨E.endChart a s, hmem⟩).1 Fin.elim0)
        (congrFun (congrFun hend a) 0)
      change ‖E.endChart a s‖ ^ 1 •
          (chartBilin3 (E.endChart a) D₁.toVacuumInitialData.metric.form (E.endChart a s) - euclidBilin3) =
        ‖E.endChart a s‖ ^ 1 •
          (chartBilin3 (E.endChart a) D₂.toVacuumInitialData.metric.form (E.endChart a s) - euclidBilin3) at hval
      rw [pow_one] at hval
      have hnorm_ne : ‖E.endChart a s‖ ≠ 0 := by
        have hpos : 0 < ‖E.endChart a s‖ := by linarith [E.hR₀_pos]
        exact hpos.ne'
      have hsub_eq := smul_right_injective Bilin3 hnorm_ne hval
      have hchart_eq : chartBilin3 (E.endChart a) D₁.toVacuumInitialData.metric.form (E.endChart a s) =
          chartBilin3 (E.endChart a) D₂.toVacuumInitialData.metric.form (E.endChart a s) :=
        sub_left_inj.mp hsub_eq
      exact eq_at_of_chartBilin3_eq (E.endChart a) (E.endChart_mem a) hs_src hchart_eq
  · intro s
    rcases coverPoint3 cov s with ⟨j, hs_src, hs_ball⟩ | ⟨a, hs_src, hs_gt⟩
    · have hmem : cov.c j s ∈ coreBallSet3 cov j := by
        rw [coreBallSet3, Metric.mem_closedBall]
        rw [Metric.mem_ball] at hs_ball
        linarith [cov.hr j]
      have hval := congrArg (fun f => (f ⟨cov.c j s, hmem⟩).2 Fin.elim0)
        (congrFun (congrFun hcore j) 0)
      change chartBilin3 (cov.c j) D₁.toVacuumInitialData.second (cov.c j s) =
        chartBilin3 (cov.c j) D₂.toVacuumInitialData.second (cov.c j s) at hval
      exact eq_at_of_chartBilin3_eq (cov.c j) (cov.hc j) hs_src hval
    · have hmem : E.endChart a s ∈ endDomainSet3 E := by
        change E.R₀ + 1 ≤ ‖E.endChart a s‖
        linarith
      have hval := congrArg (fun f => (f ⟨E.endChart a s, hmem⟩).2 Fin.elim0)
        (congrFun (congrFun hend a) 0)
      change ‖E.endChart a s‖ ^ 2 •
          chartBilin3 (E.endChart a) D₁.toVacuumInitialData.second (E.endChart a s) =
        ‖E.endChart a s‖ ^ 2 •
          chartBilin3 (E.endChart a) D₂.toVacuumInitialData.second (E.endChart a s) at hval
      have hpow_ne : ‖E.endChart a s‖ ^ 2 ≠ 0 := by
        have hpos : 0 < ‖E.endChart a s‖ := by linarith [E.hR₀_pos]
        exact pow_ne_zero 2 hpos.ne'
      have hchart_eq := smul_right_injective Bilin3 hpow_ne hval
      exact eq_at_of_chartBilin3_eq (E.endChart a) (E.endChart_mem a) hs_src hchart_eq

/-! ### 3. Exact Topology Equivalence `weightedSmoothTopology3 E = induced (jetEmbed3 cov)` -/

/-- Exact preimage identity: open `ε`-balls of `coreJetBCF cov j m` coincide with
`coreSeminormBall3 E (cov.c j) (coreBallSet3 cov j) m D₀ ε`. -/
lemma preimage_coreJetBCF_ball
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (j : Fin cov.L) (m : ℕ) (D₀ : AsymptoticallyFlatVacuumData3 E) (ε : ℝ) :
    coreJetBCF cov j m ⁻¹' Metric.ball (coreJetBCF cov j m D₀) ε =
      coreSeminormBall3 E (cov.c j) (coreBallSet3 cov j) m D₀ ε := by
  ext D
  simp only [Set.mem_preimage, Metric.mem_ball, coreSeminormBall3]; dsimp
  have hsub_eq : ∀ x ∈ coreBallSet3 cov j,
      iteratedFDeriv ℝ m
          (fun y => chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form y -
            chartBilin3 (cov.c j) D₀.toVacuumInitialData.metric.form y) x =
        iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) x -
          iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D₀.toVacuumInitialData.metric.form) x ∧
      iteratedFDeriv ℝ m
          (fun y => chartBilin3 (cov.c j) D.toVacuumInitialData.second y -
            chartBilin3 (cov.c j) D₀.toVacuumInitialData.second y) x =
        iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.second) x -
          iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D₀.toVacuumInitialData.second) x := by
    intro x hx
    have hnhds : (cov.c j).target ∈ 𝓝 x := (cov.c j).open_target.mem_nhds (cov.hball_sub j hx)
    have hg1 := ((contDiffOn_chartBilin3_metric D.toVacuumInitialData (cov.c j) (cov.hc j)).contDiffAt hnhds).of_le
      (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hg2 := ((contDiffOn_chartBilin3_metric D₀.toVacuumInitialData (cov.c j) (cov.hc j)).contDiffAt hnhds).of_le
      (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hk1 := ((contDiffOn_chartBilin3_second D.toVacuumInitialData (cov.c j) (cov.hc j)).contDiffAt hnhds).of_le
      (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hk2 := ((contDiffOn_chartBilin3_second D₀.toVacuumInitialData (cov.c j) (cov.hc j)).contDiffAt hnhds).of_le
      (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    exact ⟨iteratedFDeriv_sub_apply hg1 hg2, iteratedFDeriv_sub_apply hk1 hk2⟩
  constructor
  · intro hlt
    refine ⟨dist (coreJetBCF cov j m D) (coreJetBCF cov j m D₀), dist_nonneg, hlt, fun x hx => ?_⟩
    have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨x, hx⟩)
      (f := coreJetBCF cov j m D) (g := coreJetBCF cov j m D₀)
    rw [Prod.dist_eq, max_le_iff] at hle
    rw [dist_eq_norm, dist_eq_norm] at hle
    change ‖iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) x -
        iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D₀.toVacuumInitialData.metric.form) x‖ ≤ _ ∧
      ‖iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.second) x -
        iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D₀.toVacuumInitialData.second) x‖ ≤ _ at hle
    rw [(hsub_eq x hx).1, (hsub_eq x hx).2]
    exact hle
  · rintro ⟨θ, hθ0, hθε, hbound⟩
    refine lt_of_le_of_lt (BoundedContinuousFunction.dist_le hθ0 |>.mpr fun x => ?_) hθε
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm]
    change ‖iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) x.1 -
        iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D₀.toVacuumInitialData.metric.form) x.1‖ ≤ θ ∧
      ‖iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D.toVacuumInitialData.second) x.1 -
        iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D₀.toVacuumInitialData.second) x.1‖ ≤ θ
    have hb := hbound x.1 x.2
    rwa [(hsub_eq x.1 x.2).1, (hsub_eq x.1 x.2).2] at hb

private lemma tendsto_bilin_bilinearComp_apply
    {α E₀ F₀ : Type*} [TopologicalSpace E₀] [AddCommGroup E₀] [Module ℝ E₀]
    [IsNormableSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {l : Filter α} {Φ : α → F₀ →L[ℝ] F₀ →L[ℝ] ℝ} {B₀ : F₀ →L[ℝ] F₀ →L[ℝ] ℝ}
    (h : Tendsto Φ l (𝓝 B₀)) (L : E₀ →L[ℝ] F₀) (u v : E₀) :
    Tendsto (fun n => Φ n (L u) (L v)) l (𝓝 ((B₀.bilinearComp L L) u v)) := by
  let ev : (F₀ →L[ℝ] F₀ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (L v)).comp
      (ContinuousLinearMap.apply ℝ (F₀ →L[ℝ] ℝ) (L u))
  exact ev.continuous.continuousAt.tendsto.comp h

private lemma norm_mul_sub_inv_smul_jet {m : ℕ} {r : ℝ} (hr : 0 < r) (A B : Jet3 m) :
    r * ‖A - r⁻¹ • B‖ = ‖r • A - B‖ := by
  have heq : r • (A - r⁻¹ • B) = r • A - B := by
    rw [smul_sub, smul_inv_smul₀ hr.ne']
  rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

private lemma norm_smul_sub_jet_eq {m : ℕ} (r : ℝ) (hr : 0 ≤ r) (A B : Jet3 m) :
    ‖r • A - r • B‖ = r * ‖A - B‖ := by
  have h : r • A - r • B = r • (A - B) := (smul_sub r A B).symm
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

private lemma norm_iteratedFDeriv_zero_sub_jet0 (f : Vec3 → Bilin3) (y : Vec3) (N : Jet3 0) :
    ‖iteratedFDeriv ℝ 0 f y - N‖ = ‖f y - N Fin.elim0‖ := by
  let e0 := continuousMultilinearCurryFin0 ℝ Vec3 Bilin3
  have hN : e0 N = N Fin.elim0 := by
    rw [continuousMultilinearCurryFin0_apply]
    exact congrArg N (Subsingleton.elim _ _)
  have hf : e0 (iteratedFDeriv ℝ 0 f y) = f y := by
    rw [continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply]
  rw [← e0.norm_map, e0.map_sub, hf, hN]

private lemma norm_smul_iteratedFDeriv_zero_sub_jet0
    {r : ℝ} (hr : 0 < r) (f : Vec3 → Bilin3) (y : Vec3) (N : Jet3 0) :
    ‖r • iteratedFDeriv ℝ 0 f y - N‖ = r * ‖f y - r⁻¹ • (N Fin.elim0)‖ := by
  let e0 := continuousMultilinearCurryFin0 ℝ Vec3 Bilin3
  have hN : e0 N = N Fin.elim0 := by
    rw [continuousMultilinearCurryFin0_apply]
    exact congrArg N (Subsingleton.elim _ _)
  have hf : e0 (iteratedFDeriv ℝ 0 f y) = f y := by
    rw [continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply]
  have heq : e0 (r • iteratedFDeriv ℝ 0 f y - N) = r • (f y - r⁻¹ • (N Fin.elim0)) := by
    rw [e0.map_sub, e0.map_smul, hf, hN, smul_sub, smul_inv_smul₀ hr.ne']
  rw [← e0.norm_map, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

/-- Exact preimage identity: open `ε`-balls of `endJetBCF E a m` coincide with
`endSeminormBall3 E a m D₀ ε`. -/
lemma preimage_endJetBCF_ball
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (a : Fin E.numEnds) (m : ℕ) (D₀ : AsymptoticallyFlatVacuumData3 E) (ε : ℝ) :
    endJetBCF E a m ⁻¹' Metric.ball (endJetBCF E a m D₀) ε =
      endSeminormBall3 E a m D₀ ε := by
  ext D
  simp only [Set.mem_preimage, Metric.mem_ball, endSeminormBall3]; dsimp
  have hsub_eq : ∀ (x : Vec3) (hx : x ∈ endDomainSet3 E),
      ‖((endJetBCF E a m D) ⟨x, hx⟩).1 - ((endJetBCF E a m D₀) ⟨x, hx⟩).1‖ =
        ‖x‖ ^ (m + 1) *
          ‖iteratedFDeriv ℝ m
            (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y -
              chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form y) x‖ ∧
      ‖((endJetBCF E a m D) ⟨x, hx⟩).2 - ((endJetBCF E a m D₀) ⟨x, hx⟩).2‖ =
        ‖x‖ ^ (m + 2) *
          ‖iteratedFDeriv ℝ m
            (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.second y -
              chartBilin3 (E.endChart a) D₀.toVacuumInitialData.second y) x‖ := by
    intro x hx
    have hnhds : (E.endChart a).target ∈ 𝓝 x :=
      (E.endChart a).open_target.mem_nhds (endDomainSet3_subset_target E a hx)
    have hg1 := (((contDiffOn_chartBilin3_metric D.toVacuumInitialData (E.endChart a)
      (E.endChart_mem a)).sub (contDiffOn_const (c := euclidBilin3))).contDiffAt hnhds).of_le
      (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hg2 := (((contDiffOn_chartBilin3_metric D₀.toVacuumInitialData (E.endChart a)
      (E.endChart_mem a)).sub (contDiffOn_const (c := euclidBilin3))).contDiffAt hnhds).of_le
      (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hk1 := ((contDiffOn_chartBilin3_second D.toVacuumInitialData (E.endChart a)
      (E.endChart_mem a)).contDiffAt hnhds).of_le (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hk2 := ((contDiffOn_chartBilin3_second D₀.toVacuumInitialData (E.endChart a)
      (E.endChart_mem a)).contDiffAt hnhds).of_le (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hfun_eq : (fun y => (chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y - euclidBilin3) -
        (chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form y - euclidBilin3)) =
      (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y -
        chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form y) := by
      funext y; abel
    dsimp [endJetBCF]
    have hr1 : 0 ≤ ‖x‖ ^ (m + 1) := pow_nonneg (norm_nonneg x) _
    have hr2 : 0 ≤ ‖x‖ ^ (m + 2) := pow_nonneg (norm_nonneg x) _
    rw [norm_smul_sub_jet_eq _ hr1, norm_smul_sub_jet_eq _ hr2,
      ← iteratedFDeriv_sub_apply hg1 hg2, ← iteratedFDeriv_sub_apply hk1 hk2]
    exact ⟨congrArg (fun f => ‖x‖ ^ (m + 1) * ‖iteratedFDeriv ℝ m f x‖) hfun_eq, rfl⟩
  constructor
  · intro hlt
    refine ⟨dist (endJetBCF E a m D) (endJetBCF E a m D₀), dist_nonneg, hlt, fun x hx => ?_⟩
    have hx_mem : x ∈ endDomainSet3 E := hx
    have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨x, hx_mem⟩)
      (f := endJetBCF E a m D) (g := endJetBCF E a m D₀)
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, (hsub_eq x hx_mem).1, (hsub_eq x hx_mem).2,
      max_le_iff] at hle
    exact hle
  · rintro ⟨θ, hθ0, hθε, hbound⟩
    refine lt_of_le_of_lt (BoundedContinuousFunction.dist_le hθ0 |>.mpr fun x => ?_) hθε
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, (hsub_eq x.1 x.2).1, (hsub_eq x.1 x.2).2,
      max_le_iff]
    exact hbound x.1 x.2

/-- Continuity of `jetEmbed3 cov` from `weightedSmoothTopology3 E` to `AmbientJetSpace3 cov`. -/
lemma continuous_jetEmbed3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) :
    @Continuous (AsymptoticallyFlatVacuumData3 E) (AmbientJetSpace3 cov)
      (weightedSmoothTopology3 E) inferInstance (jetEmbed3 cov) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  have hcont_core : ∀ (j : Fin cov.L) (m : ℕ), Continuous (coreJetBCF cov j m) := by
    intro j m
    rw [Metric.continuous_iff']
    intro D₀ ε hε
    -- Show `Metric.ball (coreJetBCF cov j m D₀) ε` preimage is open and contains `D₀`
    have hopen : IsOpen (coreJetBCF cov j m ⁻¹' Metric.ball (coreJetBCF cov j m D₀) ε) := by
      rw [preimage_coreJetBCF_ball]
      exact isOpen_coreSeminormBall3 E (cov.hc j) (isCompact_coreBallSet3 cov j)
        (cov.hball_sub j) m D₀ hε
    exact Filter.eventually_of_mem (hopen.mem_nhds (Metric.mem_ball_self hε)) fun _ h => h
  have hcont_end : ∀ (a : Fin E.numEnds) (m : ℕ), Continuous (endJetBCF E a m) := by
    intro a m
    rw [Metric.continuous_iff']
    intro D₀ ε hε
    have hopen : IsOpen (endJetBCF E a m ⁻¹' Metric.ball (endJetBCF E a m D₀) ε) := by
      rw [preimage_endJetBCF_ball]
      exact isOpen_endSeminormBall3 E a m D₀ hε
    exact Filter.eventually_of_mem (hopen.mem_nhds (Metric.mem_ball_self hε)) fun _ h => h
  have hcont_ray_core : ∀ j : Fin cov.L, Continuous (fun D => (coreRayleighMin3 cov j D)⁻¹) := by
    intro j
    have hcont_min : Continuous (coreRayleighMin3 cov j) := by
      -- Direct epsilon-delta via `hcont_core j 0`:
      rw [Metric.continuous_iff']
      intro D₀ ε hε
      filter_upwards [(hcont_core j 0).continuousAt (Metric.ball_mem_nhds _ hε)] with D hD
      simp only [Set.mem_preimage, Metric.mem_ball] at hD ⊢
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (compactRayleighMin3_abs_sub_le (isCompact_coreBallSet3 cov j)
        (nonempty_coreBallSet3 cov j)
        ((contDiffOn_chartBilin3_metric D.toVacuumInitialData (cov.c j) (cov.hc j)).continuousOn.mono
          (cov.hball_sub j))
        ((contDiffOn_chartBilin3_metric D₀.toVacuumInitialData (cov.c j) (cov.hc j)).continuousOn.mono
          (cov.hball_sub j))
        dist_nonneg fun x hx => ?_) hD
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨x, hx⟩)
        (f := coreJetBCF cov j 0 D) (g := coreJetBCF cov j 0 D₀)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h1 := hle.1
      rw [dist_eq_norm] at h1
      change ‖iteratedFDeriv ℝ 0 (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) x -
        iteratedFDeriv ℝ 0 (chartBilin3 (cov.c j) D₀.toVacuumInitialData.metric.form) x‖ ≤ _ at h1
      have hnorm_eq : ‖chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form x -
          chartBilin3 (cov.c j) D₀.toVacuumInitialData.metric.form x‖ =
        ‖iteratedFDeriv ℝ 0 (chartBilin3 (cov.c j) D.toVacuumInitialData.metric.form) x -
          iteratedFDeriv ℝ 0 (chartBilin3 (cov.c j) D₀.toVacuumInitialData.metric.form) x‖ := by
        have hnhds := (cov.c j).open_target.mem_nhds (cov.hball_sub j hx)
        have hg1 := ((contDiffOn_chartBilin3_metric D.toVacuumInitialData (cov.c j) (cov.hc j)).contDiffAt hnhds).of_le (by simp : (↑(0 : ℕ∞) : ℕ∞ω) ≤ ∞)
        have hg2 := ((contDiffOn_chartBilin3_metric D₀.toVacuumInitialData (cov.c j) (cov.hc j)).contDiffAt hnhds).of_le (by simp : (↑(0 : ℕ∞) : ℕ∞ω) ≤ ∞)
        rw [← iteratedFDeriv_sub_apply hg1 hg2, norm_iteratedFDeriv_zero]; rfl
      rwa [hnorm_eq]
    exact hcont_min.inv₀ fun D =>
      (compactRayleighMin3_spec D.toVacuumInitialData (cov.hc j)
        (isCompact_coreBallSet3 cov j) (nonempty_coreBallSet3 cov j) (cov.hball_sub j)).1.ne'
  have hcont_ray_end : ∀ (a : Fin E.numEnds) (N : ℕ),
      Continuous (fun D => (endRayleighMin3 E a N D)⁻¹) := by
    intro a N
    have hann_sub : endAnnulusSet3 E N ⊆ (E.endChart a).target := fun x hx =>
      endDomainSet3_subset_target E a hx.1
    have hcont_min : Continuous (endRayleighMin3 E a N) := by
      rw [Metric.continuous_iff']
      intro D₀ ε hε
      have hRpos : 0 < E.R₀ + 1 := by linarith [E.hR₀_pos]
      filter_upwards [(hcont_end a 0).continuousAt
        (Metric.ball_mem_nhds _ (mul_pos hRpos hε))] with D hD
      simp only [Set.mem_preimage, Metric.mem_ball] at hD ⊢
      rw [Real.dist_eq]
      have hM : 0 ≤ dist (endJetBCF E a 0 D) (endJetBCF E a 0 D₀) / (E.R₀ + 1) :=
        div_nonneg dist_nonneg hRpos.le
      refine lt_of_le_of_lt (compactRayleighMin3_abs_sub_le (isCompact_endAnnulusSet3 E N)
        (nonempty_endAnnulusSet3 E N)
        ((contDiffOn_chartBilin3_metric D.toVacuumInitialData (E.endChart a) (E.endChart_mem a)).continuousOn.mono hann_sub)
        ((contDiffOn_chartBilin3_metric D₀.toVacuumInitialData (E.endChart a) (E.endChart_mem a)).continuousOn.mono hann_sub)
        hM fun x hx => ?_) ((div_lt_iff₀ hRpos).mpr (by linarith))
      have hx_dom : x ∈ endDomainSet3 E := hx.1
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨x, hx_dom⟩)
        (f := endJetBCF E a 0 D) (g := endJetBCF E a 0 D₀)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h1 := hle.1
      rw [dist_eq_norm] at h1
      change ‖(‖x‖ ^ (0 + 1)) • iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y - euclidBilin3) x -
        (‖x‖ ^ (0 + 1)) • iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form y - euclidBilin3) x‖ ≤
        dist (endJetBCF E a 0 D) (endJetBCF E a 0 D₀) at h1
      simp only [zero_add, pow_one] at h1
      have hsmul : ‖x‖ • iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y - euclidBilin3) x -
        ‖x‖ • iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form y - euclidBilin3) x =
        ‖x‖ • (iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y - euclidBilin3) x -
        iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form y - euclidBilin3) x) :=
        (smul_sub _ _ _).symm
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_norm] at h1
      have hnhds := (E.endChart a).open_target.mem_nhds (hann_sub hx)
      have hg1 := (((contDiffOn_chartBilin3_metric D.toVacuumInitialData (E.endChart a) (E.endChart_mem a)).sub (contDiffOn_const (c := euclidBilin3))).contDiffAt hnhds).of_le (by simp : (↑(0 : ℕ∞) : ℕ∞ω) ≤ ∞)
      have hg2 := (((contDiffOn_chartBilin3_metric D₀.toVacuumInitialData (E.endChart a) (E.endChart_mem a)).sub (contDiffOn_const (c := euclidBilin3))).contDiffAt hnhds).of_le (by simp : (↑(0 : ℕ∞) : ℕ∞ω) ≤ ∞)
      rw [← iteratedFDeriv_sub_apply hg1 hg2, norm_iteratedFDeriv_zero] at h1
      change ‖x‖ * ‖(chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form x - euclidBilin3) -
        (chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form x - euclidBilin3)‖ ≤ _ at h1
      have hcancel : (chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form x - euclidBilin3) -
          (chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form x - euclidBilin3) =
        chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form x -
          chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form x := by abel
      rw [hcancel] at h1
      rw [le_div_iff₀ hRpos]
      calc ‖chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form x -
              chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form x‖ * (E.R₀ + 1)
          ≤ ‖chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form x -
              chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form x‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _)
        _ = ‖x‖ * ‖chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form x -
              chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form x‖ := mul_comm _ _
        _ ≤ dist (endJetBCF E a 0 D) (endJetBCF E a 0 D₀) := h1
    exact hcont_min.inv₀ fun D =>
      (compactRayleighMin3_spec D.toVacuumInitialData (E.endChart_mem a)
        (isCompact_endAnnulusSet3 E N) (nonempty_endAnnulusSet3 E N) hann_sub).1.ne'
  exact (continuous_pi fun j => continuous_pi fun m => hcont_core j m).prodMk
    ((continuous_pi fun a => continuous_pi fun m => hcont_end a m).prodMk
      ((continuous_pi hcont_ray_core).prodMk
        (continuous_pi fun a => continuous_pi fun N => hcont_ray_end a N)))

/-- Finite-dimensional left composition `A ↦ (L ↦ A.comp L)` as a continuous bilinear map. -/
private def compLeftBilin3 : Bilin3 →L[ℝ] (Vec3 →L[ℝ] Vec3) →L[ℝ] Bilin3 :=
  (LinearMap.mk₂ ℝ (fun (A : Bilin3) (L : Vec3 →L[ℝ] Vec3) => A.comp L)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => by ext u v; simp)
    (fun _ _ _ => by ext u v; simp)).toContinuousBilinearMap

/-- Finite-dimensional right composition `A ↦ (L ↦ (A.flip.comp L).flip)` as a continuous bilinear map. -/
private def compRightBilin3 : Bilin3 →L[ℝ] (Vec3 →L[ℝ] Vec3) →L[ℝ] Bilin3 :=
  (LinearMap.mk₂ ℝ (fun (A : Bilin3) (L : Vec3 →L[ℝ] Vec3) => (A.flip.comp L).flip)
    (fun _ _ _ => by ext u v; simp) (fun _ _ _ => by ext u v; simp)
    (fun _ _ _ => by ext u v; simp) (fun _ _ _ => by ext u v; simp)).toContinuousBilinearMap

private lemma compLeftRight_eq_bilinearComp3 (A : Bilin3) (L : Vec3 →L[ℝ] Vec3) :
    compLeftBilin3 (compRightBilin3 A L) L = A.bilinearComp L L := by
  ext u v
  rfl

/-- Polymorphic smooth chart-transition jet bound: on any compact subset `K ⊆ U` of an open set `U`
mapped smoothly by `τ : E₀ → E₀` into an open set `V`, the `m`-th iterated derivative of
`z ↦ B_left (B_right (Φ (τ z)) (fderiv ℝ τ z)) (fderiv ℝ τ z)` is bounded linearly by the maximum
of the `0..m` iterated derivatives of `Φ` at `τ x` (`x ∈ K`). -/
private lemma chartTransition_jet_bound_poly
    {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (B_left B_right : F₀ →L[ℝ] (E₀ →L[ℝ] E₀) →L[ℝ] F₀)
    {U V : Set E₀} (hU : IsOpen U) (hV : IsOpen V)
    {τ : E₀ → E₀} (hτ_sm : ContDiffOn ℝ ∞ τ U) (hτ_maps : MapsTo τ U V)
    {K : Set E₀} (hK_comp : IsCompact K) (hK_sub : K ⊆ U) (m : ℕ) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ (Φ : E₀ → F₀), ContDiffOn ℝ ∞ Φ V →
        ∀ (M : ℝ), 0 ≤ M →
          (∀ k ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ k Φ (τ x)‖ ≤ M) →
          ∀ x ∈ K,
            ‖iteratedFDeriv ℝ m
              (fun z => B_left (B_right (Φ (τ z)) (fderiv ℝ τ z)) (fderiv ℝ τ z)) x‖ ≤
                C_tr * M := by
  have hJ_sm : ContDiffOn ℝ ∞ (fun z => fderiv ℝ τ z) U := by
    intro z hz
    exact ((hτ_sm.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hbound_K : ∃ D : ℝ, 1 ≤ D ∧
      (∀ i, 1 ≤ i → i ≤ m → ∀ x ∈ K, ‖iteratedFDeriv ℝ i τ x‖ ≤ D) ∧
      (∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ τ z) x‖ ≤ D) := by
    have hc1 : ∀ i ≤ m, ContinuousOn (fun x => ‖iteratedFDeriv ℝ i τ x‖) K := fun i hi =>
      continuous_norm.comp_continuousOn
        (((hτ_sm.of_le (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
          (Nat.cast_le.mpr hi) hU.uniqueDiffOn).mono hK_sub |>.congr fun x hx =>
            (iteratedFDerivWithin_of_isOpen i hU (hK_sub hx)).symm)
    have hc2 : ∀ i ≤ m, ContinuousOn (fun x => ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ τ z) x‖) K := fun i hi =>
      continuous_norm.comp_continuousOn
        (((hJ_sm.of_le (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
          (Nat.cast_le.mpr hi) hU.uniqueDiffOn).mono hK_sub |>.congr fun x hx =>
            (iteratedFDerivWithin_of_isOpen i hU (hK_sub hx)).symm)
    by_cases hKne : K.Nonempty
    · choose b1 hb1 using fun (i : Fin (m + 1)) =>
        hK_comp.exists_bound_of_continuousOn (hc1 i.1 (Nat.lt_succ_iff.mp i.2))
      choose b2 hb2 using fun (i : Fin (m + 1)) =>
        hK_comp.exists_bound_of_continuousOn (hc2 i.1 (Nat.lt_succ_iff.mp i.2))
      let D : ℝ := 1 + ∑ i : Fin (m + 1), (|b1 i| + |b2 i|)
      have hD_ge1 : 1 ≤ D := by
        have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), (|b1 i| + |b2 i|) :=
          Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
      refine ⟨D, hD_ge1, fun i _ hi x hx => ?_, fun i hi x hx => ?_⟩
      · let idx : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
        have hle1 : ‖iteratedFDeriv ℝ i τ x‖ ≤ |b1 idx| := by
          have h := hb1 idx x hx; rw [Real.norm_eq_abs, abs_norm] at h
          exact h.trans (le_abs_self _)
        have hle2 : |b1 idx| + |b2 idx| ≤ ∑ j : Fin (m + 1), (|b1 j| + |b2 j|) :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) => |b1 j| + |b2 j|)
            (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ idx)
        linarith [abs_nonneg (b2 idx)]
      · let idx : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
        have hle1 : ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ τ z) x‖ ≤ |b2 idx| := by
          have h := hb2 idx x hx; rw [Real.norm_eq_abs, abs_norm] at h
          exact h.trans (le_abs_self _)
        have hle2 : |b1 idx| + |b2 idx| ≤ ∑ j : Fin (m + 1), (|b1 j| + |b2 j|) :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) => |b1 j| + |b2 j|)
            (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ idx)
        linarith [abs_nonneg (b1 idx)]
    · refine ⟨1, le_rfl, fun _ _ _ x hx => False.elim (hKne ⟨x, hx⟩),
        fun _ _ x hx => False.elim (hKne ⟨x, hx⟩)⟩
  rcases hbound_K with ⟨D, hD1, hτ_bnd, hJ_bnd⟩
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  let C₀ : ℝ := (m.factorial : ℝ) * D ^ m
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let C₁ : ℝ := 2 ^ m * ‖B_right‖ * ((m + 1 : ℕ) : ℝ) * C₀ * D
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let C₂ : ℝ := 2 ^ m * ‖B_left‖ * ((m + 1 : ℕ) : ℝ) * C₁ * D + 1
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂_pos, fun Φ hΦ_sm M hM hΦ_bnd x hxK => ?_⟩
  have hxU : x ∈ U := hK_sub hxK
  have hcomp_bnd : ∀ k ≤ m, ‖iteratedFDeriv ℝ k (Φ ∘ τ) x‖ ≤ C₀ * M := by
    intro k hk
    rw [← iteratedFDerivWithin_of_isOpen k hU hxU]
    have h1 := norm_iteratedFDerivWithin_comp_le (N := ∞) hΦ_sm hτ_sm (by simp)
      hV.uniqueDiffOn hU.uniqueDiffOn hτ_maps hxU
      (C := M) (D := D)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i hV (hτ_maps hxU)]
        exact hΦ_bnd i (hi.trans hk) x hxK)
      (fun i hi1 hik => by
        rw [iteratedFDerivWithin_of_isOpen i hU hxU]
        exact (hτ_bnd i hi1 (hik.trans hk) x hxK).trans (le_self_pow₀ hD1 (by omega)))
    have hfac : (k.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.monotone_factorial hk
    have hpow : D ^ k ≤ D ^ m := pow_le_pow_right₀ hD1 hk
    calc ‖iteratedFDerivWithin ℝ k (Φ ∘ τ) U x‖
        ≤ (k.factorial : ℝ) * M * D ^ k := h1
      _ = ((k.factorial : ℝ) * D ^ k) * M := by ring
      _ ≤ ((m.factorial : ℝ) * D ^ m) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfac hpow (by positivity) (by positivity)) hM
  let G₁ : E₀ → F₀ := fun z => B_right ((Φ ∘ τ) z) (fderiv ℝ τ z)
  have hΦτ_sm : ContDiffOn ℝ ∞ (Φ ∘ τ) U := hΦ_sm.comp hτ_sm hτ_maps
  have hG₁_bnd : ∀ k ≤ m, ‖iteratedFDeriv ℝ k G₁ x‖ ≤ C₁ * M := by
    intro k hk
    have h2 := B_right.norm_iteratedFDerivWithin_le_of_bilinear
      hΦτ_sm hJ_sm hU.uniqueDiffOn hxU (N := ∞) (n := k) (by simp)
    simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at h2
    have hsum : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (Φ ∘ τ) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun z => fderiv ℝ τ z) x‖ ≤
        ((m + 1 : ℕ) : ℝ) * (2 ^ m * (C₀ * M) * D) := by
      calc ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (Φ ∘ τ) x‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun z => fderiv ℝ τ z) x‖
          ≤ ∑ _i ∈ Finset.range (k + 1), (2 ^ m * (C₀ * M) * D) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hchoose : (k.choose i : ℝ) ≤ 2 ^ m := by
              have hc : k.choose i ≤ 2 ^ k := Nat.choose_le_two_pow k i
              have hp : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
              exact (Nat.cast_le.mpr hc).trans (by simpa using hp)
            have hb1 := hcomp_bnd i (hik.trans hk)
            have hb2 := hJ_bnd (k - i) ((Nat.sub_le k i).trans hk) x hxK
            have hmul1 : (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (Φ ∘ τ) x‖ ≤ 2 ^ m * (C₀ * M) :=
              mul_le_mul hchoose hb1 (norm_nonneg _) (by positivity)
            exact mul_le_mul hmul1 hb2 (norm_nonneg _) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * (2 ^ m * (C₀ * M) * D) := by simp
        _ ≤ ((m + 1 : ℕ) : ℝ) * (2 ^ m * (C₀ * M) * D) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast Nat.succ_le_succ hk
            · positivity
    calc ‖iteratedFDeriv ℝ k G₁ x‖
        ≤ ‖B_right‖ * ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (Φ ∘ τ) x‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun z => fderiv ℝ τ z) x‖ := h2
      _ ≤ ‖B_right‖ * (((m + 1 : ℕ) : ℝ) * (2 ^ m * (C₀ * M) * D)) :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = C₁ * M := by dsimp [C₁]; ring
  have hG₁_sm : ContDiffOn ℝ ∞ G₁ U :=
    (B_right.contDiff.comp_contDiffOn hΦτ_sm).clm_apply hJ_sm
  have h3 := B_left.norm_iteratedFDerivWithin_le_of_bilinear
    hG₁_sm hJ_sm hU.uniqueDiffOn hxU (N := ∞) (n := m) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at h3
  have hsum2 : ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i G₁ x‖ *
        ‖iteratedFDeriv ℝ (m - i) (fun z => fderiv ℝ τ z) x‖ ≤
      ((m + 1 : ℕ) : ℝ) * (2 ^ m * (C₁ * M) * D) := by
    calc ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i G₁ x‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun z => fderiv ℝ τ z) x‖
        ≤ ∑ _i ∈ Finset.range (m + 1), (2 ^ m * (C₁ * M) * D) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hchoose : (m.choose i : ℝ) ≤ 2 ^ m := by
            have hc : m.choose i ≤ 2 ^ m := Nat.choose_le_two_pow m i
            exact (Nat.cast_le.mpr hc).trans (by simp)
          have hb1 := hG₁_bnd i him
          have hb2 := hJ_bnd (m - i) (Nat.sub_le m i) x hxK
          have hmul1 : (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i G₁ x‖ ≤ 2 ^ m * (C₁ * M) :=
            mul_le_mul hchoose hb1 (norm_nonneg _) (by positivity)
          exact mul_le_mul hmul1 hb2 (norm_nonneg _) (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * (2 ^ m * (C₁ * M) * D) := by simp
  calc ‖iteratedFDeriv ℝ m (fun z => B_left (G₁ z) (fderiv ℝ τ z)) x‖
      ≤ ‖B_left‖ * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i G₁ x‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun z => fderiv ℝ τ z) x‖ := h3
    _ ≤ ‖B_left‖ * (((m + 1 : ℕ) : ℝ) * (2 ^ m * (C₁ * M) * D)) :=
        mul_le_mul_of_nonneg_left hsum2 (norm_nonneg _)
    _ ≤ C₂ * M := by dsimp [C₂]; nlinarith

/-- Every `coreSeminormBall3 E c K m D₀ ε` is open in the topology induced by `jetEmbed3 cov`. -/
private lemma isOpen_induced_coreSeminormBall3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    {c : OpenPartialHomeomorph S Vec3} (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {K : Set Vec3} (hK : IsCompact K) (hKt : K ⊆ c.target)
    (m : ℕ) (D₀ : AsymptoticallyFlatVacuumData3 E) {ε : ℝ} (_hε : 0 < ε) :
    @IsOpen (AsymptoticallyFlatVacuumData3 E)
      (TopologicalSpace.induced (jetEmbed3 cov) inferInstance)
      (coreSeminormBall3 E c K m D₀ ε) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) :=
    TopologicalSpace.induced (jetEmbed3 cov) inferInstance
  have hcont_emb : Continuous (jetEmbed3 cov) := continuous_induced_dom
  have hcont_core : ∀ (j : Fin cov.L) (k : ℕ), Continuous (coreJetBCF cov j k) := fun j k => by
    simpa only [Function.comp_def, jetEmbed3] using
      (((continuous_apply k).comp ((continuous_apply j).comp continuous_fst)).comp hcont_emb)
  have hcont_end : ∀ (a : Fin E.numEnds) (k : ℕ), Continuous (endJetBCF E a k) := fun a k => by
    simpa only [Function.comp_def, jetEmbed3] using
      (((continuous_apply k).comp ((continuous_apply a).comp (continuous_fst.comp continuous_snd))).comp
        hcont_emb)
  rw [isOpen_iff_mem_nhds]
  intro D₁ hD₁
  rcases hD₁ with ⟨θ₁, hθ₁_nn, hθ₁_lt, hD₁_bnd⟩
  let ε' : ℝ := ε - θ₁
  have hε'_pos : 0 < ε' := sub_pos.mpr hθ₁_lt
  -- Triangle reduction: `coreSeminormBall3 E c K m D₁ ε' ⊆ coreSeminormBall3 E c K m D₀ ε`
  have htri : coreSeminormBall3 E c K m D₁ ε' ⊆ coreSeminormBall3 E c K m D₀ ε := by
    rintro D ⟨θ', hθ'_nn, hθ'_lt, hD_bnd⟩
    refine ⟨θ' + θ₁, add_nonneg hθ'_nn hθ₁_nn, by dsimp [ε'] at hθ'_lt; linarith, fun x hx => ?_⟩
    have hnhds : c.target ∈ 𝓝 x := c.open_target.mem_nhds (hKt hx)
    have hgm := fun (A B : AsymptoticallyFlatVacuumData3 E) =>
      (((contDiffOn_chartBilin3_metric A.toVacuumInitialData c hc).sub
        (contDiffOn_chartBilin3_metric B.toVacuumInitialData c hc)).contDiffAt hnhds).of_le
        (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hkm := fun (A B : AsymptoticallyFlatVacuumData3 E) =>
      (((contDiffOn_chartBilin3_second A.toVacuumInitialData c hc).sub
        (contDiffOn_chartBilin3_second B.toVacuumInitialData c hc)).contDiffAt hnhds).of_le
        (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)
    have hgeq : (fun y => chartBilin3 c D.toVacuumInitialData.metric.form y -
        chartBilin3 c D₀.toVacuumInitialData.metric.form y) =
      ((fun y => chartBilin3 c D.toVacuumInitialData.metric.form y -
          chartBilin3 c D₁.toVacuumInitialData.metric.form y) +
       (fun y => chartBilin3 c D₁.toVacuumInitialData.metric.form y -
          chartBilin3 c D₀.toVacuumInitialData.metric.form y)) := by
      funext y; dsimp; abel
    have hkeq : (fun y => chartBilin3 c D.toVacuumInitialData.second y -
        chartBilin3 c D₀.toVacuumInitialData.second y) =
      ((fun y => chartBilin3 c D.toVacuumInitialData.second y -
          chartBilin3 c D₁.toVacuumInitialData.second y) +
       (fun y => chartBilin3 c D₁.toVacuumInitialData.second y -
          chartBilin3 c D₀.toVacuumInitialData.second y)) := by
      funext y; dsimp; abel
    rw [hgeq, hkeq, iteratedFDeriv_add_apply (hgm D D₁) (hgm D₁ D₀),
      iteratedFDeriv_add_apply (hkm D D₁) (hkm D₁ D₀)]
    exact ⟨(norm_add_le _ _).trans (add_le_add (hD_bnd x hx).1 (hD₁_bnd x hx).1),
      (norm_add_le _ _).trans (add_le_add (hD_bnd x hx).2 (hD₁_bnd x hx).2)⟩
  -- For each `y ∈ K`, construct a local closed ball `closedBall y δ_y ⊆ U_y` where `c` transitions
  -- smoothly into either a core chart ball `coreBallSet3 cov j` or an end domain `endDomainSet3 E`
  have hlocal : ∀ y ∈ K, ∃ (δ : ℝ) (N_y : Set (AsymptoticallyFlatVacuumData3 E)),
      0 < δ ∧ N_y ∈ 𝓝 D₁ ∧
      ∀ D ∈ N_y, ∀ x ∈ Metric.closedBall y δ,
        ‖iteratedFDeriv ℝ m
          (fun z => chartBilin3 c D.toVacuumInitialData.metric.form z -
            chartBilin3 c D₁.toVacuumInitialData.metric.form z) x‖ ≤ ε' / 2 ∧
        ‖iteratedFDeriv ℝ m
          (fun z => chartBilin3 c D.toVacuumInitialData.second z -
            chartBilin3 c D₁.toVacuumInitialData.second z) x‖ ≤ ε' / 2 := by
    intro y hyK
    have hy_t : y ∈ c.target := hKt hyK
    let s := c.symm y
    rcases coverPoint3 cov s with ⟨j, hs_src, hs_ball⟩ | ⟨a, hs_src, hs_gt⟩
    · -- Core chart transition `τ = cov.c j ∘ c.symm` into `Metric.ball (cov.y j) (2 * cov.r j)`
      let d := cov.c j
      have hd : d ∈ IsManifold.maximalAtlas I₃ ∞ S := cov.hc j
      let V_d : Set Vec3 := Metric.ball (cov.y j) (2 * cov.r j)
      have hVd_open : IsOpen V_d := Metric.isOpen_ball
      have hVd_sub_K : V_d ⊆ coreBallSet3 cov j := Metric.ball_subset_closedBall
      have hVd_sub_t : V_d ⊆ d.target := hVd_sub_K.trans (cov.hball_sub j)
      have hds_Vd : d s ∈ V_d := by
        rw [Metric.mem_ball] at hs_ball ⊢
        linarith [cov.hr j]
      let O : Set Vec3 := c.target ∩ c.symm ⁻¹' (d.source ∩ d ⁻¹' V_d)
      have hO_open : IsOpen O :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target
          (d.continuousOn.isOpen_inter_preimage d.open_source hVd_open)
      have hyO : y ∈ O := ⟨hy_t, hs_src, hds_Vd⟩
      obtain ⟨ρ, hρ, hball_O⟩ := Metric.isOpen_iff.mp hO_open y hyO
      let δ := ρ / 2
      have hδ : 0 < δ := half_pos hρ
      let U_y := Metric.ball y ρ
      let K_y := Metric.closedBall y δ
      have hKy_sub_Uy : K_y ⊆ U_y :=
        Metric.closedBall_subset_ball (by dsimp [δ]; linarith)
      let τ : Vec3 → Vec3 := d ∘ c.symm
      have hτ_sm : ContDiffOn ℝ ∞ τ U_y := by
        intro z hz
        have hzO : z ∈ O := hball_O hz
        have h1 : ContMDiffAt I₃ I₃ ∞ c.symm z := contMDiffAt_symm_of_mem_maximalAtlas hc hzO.1
        have h2 : ContMDiffAt I₃ I₃ ∞ d (c.symm z) := contMDiffAt_of_mem_maximalAtlas hd hzO.2.1
        exact (contMDiffAt_iff_contDiffAt.mp (h2.comp z h1)).contDiffWithinAt
      have hτ_maps : MapsTo τ U_y V_d := fun z hz => (hball_O hz).2.2
      obtain ⟨C_tr, hC_tr_pos, htr_bnd⟩ :=
        chartTransition_jet_bound_poly compLeftBilin3 compRightBilin3
          Metric.isOpen_ball hVd_open hτ_sm hτ_maps (isCompact_closedBall y δ) hKy_sub_Uy m
      let η : ℝ := (ε' / 2) / C_tr
      have hη_pos : 0 < η := div_pos (half_pos hε'_pos) hC_tr_pos
      let N_y : Set (AsymptoticallyFlatVacuumData3 E) :=
        ⋂ k : Fin (m + 1),
          coreJetBCF cov j k.1 ⁻¹' Metric.ball (coreJetBCF cov j k.1 D₁) η
      have hNy_nhds : N_y ∈ 𝓝 D₁ :=
        Filter.iInter_mem.mpr fun k =>
          (hcont_core j k.1).continuousAt (Metric.ball_mem_nhds _ hη_pos)
      refine ⟨δ, N_y, hδ, hNy_nhds, fun D hD x hxKy => ?_⟩
      have hD_k : ∀ k ≤ m, dist (coreJetBCF cov j k D) (coreJetBCF cov j k D₁) < η := by
        intro k hk
        have hm_k := Set.mem_iInter.mp hD ⟨k, Nat.lt_succ_of_le hk⟩
        simpa [Metric.mem_ball] using hm_k
      let Bg := fun s' => D.toVacuumInitialData.metric.form s' - D₁.toVacuumInitialData.metric.form s'
      let Bk := fun s' => D.toVacuumInitialData.second s' - D₁.toVacuumInitialData.second s'
      have hFg_eq : ∀ z ∈ U_y,
          chartBilin3 c D.toVacuumInitialData.metric.form z -
            chartBilin3 c D₁.toVacuumInitialData.metric.form z =
          compLeftBilin3 (compRightBilin3
            ((chartBilin3 d D.toVacuumInitialData.metric.form (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.metric.form (τ z))) (fderiv ℝ τ z)) (fderiv ℝ τ z) := by
        intro z hz
        have hzO := hball_O hz
        have hbg : chartBilin3 c Bg z =
            chartBilin3 c D.toVacuumInitialData.metric.form z -
              chartBilin3 c D₁.toVacuumInitialData.metric.form z := by
          ext u v; simp [chartBilin3, Bg]
        have hdg : chartBilin3 d Bg (τ z) =
            chartBilin3 d D.toVacuumInitialData.metric.form (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.metric.form (τ z) := by
          ext u v; simp [chartBilin3, Bg]
        rw [compLeftRight_eq_bilinearComp3, ← hbg, ← hdg]
        exact chartBilin3_transition_apply c d hc hd Bg hzO.1 hzO.2.1
      have hFk_eq : ∀ z ∈ U_y,
          chartBilin3 c D.toVacuumInitialData.second z -
            chartBilin3 c D₁.toVacuumInitialData.second z =
          compLeftBilin3 (compRightBilin3
            ((chartBilin3 d D.toVacuumInitialData.second (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.second (τ z))) (fderiv ℝ τ z)) (fderiv ℝ τ z) := by
        intro z hz
        have hzO := hball_O hz
        have hbk : chartBilin3 c Bk z =
            chartBilin3 c D.toVacuumInitialData.second z -
              chartBilin3 c D₁.toVacuumInitialData.second z := by
          ext u v; simp [chartBilin3, Bk]
        have hdk : chartBilin3 d Bk (τ z) =
            chartBilin3 d D.toVacuumInitialData.second (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.second (τ z) := by
          ext u v; simp [chartBilin3, Bk]
        rw [compLeftRight_eq_bilinearComp3, ← hbk, ← hdk]
        exact chartBilin3_transition_apply c d hc hd Bk hzO.1 hzO.2.1
      have hev_g : Filter.EventuallyEq (𝓝 x)
          (fun z => chartBilin3 c D.toVacuumInitialData.metric.form z -
            chartBilin3 c D₁.toVacuumInitialData.metric.form z)
          (fun z => compLeftBilin3 (compRightBilin3
            ((chartBilin3 d D.toVacuumInitialData.metric.form (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.metric.form (τ z))) (fderiv ℝ τ z)) (fderiv ℝ τ z)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hKy_sub_Uy hxKy)) hFg_eq
      have hev_k : Filter.EventuallyEq (𝓝 x)
          (fun z => chartBilin3 c D.toVacuumInitialData.second z -
            chartBilin3 c D₁.toVacuumInitialData.second z)
          (fun z => compLeftBilin3 (compRightBilin3
            ((chartBilin3 d D.toVacuumInitialData.second (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.second (τ z))) (fderiv ℝ τ z)) (fderiv ℝ τ z)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hKy_sub_Uy hxKy)) hFk_eq
      have hiter_ev : ∀ {f₁ f₂ : Vec3 → Bilin3}, Filter.EventuallyEq (𝓝 x) f₁ f₂ →
          iteratedFDeriv ℝ m f₁ x = iteratedFDeriv ℝ m f₂ x := by
        intro f₁ f₂ hev
        obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev
        rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          ← iteratedFDerivWithin_of_isOpen m hW_open hW_x]
        exact iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m
      rw [hiter_ev hev_g, hiter_ev hev_k]
      have hΦg_sm : ContDiffOn ℝ ∞
          (fun w => chartBilin3 d D.toVacuumInitialData.metric.form w -
            chartBilin3 d D₁.toVacuumInitialData.metric.form w) V_d :=
        ((contDiffOn_chartBilin3_metric D.toVacuumInitialData d hd).sub
          (contDiffOn_chartBilin3_metric D₁.toVacuumInitialData d hd)).mono hVd_sub_t
      have hΦk_sm : ContDiffOn ℝ ∞
          (fun w => chartBilin3 d D.toVacuumInitialData.second w -
            chartBilin3 d D₁.toVacuumInitialData.second w) V_d :=
        ((contDiffOn_chartBilin3_second D.toVacuumInitialData d hd).sub
          (contDiffOn_chartBilin3_second D₁.toVacuumInitialData d hd)).mono hVd_sub_t
      have hCη : C_tr * η = ε' / 2 := mul_div_cancel₀ _ hC_tr_pos.ne'
      constructor
      · refine (htr_bnd _ hΦg_sm η hη_pos.le (fun k hk z hz => ?_) x hxKy).trans (le_of_eq hCη)
        have hτz_K : τ z ∈ coreBallSet3 cov j := hVd_sub_K (hτ_maps (hKy_sub_Uy hz))
        have hmem_ball : D ∈ coreSeminormBall3 E d (coreBallSet3 cov j) k D₁ η := by
          rw [← preimage_coreJetBCF_ball]; exact hD_k k hk
        rcases hmem_ball with ⟨θ, _, hθη, hb⟩
        exact ((hb (τ z) hτz_K).1).trans hθη.le
      · refine (htr_bnd _ hΦk_sm η hη_pos.le (fun k hk z hz => ?_) x hxKy).trans (le_of_eq hCη)
        have hτz_K : τ z ∈ coreBallSet3 cov j := hVd_sub_K (hτ_maps (hKy_sub_Uy hz))
        have hmem_ball : D ∈ coreSeminormBall3 E d (coreBallSet3 cov j) k D₁ η := by
          rw [← preimage_coreJetBCF_ball]; exact hD_k k hk
        rcases hmem_ball with ⟨θ, _, hθη, hb⟩
        exact ((hb (τ z) hτz_K).2).trans hθη.le
    · -- End chart transition `τ = E.endChart a ∘ c.symm` into `V_d = {E.R₀ + 1 < ‖x‖}`
      let d := E.endChart a
      have hd : d ∈ IsManifold.maximalAtlas I₃ ∞ S := E.endChart_mem a
      let V_d : Set Vec3 := {w : Vec3 | E.R₀ + 1 < ‖w‖}
      have hVd_open : IsOpen V_d := isOpen_lt continuous_const continuous_norm
      have hVd_sub_dom : V_d ⊆ endDomainSet3 E := fun _ (hw : E.R₀ + 1 < _) => le_of_lt hw
      have hVd_sub_t : V_d ⊆ d.target := hVd_sub_dom.trans (endDomainSet3_subset_target E a)
      let O : Set Vec3 := c.target ∩ c.symm ⁻¹' (d.source ∩ d ⁻¹' V_d)
      have hO_open : IsOpen O :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target
          (d.continuousOn.isOpen_inter_preimage d.open_source hVd_open)
      have hyO : y ∈ O := ⟨hy_t, hs_src, hs_gt⟩
      obtain ⟨ρ, hρ, hball_O⟩ := Metric.isOpen_iff.mp hO_open y hyO
      let δ := ρ / 2
      have hδ : 0 < δ := half_pos hρ
      let U_y := Metric.ball y ρ
      let K_y := Metric.closedBall y δ
      have hKy_sub_Uy : K_y ⊆ U_y :=
        Metric.closedBall_subset_ball (by dsimp [δ]; linarith)
      let τ : Vec3 → Vec3 := d ∘ c.symm
      have hτ_sm : ContDiffOn ℝ ∞ τ U_y := by
        intro z hz
        have hzO : z ∈ O := hball_O hz
        have h1 : ContMDiffAt I₃ I₃ ∞ c.symm z := contMDiffAt_symm_of_mem_maximalAtlas hc hzO.1
        have h2 : ContMDiffAt I₃ I₃ ∞ d (c.symm z) := contMDiffAt_of_mem_maximalAtlas hd hzO.2.1
        exact (contMDiffAt_iff_contDiffAt.mp (h2.comp z h1)).contDiffWithinAt
      have hτ_maps : MapsTo τ U_y V_d := fun z hz => (hball_O hz).2.2
      obtain ⟨C_tr, hC_tr_pos, htr_bnd⟩ :=
        chartTransition_jet_bound_poly compLeftBilin3 compRightBilin3
          Metric.isOpen_ball hVd_open hτ_sm hτ_maps (isCompact_closedBall y δ) hKy_sub_Uy m
      let η : ℝ := (ε' / 2) / C_tr
      have hη_pos : 0 < η := div_pos (half_pos hε'_pos) hC_tr_pos
      let N_y : Set (AsymptoticallyFlatVacuumData3 E) :=
        ⋂ k : Fin (m + 1),
          endJetBCF E a k.1 ⁻¹' Metric.ball (endJetBCF E a k.1 D₁) η
      have hNy_nhds : N_y ∈ 𝓝 D₁ :=
        Filter.iInter_mem.mpr fun k =>
          (hcont_end a k.1).continuousAt (Metric.ball_mem_nhds _ hη_pos)
      refine ⟨δ, N_y, hδ, hNy_nhds, fun D hD x hxKy => ?_⟩
      have hD_k : ∀ k ≤ m, dist (endJetBCF E a k D) (endJetBCF E a k D₁) < η := by
        intro k hk
        have hm_k := Set.mem_iInter.mp hD ⟨k, Nat.lt_succ_of_le hk⟩
        simpa [Metric.mem_ball] using hm_k
      let Bg := fun s' => D.toVacuumInitialData.metric.form s' - D₁.toVacuumInitialData.metric.form s'
      let Bk := fun s' => D.toVacuumInitialData.second s' - D₁.toVacuumInitialData.second s'
      have hFg_eq : ∀ z ∈ U_y,
          chartBilin3 c D.toVacuumInitialData.metric.form z -
            chartBilin3 c D₁.toVacuumInitialData.metric.form z =
          compLeftBilin3 (compRightBilin3
            ((chartBilin3 d D.toVacuumInitialData.metric.form (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.metric.form (τ z))) (fderiv ℝ τ z)) (fderiv ℝ τ z) := by
        intro z hz
        have hzO := hball_O hz
        have hbg : chartBilin3 c Bg z =
            chartBilin3 c D.toVacuumInitialData.metric.form z -
              chartBilin3 c D₁.toVacuumInitialData.metric.form z := by
          ext u v; simp [chartBilin3, Bg]
        have hdg : chartBilin3 d Bg (τ z) =
            chartBilin3 d D.toVacuumInitialData.metric.form (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.metric.form (τ z) := by
          ext u v; simp [chartBilin3, Bg]
        rw [compLeftRight_eq_bilinearComp3, ← hbg, ← hdg]
        exact chartBilin3_transition_apply c d hc hd Bg hzO.1 hzO.2.1
      have hFk_eq : ∀ z ∈ U_y,
          chartBilin3 c D.toVacuumInitialData.second z -
            chartBilin3 c D₁.toVacuumInitialData.second z =
          compLeftBilin3 (compRightBilin3
            ((chartBilin3 d D.toVacuumInitialData.second (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.second (τ z))) (fderiv ℝ τ z)) (fderiv ℝ τ z) := by
        intro z hz
        have hzO := hball_O hz
        have hbk : chartBilin3 c Bk z =
            chartBilin3 c D.toVacuumInitialData.second z -
              chartBilin3 c D₁.toVacuumInitialData.second z := by
          ext u v; simp [chartBilin3, Bk]
        have hdk : chartBilin3 d Bk (τ z) =
            chartBilin3 d D.toVacuumInitialData.second (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.second (τ z) := by
          ext u v; simp [chartBilin3, Bk]
        rw [compLeftRight_eq_bilinearComp3, ← hbk, ← hdk]
        exact chartBilin3_transition_apply c d hc hd Bk hzO.1 hzO.2.1
      have hev_g : Filter.EventuallyEq (𝓝 x)
          (fun z => chartBilin3 c D.toVacuumInitialData.metric.form z -
            chartBilin3 c D₁.toVacuumInitialData.metric.form z)
          (fun z => compLeftBilin3 (compRightBilin3
            ((chartBilin3 d D.toVacuumInitialData.metric.form (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.metric.form (τ z))) (fderiv ℝ τ z)) (fderiv ℝ τ z)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hKy_sub_Uy hxKy)) hFg_eq
      have hev_k : Filter.EventuallyEq (𝓝 x)
          (fun z => chartBilin3 c D.toVacuumInitialData.second z -
            chartBilin3 c D₁.toVacuumInitialData.second z)
          (fun z => compLeftBilin3 (compRightBilin3
            ((chartBilin3 d D.toVacuumInitialData.second (τ z) -
              chartBilin3 d D₁.toVacuumInitialData.second (τ z))) (fderiv ℝ τ z)) (fderiv ℝ τ z)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hKy_sub_Uy hxKy)) hFk_eq
      have hiter_ev : ∀ {f₁ f₂ : Vec3 → Bilin3}, Filter.EventuallyEq (𝓝 x) f₁ f₂ →
          iteratedFDeriv ℝ m f₁ x = iteratedFDeriv ℝ m f₂ x := by
        intro f₁ f₂ hev
        obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev
        rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          ← iteratedFDerivWithin_of_isOpen m hW_open hW_x]
        exact iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m
      rw [hiter_ev hev_g, hiter_ev hev_k]
      have hΦg_sm : ContDiffOn ℝ ∞
          (fun w => chartBilin3 d D.toVacuumInitialData.metric.form w -
            chartBilin3 d D₁.toVacuumInitialData.metric.form w) V_d :=
        ((contDiffOn_chartBilin3_metric D.toVacuumInitialData d hd).sub
          (contDiffOn_chartBilin3_metric D₁.toVacuumInitialData d hd)).mono hVd_sub_t
      have hΦk_sm : ContDiffOn ℝ ∞
          (fun w => chartBilin3 d D.toVacuumInitialData.second w -
            chartBilin3 d D₁.toVacuumInitialData.second w) V_d :=
        ((contDiffOn_chartBilin3_second D.toVacuumInitialData d hd).sub
          (contDiffOn_chartBilin3_second D₁.toVacuumInitialData d hd)).mono hVd_sub_t
      have hCη : C_tr * η = ε' / 2 := mul_div_cancel₀ _ hC_tr_pos.ne'
      constructor
      · refine (htr_bnd _ hΦg_sm η hη_pos.le (fun k hk z hz => ?_) x hxKy).trans (le_of_eq hCη)
        have hτz_Vd : τ z ∈ V_d := hτ_maps (hKy_sub_Uy hz)
        have hτz_gt1 : (1 : ℝ) ≤ ‖τ z‖ := by
          change E.R₀ + 1 < ‖τ z‖ at hτz_Vd
          linarith [E.hR₀_pos]
        have hpow_ge1 : (1 : ℝ) ≤ ‖τ z‖ ^ (k + 1) := one_le_pow₀ hτz_gt1
        have hmem_ball : D ∈ endSeminormBall3 E a k D₁ η := by
          rw [← preimage_endJetBCF_ball]; exact hD_k k hk
        rcases hmem_ball with ⟨θ, _, hθη, hb⟩
        have hb1 := (hb (τ z) (le_of_lt hτz_Vd)).1
        calc ‖iteratedFDeriv ℝ k _ (τ z)‖
            ≤ ‖τ z‖ ^ (k + 1) * ‖iteratedFDeriv ℝ k _ (τ z)‖ :=
              le_mul_of_one_le_left (norm_nonneg _) hpow_ge1
          _ ≤ θ := hb1
          _ ≤ η := hθη.le
      · refine (htr_bnd _ hΦk_sm η hη_pos.le (fun k hk z hz => ?_) x hxKy).trans (le_of_eq hCη)
        have hτz_Vd : τ z ∈ V_d := hτ_maps (hKy_sub_Uy hz)
        have hτz_gt1 : (1 : ℝ) ≤ ‖τ z‖ := by
          change E.R₀ + 1 < ‖τ z‖ at hτz_Vd
          linarith [E.hR₀_pos]
        have hpow_ge1 : (1 : ℝ) ≤ ‖τ z‖ ^ (k + 2) := one_le_pow₀ hτz_gt1
        have hmem_ball : D ∈ endSeminormBall3 E a k D₁ η := by
          rw [← preimage_endJetBCF_ball]; exact hD_k k hk
        rcases hmem_ball with ⟨θ, _, hθη, hb⟩
        have hb2 := (hb (τ z) (le_of_lt hτz_Vd)).2
        calc ‖iteratedFDeriv ℝ k _ (τ z)‖
            ≤ ‖τ z‖ ^ (k + 2) * ‖iteratedFDeriv ℝ k _ (τ z)‖ :=
              le_mul_of_one_le_left (norm_nonneg _) hpow_ge1
          _ ≤ θ := hb2
          _ ≤ η := hθη.le
  classical
  choose! δ_y N_y hδ_y hNy_nhds hNy_bnd using hlocal
  obtain ⟨F, hK_cov⟩ := hK.elim_finite_subcover
    (fun y : K => Metric.ball y.1 (δ_y y.1))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_y x hx)⟩)
  have hN_fin : (⋂ y ∈ F, N_y y.1) ∈ 𝓝 D₁ :=
    (Filter.biInter_finset_mem F).mpr fun y _ => hNy_nhds y.1 y.2
  filter_upwards [hN_fin] with D hD
  apply htri
  refine ⟨ε' / 2, (half_pos hε'_pos).le, half_lt_self hε'_pos, fun x hxK => ?_⟩
  have hx_cov := hK_cov hxK
  simp only [Set.mem_iUnion, exists_prop] at hx_cov
  rcases hx_cov with ⟨y, hyF, hx_ball⟩
  have hDy : D ∈ N_y y.1 := (Set.mem_iInter₂.mp hD) y hyF
  exact hNy_bnd y.1 y.2 D hDy x (Metric.ball_subset_closedBall hx_ball)

/-- The canonical weighted smooth topology `weightedSmoothTopology3 E` coincides *identically*
with the topology induced from `AmbientJetSpace3 cov` by `jetEmbed3 cov`. -/
theorem weightedSmoothTopology3_eq_induced
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) :
    weightedSmoothTopology3 E =
      TopologicalSpace.induced (jetEmbed3 cov) inferInstance := by
  apply le_antisymm
  · -- `induced (jetEmbed3 cov) ≤ weightedSmoothTopology3 E` (note: in Mathlib's `TopologicalSpace`
    -- lattice, `t₁ ≤ t₂` means `t₁` is finer than `t₂`, i.e., every `t₂`-open set is `t₁`-open!)
    -- Let's check both directions using `continuous_iff_le_induced` and `generateFrom_le`!
    exact continuous_iff_le_induced.mp (continuous_jetEmbed3 cov)
  · rw [weightedSmoothTopology3]
    intro U hU
    induction hU with
    | basic U hmem =>
      rcases hmem with ⟨c, K, m, D₀, ε, hc, hK, hKt, hε, rfl⟩ | ⟨a, m, D₀, ε, hε, rfl⟩
      · exact isOpen_induced_coreSeminormBall3 cov hc hK hKt m D₀ hε
      · rw [← preimage_endJetBCF_ball]
        let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) :=
          TopologicalSpace.induced (jetEmbed3 cov) inferInstance
        have hcont_emb : Continuous (jetEmbed3 cov) := continuous_induced_dom
        have hcont : Continuous (endJetBCF E a m) := by
          simpa only [Function.comp_def, jetEmbed3] using
            (((continuous_apply m).comp ((continuous_apply a).comp
              (continuous_fst.comp continuous_snd))).comp hcont_emb)
        exact Metric.isOpen_ball.preimage hcont
    | univ => exact @isOpen_univ _ (TopologicalSpace.induced (jetEmbed3 cov) inferInstance)
    | inter _ _ _ _ ih1 ih2 =>
      exact @IsOpen.inter _ (TopologicalSpace.induced (jetEmbed3 cov) inferInstance) _ _ ih1 ih2
    | sUnion _ _ ih =>
      exact @isOpen_sUnion _ (TopologicalSpace.induced (jetEmbed3 cov) inferInstance) _ ih

lemma isInducing_jetEmbed3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) :
    letI : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
    Topology.IsInducing (jetEmbed3 cov) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  exact ⟨weightedSmoothTopology3_eq_induced cov⟩

/-! ### 4. Sequential Closedness of `Set.range (jetEmbed3 cov)` -/

/-- Polymorphic local uniform derivative-limit lemma: if `f n` is `C^∞` on an open set `U` and for
every `m : ℕ` its `m`-th iterated derivative converges locally uniformly on `U` to `G m`, then
`g₀ y := G 0 y Fin.elim0` is `ContDiffOn ℝ ∞` on `U` with `iteratedFDeriv ℝ m g₀ x = G m x`. -/
private lemma contDiffOn_of_local_uniform_iteratedFDeriv_poly
    {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {U : Set E₀} (hU : IsOpen U)
    {f : ℕ → E₀ → F₀} (hf_sm : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    {G : (m : ℕ) → E₀ → ContinuousMultilinearMap ℝ (fun _ : Fin m => E₀) F₀}
    (hG_unif : ∀ m, ∀ x ∈ U, ∃ ρ > 0, Metric.ball x ρ ⊆ U ∧
      TendstoUniformlyOn (fun n y => iteratedFDeriv ℝ m (f n) y) (G m) atTop (Metric.ball x ρ)) :
    ContDiffOn ℝ ∞ (fun y => G 0 y Fin.elim0) U ∧
      ∀ m, ∀ x ∈ U, iteratedFDeriv ℝ m (fun y => G 0 y Fin.elim0) x = G m x := by
  let g₀ : E₀ → F₀ := fun y => G 0 y Fin.elim0
  have hG_cont : ∀ m, ContinuousOn (G m) U := by
    intro m x hx
    obtain ⟨ρ, hρ, hball_sub, hunif⟩ := hG_unif m x hx
    have hfn_cont : ∀ n, ContinuousOn (fun y => iteratedFDeriv ℝ m (f n) y) (Metric.ball x ρ) := by
      intro n
      exact (((hf_sm n).of_le (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
        le_rfl hU.uniqueDiffOn).mono hball_sub |>.congr fun y hy =>
          (iteratedFDerivWithin_of_isOpen m hU (hball_sub hy)).symm
    have hc_ball : ContinuousOn (G m) (Metric.ball x ρ) :=
      hunif.continuousOn (Eventually.of_forall hfn_cont).frequently
    exact (hc_ball.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).continuousWithinAt
  have hG_hasFDeriv : ∀ m, ∀ x ∈ U,
      HasFDerivAt (G m)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E₀) F₀ :
          ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E₀) F₀ ≃ₗᵢ[ℝ]
            (E₀ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E₀) F₀)) (G (m + 1) x)) x := by
    intro m x hx
    let e_m := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E₀) F₀
    obtain ⟨ρ₁, hρ₁, hb₁, hunif_m⟩ := hG_unif m x hx
    obtain ⟨ρ₂, hρ₂, _, hunif_m1⟩ := hG_unif (m + 1) x hx
    let ρ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    have hb_sub : Metric.ball x ρ ⊆ U :=
      (Metric.ball_subset_ball (min_le_left ρ₁ ρ₂)).trans hb₁
    have hunif_m' := hunif_m.mono (Metric.ball_subset_ball (min_le_left ρ₁ ρ₂))
    have hunif_m1' := hunif_m1.mono (Metric.ball_subset_ball (min_le_right ρ₁ ρ₂))
    have hunif_nhds : TendstoUniformlyOnFilter
        (fun n y => e_m (iteratedFDeriv ℝ (m + 1) (f n) y))
        (fun y => e_m (G (m + 1) y))
        atTop (𝓝 x) :=
      (e_m.toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn
        hunif_m1').tendstoUniformlyOnFilter.mono_right
        (le_principal_iff.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)))
    have hhas_n : ∀ᶠ (ny : ℕ × E₀) in atTop ×ˢ 𝓝 x,
        HasFDerivAt (iteratedFDeriv ℝ m (f ny.1))
          (e_m (iteratedFDeriv ℝ (m + 1) (f ny.1) ny.2)) ny.2 := by
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))] with ny hny
      have hyU : ny.2 ∈ U := hb_sub hny.2
      have hd_within : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ m (f ny.1) U) U ny.2 :=
        ((hf_sm ny.1).of_le (by simp : (↑((m + 1 : ℕ) : ℕ∞) : ℕ∞ω) ≤ ∞)).differentiableOn_iteratedFDerivWithin
          (by exact_mod_cast Nat.lt_succ_self m) hU.uniqueDiffOn ny.2 hyU
      have hd_at : DifferentiableAt ℝ (iteratedFDeriv ℝ m (f ny.1)) ny.2 :=
        (hd_within.differentiableAt (hU.mem_nhds hyU)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hyU) fun z hz =>
            (iteratedFDerivWithin_of_isOpen m hU hz).symm)
      have hfderiv_eq : e_m (iteratedFDeriv ℝ (m + 1) (f ny.1) ny.2) =
          fderiv ℝ (iteratedFDeriv ℝ m (f ny.1)) ny.2 := by
        rw [iteratedFDeriv_succ_eq_comp_left]
        exact e_m.apply_symm_apply _
      rw [hfderiv_eq]
      exact hd_at.hasFDerivAt
    have hpt : ∀ᶠ y in 𝓝 x, Tendsto (fun n => iteratedFDeriv ℝ m (f n) y) atTop (𝓝 (G m y)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)] with y hy
      exact hunif_m'.tendsto_at hy
    exact hasFDerivAt_of_tendstoUniformlyOnFilter hunif_nhds hhas_n hpt
  have hiter_eq : ∀ m, ∀ x ∈ U, iteratedFDeriv ℝ m g₀ x = G m x := by
    intro m
    induction m with
    | zero =>
      intro x _
      ext v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      rw [hv]
      rfl
    | succ m ih =>
      intro x hx
      let e_m := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E₀) F₀
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp only [Function.comp_apply]
      have hev_eq : Filter.EventuallyEq (𝓝 x) (iteratedFDeriv ℝ m g₀) (G m) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih y hy)
      rw [hev_eq.fderiv_eq, (hG_hasFDeriv m x hx).fderiv]
      exact e_m.symm_apply_apply (G (m + 1) x)
  refine ⟨contDiffOn_infty.mpr fun n => ?_, hiter_eq⟩
  rw [← WithTop.coe_natCast, contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn]
  refine ⟨fun m _ => ?_, fun m _ x hx => ?_⟩
  · exact (hG_cont m).congr fun x hx => (iteratedFDerivWithin_of_isOpen m hU hx).trans (hiter_eq m x hx)
  · have hev_g : Filter.EventuallyEq (𝓝 x) (iteratedFDerivWithin ℝ m g₀ U) (G m) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
        (iteratedFDerivWithin_of_isOpen m hU hy).trans (hiter_eq m y hy)
    exact ((hG_hasFDeriv m x hx).congr_of_eventuallyEq hev_g).differentiableAt.differentiableWithinAt

/-! #### Explicit Rational-Gram Representation of the 3D Vacuum Constraints -/

private def matDet3 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) * (M (σ 0) 0 * M (σ 1) 1 * M (σ 2) 2)

private lemma matDet3_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : M.det = matDet3 M := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_three]

private def matDetDeriv3 (M dM : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) *
    ((dM (σ 0) 0 * M (σ 1) 1 + M (σ 0) 0 * dM (σ 1) 1) * M (σ 2) 2 +
      (M (σ 0) 0 * M (σ 1) 1) * dM (σ 2) 2)

private lemma hasDerivAt_matDet3 {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {dM : Matrix (Fin 3) (Fin 3) ℝ}
    (hγ : ∀ i j, HasDerivAt (fun t => γ t i j) (dM i j) 0) :
    HasDerivAt (fun t => (γ t).det) (matDetDeriv3 (γ 0) dM) 0 := by
  have heq : (fun t => (γ t).det) = fun t => matDet3 (γ t) := funext fun t => matDet3_eq (γ t)
  rw [heq]
  unfold matDet3 matDetDeriv3
  refine HasDerivAt.fun_sum fun σ _ => ?_
  exact (((hγ (σ 0) 0).mul (hγ (σ 1) 1)).mul (hγ (σ 2) 2)).const_mul _

private def matAdjDeriv3 (M dM : Matrix (Fin 3) (Fin 3) ℝ) (k a : Fin 3) : ℝ :=
  matDetDeriv3 (M.updateRow a (Pi.single (M := fun _ : Fin 3 => ℝ) k 1)) (dM.updateRow a 0)

private lemma hasDerivAt_matAdj3 {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {dM : Matrix (Fin 3) (Fin 3) ℝ}
    (hγ : ∀ i j, HasDerivAt (fun t => γ t i j) (dM i j) 0) (k a : Fin 3) :
    HasDerivAt (fun t => (γ t).adjugate k a) (matAdjDeriv3 (γ 0) dM k a) 0 := by
  have heq : (fun t => (γ t).adjugate k a) =
      fun t => ((γ t).updateRow a (Pi.single (M := fun _ : Fin 3 => ℝ) k 1)).det :=
    funext fun t => Matrix.adjugate_apply (γ t) k a
  rw [heq]
  refine hasDerivAt_matDet3 fun i j => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · simpa using hasDerivAt_const (0 : ℝ)
      (Pi.single (M := fun _ : Fin 3 => ℝ) k (1 : ℝ) j)
  · exact hγ i j

private def matInvDeriv3 (M dM : Matrix (Fin 3) (Fin 3) ℝ) (k a : Fin 3) : ℝ :=
  (matAdjDeriv3 M dM k a * M.det - M.adjugate k a * matDetDeriv3 M dM) / (M.det ^ 2)

private lemma hasDerivAt_matInv3 {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {dM : Matrix (Fin 3) (Fin 3) ℝ}
    (hγ : ∀ i j, HasDerivAt (fun t => γ t i j) (dM i j) 0)
    (hdet : (γ 0).det ≠ 0) (k a : Fin 3) :
    HasDerivAt (fun t => (γ t)⁻¹ k a) (matInvDeriv3 (γ 0) dM k a) 0 := by
  have hd_det := hasDerivAt_matDet3 hγ
  have hd_adj := hasDerivAt_matAdj3 hγ k a
  have hev : Filter.EventuallyEq (𝓝 (0 : ℝ))
      (fun t => (γ t)⁻¹ k a) (fun t => (γ t).adjugate k a / (γ t).det) := by
    filter_upwards [hd_det.continuousAt.eventually_ne hdet] with t _
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  exact (hd_adj.div hd_det hdet).congr_of_eventuallyEq hev

private lemma hasDerivAt_bilin3_line {B : Vec3 → Bilin3} {y₀ : Vec3} {U : Set Vec3}
    (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hB : ContDiffOn ℝ ∞ B U) (w p q : Vec3) :
    HasDerivAt (fun t : ℝ => B (y₀ + t • w) p q) (fderiv ℝ B y₀ w p q) 0 := by
  let ev_pq : Bilin3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ q).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) p)
  have hdB : HasFDerivAt B (fderiv ℝ B y₀) (y₀ + (0 : ℝ) • w) := by
    simpa using ((hB.contDiffAt (hU.mem_nhds hy₀)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => y₀ + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y₀
  have h1 : HasDerivAt (fun t : ℝ => B (y₀ + t • w)) (fderiv ℝ B y₀ w) 0 :=
    hdB.comp_hasDerivAt 0 hline
  exact (ev_pq.hasFDerivAt (x := B (y₀ + (0 : ℝ) • w))).comp_hasDerivAt 0 h1

private lemma fderiv_bilin3_apply_eq {B : Vec3 → Bilin3} {y : Vec3} {U : Set Vec3}
    (hU : IsOpen U) (hy : y ∈ U) (hB : ContDiffOn ℝ ∞ B U) (u p q : Vec3) :
    fderiv ℝ (fun z => B z p q) y u = fderiv ℝ B y u p q := by
  let ev_pq : Bilin3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ q).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) p)
  have hdB : DifferentiableAt ℝ B y := (hB.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  change fderiv ℝ (ev_pq ∘ B) y u = ev_pq (fderiv ℝ B y u)
  rw [(ev_pq.hasFDerivAt.comp y hdB.hasFDerivAt).fderiv]
  rfl

private lemma hasDerivAt_fderiv_bilin3 {B : Vec3 → Bilin3} {y₀ : Vec3} {U : Set Vec3}
    (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hB : ContDiffOn ℝ ∞ B U) (w u p q : Vec3) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun y => B y p q) (y₀ + t • w) u)
      (iteratedFDeriv ℝ 2 B y₀ ![w, u] p q) 0 := by
  let ev_pq : Bilin3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ q).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) p)
  let ev_u : (Vec3 →L[ℝ] Bilin3) →L[ℝ] ℝ :=
    ev_pq.comp (ContinuousLinearMap.apply ℝ Bilin3 u)
  have hB_at : ContDiffAt ℝ ∞ B y₀ := hB.contDiffAt (hU.mem_nhds hy₀)
  have hfd_sm : ContDiffAt ℝ ∞ (fderiv ℝ B) y₀ := hB_at.fderiv_right (m := ∞) (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ B) y₀ := hfd_sm.differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => y₀ + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y₀
  have hfd_at0 : HasFDerivAt (fderiv ℝ B) (fderiv ℝ (fderiv ℝ B) y₀) (y₀ + (0 : ℝ) • w) := by
    simpa using hfd_diff.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ B (y₀ + t • w))
      (fderiv ℝ (fderiv ℝ B) y₀ w) 0 :=
    hfd_at0.comp_hasDerivAt 0 hline
  have hcomp : HasDerivAt (fun t : ℝ => ev_u (fderiv ℝ B (y₀ + t • w)))
      (ev_u (fderiv ℝ (fderiv ℝ B) y₀ w)) 0 :=
    (ev_u.hasFDerivAt (x := fderiv ℝ B (y₀ + (0 : ℝ) • w))).comp_hasDerivAt 0 h1
  have hev : Filter.EventuallyEq (𝓝 (0 : ℝ))
      (fun t : ℝ => fderiv ℝ (fun y => B y p q) (y₀ + t • w) u)
      (fun t : ℝ => ev_u (fderiv ℝ B (y₀ + t • w))) := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, y₀ + t • w ∈ U :=
      hline.continuousAt (by simpa using hU.mem_nhds hy₀)
    filter_upwards [hmem] with t ht
    exact fderiv_bilin3_apply_eq hU ht hB u p q
  have hval : ev_u (fderiv ℝ (fderiv ℝ B) y₀ w) = iteratedFDeriv ℝ 2 B y₀ ![w, u] p q := by
    change ev_u (fderiv ℝ (fderiv ℝ B) y₀ w) = iteratedFDeriv ℝ (1 + 1) B y₀ ![w, u] p q
    rw [iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
      Matrix.cons_val_zero]
    let e1 := (continuousMultilinearCurryFin1 ℝ Vec3 Bilin3).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h1' : iteratedFDeriv ℝ 1 B = e1 ∘ fderiv ℝ B := by
      funext z
      ext v
      rw [iteratedFDeriv_one_apply]
      simp [e1]
    rw [h1', (e1.hasFDerivAt.comp y₀ hfd_diff.hasFDerivAt).fderiv]
    simp [e1, ev_u, ev_pq]
  rw [← hval]
  exact hcomp.congr_of_eventuallyEq hev

/-- Algebraic formula for the Christoffel symbols `Γ^k_{ij}(y₀)` from the 0- and 1-jets of
`B = chartBilin3 c g.form` at `y₀`. -/
private def christoffelJet3
    (B0 : Bilin3) (B1 : Jet3 1) (k i j : Fin 3) : ℝ :=
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let G0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => B0 (b₀ p) (b₀ q)
  (1 / 2 : ℝ) * ∑ a : Fin 3, G0⁻¹ k a *
    (B1 ![b₀ i] (b₀ j) (b₀ a) + B1 ![b₀ j] (b₀ i) (b₀ a) - B1 ![b₀ a] (b₀ i) (b₀ j))

/-- Algebraic formula for the coordinate derivatives `∂_r Γ^k_{ij}(y₀)` from the 0-, 1-, and 2-jets
of `B = chartBilin3 c g.form` at `y₀`. -/
private def christoffelRateJet3
    (B0 : Bilin3) (B1 : Jet3 1) (B2 : Jet3 2) (r k i j : Fin 3) : ℝ :=
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let G0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => B0 (b₀ p) (b₀ q)
  let dG_r : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => B1 ![b₀ r] (b₀ p) (b₀ q)
  (1 / 2 : ℝ) * ∑ a : Fin 3,
    (matInvDeriv3 G0 dG_r k a *
      (B1 ![b₀ i] (b₀ j) (b₀ a) + B1 ![b₀ j] (b₀ i) (b₀ a) - B1 ![b₀ a] (b₀ i) (b₀ j)) +
     G0⁻¹ k a *
      (B2 ![b₀ r, b₀ i] (b₀ j) (b₀ a) + B2 ![b₀ r, b₀ j] (b₀ i) (b₀ a) -
       B2 ![b₀ r, b₀ a] (b₀ i) (b₀ j)))

/-- Exact evaluation of `connectionCoefficient` and `connectionCoefficientRate` in terms of
`christoffelJet3` and `christoffelRateJet3` of `chartBilin3 c g.form` at `y₀ = c s`. -/
private lemma connectionCoefficient_and_rate_eq_jet3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g : PseudoRiemannianMetric I₃ S)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (hmet : g.Compatible C) (htor : C.torsion = 0)
    {s : S} (hs : s ∈ c.source) :
    let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let B := chartBilin3 c g.form
    let y₀ := c s
    let B0 := B y₀
    let B1 := iteratedFDeriv ℝ 1 B y₀
    let B2 := iteratedFDeriv ℝ 2 B y₀
    (∀ k i j : Fin 3,
      AtlasChart.connectionCoefficient b₀ c C s k i j = christoffelJet3 B0 B1 k i j) ∧
    (∀ r k i j : Fin 3,
      AtlasChart.connectionCoefficientRate b₀ c C s r k i j =
        christoffelRateJet3 B0 B1 B2 r k i j) := by
  intro b₀ B y₀ B0 B1 B2
  have hy₀ : y₀ ∈ c.target := c.map_source hs
  have hB_sm : ContDiffOn ℝ ∞ B c.target :=
    (AtlasChart.metricInChart_smooth g c hc).congr fun _ hy =>
      chartBilin3_eq_metricInChart g c hc hy
  have hB1_apply : ∀ u p q : Vec3, B1 ![u] p q = fderiv ℝ B y₀ u p q := by
    intro u p q
    dsimp [B1]
    rw [iteratedFDeriv_one_apply]
    simp
  -- Formula for `connectionCoefficient b₀ c C (c.symm y) k i j` for ALL `y ∈ c.target`
  have hcoeff_target : ∀ y ∈ c.target, ∀ k i j : Fin 3,
      AtlasChart.connectionCoefficient b₀ c C (c.symm y) k i j =
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (Matrix.of (fun p q => B y (b₀ p) (b₀ q)))⁻¹ k a *
            (fderiv ℝ (fun z => B z (b₀ j) (b₀ a)) y (b₀ i) +
             fderiv ℝ (fun z => B z (b₀ i) (b₀ a)) y (b₀ j) -
             fderiv ℝ (fun z => B z (b₀ i) (b₀ j)) y (b₀ a)) := by
    intro y hy k i j
    have hp : c.symm y ∈ c.source := c.map_target hy
    have hgram := AtlasChart.connectionCoefficient_eq_gram b₀ g c C hmet htor hc (c.symm y) hp k i j
    rw [c.right_inv hy] at hgram
    have hmat_eq : Matrix.of (fun p q => AtlasChart.metricInChart g c y (b₀ p) (b₀ q)) =
        Matrix.of (fun p q => B y (b₀ p) (b₀ q)) := by
      ext p q
      exact (DFunLike.congr_fun (DFunLike.congr_fun (chartBilin3_eq_metricInChart g c hc hy).symm (b₀ p)) (b₀ q))
    have hfd_eq : ∀ (p q : Fin 3) (u : Vec3),
        fderiv ℝ (fun z => AtlasChart.metricInChart g c z (b₀ p) (b₀ q)) y u =
          fderiv ℝ (fun z => B z (b₀ p) (b₀ q)) y u := by
      intro p q u
      have hev : Filter.EventuallyEq (𝓝 y)
          (fun z => AtlasChart.metricInChart g c z (b₀ p) (b₀ q))
          (fun z => B z (b₀ p) (b₀ q)) := by
        filter_upwards [c.open_target.mem_nhds hy] with z hz
        exact DFunLike.congr_fun (DFunLike.congr_fun (chartBilin3_eq_metricInChart g c hc hz).symm (b₀ p)) (b₀ q)
      rw [hev.fderiv_eq]
    rw [hmat_eq] at hgram
    simpa only [hfd_eq] using hgram
  have hcoeff_s : ∀ k i j : Fin 3,
      AtlasChart.connectionCoefficient b₀ c C s k i j = christoffelJet3 B0 B1 k i j := by
    intro k i j
    have h1 := hcoeff_target y₀ hy₀ k i j
    rw [c.left_inv hs] at h1
    rw [h1]
    unfold christoffelJet3
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hB1_apply, hB1_apply, hB1_apply,
      fderiv_bilin3_apply_eq c.open_target hy₀ hB_sm,
      fderiv_bilin3_apply_eq c.open_target hy₀ hB_sm,
      fderiv_bilin3_apply_eq c.open_target hy₀ hB_sm]
  refine ⟨hcoeff_s, fun r k i j => ?_⟩
  unfold AtlasChart.connectionCoefficientRate
  -- `Γ_{kij}(y) := connectionCoefficient b₀ c C (c.symm y) k i j` is smooth on `c.target`
  have hΓ_diff : DifferentiableAt ℝ
      (fun y => AtlasChart.connectionCoefficient b₀ c C (c.symm y) k i j) y₀ := by
    -- Wait: let's check `connectionCoefficient` definition! Regardless of argument order `(i, j)` vs `(j, i)`,
    -- `hcoeff_target` ALREADY expresses `connectionCoefficient` on `c.target`, and our 1D `HasDerivAt`
    -- proves `HasDerivAt` along `t ↦ y₀ + t • b₀ r`! Let's check differentiability directly from `AtlasChart.metricSymbol_smooth`!
    obtain ⟨bt, hbt, _⟩ := AtlasChart.tangentBasis_of_chart b₀ c hc hs
    have hdet_ne : (Matrix.of (fun p q => B y₀ (b₀ p) (b₀ q))).det ≠ 0 := by
      have hgram_eq : Matrix.of (fun p q => B y₀ (b₀ p) (b₀ q)) = ChartMetricGram.gram g s bt := by
        ext p q
        dsimp [B, y₀, ChartMetricGram.gram]
        rw [chartBilin3_eq_metricInChart g c hc hy₀]
        unfold AtlasChart.metricInChart
        change g.form (c.symm (c s)) (AtlasChart.field c (b₀ p) (c.symm (c s)))
          (AtlasChart.field c (b₀ q) (c.symm (c s))) = g.form s (bt p) (bt q)
        rw [c.left_inv hs, hbt p, hbt q]
      rw [hgram_eq]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (ChartMetricGram.gram_unit g s bt)).ne_zero
    have hG_sm : ∀ p q : Fin 3, ContDiffAt ℝ ∞ (fun y => B y (b₀ p) (b₀ q)) y₀ := fun p q => by
      let ev : Bilin3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (b₀ q)).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) (b₀ p))
      exact ev.contDiff.contDiffAt.comp y₀ (hB_sm.contDiffAt (c.open_target.mem_nhds hy₀))
    have hdet_sm : ContDiffAt ℝ ∞ (fun y => (Matrix.of (fun p q => B y (b₀ p) (b₀ q))).det) y₀ := by
      have heq : (fun y => (Matrix.of (fun p q => B y (b₀ p) (b₀ q))).det) =
          fun y => matDet3 (Matrix.of (fun p q => B y (b₀ p) (b₀ q))) :=
        funext fun y => matDet3_eq _
      rw [heq]
      unfold matDet3
      exact ContDiffAt.sum fun σ _ =>
        contDiffAt_const.mul (((hG_sm (σ 0) 0).mul (hG_sm (σ 1) 1)).mul (hG_sm (σ 2) 2))
    have hadj_sm : ∀ a : Fin 3,
        ContDiffAt ℝ ∞ (fun y => (Matrix.of (fun p q => B y (b₀ p) (b₀ q))).adjugate k a) y₀ := by
      intro a
      have heq : (fun y => (Matrix.of (fun p q => B y (b₀ p) (b₀ q))).adjugate k a) =
          fun y => matDet3 ((Matrix.of (fun p q => B y (b₀ p) (b₀ q))).updateRow a
            (Pi.single (M := fun _ : Fin 3 => ℝ) k 1)) :=
        funext fun y => (Matrix.adjugate_apply _ k a).trans (matDet3_eq _)
      rw [heq]
      unfold matDet3
      refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
      have hent : ∀ l : Fin 3, ContDiffAt ℝ ∞
          (fun y => (Matrix.of (fun p q => B y (b₀ p) (b₀ q))).updateRow a
            (Pi.single (M := fun _ : Fin 3 => ℝ) k 1) (σ l) l) y₀ := by
        intro l
        simp only [Matrix.updateRow_apply]
        split_ifs
        · exact contDiffAt_const
        · exact hG_sm (σ l) l
      exact ((hent 0).mul (hent 1)).mul (hent 2)
    have hfd_sm : ∀ p q u, ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun z => B z p q) y u) y₀ := by
      intro p q u
      let ev_pq : Bilin3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ q).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) p)
      have h1 : ContDiffAt ℝ ∞ (fun z => B z p q) y₀ :=
        ev_pq.contDiff.contDiffAt.comp y₀ (hB_sm.contDiffAt (c.open_target.mem_nhds hy₀))
      exact (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hformula_cd : ContDiffAt ℝ ∞
        (fun y => (1 / 2 : ℝ) * ∑ a : Fin 3,
          ((Matrix.of (fun p q => B y (b₀ p) (b₀ q))).adjugate k a /
            (Matrix.of (fun p q => B y (b₀ p) (b₀ q))).det) *
            (fderiv ℝ (fun z => B z (b₀ j) (b₀ a)) y (b₀ i) +
             fderiv ℝ (fun z => B z (b₀ i) (b₀ a)) y (b₀ j) -
             fderiv ℝ (fun z => B z (b₀ i) (b₀ j)) y (b₀ a))) y₀ := by
      refine contDiffAt_const.mul (ContDiffAt.sum fun a _ => ?_)
      exact ((hadj_sm a).div hdet_sm hdet_ne).mul
        (((hfd_sm _ _ _).add (hfd_sm _ _ _)).sub (hfd_sm _ _ _))
    have hformula_diff := hformula_cd.differentiableAt (by simp)
    refine hformula_diff.congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hy₀,
      (hdet_sm.continuousAt).eventually_ne hdet_ne] with y hy _hdet_y
    simp only [hcoeff_target y hy k i j, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv',
      smul_eq_mul, div_eq_inv_mul]
  -- Evaluate `fderiv` along `b₀ r` as 1D `deriv` along `t ↦ y₀ + t • b₀ r` at `t = 0`
  have hline : HasDerivAt (fun t : ℝ => y₀ + t • b₀ r) (b₀ r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b₀ r)).const_add y₀
  let Γ_fn : Vec3 → ℝ := fun y => AtlasChart.connectionCoefficient b₀ c C (c.symm y) k i j
  have hΓ_at0 : HasFDerivAt Γ_fn (fderiv ℝ Γ_fn y₀) ((fun t : ℝ => y₀ + t • b₀ r) 0) := by
    simpa [Γ_fn] using hΓ_diff.hasFDerivAt
  have h1d_lhs : HasDerivAt
      (fun t : ℝ => AtlasChart.connectionCoefficient b₀ c C (c.symm (y₀ + t • b₀ r)) k i j)
      (fderiv ℝ (fun y => AtlasChart.connectionCoefficient b₀ c C (c.symm y) k i j) y₀ (b₀ r)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := Γ_fn) (f := fun t : ℝ => y₀ + t • b₀ r) 0 hΓ_at0 hline
  obtain ⟨bt, hbt, _⟩ := AtlasChart.tangentBasis_of_chart b₀ c hc hs
  have hdet_ne : (Matrix.of (fun p q => B y₀ (b₀ p) (b₀ q))).det ≠ 0 := by
    have hgram_eq : Matrix.of (fun p q => B y₀ (b₀ p) (b₀ q)) = ChartMetricGram.gram g s bt := by
      ext p q
      dsimp [B, y₀, ChartMetricGram.gram]
      rw [chartBilin3_eq_metricInChart g c hc hy₀]
      unfold AtlasChart.metricInChart
      change g.form (c.symm (c s)) (AtlasChart.field c (b₀ p) (c.symm (c s)))
        (AtlasChart.field c (b₀ q) (c.symm (c s))) = g.form s (bt p) (bt q)
      rw [c.left_inv hs, hbt p, hbt q]
    rw [hgram_eq]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (ChartMetricGram.gram_unit g s bt)).ne_zero
  let γG : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t => Matrix.of fun p q => B (y₀ + t • b₀ r) (b₀ p) (b₀ q)
  let dG_r : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun p q => B1 ![b₀ r] (b₀ p) (b₀ q)
  have hγG0 : γG 0 = Matrix.of (fun p q => B0 (b₀ p) (b₀ q)) := by
    ext p q; simp [γG, B0]
  have hγG_deriv : ∀ p q : Fin 3, HasDerivAt (fun t => γG t p q) (dG_r p q) 0 := by
    intro p q
    dsimp [γG, dG_r]
    rw [hB1_apply]
    exact hasDerivAt_bilin3_line c.open_target hy₀ hB_sm (b₀ r) (b₀ p) (b₀ q)
  have hdet0_ne : (γG 0).det ≠ 0 := by rw [hγG0]; exact hdet_ne
  have h1d_rhs : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * ∑ a : Fin 3,
        (γG t)⁻¹ k a *
          (fderiv ℝ (fun z => B z (b₀ j) (b₀ a)) (y₀ + t • b₀ r) (b₀ i) +
           fderiv ℝ (fun z => B z (b₀ i) (b₀ a)) (y₀ + t • b₀ r) (b₀ j) -
           fderiv ℝ (fun z => B z (b₀ i) (b₀ j)) (y₀ + t • b₀ r) (b₀ a)))
      (christoffelRateJet3 B0 B1 B2 r k i j) 0 := by
    unfold christoffelRateJet3
    have hsum_d : HasDerivAt
        (fun t : ℝ => ∑ a : Fin 3,
          (γG t)⁻¹ k a *
            (fderiv ℝ (fun z => B z (b₀ j) (b₀ a)) (y₀ + t • b₀ r) (b₀ i) +
             fderiv ℝ (fun z => B z (b₀ i) (b₀ a)) (y₀ + t • b₀ r) (b₀ j) -
             fderiv ℝ (fun z => B z (b₀ i) (b₀ j)) (y₀ + t • b₀ r) (b₀ a)))
        (∑ a : Fin 3,
          (matInvDeriv3 (γG 0) dG_r k a *
            (fderiv ℝ (fun z => B z (b₀ j) (b₀ a)) (y₀ + (0 : ℝ) • b₀ r) (b₀ i) +
             fderiv ℝ (fun z => B z (b₀ i) (b₀ a)) (y₀ + (0 : ℝ) • b₀ r) (b₀ j) -
             fderiv ℝ (fun z => B z (b₀ i) (b₀ j)) (y₀ + (0 : ℝ) • b₀ r) (b₀ a)) +
           (γG 0)⁻¹ k a *
            (B2 ![b₀ r, b₀ i] (b₀ j) (b₀ a) + B2 ![b₀ r, b₀ j] (b₀ i) (b₀ a) -
             B2 ![b₀ r, b₀ a] (b₀ i) (b₀ j)))) 0 := by
      refine HasDerivAt.fun_sum fun a _ => ?_
      have hinv_a := hasDerivAt_matInv3 hγG_deriv hdet0_ne k a
      have hd1 := hasDerivAt_fderiv_bilin3 c.open_target hy₀ hB_sm (b₀ r) (b₀ i) (b₀ j) (b₀ a)
      have hd2 := hasDerivAt_fderiv_bilin3 c.open_target hy₀ hB_sm (b₀ r) (b₀ j) (b₀ i) (b₀ a)
      have hd3 := hasDerivAt_fderiv_bilin3 c.open_target hy₀ hB_sm (b₀ r) (b₀ a) (b₀ i) (b₀ j)
      exact hinv_a.mul ((hd1.add hd2).sub hd3)
    have hconst := hsum_d.const_mul (1 / 2 : ℝ)
    convert hconst using 2
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [zero_smul, add_zero, hγG0]
    rw [hB1_apply, hB1_apply, hB1_apply,
      fderiv_bilin3_apply_eq c.open_target hy₀ hB_sm,
      fderiv_bilin3_apply_eq c.open_target hy₀ hB_sm,
      fderiv_bilin3_apply_eq c.open_target hy₀ hB_sm]
  have hev_line : Filter.EventuallyEq (𝓝 (0 : ℝ))
      (fun t : ℝ => AtlasChart.connectionCoefficient b₀ c C (c.symm (y₀ + t • b₀ r)) k i j)
      (fun t : ℝ => (1 / 2 : ℝ) * ∑ a : Fin 3,
        (γG t)⁻¹ k a *
          (fderiv ℝ (fun z => B z (b₀ j) (b₀ a)) (y₀ + t • b₀ r) (b₀ i) +
           fderiv ℝ (fun z => B z (b₀ i) (b₀ a)) (y₀ + t • b₀ r) (b₀ j) -
           fderiv ℝ (fun z => B z (b₀ i) (b₀ j)) (y₀ + t • b₀ r) (b₀ a))) := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y₀ + t • b₀ r ∈ c.target :=
      hline.continuousAt (by simpa using c.open_target.mem_nhds hy₀)
    filter_upwards [hmem] with t ht
    exact hcoeff_target (y₀ + t • b₀ r) ht k i j
  exact h1d_lhs.unique (h1d_rhs.congr_of_eventuallyEq hev_line)

/-- Algebraic Hamiltonian-constraint functional in chart coordinates at `y₀ = c s`. -/
private def hamiltonianJet3
    (B0 : Bilin3) (B1 : Jet3 1) (B2 : Jet3 2) (K0 : Bilin3) : ℝ :=
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let G0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => B0 (b₀ p) (b₀ q)
  let Γ := christoffelJet3 B0 B1
  let dΓ := christoffelRateJet3 B0 B1 B2
  let ric (j i : Fin 3) : ℝ :=
    ∑ a : Fin 3, (dΓ a a i j - dΓ i a a j +
      ∑ k : Fin 3, (Γ k i j * Γ a a k - Γ k a j * Γ a i k))
  let trK : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, G0⁻¹ i j * K0 (b₀ i) (b₀ j)
  let normSqK : ℝ :=
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ l : Fin 3,
      G0⁻¹ i a * G0⁻¹ j l * K0 (b₀ i) (b₀ j) * K0 (b₀ a) (b₀ l)
  (∑ i : Fin 3, ∑ j : Fin 3, G0⁻¹ i j * ric i j) + trK ^ 2 - normSqK

/-- Algebraic momentum-constraint functional along the `r`-th chart basis vector at `y₀ = c s`. -/
private def momentumJet3
    (B0 : Bilin3) (B1 : Jet3 1) (K0 : Bilin3) (K1 : Jet3 1) (r : Fin 3) : ℝ :=
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let G0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => B0 (b₀ p) (b₀ q)
  let Γ := christoffelJet3 B0 B1
  -- Note: `connectionSymbol b₀ c C s (b₀ β) (b₀ α) = ∑ k, Γ k α β • b₀ k`
  let covK (α β γ : Fin 3) : ℝ :=
    K1 ![b₀ α] (b₀ β) (b₀ γ) -
      (∑ k : Fin 3, Γ k α β * K0 (b₀ k) (b₀ γ)) -
      (∑ k : Fin 3, Γ k α γ * K0 (b₀ β) (b₀ k))
  ∑ i : Fin 3, ∑ j : Fin 3, G0⁻¹ i j * (covK i j r - covK r i j)

/-- Exact identity between the intrinsic orthonormal-frame Hamiltonian and momentum constraint
quantities at `(s, b)` and `hamiltonianJet3` / `momentumJet3` of `(chartBilin3 c g.form, chartBilin3 c K)`
at `y₀ = c s`. -/
private lemma constraints_eq_chart_jets3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g : PseudoRiemannianMetric I₃ S)
    (K : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (smoothK : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Bilin3)) ∞
      (fun s => TotalSpace.mk' Bilin3 s (K s)))
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (htor : C.torsion = 0)
    (hreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn Vec3 ∞ C.toFun U)
    (hmet : g.Compatible C)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {s : S} (hs : s ∈ c.source)
    (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I₃ s))) ℝ (TangentSpace I₃ s))
    (hb : ∀ i j, g.form s (b i) (b j) = if i = j then 1 else 0) :
    let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let Bg := chartBilin3 c g.form
    let Bk := chartBilin3 c K
    let y₀ := c s
    ((∑ p, CurvatureOperator.ricciTensor C hreg htor s (b p) (b p)) +
      (g.meanCurvature K s) ^ 2 - ∑ p, ∑ q, (K s (b p) (b q)) ^ 2 =
        hamiltonianJet3 (Bg y₀) (iteratedFDeriv ℝ 1 Bg y₀) (iteratedFDeriv ℝ 2 Bg y₀) (Bk y₀)) ∧
    (∀ r : Fin 3,
      (∑ p, SpacelikeMarking.covariantSecondFormAt C K s (b p) (b p)
        (AtlasChart.field c (b₀ r) s)) -
        mvfderiv I₃ (g.meanCurvature K) s (AtlasChart.field c (b₀ r) s) =
          momentumJet3 (Bg y₀) (iteratedFDeriv ℝ 1 Bg y₀) (Bk y₀) (iteratedFDeriv ℝ 1 Bk y₀) r) := by
  intro b₀ Bg Bk y₀
  have hy₀ : y₀ ∈ c.target := c.map_source hs
  obtain ⟨e_s, he_s, _⟩ := AtlasChart.tangentBasis_of_chart b₀ c hc hs
  obtain ⟨hΓ_eq, hdΓ_eq⟩ := connectionCoefficient_and_rate_eq_jet3 g c hc C hmet htor hs
  have hgram_eq : ChartMetricGram.gram g s e_s =
      Matrix.of (fun p q => Bg y₀ (b₀ p) (b₀ q)) := by
    ext p q
    dsimp [ChartMetricGram.gram, Bg, y₀]
    rw [chartBilin3_eq_metricInChart g c hc hy₀]
    unfold AtlasChart.metricInChart
    change g.form s (e_s p) (e_s q) =
      g.form (c.symm (c s)) (AtlasChart.field c (b₀ p) (c.symm (c s)))
        (AtlasChart.field c (b₀ q) (c.symm (c s)))
    rw [c.left_inv hs, he_s p, he_s q]
  have hK_entry : ∀ p q : Fin 3, K s (e_s p) (e_s q) = Bk y₀ (b₀ p) (b₀ q) := by
    intro p q
    dsimp [Bk, y₀]
    rw [chartBilin3_eq_bilinearInChart K c hc hy₀]
    unfold SpacelikeMarking.bilinearInChart
    change K s (e_s p) (e_s q) =
      K (c.symm (c s)) (AtlasChart.field c (b₀ p) (c.symm (c s)))
        (AtlasChart.field c (b₀ q) (c.symm (c s)))
    rw [c.left_inv hs, he_s p, he_s q]
  constructor
  · -- Hamiltonian constraint identity
    have hric_sum : (∑ p, CurvatureOperator.ricciTensor C hreg htor s (b p) (b p)) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (ChartMetricGram.gram g s e_s)⁻¹ i j *
            CurvatureOperator.ricciTensor C hreg htor s (e_s i) (e_s j) := by
      let P_ric : TangentSpace I₃ s →ₗ[ℝ] TangentSpace I₃ s →ₗ[ℝ] ℝ :=
        { toFun := fun u => (CurvatureOperator.ricciTensor C hreg htor s u).toLinearMap
          map_add' := fun u v => by ext w; simp
          map_smul' := fun r u => by ext w; simp }
      exact (ChartMetricGram.contract_orthonormal g s e_s b hb P_ric).symm
    have hmean_sum : g.meanCurvature K s =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (ChartMetricGram.gram g s e_s)⁻¹ i j * K s (e_s i) (e_s j) := by
      rw [g.meanCurvature_eq_sum K s b hb]
      let P_K : TangentSpace I₃ s →ₗ[ℝ] TangentSpace I₃ s →ₗ[ℝ] ℝ :=
        { toFun := fun u => (K s u).toLinearMap
          map_add' := fun u v => by ext w; simp
          map_smul' := fun r u => by ext w; simp }
      exact (ChartMetricGram.contract_orthonormal g s e_s b hb P_K).symm
    have hnormK_sum : (∑ p, ∑ q, (K s (b p) (b q)) ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ l : Fin 3,
          (ChartMetricGram.gram g s e_s)⁻¹ i a * (ChartMetricGram.gram g s e_s)⁻¹ j l *
            K s (e_s i) (e_s j) * K s (e_s a) (e_s l) := by
      let P_K : TangentSpace I₃ s →ₗ[ℝ] TangentSpace I₃ s →ₗ[ℝ] ℝ :=
        { toFun := fun u => (K s u).toLinearMap
          map_add' := fun u v => by ext w; simp
          map_smul' := fun r u => by ext w; simp }
      exact (ChartMetricGram.normSq_orthonormal g s e_s b hb P_K).symm
    rw [hric_sum, hmean_sum, hnormK_sum]
    unfold hamiltonianJet3
    simp only [hgram_eq, hK_entry]
    congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [he_s i, he_s j, AtlasChart.ricciTensor_basis b₀ c hc C hreg htor hs j i]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hdΓ_eq a a j i, hdΓ_eq j a a i]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΓ_eq k j i, hΓ_eq a a k, hΓ_eq k a i, hΓ_eq a j k]
  · -- Momentum constraint identity along `AtlasChart.field c (b₀ r) s`
    intro r
    let v_r := AtlasChart.field c (b₀ r) s
    rw [(g.meanCurvature_rate K C hmet smoothK s b hb v_r).2]
    have hcov1 : (∑ p, SpacelikeMarking.covariantSecondFormAt C K s (b p) (b p) v_r) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (ChartMetricGram.gram g s e_s)⁻¹ i j *
            SpacelikeMarking.covariantSecondFormAt C K s (e_s i) (e_s j) v_r := by
      let P1 := SpacelikeMarking.covariantSecondFormBilinear K C smoothK s v_r
      exact (ChartMetricGram.contract_orthonormal g s e_s b hb P1).symm
    have hcov2 : (∑ p, SpacelikeMarking.covariantSecondFormAt C K s v_r (b p) (b p)) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (ChartMetricGram.gram g s e_s)⁻¹ i j *
            SpacelikeMarking.covariantSecondFormAt C K s v_r (e_s i) (e_s j) := by
      have hchart := SpacelikeMarking.covariantSecondFormAt_chart c hc K C smoothK s hs
      have hfieldAdd : ∀ x y : Vec3, AtlasChart.field c (x + y) s =
          AtlasChart.field c x s + AtlasChart.field c y s := fun x y =>
        map_add (mfderiv I₃ I₃ c s).inverse x y
      have hfieldSmul : ∀ (t : ℝ) (x : Vec3), AtlasChart.field c (t • x) s =
          t • AtlasChart.field c x s := fun t x =>
        map_smul (mfderiv I₃ I₃ c s).inverse t x
      let P2 : TangentSpace I₃ s →ₗ[ℝ] TangentSpace I₃ s →ₗ[ℝ] ℝ :=
        { toFun := fun u =>
            { toFun := fun w => SpacelikeMarking.covariantSecondFormAt C K s v_r u w
              map_add' := fun w₁ w₂ => by
                simp only [hchart, hfieldAdd, map_add, add_apply]; ring
              map_smul' := fun t w => by
                simp only [hchart, hfieldSmul, map_smul, smul_apply,
                  smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun u₁ u₂ => by
            ext w
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
              hchart, hfieldAdd, map_add, add_apply]; ring
          map_smul' := fun t u => by
            ext w
            simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
              hchart, hfieldSmul, map_smul, smul_apply,
              smul_eq_mul, RingHom.id_apply]; ring }
      exact (ChartMetricGram.contract_orthonormal g s e_s b hb P2).symm
    rw [hcov1, hcov2, ← Finset.sum_sub_distrib]
    unfold momentumJet3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, hgram_eq]
    congr 1
    -- Express `covariantSecondFormAt C K s (e_s α) (e_s β) (e_s γ)` via `covariantSecondFormAt_chart_field`
    have hcov_entry : ∀ α β γ : Fin 3,
        SpacelikeMarking.covariantSecondFormAt C K s
          (AtlasChart.field c (b₀ α) s) (AtlasChart.field c (b₀ β) s) (AtlasChart.field c (b₀ γ) s) =
        iteratedFDeriv ℝ 1 Bk y₀ ![b₀ α] (b₀ β) (b₀ γ) -
          (∑ k : Fin 3, christoffelJet3 (Bg y₀) (iteratedFDeriv ℝ 1 Bg y₀) k α β * Bk y₀ (b₀ k) (b₀ γ)) -
          (∑ k : Fin 3, christoffelJet3 (Bg y₀) (iteratedFDeriv ℝ 1 Bg y₀) k α γ * Bk y₀ (b₀ β) (b₀ k)) := by
      intro α β γ
      rw [SpacelikeMarking.covariantSecondFormAt_chart_field c hc K C smoothK s hs]
      have hfd_bk : fderiv ℝ (SpacelikeMarking.bilinearInChart c K) y₀ (b₀ α) (b₀ β) (b₀ γ) =
          iteratedFDeriv ℝ 1 Bk y₀ ![b₀ α] (b₀ β) (b₀ γ) := by
        have hev : Filter.EventuallyEq (𝓝 y₀) (SpacelikeMarking.bilinearInChart c K) Bk := by
          filter_upwards [c.open_target.mem_nhds hy₀] with z hz
          exact (chartBilin3_eq_bilinearInChart K c hc hz).symm
        rw [hev.fderiv_eq, iteratedFDeriv_one_apply]
        simp
      have hsym_eq_b0 : ∀ (p q : Fin 3),
          AtlasChart.connectionSymbol (Module.finBasis ℝ Vec3) c C s (b₀ q) (b₀ p) =
            AtlasChart.connectionSymbol b₀ c C s (b₀ q) (b₀ p) := fun p q =>
        (AtlasChart.connectionSymbol_apply (Module.finBasis ℝ Vec3) c hc C hs (b₀ q) (b₀ p)).trans
          (AtlasChart.connectionSymbol_apply b₀ c hc C hs (b₀ q) (b₀ p)).symm
      have hsym_expand : ∀ (p q : Fin 3),
          AtlasChart.field c (AtlasChart.connectionSymbol (Module.finBasis ℝ Vec3) c C s (b₀ q) (b₀ p)) s =
            ∑ k : Fin 3, AtlasChart.connectionCoefficient b₀ c C s k p q • (e_s k) := by
        intro p q
        rw [hsym_eq_b0 p q]
        have hrepr := (b₀.sum_repr (AtlasChart.connectionSymbol b₀ c C s (b₀ q) (b₀ p))).symm
        have hlin : AtlasChart.field c
            (∑ k : Fin 3, (b₀.repr (AtlasChart.connectionSymbol b₀ c C s (b₀ q) (b₀ p)) k) • b₀ k) s =
          ∑ k : Fin 3, (b₀.repr (AtlasChart.connectionSymbol b₀ c C s (b₀ q) (b₀ p)) k) •
            AtlasChart.field c (b₀ k) s :=
          (map_sum (mfderiv I₃ I₃ c s).inverse
            (fun k : Fin 3 => (b₀.repr (AtlasChart.connectionSymbol b₀ c C s (b₀ q) (b₀ p)) k) • b₀ k)
            Finset.univ).trans
            (Finset.sum_congr rfl fun k _ => map_smul (mfderiv I₃ I₃ c s).inverse _ _)
        rw [hrepr, hlin]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← he_s k, AtlasChart.connectionSymbol_apply b₀ c hc C hs (b₀ q) (b₀ p)]
        rfl
      rw [hfd_bk, hsym_expand α β, hsym_expand α γ]
      have h1 : K s (∑ k : Fin 3, AtlasChart.connectionCoefficient b₀ c C s k α β • e_s k)
          (AtlasChart.field c (b₀ γ) s) =
        ∑ k : Fin 3, christoffelJet3 (Bg y₀) (iteratedFDeriv ℝ 1 Bg y₀) k α β * Bk y₀ (b₀ k) (b₀ γ) := by
        rw [← he_s γ, map_sum, sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_apply, smul_eq_mul, hΓ_eq k α β, hK_entry k γ]
      have h2 : K s (AtlasChart.field c (b₀ β) s)
          (∑ k : Fin 3, AtlasChart.connectionCoefficient b₀ c C s k α γ • e_s k) =
        ∑ k : Fin 3, christoffelJet3 (Bg y₀) (iteratedFDeriv ℝ 1 Bg y₀) k α γ * Bk y₀ (b₀ β) (b₀ k) := by
        rw [← he_s β, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, hΓ_eq k α γ, hK_entry β k]
      rw [h1, h2]
    rw [he_s i, he_s j, show v_r = AtlasChart.field c (b₀ r) s from rfl,
      hcov_entry i j r, hcov_entry r i j]

/-- Continuity of `hamiltonianJet3` and `momentumJet3` along a sequence of chart jets when the
limit Gram determinant is nonzero. -/
private lemma tendsto_hamiltonian_and_momentum_jet3
    {Bg_n : ℕ → Bilin3} {Bg1_n : ℕ → Jet3 1} {Bg2_n : ℕ → Jet3 2}
    {Bk_n : ℕ → Bilin3} {Bk1_n : ℕ → Jet3 1}
    {Bg0 : Bilin3} {Bg1 : Jet3 1} {Bg2 : Jet3 2} {Bk0 : Bilin3} {Bk1 : Jet3 1}
    (hBg0 : Tendsto Bg_n atTop (𝓝 Bg0))
    (hBg1 : Tendsto Bg1_n atTop (𝓝 Bg1))
    (hBg2 : Tendsto Bg2_n atTop (𝓝 Bg2))
    (hBk0 : Tendsto Bk_n atTop (𝓝 Bk0))
    (hBk1 : Tendsto Bk1_n atTop (𝓝 Bk1))
    (hdet : (Matrix.of (fun p q : Fin 3 => Bg0 ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis p)
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis q))).det ≠ 0) :
    Tendsto (fun n => hamiltonianJet3 (Bg_n n) (Bg1_n n) (Bg2_n n) (Bk_n n))
        atTop (𝓝 (hamiltonianJet3 Bg0 Bg1 Bg2 Bk0)) ∧
      ∀ r : Fin 3,
        Tendsto (fun n => momentumJet3 (Bg_n n) (Bg1_n n) (Bk_n n) (Bk1_n n) r)
          atTop (𝓝 (momentumJet3 Bg0 Bg1 Bk0 Bk1 r)) := by
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let G_n : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n => Matrix.of fun p q => Bg_n n (b₀ p) (b₀ q)
  let G0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => Bg0 (b₀ p) (b₀ q)
  have hG_entry : ∀ p q : Fin 3, Tendsto (fun n => G_n n p q) atTop (𝓝 (G0 p q)) := by
    intro p q
    let ev : Bilin3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (b₀ q)).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) (b₀ p))
    exact ev.continuous.continuousAt.tendsto.comp hBg0
  have hK_entry : ∀ p q : Fin 3, Tendsto (fun n => Bk_n n (b₀ p) (b₀ q)) atTop (𝓝 (Bk0 (b₀ p) (b₀ q))) := by
    intro p q
    let ev : Bilin3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (b₀ q)).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) (b₀ p))
    exact ev.continuous.continuousAt.tendsto.comp hBk0
  have hBg1_entry : ∀ u p q : Vec3, Tendsto (fun n => Bg1_n n ![u] p q) atTop (𝓝 (Bg1 ![u] p q)) := by
    intro u p q
    let ev_b : Bilin3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ q).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) p)
    let ev_1 : Jet3 1 →L[ℝ] ℝ :=
      ev_b.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vec3) Bilin3 ![u])
    exact ev_1.continuous.continuousAt.tendsto.comp hBg1
  have hBk1_entry : ∀ u p q : Vec3, Tendsto (fun n => Bk1_n n ![u] p q) atTop (𝓝 (Bk1 ![u] p q)) := by
    intro u p q
    let ev_b : Bilin3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ q).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) p)
    let ev_1 : Jet3 1 →L[ℝ] ℝ :=
      ev_b.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vec3) Bilin3 ![u])
    exact ev_1.continuous.continuousAt.tendsto.comp hBk1
  have hBg2_entry : ∀ w u p q : Vec3,
      Tendsto (fun n => Bg2_n n ![w, u] p q) atTop (𝓝 (Bg2 ![w, u] p q)) := by
    intro w u p q
    let ev_b : Bilin3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ q).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) p)
    let ev_2 : Jet3 2 →L[ℝ] ℝ :=
      ev_b.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Vec3) Bilin3 ![w, u])
    exact ev_2.continuous.continuousAt.tendsto.comp hBg2
  have hdet_tend : Tendsto (fun n => (G_n n).det) atTop (𝓝 G0.det) := by
    simp only [matDet3_eq]
    unfold matDet3
    exact tendsto_finsetSum _ fun σ _ =>
      tendsto_const_nhds.mul (((hG_entry _ _).mul (hG_entry _ _)).mul (hG_entry _ _))
  have hadj_tend : ∀ k a : Fin 3,
      Tendsto (fun n => (G_n n).adjugate k a) atTop (𝓝 (G0.adjugate k a)) := by
    intro k a
    simp only [Matrix.adjugate_apply, matDet3_eq]
    unfold matDet3
    refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul ?_
    have hent : ∀ l : Fin 3,
        Tendsto (fun n => (G_n n).updateRow a (Pi.single (M := fun _ : Fin 3 => ℝ) k 1) (σ l) l)
          atTop (𝓝 (G0.updateRow a (Pi.single (M := fun _ : Fin 3 => ℝ) k 1) (σ l) l)) := by
      intro l
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact tendsto_const_nhds
      · exact hG_entry (σ l) l
    exact ((hent 0).mul (hent 1)).mul (hent 2)
  have hinv_tend : ∀ k a : Fin 3, Tendsto (fun n => (G_n n)⁻¹ k a) atTop (𝓝 (G0⁻¹ k a)) := by
    intro k a
    have hdiv := (hadj_tend k a).div hdet_tend hdet
    have hev : Filter.EventuallyEq atTop
        (fun n => (G_n n).adjugate k a / (G_n n).det) (fun n => (G_n n)⁻¹ k a) := by
      filter_upwards [hdet_tend.eventually_ne hdet] with n _
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
    have hlim_eq : G0.adjugate k a / G0.det = G0⁻¹ k a := by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
    rw [← hlim_eq]
    exact hdiv.congr' hev
  have hdet_deriv_tend : ∀ (M_n dM_n : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
      (M0 dM0 : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ p q, Tendsto (fun n => M_n n p q) atTop (𝓝 (M0 p q))) →
      (∀ p q, Tendsto (fun n => dM_n n p q) atTop (𝓝 (dM0 p q))) →
      Tendsto (fun n => matDetDeriv3 (M_n n) (dM_n n)) atTop (𝓝 (matDetDeriv3 M0 dM0)) := by
    intro M_n dM_n M0 dM0 hM hdM
    unfold matDetDeriv3
    exact tendsto_finsetSum _ fun σ _ =>
      tendsto_const_nhds.mul
        ((((hdM _ _).mul (hM _ _)).add ((hM _ _).mul (hdM _ _))).mul (hM _ _) |>.add
          (((hM _ _).mul (hM _ _)).mul (hdM _ _)))
  have hinv_deriv_tend : ∀ r k a : Fin 3,
      Tendsto (fun n => matInvDeriv3 (G_n n)
          (Matrix.of fun p q => Bg1_n n ![b₀ r] (b₀ p) (b₀ q)) k a)
        atTop (𝓝 (matInvDeriv3 G0 (Matrix.of fun p q => Bg1 ![b₀ r] (b₀ p) (b₀ q)) k a)) := by
    intro r k a
    unfold matInvDeriv3 matAdjDeriv3
    have hdM : ∀ p q, Tendsto (fun n => Bg1_n n ![b₀ r] (b₀ p) (b₀ q))
        atTop (𝓝 (Bg1 ![b₀ r] (b₀ p) (b₀ q))) := fun p q => hBg1_entry (b₀ r) (b₀ p) (b₀ q)
    have hadj_d := hdet_deriv_tend
      (fun n => (G_n n).updateRow a (Pi.single (M := fun _ : Fin 3 => ℝ) k 1))
      (fun n => (Matrix.of fun p q => Bg1_n n ![b₀ r] (b₀ p) (b₀ q)).updateRow a 0)
      (G0.updateRow a (Pi.single (M := fun _ : Fin 3 => ℝ) k 1))
      ((Matrix.of fun p q => Bg1 ![b₀ r] (b₀ p) (b₀ q)).updateRow a 0)
      (fun p q => by simp only [Matrix.updateRow_apply]; split_ifs; exact tendsto_const_nhds; exact hG_entry p q)
      (fun p q => by simp only [Matrix.updateRow_apply]; split_ifs; exact tendsto_const_nhds; exact hdM p q)
    have hdet_d := hdet_deriv_tend G_n
      (fun n => Matrix.of fun p q => Bg1_n n ![b₀ r] (b₀ p) (b₀ q))
      G0 (Matrix.of fun p q => Bg1 ![b₀ r] (b₀ p) (b₀ q)) hG_entry hdM
    exact ((hadj_d.mul hdet_tend).sub ((hadj_tend k a).mul hdet_d)).div
      (hdet_tend.pow 2) (pow_ne_zero 2 hdet)
  have hΓ_tend : ∀ k i j : Fin 3,
      Tendsto (fun n => christoffelJet3 (Bg_n n) (Bg1_n n) k i j)
        atTop (𝓝 (christoffelJet3 Bg0 Bg1 k i j)) := by
    intro k i j
    unfold christoffelJet3
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ =>
      (hinv_tend k a).mul
        (((hBg1_entry _ _ _).add (hBg1_entry _ _ _)).sub (hBg1_entry _ _ _)))
  have hdΓ_tend : ∀ r k i j : Fin 3,
      Tendsto (fun n => christoffelRateJet3 (Bg_n n) (Bg1_n n) (Bg2_n n) r k i j)
        atTop (𝓝 (christoffelRateJet3 Bg0 Bg1 Bg2 r k i j)) := by
    intro r k i j
    unfold christoffelRateJet3
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ =>
      ((hinv_deriv_tend r k a).mul
        (((hBg1_entry _ _ _).add (hBg1_entry _ _ _)).sub (hBg1_entry _ _ _))).add
      ((hinv_tend k a).mul
        (((hBg2_entry _ _ _ _).add (hBg2_entry _ _ _ _)).sub (hBg2_entry _ _ _ _))))
  constructor
  · unfold hamiltonianJet3
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hinv_tend i j).mul (tendsto_finsetSum _ fun a _ =>
          (((hdΓ_tend a a j i).sub (hdΓ_tend j a a i)).add
            (tendsto_finsetSum _ fun k _ =>
              ((hΓ_tend k j i).mul (hΓ_tend a a k)).sub
                ((hΓ_tend k a i).mul (hΓ_tend a j k)))))).add
      ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hinv_tend i j).mul (hK_entry i j)).pow 2)).sub
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun l _ =>
          (((hinv_tend i a).mul (hinv_tend j l)).mul (hK_entry i j)).mul (hK_entry a l))
  · intro r
    unfold momentumJet3
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hinv_tend i j).mul ?_
    have hcov_tend : ∀ α β γ : Fin 3,
        Tendsto (fun n => Bk1_n n ![b₀ α] (b₀ β) (b₀ γ) -
            (∑ k : Fin 3, christoffelJet3 (Bg_n n) (Bg1_n n) k α β * Bk_n n (b₀ k) (b₀ γ)) -
            (∑ k : Fin 3, christoffelJet3 (Bg_n n) (Bg1_n n) k α γ * Bk_n n (b₀ β) (b₀ k)))
          atTop
          (𝓝 (Bk1 ![b₀ α] (b₀ β) (b₀ γ) -
            (∑ k : Fin 3, christoffelJet3 Bg0 Bg1 k α β * Bk0 (b₀ k) (b₀ γ)) -
            (∑ k : Fin 3, christoffelJet3 Bg0 Bg1 k α γ * Bk0 (b₀ β) (b₀ k)))) := by
      intro α β γ
      exact ((hBk1_entry _ _ _).sub
        (tendsto_finsetSum _ fun k _ => (hΓ_tend k α β).mul (hK_entry k γ))).sub
        (tendsto_finsetSum _ fun k _ => (hΓ_tend k α γ).mul (hK_entry β k))
    exact (hcov_tend i j r).sub (hcov_tend r i j)

/-- Closedness of `SatisfiesVacuumConstraints` under local chart `C² × C¹` jet convergence. -/
private lemma satisfiesVacuumConstraints_of_chart_jet_tendsto
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (D_seq : ℕ → VacuumInitialData Vec3 S)
    (g_lim : PseudoRiemannianMetric I₃ S)
    (K_lim : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (hK_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Bilin3)) ∞
      (fun s => TotalSpace.mk' Bilin3 s (K_lim s)))
    (hlocal_jets : ∀ s : S, ∃ c : OpenPartialHomeomorph S Vec3,
      c ∈ IsManifold.maximalAtlas I₃ ∞ S ∧ s ∈ c.source ∧
      (∀ m ≤ 2, Tendsto (fun n => iteratedFDeriv ℝ m (chartBilin3 c (D_seq n).metric.form) (c s))
        atTop (𝓝 (iteratedFDeriv ℝ m (chartBilin3 c g_lim.form) (c s)))) ∧
      (∀ m ≤ 1, Tendsto (fun n => iteratedFDeriv ℝ m (chartBilin3 c (D_seq n).second) (c s))
        atTop (𝓝 (iteratedFDeriv ℝ m (chartBilin3 c K_lim) (c s))))) :
    g_lim.SatisfiesVacuumConstraints K_lim := by
  obtain ⟨C_lim, hmet_lim, htor_lim⟩ := AtlasConnection.existsCompatibleTorsionFree g_lim
  have hreg_lim := g_lim.compatible_torsionFree_smooth C_lim hmet_lim htor_lim
  refine ⟨C_lim, htor_lim, hreg_lim, hmet_lim, fun s b hb => ?_⟩
  obtain ⟨c, hc, hs, hjets_g, hjets_k⟩ := hlocal_jets s
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Bg := chartBilin3 c g_lim.form
  let Bk := chartBilin3 c K_lim
  let y₀ := c s
  have hy₀ : y₀ ∈ c.target := c.map_source hs
  obtain ⟨e_s, he_s, _⟩ := AtlasChart.tangentBasis_of_chart b₀ c hc hs
  have hdet_ne : (Matrix.of (fun p q : Fin 3 => Bg y₀ (b₀ p) (b₀ q))).det ≠ 0 := by
    have hgram_eq : Matrix.of (fun p q : Fin 3 => Bg y₀ (b₀ p) (b₀ q)) =
        ChartMetricGram.gram g_lim s e_s := by
      ext p q
      dsimp [Bg, y₀, ChartMetricGram.gram]
      rw [chartBilin3_eq_metricInChart g_lim c hc hy₀]
      unfold AtlasChart.metricInChart
      change g_lim.form (c.symm (c s)) (AtlasChart.field c (b₀ p) (c.symm (c s)))
        (AtlasChart.field c (b₀ q) (c.symm (c s))) = g_lim.form s (e_s p) (e_s q)
      rw [c.left_inv hs, he_s p, he_s q]
    rw [hgram_eq]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (ChartMetricGram.gram_unit g_lim s e_s)).ne_zero
  have hBg0 : Tendsto (fun n => chartBilin3 c (D_seq n).metric.form y₀) atTop (𝓝 (Bg y₀)) := by
    have h0 := hjets_g 0 (by omega)
    let ev0 : Jet3 0 →L[ℝ] Bilin3 :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Vec3) Bilin3 Fin.elim0
    simpa [ev0, Function.comp_def] using ev0.continuous.continuousAt.tendsto.comp h0
  have hBk0 : Tendsto (fun n => chartBilin3 c (D_seq n).second y₀) atTop (𝓝 (Bk y₀)) := by
    have h0 := hjets_k 0 (by omega)
    let ev0 : Jet3 0 →L[ℝ] Bilin3 :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Vec3) Bilin3 Fin.elim0
    simpa [ev0, Function.comp_def] using ev0.continuous.continuousAt.tendsto.comp h0
  obtain ⟨htend_ham, htend_mom⟩ := tendsto_hamiltonian_and_momentum_jet3
    hBg0 (hjets_g 1 (by omega)) (hjets_g 2 (by omega)) hBk0 (hjets_k 1 (by omega)) hdet_ne
  -- Each `D_seq n` satisfies the vacuum constraints, so `hamiltonianJet3` and `momentumJet3` vanish for all `n`
  have hzero_n : ∀ n : ℕ,
      hamiltonianJet3 (chartBilin3 c (D_seq n).metric.form y₀)
        (iteratedFDeriv ℝ 1 (chartBilin3 c (D_seq n).metric.form) y₀)
        (iteratedFDeriv ℝ 2 (chartBilin3 c (D_seq n).metric.form) y₀)
        (chartBilin3 c (D_seq n).second y₀) = 0 ∧
      ∀ r : Fin 3,
        momentumJet3 (chartBilin3 c (D_seq n).metric.form y₀)
          (iteratedFDeriv ℝ 1 (chartBilin3 c (D_seq n).metric.form) y₀)
          (chartBilin3 c (D_seq n).second y₀)
          (iteratedFDeriv ℝ 1 (chartBilin3 c (D_seq n).second) y₀) r = 0 := by
    intro n
    rcases (D_seq n).constraints with ⟨Cn, htor_n, hreg_n, hmet_n, hcon_n⟩
    obtain ⟨bn, hbn⟩ := (D_seq n).metric.exists_orthonormalBasis_of_positive (D_seq n).positive s
    obtain ⟨hham_n, hmom_n⟩ := constraints_eq_chart_jets3 (D_seq n).metric (D_seq n).second
      (D_seq n).second_smooth Cn htor_n hreg_n hmet_n c hc hs bn hbn
    obtain ⟨hc1, hc2⟩ := hcon_n s bn hbn
    exact ⟨hham_n.symm.trans hc1, fun r => (hmom_n r).symm.trans (hc2 _)⟩
  have hham_lim0 : hamiltonianJet3 (Bg y₀) (iteratedFDeriv ℝ 1 Bg y₀)
      (iteratedFDeriv ℝ 2 Bg y₀) (Bk y₀) = 0 :=
    tendsto_nhds_unique htend_ham
      (tendsto_const_nhds.congr fun n => ((hzero_n n).1).symm)
  have hmom_lim0 : ∀ r : Fin 3,
      momentumJet3 (Bg y₀) (iteratedFDeriv ℝ 1 Bg y₀) (Bk y₀) (iteratedFDeriv ℝ 1 Bk y₀) r = 0 :=
    fun r => tendsto_nhds_unique (htend_mom r)
      (tendsto_const_nhds.congr fun n => ((hzero_n n).2 r).symm)
  obtain ⟨hham_eq, hmom_eq⟩ := constraints_eq_chart_jets3 g_lim K_lim hK_smooth
    C_lim htor_lim hreg_lim hmet_lim c hc hs b hb
  refine ⟨hham_eq.trans hham_lim0, fun v => ?_⟩
  -- Linearity of the momentum constraint in `v ∈ TangentSpace I₃ s` across the chart basis `e_s`
  have hmom_es : ∀ r : Fin 3,
      (∑ p, SpacelikeMarking.covariantSecondFormAt C_lim K_lim s (b p) (b p) (e_s r)) -
        mvfderiv I₃ (g_lim.meanCurvature K_lim) s (e_s r) = 0 := by
    intro r
    rw [he_s r]
    exact (hmom_eq r).trans (hmom_lim0 r)
  have hchart := SpacelikeMarking.covariantSecondFormAt_chart c hc K_lim C_lim hK_smooth s hs
  have hfieldAdd : ∀ x y : Vec3, AtlasChart.field c (x + y) s =
      AtlasChart.field c x s + AtlasChart.field c y s := fun x y =>
    map_add (mfderiv I₃ I₃ c s).inverse x y
  have hfieldSmul : ∀ (t : ℝ) (x : Vec3), AtlasChart.field c (t • x) s =
      t • AtlasChart.field c x s := fun t x =>
    map_smul (mfderiv I₃ I₃ c s).inverse t x
  let L_mom : TangentSpace I₃ s →ₗ[ℝ] ℝ :=
    { toFun := fun w =>
        (∑ p, SpacelikeMarking.covariantSecondFormAt C_lim K_lim s (b p) (b p) w) -
          mvfderiv I₃ (g_lim.meanCurvature K_lim) s w
      map_add' := fun w₁ w₂ => by
        rw [map_add]
        have hsum_add : (∑ p, SpacelikeMarking.covariantSecondFormAt C_lim K_lim s (b p) (b p) (w₁ + w₂)) =
            (∑ p, SpacelikeMarking.covariantSecondFormAt C_lim K_lim s (b p) (b p) w₁) +
              (∑ p, SpacelikeMarking.covariantSecondFormAt C_lim K_lim s (b p) (b p) w₂) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hchart, hfieldAdd, map_add, add_apply]
          ring
        rw [hsum_add]; ring
      map_smul' := fun t w => by
        rw [map_smul]
        have hsum_smul : (∑ p, SpacelikeMarking.covariantSecondFormAt C_lim K_lim s (b p) (b p) (t • w)) =
            t * (∑ p, SpacelikeMarking.covariantSecondFormAt C_lim K_lim s (b p) (b p) w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hchart, hfieldSmul, map_smul, smul_apply, smul_eq_mul]
          ring
        rw [hsum_smul]; simp only [RingHom.id_apply, smul_eq_mul]; ring }
  change L_mom v = 0
  rw [← e_s.sum_repr v, map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  simp only [map_smul, smul_eq_mul, L_mom, LinearMap.coe_mk, AddHom.coe_mk, hmom_es r, mul_zero]

/-- Density of the strict open exterior `{E.R₀ + 1 < ‖x‖}` in `endDomainSet3 E = {E.R₀ + 1 ≤ ‖x‖}`. -/
private lemma closure_strictEnd_eq_endDomainSet3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) :
    endDomainSet3 E ⊆ closure {x : Vec3 | E.R₀ + 1 < ‖x‖} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  change E.R₀ + 1 ≤ ‖x‖ at hx
  have hx_pos : 0 < ‖x‖ := by linarith [E.hR₀_pos]
  let δ : ℝ := ε / (2 * ‖x‖)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨(1 + δ) • x, ?_, ?_⟩
  · change E.R₀ + 1 < ‖(1 + δ) • x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith
  · rw [dist_eq_norm]
    have hsub : x - (1 + δ) • x = (-δ) • x := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
    dsimp [δ]
    have h1 : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp [hx_pos.ne']
    rw [h1]
    exact half_lt_self hε

private abbrev CoreJetLimit3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) : Type :=
  (j : Fin cov.L) → (m : ℕ) → BoundedContinuousFunction (coreBallSet3 cov j) (Jet3 m × Jet3 m)

private abbrev EndJetLimit3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) : Type :=
  (a : Fin E.numEnds) → (m : ℕ) → BoundedContinuousFunction (endDomainSet3 E) (Jet3 m × Jet3 m)

private def coreOpenBall3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) (j : Fin cov.L) : Set Vec3 :=
  Metric.ball (cov.y j) (2 * cov.r j)

private def strictEndSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) : Set Vec3 :=
  {x : Vec3 | E.R₀ + 1 < ‖x‖}

private lemma isOpen_strictEndSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) : IsOpen (strictEndSet3 E) :=
  isOpen_lt continuous_const continuous_norm

private lemma strictEndSet3_subset_endDomainSet3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) : strictEndSet3 E ⊆ endDomainSet3 E :=
  fun _ (hx : E.R₀ + 1 < _) => le_of_lt hx

private def limitCoreJetG {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (ξ_core : CoreJetLimit3 cov) (j : Fin cov.L) (m : ℕ) (y : Vec3) : Jet3 m :=
  letI := Classical.propDecidable
  if hy : y ∈ coreBallSet3 cov j then (ξ_core j m ⟨y, hy⟩).1 else 0

private def limitCoreJetK {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (ξ_core : CoreJetLimit3 cov) (j : Fin cov.L) (m : ℕ) (y : Vec3) : Jet3 m :=
  letI := Classical.propDecidable
  if hy : y ∈ coreBallSet3 cov j then (ξ_core j m ⟨y, hy⟩).2 else 0

private def limitCoreBilinG {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (ξ_core : CoreJetLimit3 cov) (j : Fin cov.L) (y : Vec3) : Bilin3 :=
  limitCoreJetG cov ξ_core j 0 y Fin.elim0

private def limitCoreBilinK {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (ξ_core : CoreJetLimit3 cov) (j : Fin cov.L) (y : Vec3) : Bilin3 :=
  limitCoreJetK cov ξ_core j 0 y Fin.elim0

private def limitEndJetDG {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (ξ_end : EndJetLimit3 E) (a : Fin E.numEnds) (m : ℕ) (y : Vec3) : Jet3 m :=
  letI := Classical.propDecidable
  if hy : y ∈ endDomainSet3 E then (‖y‖ ^ (m + 1))⁻¹ • (ξ_end a m ⟨y, hy⟩).1 else 0

private def limitEndJetK {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (ξ_end : EndJetLimit3 E) (a : Fin E.numEnds) (m : ℕ) (y : Vec3) : Jet3 m :=
  letI := Classical.propDecidable
  if hy : y ∈ endDomainSet3 E then (‖y‖ ^ (m + 2))⁻¹ • (ξ_end a m ⟨y, hy⟩).2 else 0

private def limitEndBilinDG {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (ξ_end : EndJetLimit3 E) (a : Fin E.numEnds) (y : Vec3) : Bilin3 :=
  limitEndJetDG E ξ_end a 0 y Fin.elim0

private def limitEndBilinG {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (ξ_end : EndJetLimit3 E) (a : Fin E.numEnds) (y : Vec3) : Bilin3 :=
  limitEndBilinDG E ξ_end a y + euclidBilin3

private def limitEndBilinK {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (ξ_end : EndJetLimit3 E) (a : Fin E.numEnds) (y : Vec3) : Bilin3 :=
  limitEndJetK E ξ_end a 0 y Fin.elim0

private def limitGlobalBilinG {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (s : S) : TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ :=
  letI := Classical.propDecidable
  if h : ∃ j, s ∈ (cov.c j).source ∧ cov.c j s ∈ Metric.ball (cov.y j) (cov.r j) then
    let j := Classical.choose h
    (limitCoreBilinG cov ξ_core j (cov.c j s)).bilinearComp
      (mfderiv I₃ I₃ (cov.c j) s) (mfderiv I₃ I₃ (cov.c j) s)
  else
    let h' := (coverPoint3 cov s).resolve_left h
    let a := Classical.choose h'
    (limitEndBilinG E ξ_end a (E.endChart a s)).bilinearComp
      (mfderiv I₃ I₃ (E.endChart a) s) (mfderiv I₃ I₃ (E.endChart a) s)

private def limitGlobalBilinK {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (s : S) : TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ :=
  letI := Classical.propDecidable
  if h : ∃ j, s ∈ (cov.c j).source ∧ cov.c j s ∈ Metric.ball (cov.y j) (cov.r j) then
    let j := Classical.choose h
    (limitCoreBilinK cov ξ_core j (cov.c j s)).bilinearComp
      (mfderiv I₃ I₃ (cov.c j) s) (mfderiv I₃ I₃ (cov.c j) s)
  else
    let h' := (coverPoint3 cov s).resolve_left h
    let a := Classical.choose h'
    (limitEndBilinK E ξ_end a (E.endChart a s)).bilinearComp
      (mfderiv I₃ I₃ (E.endChart a) s) (mfderiv I₃ I₃ (E.endChart a) s)

private lemma recover_pointwise_chartBilin3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (B : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    {s : S} (hs : s ∈ c.source) (u v : TangentSpace I₃ s) :
    B s u v = chartBilin3 c B (c s) (mfderiv I₃ I₃ c s u) (mfderiv I₃ I₃ c s v) := by
  have hy : c s ∈ c.target := c.map_source hs
  have h1 := recover_from_chartBilin3_symm c hc B hy
  have hpt : c.symm (c s) = s := c.left_inv hs
  have hB_eq : B (c.symm (c s)) = B s := by rw [hpt]
  have hmf_eq : mfderiv I₃ I₃ c (c.symm (c s)) = mfderiv I₃ I₃ c s := by rw [hpt]
  have h2 := h1 u v
  rwa [hB_eq, hmf_eq] at h2

private lemma contMDiff_bilinearSection_of_cover_charts
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (B : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (hB_core : ∀ j : Fin cov.L, ContDiffOn ℝ ∞ (chartBilin3 (cov.c j) B) (coreOpenBall3 cov j))
    (hB_end : ∀ a : Fin E.numEnds, ContDiffOn ℝ ∞ (chartBilin3 (E.endChart a) B) (strictEndSet3 E)) :
    ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Bilin3)) ∞
      (fun s => TotalSpace.mk' Bilin3 s (B s)) := by
  apply AtlasChart.bilinearSection_smooth_of_fields
  intro c hc s hs_c u v
  have hvia_cover : ∀ (d : OpenPartialHomeomorph S Vec3)
      (hd : d ∈ IsManifold.maximalAtlas I₃ ∞ S) (U_d : Set Vec3) (hUd_open : IsOpen U_d),
      s ∈ d.source → d s ∈ U_d → ContDiffOn ℝ ∞ (chartBilin3 d B) U_d →
      ContMDiffAt I₃ 𝓘(ℝ, ℝ) ∞ (fun q => B q (AtlasChart.field c u q) (AtlasChart.field c v q)) s := by
    intro d hd U_d hUd_open hs_d hds_Ud hBd_sm
    let O : Set Vec3 := c.target ∩ c.symm ⁻¹' (d.source ∩ d ⁻¹' U_d)
    have hO_open : IsOpen O :=
      c.continuousOn_symm.isOpen_inter_preimage c.open_target
        (d.continuousOn.isOpen_inter_preimage d.open_source hUd_open)
    have hcs_O : c s ∈ O := by
      refine ⟨c.map_source hs_c, ?_⟩
      change c.symm (c s) ∈ d.source ∩ d ⁻¹' U_d
      rw [c.left_inv hs_c]
      exact ⟨hs_d, hds_Ud⟩
    let τ : Vec3 → Vec3 := d ∘ c.symm
    have hτ_sm : ContDiffAt ℝ ∞ τ (c s) := by
      have h1 : ContMDiffAt I₃ I₃ ∞ c.symm (c s) :=
        contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hs_c)
      have h2 : ContMDiffAt I₃ I₃ ∞ d (c.symm (c s)) := by
        rw [c.left_inv hs_c]; exact contMDiffAt_of_mem_maximalAtlas hd hs_d
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp (c s) h1)
    have hJ_sm : ContDiffAt ℝ ∞ (fun z => fderiv ℝ τ z) (c s) :=
      hτ_sm.fderiv_right (m := ∞) (by simp)
    have hBd_at : ContDiffAt ℝ ∞ (chartBilin3 d B) (τ (c s)) := by
      have hτ_cs : τ (c s) ∈ U_d := by dsimp [τ]; rw [c.left_inv hs_c]; exact hds_Ud
      exact hBd_sm.contDiffAt (hUd_open.mem_nhds hτ_cs)
    let φ : Vec3 → ℝ := fun z =>
      ((chartBilin3 d B (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z)) u v
    have hφ_sm : ContDiffAt ℝ ∞ φ (c s) := by
      have hcomp : ContDiffAt ℝ ∞ (fun z => chartBilin3 d B (τ z)) (c s) :=
        hBd_at.comp (c s) hτ_sm
      have hbil : ContDiffAt ℝ ∞
          (fun z => compLeftBilin3 (compRightBilin3 (chartBilin3 d B (τ z)) (fderiv ℝ τ z)) (fderiv ℝ τ z))
          (c s) :=
        (compLeftBilin3.contDiff.contDiffAt.comp (c s)
          ((compRightBilin3.contDiff.contDiffAt.comp (c s) hcomp).clm_apply hJ_sm)).clm_apply hJ_sm
      let ev_uv : Bilin3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) u)
      have hev_φ : φ = fun z => ev_uv
          (compLeftBilin3 (compRightBilin3 (chartBilin3 d B (τ z)) (fderiv ℝ τ z)) (fderiv ℝ τ z)) := by
        funext z; dsimp [φ, ev_uv]; rw [compLeftRight_eq_bilinearComp3]; rfl
      rw [hev_φ]
      exact ev_uv.contDiff.contDiffAt.comp (c s) hbil
    have hcomp_c : ContMDiffAt I₃ 𝓘(ℝ, ℝ) ∞ (φ ∘ c) s :=
      hφ_sm.contMDiffAt.comp s (contMDiffAt_of_mem_maximalAtlas hc hs_c)
    refine hcomp_c.congr_of_eventuallyEq ?_
    have hW_nhds : (c.source ∩ c ⁻¹' O) ∈ 𝓝 s :=
      (c.continuousOn.isOpen_inter_preimage c.open_source hO_open).mem_nhds ⟨hs_c, hcs_O⟩
    filter_upwards [hW_nhds] with q ⟨hq_c, hcq_O⟩
    have htr := DFunLike.congr_fun
      (DFunLike.congr_fun (chartBilin3_transition_apply c d hc hd B hcq_O.1 hcq_O.2.1) u) v
    have hpush : B q (AtlasChart.field c u q) (AtlasChart.field c v q) =
        chartBilin3 c B (c q) u v := by
      rw [recover_pointwise_chartBilin3 c hc B hq_c,
        AtlasChart.push_field c hc u hq_c, AtlasChart.push_field c hc v hq_c]
    exact hpush.trans htr
  rcases coverPoint3 cov s with ⟨j, hs_src, hs_ball⟩ | ⟨a, hs_src, hs_gt⟩
  · refine hvia_cover (cov.c j) (cov.hc j) (coreOpenBall3 cov j) Metric.isOpen_ball hs_src ?_ (hB_core j)
    change cov.c j s ∈ Metric.ball (cov.y j) (2 * cov.r j)
    rw [Metric.mem_ball] at hs_ball ⊢; linarith [cov.hr j]
  · exact hvia_cover (E.endChart a) (E.endChart_mem a) (strictEndSet3 E)
      (isOpen_strictEndSet3 E) hs_src hs_gt (hB_end a)

private lemma limitCoreBilin_smooth_and_jets
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_core : CoreJetLimit3 cov)
    (htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)))
    (j : Fin cov.L) :
    (ContDiffOn ℝ ∞ (limitCoreBilinG cov ξ_core j) (coreOpenBall3 cov j) ∧
      ∀ m, ∀ x ∈ coreOpenBall3 cov j,
        iteratedFDeriv ℝ m (limitCoreBilinG cov ξ_core j) x = limitCoreJetG cov ξ_core j m x) ∧
    (ContDiffOn ℝ ∞ (limitCoreBilinK cov ξ_core j) (coreOpenBall3 cov j) ∧
      ∀ m, ∀ x ∈ coreOpenBall3 cov j,
        iteratedFDeriv ℝ m (limitCoreBilinK cov ξ_core j) x = limitCoreJetK cov ξ_core j m x) := by
  classical
  have hU_sub : coreOpenBall3 cov j ⊆ coreBallSet3 cov j := Metric.ball_subset_closedBall
  have hU_t : coreOpenBall3 cov j ⊆ (cov.c j).target := hU_sub.trans (cov.hball_sub j)
  constructor
  · refine contDiffOn_of_local_uniform_iteratedFDeriv_poly Metric.isOpen_ball
      (fun n => (contDiffOn_chartBilin3_metric (D_seq n).toVacuumInitialData (cov.c j) (cov.hc j)).mono hU_t)
      (fun m x hx => ?_)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
    refine ⟨ρ, hρ, hball, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp (htend_core j m)) ε hε] with n hn y hy
    have hyK : y ∈ coreBallSet3 cov j := hU_sub (hball hy)
    have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨y, hyK⟩)
      (f := coreJetBCF cov j m (D_seq n)) (g := ξ_core j m)
    rw [Prod.dist_eq, max_le_iff] at hle
    rw [coreJetBCF_fst] at hle
    simp only [limitCoreJetG, hyK, ↓reduceDIte] at hle ⊢
    rw [dist_comm]
    exact lt_of_le_of_lt hle.1 hn
  · refine contDiffOn_of_local_uniform_iteratedFDeriv_poly Metric.isOpen_ball
      (fun n => (contDiffOn_chartBilin3_second (D_seq n).toVacuumInitialData (cov.c j) (cov.hc j)).mono hU_t)
      (fun m x hx => ?_)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
    refine ⟨ρ, hρ, hball, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp (htend_core j m)) ε hε] with n hn y hy
    have hyK : y ∈ coreBallSet3 cov j := hU_sub (hball hy)
    have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨y, hyK⟩)
      (f := coreJetBCF cov j m (D_seq n)) (g := ξ_core j m)
    rw [Prod.dist_eq, max_le_iff] at hle
    rw [coreJetBCF_snd] at hle
    simp only [limitCoreJetK, hyK, ↓reduceDIte] at hle ⊢
    rw [dist_comm]
    exact lt_of_le_of_lt hle.2 hn

private lemma limitEndBilin_smooth_and_jets
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_end : EndJetLimit3 E)
    (htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)))
    (a : Fin E.numEnds) :
    (ContDiffOn ℝ ∞ (limitEndBilinDG E ξ_end a) (strictEndSet3 E) ∧
      ∀ m, ∀ x ∈ strictEndSet3 E,
        iteratedFDeriv ℝ m (limitEndBilinDG E ξ_end a) x = limitEndJetDG E ξ_end a m x) ∧
    (ContDiffOn ℝ ∞ (limitEndBilinK E ξ_end a) (strictEndSet3 E) ∧
      ∀ m, ∀ x ∈ strictEndSet3 E,
        iteratedFDeriv ℝ m (limitEndBilinK E ξ_end a) x = limitEndJetK E ξ_end a m x) := by
  classical
  have hU_end_open := isOpen_strictEndSet3 E
  have hU_end_dom := strictEndSet3_subset_endDomainSet3 E
  have hU_t : strictEndSet3 E ⊆ (E.endChart a).target :=
    hU_end_dom.trans (endDomainSet3_subset_target E a)
  constructor
  · refine contDiffOn_of_local_uniform_iteratedFDeriv_poly hU_end_open
      (fun n => ((contDiffOn_chartBilin3_metric (D_seq n).toVacuumInitialData
        (E.endChart a) (E.endChart_mem a)).sub (contDiffOn_const (c := euclidBilin3))).mono hU_t)
      (fun m x hx => ?_)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU_end_open x hx
    refine ⟨ρ, hρ, hball, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp (htend_end a m)) ε hε] with n hn y hy
    have hy_dom : y ∈ endDomainSet3 E := hU_end_dom (hball hy)
    have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨y, hy_dom⟩)
      (f := endJetBCF E a m (D_seq n)) (g := ξ_end a m)
    rw [Prod.dist_eq, max_le_iff] at hle
    have h1 := hle.1
    rw [endJetBCF_fst] at h1
    simp only [dist_eq_norm] at h1
    have hy_gt1 : (1 : ℝ) ≤ ‖y‖ := by
      change E.R₀ + 1 ≤ ‖y‖ at hy_dom; linarith [E.hR₀_pos]
    have hpow_ge1 : (1 : ℝ) ≤ ‖y‖ ^ (m + 1) := one_le_pow₀ hy_gt1
    have hpow_pos : 0 < ‖y‖ ^ (m + 1) := lt_of_lt_of_le zero_lt_one hpow_ge1
    simp only [limitEndJetDG, hy_dom, ↓reduceDIte]
    rw [dist_comm, dist_eq_norm]
    let iter_sub := iteratedFDeriv ℝ m
        (fun z => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form z - euclidBilin3) y -
      (‖y‖ ^ (m + 1))⁻¹ • (ξ_end a m ⟨y, hy_dom⟩).1
    have hscale : iter_sub = (‖y‖ ^ (m + 1))⁻¹ •
        (‖y‖ ^ (m + 1) • iteratedFDeriv ℝ m
          (fun z => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form z - euclidBilin3) y -
          (ξ_end a m ⟨y, hy_dom⟩).1) := by
      dsimp [iter_sub]
      rw [smul_sub, inv_smul_smul₀ hpow_pos.ne']
    change ‖iter_sub‖ < ε
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpow_pos)]
    have hinv_le1 : (‖y‖ ^ (m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge1
    calc (‖y‖ ^ (m + 1))⁻¹ * ‖_‖
        ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right hinv_le1 (norm_nonneg _)
      _ = ‖_‖ := one_mul _
      _ < ε := lt_of_le_of_lt h1 hn
  · refine contDiffOn_of_local_uniform_iteratedFDeriv_poly hU_end_open
      (fun n => (contDiffOn_chartBilin3_second (D_seq n).toVacuumInitialData
        (E.endChart a) (E.endChart_mem a)).mono hU_t)
      (fun m x hx => ?_)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU_end_open x hx
    refine ⟨ρ, hρ, hball, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp (htend_end a m)) ε hε] with n hn y hy
    have hy_dom : y ∈ endDomainSet3 E := hU_end_dom (hball hy)
    have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨y, hy_dom⟩)
      (f := endJetBCF E a m (D_seq n)) (g := ξ_end a m)
    rw [Prod.dist_eq, max_le_iff] at hle
    have h2 := hle.2
    rw [endJetBCF_snd] at h2
    simp only [dist_eq_norm] at h2
    have hy_gt1 : (1 : ℝ) ≤ ‖y‖ := by
      change E.R₀ + 1 ≤ ‖y‖ at hy_dom; linarith [E.hR₀_pos]
    have hpow_ge1 : (1 : ℝ) ≤ ‖y‖ ^ (m + 2) := one_le_pow₀ hy_gt1
    have hpow_pos : 0 < ‖y‖ ^ (m + 2) := lt_of_lt_of_le zero_lt_one hpow_ge1
    simp only [limitEndJetK, hy_dom, ↓reduceDIte]
    rw [dist_comm, dist_eq_norm]
    have hscale : iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second) y -
        (‖y‖ ^ (m + 2))⁻¹ • (ξ_end a m ⟨y, hy_dom⟩).2 =
      (‖y‖ ^ (m + 2))⁻¹ •
        (‖y‖ ^ (m + 2) • iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second) y -
          (ξ_end a m ⟨y, hy_dom⟩).2) := by
      rw [smul_sub, inv_smul_smul₀ hpow_pos.ne']
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpow_pos)]
    have hinv_le1 : (‖y‖ ^ (m + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge1
    calc (‖y‖ ^ (m + 2))⁻¹ * ‖_‖
        ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right hinv_le1 (norm_nonneg _)
      _ = ‖_‖ := one_mul _
      _ < ε := lt_of_le_of_lt h2 hn

private lemma tendsto_pointwise_limitGlobalBilinG
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)))
    (htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)))
    (s : S) (u v : TangentSpace I₃ s) :
    Tendsto (fun n => (D_seq n).toVacuumInitialData.metric.form s u v)
      atTop (𝓝 (limitGlobalBilinG cov ξ_core ξ_end s u v)) := by
  classical
  dsimp only [limitGlobalBilinG]
  split_ifs with h
  · let j := Classical.choose h
    obtain ⟨hs_src, hs_ball⟩ := Classical.choose_spec h
    have hyK : cov.c j s ∈ coreBallSet3 cov j := by
      rw [coreBallSet3, Metric.mem_closedBall]
      rw [Metric.mem_ball] at hs_ball
      linarith [cov.hr j]
    have hconv_bilin : Tendsto
        (fun n => chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form (cov.c j s))
        atTop (𝓝 (limitCoreBilinG cov ξ_core j (cov.c j s))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp (htend_core j 0)) ε hε] with n hn
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨cov.c j s, hyK⟩)
        (f := coreJetBCF cov j 0 (D_seq n)) (g := ξ_core j 0)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h1 := hle.1
      rw [coreJetBCF_fst] at h1
      dsimp [limitCoreBilinG, limitCoreJetG] at h1 ⊢
      simp only [hyK, ↓reduceDIte, dist_eq_norm] at h1 ⊢
      have hnorm0 := norm_iteratedFDeriv_zero_sub_jet0
        (chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form) (cov.c j s)
        (ξ_core j 0 ⟨cov.c j s, hyK⟩).1
      exact lt_of_le_of_lt (hnorm0.symm.trans_le h1) hn
    exact (tendsto_bilin_bilinearComp_apply hconv_bilin
      (mfderiv I₃ I₃ (cov.c j) s) u v).congr fun n =>
      (recover_pointwise_chartBilin3 (cov.c j) (cov.hc j)
        (D_seq n).toVacuumInitialData.metric.form hs_src u v).symm
  · have h' := (coverPoint3 cov s).resolve_left h
    let a := Classical.choose h'
    obtain ⟨hs_src, hs_gt⟩ := Classical.choose_spec h'
    have hy_dom : E.endChart a s ∈ endDomainSet3 E := le_of_lt hs_gt
    have hy_pos : 0 < ‖E.endChart a s‖ := by linarith [E.hR₀_pos]
    have hconv_dg : Tendsto
        (fun n => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form (E.endChart a s) -
          euclidBilin3)
        atTop (𝓝 (limitEndBilinDG E ξ_end a (E.endChart a s))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp (htend_end a 0)) (‖E.endChart a s‖ * ε)
        (mul_pos hy_pos hε)] with n hn
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨E.endChart a s, hy_dom⟩)
        (f := endJetBCF E a 0 (D_seq n)) (g := ξ_end a 0)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h1 := hle.1
      rw [endJetBCF_fst] at h1
      dsimp [limitEndBilinDG, limitEndJetDG] at h1 ⊢
      simp only [hy_dom, ↓reduceDIte, dist_eq_norm, pow_one] at h1 ⊢
      have hnorm0 := norm_smul_iteratedFDeriv_zero_sub_jet0 hy_pos
        (fun z => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form z - euclidBilin3)
        (E.endChart a s) (ξ_end a 0 ⟨E.endChart a s, hy_dom⟩).1
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (hnorm0.symm.trans_le h1) hn) hy_pos.le
    have hconv_bilin : Tendsto
        (fun n => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form (E.endChart a s))
        atTop (𝓝 (limitEndBilinG E ξ_end a (E.endChart a s))) :=
      (hconv_dg.add (tendsto_const_nhds (x := euclidBilin3))).congr fun _ =>
        sub_add_cancel _ _
    exact (tendsto_bilin_bilinearComp_apply hconv_bilin
      (mfderiv I₃ I₃ (E.endChart a) s) u v).congr fun n =>
      (recover_pointwise_chartBilin3 (E.endChart a) (E.endChart_mem a)
        (D_seq n).toVacuumInitialData.metric.form hs_src u v).symm

private lemma tendsto_pointwise_limitGlobalBilinK
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)))
    (htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)))
    (s : S) (u v : TangentSpace I₃ s) :
    Tendsto (fun n => (D_seq n).toVacuumInitialData.second s u v)
      atTop (𝓝 (limitGlobalBilinK cov ξ_core ξ_end s u v)) := by
  classical
  dsimp only [limitGlobalBilinK]
  split_ifs with h
  · let j := Classical.choose h
    obtain ⟨hs_src, hs_ball⟩ := Classical.choose_spec h
    have hyK : cov.c j s ∈ coreBallSet3 cov j := by
      rw [coreBallSet3, Metric.mem_closedBall]
      rw [Metric.mem_ball] at hs_ball
      linarith [cov.hr j]
    have hconv_bilin : Tendsto
        (fun n => chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second (cov.c j s))
        atTop (𝓝 (limitCoreBilinK cov ξ_core j (cov.c j s))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp (htend_core j 0)) ε hε] with n hn
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨cov.c j s, hyK⟩)
        (f := coreJetBCF cov j 0 (D_seq n)) (g := ξ_core j 0)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h2 := hle.2
      rw [coreJetBCF_snd] at h2
      dsimp [limitCoreBilinK, limitCoreJetK] at h2 ⊢
      simp only [hyK, ↓reduceDIte, dist_eq_norm] at h2 ⊢
      have hnorm0 := norm_iteratedFDeriv_zero_sub_jet0
        (chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second) (cov.c j s)
        (ξ_core j 0 ⟨cov.c j s, hyK⟩).2
      exact lt_of_le_of_lt (hnorm0.symm.trans_le h2) hn
    exact (tendsto_bilin_bilinearComp_apply hconv_bilin
      (mfderiv I₃ I₃ (cov.c j) s) u v).congr fun n =>
      (recover_pointwise_chartBilin3 (cov.c j) (cov.hc j)
        (D_seq n).toVacuumInitialData.second hs_src u v).symm
  · have h' := (coverPoint3 cov s).resolve_left h
    let a := Classical.choose h'
    obtain ⟨hs_src, hs_gt⟩ := Classical.choose_spec h'
    have hy_dom : E.endChart a s ∈ endDomainSet3 E := le_of_lt hs_gt
    have hy_pos : 0 < ‖E.endChart a s‖ ^ 2 := sq_pos_of_pos (by linarith [E.hR₀_pos])
    have hconv_bilin : Tendsto
        (fun n => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second (E.endChart a s))
        atTop (𝓝 (limitEndBilinK E ξ_end a (E.endChart a s))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp (htend_end a 0)) (‖E.endChart a s‖ ^ 2 * ε)
        (mul_pos hy_pos hε)] with n hn
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨E.endChart a s, hy_dom⟩)
        (f := endJetBCF E a 0 (D_seq n)) (g := ξ_end a 0)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h2 := hle.2
      rw [endJetBCF_snd] at h2
      dsimp [limitEndBilinK, limitEndJetK] at h2 ⊢
      simp only [hy_dom, ↓reduceDIte, dist_eq_norm] at h2 ⊢
      have hnorm0 := norm_smul_iteratedFDeriv_zero_sub_jet0 hy_pos
        (chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second)
        (E.endChart a s) (ξ_end a 0 ⟨E.endChart a s, hy_dom⟩).2
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (hnorm0.symm.trans_le h2) hn) hy_pos.le
    exact (tendsto_bilin_bilinearComp_apply hconv_bilin
      (mfderiv I₃ I₃ (E.endChart a) s) u v).congr fun n =>
      (recover_pointwise_chartBilin3 (E.endChart a) (E.endChart_mem a)
        (D_seq n).toVacuumInitialData.second hs_src u v).symm

private lemma chartBilin3_limitGlobalBilin_core
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)))
    (htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)))
    (j : Fin cov.L) {y : Vec3} (hyK : y ∈ coreBallSet3 cov j) :
    chartBilin3 (cov.c j) (limitGlobalBilinG cov ξ_core ξ_end) y = limitCoreBilinG cov ξ_core j y ∧
    chartBilin3 (cov.c j) (limitGlobalBilinK cov ξ_core ξ_end) y = limitCoreBilinK cov ξ_core j y := by
  classical
  constructor
  · ext u v
    have lhs_tend : Tendsto
        (fun n => chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form y u v)
        atTop (𝓝 (chartBilin3 (cov.c j) (limitGlobalBilinG cov ξ_core ξ_end) y u v)) :=
      tendsto_pointwise_limitGlobalBilinG cov D_seq ξ_core ξ_end htend_core htend_end
        ((cov.c j).symm y) (mfderiv I₃ I₃ (cov.c j).symm y u) (mfderiv I₃ I₃ (cov.c j).symm y v)
    have rhs_tend : Tendsto
        (fun n => chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form y u v)
        atTop (𝓝 (limitCoreBilinG cov ξ_core j y u v)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpos_uv : 0 < (‖u‖ + 1) * (‖v‖ + 1) := by positivity
      filter_upwards [(Metric.tendsto_nhds.mp (htend_core j 0))
        (ε / ((‖u‖ + 1) * (‖v‖ + 1))) (div_pos hε hpos_uv)] with n hn
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨y, hyK⟩)
        (f := coreJetBCF cov j 0 (D_seq n)) (g := ξ_core j 0)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h1 := hle.1
      rw [coreJetBCF_fst] at h1
      dsimp [limitCoreBilinG, limitCoreJetG] at h1 ⊢
      simp only [hyK, ↓reduceDIte, dist_eq_norm] at h1 ⊢
      have hnorm0 := (norm_iteratedFDeriv_zero_sub_jet0
        (chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form) y
        (ξ_core j 0 ⟨y, hyK⟩).1).symm
      have hop : ‖(chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form y -
          (ξ_core j 0 ⟨y, hyK⟩).1 Fin.elim0) u v‖ ≤
        ‖chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form y -
          (ξ_core j 0 ⟨y, hyK⟩).1 Fin.elim0‖ * ((‖u‖ + 1) * (‖v‖ + 1)) := by
        have hnn := norm_nonneg (chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form y -
          (ξ_core j 0 ⟨y, hyK⟩).1 Fin.elim0)
        have h_op1 := ContinuousLinearMap.le_opNorm
          ((chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form y -
            (ξ_core j 0 ⟨y, hyK⟩).1 Fin.elim0) u) v
        have h_op2 := ContinuousLinearMap.le_opNorm
          (chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.metric.form y -
            (ξ_core j 0 ⟨y, hyK⟩).1 Fin.elim0) u
        nlinarith [norm_nonneg u, norm_nonneg v]
      rw [← sub_apply, ← sub_apply]
      exact lt_of_le_of_lt hop ((lt_div_iff₀ hpos_uv).mp (lt_of_le_of_lt (hnorm0.trans_le h1) hn))
    exact tendsto_nhds_unique lhs_tend rhs_tend
  · ext u v
    have lhs_tend : Tendsto
        (fun n => chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second y u v)
        atTop (𝓝 (chartBilin3 (cov.c j) (limitGlobalBilinK cov ξ_core ξ_end) y u v)) :=
      tendsto_pointwise_limitGlobalBilinK cov D_seq ξ_core ξ_end htend_core htend_end
        ((cov.c j).symm y) (mfderiv I₃ I₃ (cov.c j).symm y u) (mfderiv I₃ I₃ (cov.c j).symm y v)
    have rhs_tend : Tendsto
        (fun n => chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second y u v)
        atTop (𝓝 (limitCoreBilinK cov ξ_core j y u v)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpos_uv : 0 < (‖u‖ + 1) * (‖v‖ + 1) := by positivity
      filter_upwards [(Metric.tendsto_nhds.mp (htend_core j 0))
        (ε / ((‖u‖ + 1) * (‖v‖ + 1))) (div_pos hε hpos_uv)] with n hn
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨y, hyK⟩)
        (f := coreJetBCF cov j 0 (D_seq n)) (g := ξ_core j 0)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h2 := hle.2
      rw [coreJetBCF_snd] at h2
      dsimp [limitCoreBilinK, limitCoreJetK] at h2 ⊢
      simp only [hyK, ↓reduceDIte, dist_eq_norm] at h2 ⊢
      have hnorm0 := (norm_iteratedFDeriv_zero_sub_jet0
        (chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second) y
        (ξ_core j 0 ⟨y, hyK⟩).2).symm
      have hop : ‖(chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second y -
          (ξ_core j 0 ⟨y, hyK⟩).2 Fin.elim0) u v‖ ≤
        ‖chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second y -
          (ξ_core j 0 ⟨y, hyK⟩).2 Fin.elim0‖ * ((‖u‖ + 1) * (‖v‖ + 1)) := by
        have hnn := norm_nonneg (chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second y -
          (ξ_core j 0 ⟨y, hyK⟩).2 Fin.elim0)
        have h_op1 := ContinuousLinearMap.le_opNorm
          ((chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second y -
            (ξ_core j 0 ⟨y, hyK⟩).2 Fin.elim0) u) v
        have h_op2 := ContinuousLinearMap.le_opNorm
          (chartBilin3 (cov.c j) (D_seq n).toVacuumInitialData.second y -
            (ξ_core j 0 ⟨y, hyK⟩).2 Fin.elim0) u
        nlinarith [norm_nonneg u, norm_nonneg v]
      rw [← sub_apply, ← sub_apply]
      exact lt_of_le_of_lt hop ((lt_div_iff₀ hpos_uv).mp (lt_of_le_of_lt (hnorm0.trans_le h2) hn))
    exact tendsto_nhds_unique lhs_tend rhs_tend

private lemma chartBilin3_limitGlobalBilin_end
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)))
    (htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)))
    (a : Fin E.numEnds) {y : Vec3} (hy_dom : y ∈ endDomainSet3 E) :
    chartBilin3 (E.endChart a) (limitGlobalBilinG cov ξ_core ξ_end) y = limitEndBilinG E ξ_end a y ∧
    chartBilin3 (E.endChart a) (limitGlobalBilinK cov ξ_core ξ_end) y = limitEndBilinK E ξ_end a y := by
  classical
  have hy_pos1 : 0 < ‖y‖ := by
    change E.R₀ + 1 ≤ ‖y‖ at hy_dom; linarith [E.hR₀_pos]
  have hy_pos2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hy_pos1
  constructor
  · ext u v
    have lhs_tend : Tendsto
        (fun n => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form y u v)
        atTop (𝓝 (chartBilin3 (E.endChart a) (limitGlobalBilinG cov ξ_core ξ_end) y u v)) :=
      tendsto_pointwise_limitGlobalBilinG cov D_seq ξ_core ξ_end htend_core htend_end
        ((E.endChart a).symm y) (mfderiv I₃ I₃ (E.endChart a).symm y u)
        (mfderiv I₃ I₃ (E.endChart a).symm y v)
    have rhs_tend : Tendsto
        (fun n => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form y u v)
        atTop (𝓝 (limitEndBilinG E ξ_end a y u v)) := by
      have hdg_t : Tendsto
          (fun n => (chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form y - euclidBilin3) u v)
          atTop (𝓝 (limitEndBilinDG E ξ_end a y u v)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hpos_uv : 0 < (‖u‖ + 1) * (‖v‖ + 1) := by positivity
        filter_upwards [(Metric.tendsto_nhds.mp (htend_end a 0))
          (‖y‖ * (ε / ((‖u‖ + 1) * (‖v‖ + 1))))
          (mul_pos hy_pos1 (div_pos hε hpos_uv))] with n hn
        have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨y, hy_dom⟩)
          (f := endJetBCF E a 0 (D_seq n)) (g := ξ_end a 0)
        rw [Prod.dist_eq, max_le_iff] at hle
        have h1 := hle.1
        rw [endJetBCF_fst] at h1
        dsimp [limitEndBilinDG, limitEndJetDG] at h1 ⊢
        simp only [hy_dom, ↓reduceDIte, dist_eq_norm, pow_one] at h1 ⊢
        have hnorm0 := (norm_smul_iteratedFDeriv_zero_sub_jet0 hy_pos1
          (fun z => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form z - euclidBilin3)
          y (ξ_end a 0 ⟨y, hy_dom⟩).1).symm
        have hlt_op : ‖(chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form y - euclidBilin3) -
            (‖y‖)⁻¹ • (ξ_end a 0 ⟨y, hy_dom⟩).1 Fin.elim0‖ <
          ε / ((‖u‖ + 1) * (‖v‖ + 1)) :=
          lt_of_mul_lt_mul_left (lt_of_le_of_lt (hnorm0.trans_le h1) hn) hy_pos1.le
        let Δ := (chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form y - euclidBilin3) -
          (‖y‖)⁻¹ • (ξ_end a 0 ⟨y, hy_dom⟩).1 Fin.elim0
        have hop : ‖Δ u v‖ ≤ ‖Δ‖ * ((‖u‖ + 1) * (‖v‖ + 1)) := by
          have h_op1 := ContinuousLinearMap.le_opNorm (Δ u) v
          have h_op2 := ContinuousLinearMap.le_opNorm Δ u
          nlinarith [norm_nonneg Δ, norm_nonneg u, norm_nonneg v]
        rw [smul_apply, ← sub_apply, ← sub_apply]
        exact lt_of_le_of_lt hop ((lt_div_iff₀ hpos_uv).mp hlt_op)
      exact (hdg_t.add (tendsto_const_nhds (x := euclidBilin3 u v))).congr fun _ => by
        change (chartBilin3 (E.endChart a) _ y u v - euclidBilin3 u v) + euclidBilin3 u v = _
        exact sub_add_cancel _ _
    exact tendsto_nhds_unique lhs_tend rhs_tend
  · ext u v
    have lhs_tend : Tendsto
        (fun n => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second y u v)
        atTop (𝓝 (chartBilin3 (E.endChart a) (limitGlobalBilinK cov ξ_core ξ_end) y u v)) :=
      tendsto_pointwise_limitGlobalBilinK cov D_seq ξ_core ξ_end htend_core htend_end
        ((E.endChart a).symm y) (mfderiv I₃ I₃ (E.endChart a).symm y u)
        (mfderiv I₃ I₃ (E.endChart a).symm y v)
    have rhs_tend : Tendsto
        (fun n => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second y u v)
        atTop (𝓝 (limitEndBilinK E ξ_end a y u v)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpos_uv : 0 < (‖u‖ + 1) * (‖v‖ + 1) := by positivity
      filter_upwards [(Metric.tendsto_nhds.mp (htend_end a 0))
        (‖y‖ ^ 2 * (ε / ((‖u‖ + 1) * (‖v‖ + 1))))
        (mul_pos hy_pos2 (div_pos hε hpos_uv))] with n hn
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨y, hy_dom⟩)
        (f := endJetBCF E a 0 (D_seq n)) (g := ξ_end a 0)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h2 := hle.2
      rw [endJetBCF_snd] at h2
      dsimp [limitEndBilinK, limitEndJetK] at h2 ⊢
      simp only [hy_dom, ↓reduceDIte, dist_eq_norm] at h2 ⊢
      have hnorm0 := (norm_smul_iteratedFDeriv_zero_sub_jet0 hy_pos2
        (chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second)
        y (ξ_end a 0 ⟨y, hy_dom⟩).2).symm
      have hlt_op : ‖chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second y -
          (‖y‖ ^ 2)⁻¹ • (ξ_end a 0 ⟨y, hy_dom⟩).2 Fin.elim0‖ <
        ε / ((‖u‖ + 1) * (‖v‖ + 1)) :=
        lt_of_mul_lt_mul_left (lt_of_le_of_lt (hnorm0.trans_le h2) hn) hy_pos2.le
      let Δ := chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second y -
        (‖y‖ ^ 2)⁻¹ • (ξ_end a 0 ⟨y, hy_dom⟩).2 Fin.elim0
      have hop : ‖Δ u v‖ ≤ ‖Δ‖ * ((‖u‖ + 1) * (‖v‖ + 1)) := by
        have h_op1 := ContinuousLinearMap.le_opNorm (Δ u) v
        have h_op2 := ContinuousLinearMap.le_opNorm Δ u
        nlinarith [norm_nonneg Δ, norm_nonneg u, norm_nonneg v]
      rw [smul_apply, ← sub_apply, ← sub_apply]
      exact lt_of_le_of_lt hop ((lt_div_iff₀ hpos_uv).mp hlt_op)
    exact tendsto_nhds_unique lhs_tend rhs_tend

private lemma limitGlobalBilinG_pos
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (ξ_rcore : Fin cov.L → ℝ) (ξ_rend : Fin E.numEnds → ℕ → ℝ)
    (htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)))
    (htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)))
    (htend_rcore : ∀ j : Fin cov.L,
      Tendsto (fun n => (coreRayleighMin3 cov j (D_seq n))⁻¹) atTop (𝓝 (ξ_rcore j)))
    (htend_rend : ∀ (a : Fin E.numEnds) (N : ℕ),
      Tendsto (fun n => (endRayleighMin3 E a N (D_seq n))⁻¹) atTop (𝓝 (ξ_rend a N)))
    (s : S) (w : TangentSpace I₃ s) (hw : w ≠ 0) :
    0 < limitGlobalBilinG cov ξ_core ξ_end s w w := by
  have hpt_g := tendsto_pointwise_limitGlobalBilinG cov D_seq ξ_core ξ_end htend_core htend_end s w w
  rcases coverPoint3 cov s with ⟨j, hs_src, hs_ball⟩ | ⟨a, hs_src, hs_gt⟩
  · have hyK : cov.c j s ∈ coreBallSet3 cov j := by
      rw [coreBallSet3, Metric.mem_closedBall]
      rw [Metric.mem_ball] at hs_ball; linarith [cov.hr j]
    let u : Vec3 := mfderiv I₃ I₃ (cov.c j) s w
    have hu_ne : u ≠ 0 := fun hu0 => hw ((AtlasChart.deriv_invertible (cov.c j) (cov.hc j) hs_src).injective
      (hu0.trans (map_zero _).symm))
    let M_j : ℝ := |ξ_rcore j| + 1
    have hMj_pos : 0 < M_j := by positivity
    have hev_lb : ∀ᶠ n : ℕ in atTop, M_j⁻¹ * ‖u‖ ^ 2 ≤ (D_seq n).toVacuumInitialData.metric.form s w w := by
      filter_upwards [(Metric.tendsto_nhds.mp (htend_rcore j)) 1 zero_lt_one] with n hn
      rw [Real.dist_eq] at hn
      have hinv_le : (coreRayleighMin3 cov j (D_seq n))⁻¹ ≤ M_j := by
        dsimp [M_j]; linarith [(abs_lt.mp hn).2, le_abs_self (ξ_rcore j)]
      have hmin_pos := (compactRayleighMin3_spec (D_seq n).toVacuumInitialData (cov.hc j)
        (isCompact_coreBallSet3 cov j) (nonempty_coreBallSet3 cov j) (cov.hball_sub j)).1
      have hmin_ge : M_j⁻¹ ≤ coreRayleighMin3 cov j (D_seq n) :=
        (inv_le_comm₀ hMj_pos hmin_pos).mpr hinv_le
      have hspec := (compactRayleighMin3_spec (D_seq n).toVacuumInitialData (cov.hc j)
        (isCompact_coreBallSet3 cov j) (nonempty_coreBallSet3 cov j) (cov.hball_sub j)).2
        (cov.c j s) hyK u
      rw [recover_pointwise_chartBilin3 (cov.c j) (cov.hc j) _ hs_src w w]
      exact (mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg ‖u‖)).trans hspec
    have hlim_ge : M_j⁻¹ * ‖u‖ ^ 2 ≤ limitGlobalBilinG cov ξ_core ξ_end s w w :=
      ge_of_tendsto hpt_g hev_lb
    have hlb_pos : 0 < M_j⁻¹ * ‖u‖ ^ 2 :=
      mul_pos (inv_pos.mpr hMj_pos) (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
    exact lt_of_lt_of_le hlb_pos hlim_ge
  · let y := E.endChart a s
    let N : ℕ := ⌈‖y‖⌉₊
    have hy_ann : y ∈ endAnnulusSet3 E N := by
      refine ⟨le_of_lt hs_gt, ?_⟩
      have hle : ‖y‖ ≤ (N : ℝ) := Nat.le_ceil ‖y‖
      linarith [E.hR₀_pos]
    have hann_sub : endAnnulusSet3 E N ⊆ (E.endChart a).target := fun x hx =>
      endDomainSet3_subset_target E a hx.1
    let u : Vec3 := mfderiv I₃ I₃ (E.endChart a) s w
    have hu_ne : u ≠ 0 := fun hu0 => hw ((AtlasChart.deriv_invertible (E.endChart a) (E.endChart_mem a) hs_src).injective
      (hu0.trans (map_zero _).symm))
    let M_a : ℝ := |ξ_rend a N| + 1
    have hMa_pos : 0 < M_a := by positivity
    have hev_lb : ∀ᶠ n : ℕ in atTop, M_a⁻¹ * ‖u‖ ^ 2 ≤ (D_seq n).toVacuumInitialData.metric.form s w w := by
      filter_upwards [(Metric.tendsto_nhds.mp (htend_rend a N)) 1 zero_lt_one] with n hn
      rw [Real.dist_eq] at hn
      have hinv_le : (endRayleighMin3 E a N (D_seq n))⁻¹ ≤ M_a := by
        dsimp [M_a]; linarith [(abs_lt.mp hn).2, le_abs_self (ξ_rend a N)]
      have hmin_pos := (compactRayleighMin3_spec (D_seq n).toVacuumInitialData (E.endChart_mem a)
        (isCompact_endAnnulusSet3 E N) (nonempty_endAnnulusSet3 E N) hann_sub).1
      have hmin_ge : M_a⁻¹ ≤ endRayleighMin3 E a N (D_seq n) :=
        (inv_le_comm₀ hMa_pos hmin_pos).mpr hinv_le
      have hspec := (compactRayleighMin3_spec (D_seq n).toVacuumInitialData (E.endChart_mem a)
        (isCompact_endAnnulusSet3 E N) (nonempty_endAnnulusSet3 E N) hann_sub).2
        y hy_ann u
      rw [recover_pointwise_chartBilin3 (E.endChart a) (E.endChart_mem a) _ hs_src w w]
      exact (mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg ‖u‖)).trans hspec
    have hlim_ge : M_a⁻¹ * ‖u‖ ^ 2 ≤ limitGlobalBilinG cov ξ_core ξ_end s w w :=
      ge_of_tendsto hpt_g hev_lb
    have hlb_pos : 0 < M_a⁻¹ * ‖u‖ ^ 2 :=
      mul_pos (inv_pos.mpr hMa_pos) (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
    exact lt_of_lt_of_le hlb_pos hlim_ge

private lemma exists_limit_vacuumInitialData3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (ξ_rcore : Fin cov.L → ℝ) (ξ_rend : Fin E.numEnds → ℕ → ℝ)
    (htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)))
    (htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)))
    (htend_rcore : ∀ j : Fin cov.L,
      Tendsto (fun n => (coreRayleighMin3 cov j (D_seq n))⁻¹) atTop (𝓝 (ξ_rcore j)))
    (htend_rend : ∀ (a : Fin E.numEnds) (N : ℕ),
      Tendsto (fun n => (endRayleighMin3 E a N (D_seq n))⁻¹) atTop (𝓝 (ξ_rend a N))) :
    ∃ D_init : VacuumInitialData Vec3 S,
      D_init.metric.form = limitGlobalBilinG cov ξ_core ξ_end ∧
      D_init.second = limitGlobalBilinK cov ξ_core ξ_end := by
  classical
  have hcore_lim := limitCoreBilin_smooth_and_jets cov D_seq ξ_core htend_core
  have hend_lim := limitEndBilin_smooth_and_jets E D_seq ξ_end htend_end
  have hchart_core_eq : ∀ (j : Fin cov.L), ∀ y ∈ coreBallSet3 cov j,
      chartBilin3 (cov.c j) (limitGlobalBilinG cov ξ_core ξ_end) y = limitCoreBilinG cov ξ_core j y ∧
      chartBilin3 (cov.c j) (limitGlobalBilinK cov ξ_core ξ_end) y = limitCoreBilinK cov ξ_core j y :=
    fun j _ hyK => chartBilin3_limitGlobalBilin_core cov D_seq ξ_core ξ_end htend_core htend_end j hyK
  have hchart_end_eq : ∀ (a : Fin E.numEnds), ∀ y ∈ endDomainSet3 E,
      chartBilin3 (E.endChart a) (limitGlobalBilinG cov ξ_core ξ_end) y = limitEndBilinG E ξ_end a y ∧
      chartBilin3 (E.endChart a) (limitGlobalBilinK cov ξ_core ξ_end) y = limitEndBilinK E ξ_end a y :=
    fun a _ hy => chartBilin3_limitGlobalBilin_end cov D_seq ξ_core ξ_end htend_core htend_end a hy
  have hsym_g : ∀ (s : S) (u v : TangentSpace I₃ s),
      limitGlobalBilinG cov ξ_core ξ_end s u v = limitGlobalBilinG cov ξ_core ξ_end s v u :=
    fun s u v => tendsto_nhds_unique
      (tendsto_pointwise_limitGlobalBilinG cov D_seq ξ_core ξ_end htend_core htend_end s u v)
      ((tendsto_pointwise_limitGlobalBilinG cov D_seq ξ_core ξ_end htend_core htend_end s v u).congr
        fun n => (D_seq n).toVacuumInitialData.metric.symmetric s v u)
  have hsym_k : ∀ (s : S) (u v : TangentSpace I₃ s),
      limitGlobalBilinK cov ξ_core ξ_end s u v = limitGlobalBilinK cov ξ_core ξ_end s v u :=
    fun s u v => tendsto_nhds_unique
      (tendsto_pointwise_limitGlobalBilinK cov D_seq ξ_core ξ_end htend_core htend_end s u v)
      ((tendsto_pointwise_limitGlobalBilinK cov D_seq ξ_core ξ_end htend_core htend_end s v u).congr
        fun n => (D_seq n).toVacuumInitialData.second_symmetric s v u)
  have hpos_g := limitGlobalBilinG_pos cov D_seq ξ_core ξ_end ξ_rcore ξ_rend
    htend_core htend_end htend_rcore htend_rend
  have hg_core_sm_chart : ∀ j : Fin cov.L,
      ContDiffOn ℝ ∞ (chartBilin3 (cov.c j) (limitGlobalBilinG cov ξ_core ξ_end)) (coreOpenBall3 cov j) :=
    fun j => (hcore_lim j).1.1.congr fun y hy => (hchart_core_eq j y (Metric.ball_subset_closedBall hy)).1
  have hg_end_sm_chart : ∀ a : Fin E.numEnds,
      ContDiffOn ℝ ∞ (chartBilin3 (E.endChart a) (limitGlobalBilinG cov ξ_core ξ_end)) (strictEndSet3 E) :=
    fun a => ((hend_lim a).1.1.add (contDiffOn_const (c := euclidBilin3))).congr fun y hy =>
      (hchart_end_eq a y (strictEndSet3_subset_endDomainSet3 E hy)).1
  have hk_core_sm_chart : ∀ j : Fin cov.L,
      ContDiffOn ℝ ∞ (chartBilin3 (cov.c j) (limitGlobalBilinK cov ξ_core ξ_end)) (coreOpenBall3 cov j) :=
    fun j => (hcore_lim j).2.1.congr fun y hy => (hchart_core_eq j y (Metric.ball_subset_closedBall hy)).2
  have hk_end_sm_chart : ∀ a : Fin E.numEnds,
      ContDiffOn ℝ ∞ (chartBilin3 (E.endChart a) (limitGlobalBilinK cov ξ_core ξ_end)) (strictEndSet3 E) :=
    fun a => (hend_lim a).2.1.congr fun y hy => (hchart_end_eq a y (strictEndSet3_subset_endDomainSet3 E hy)).2
  let g_lim : PseudoRiemannianMetric I₃ S :=
    { form := limitGlobalBilinG cov ξ_core ξ_end
      smooth_form := contMDiff_bilinearSection_of_cover_charts cov
        (limitGlobalBilinG cov ξ_core ξ_end) hg_core_sm_chart hg_end_sm_chart
      symmetric := hsym_g
      nondegenerate := fun s u₁ u₂ heq => by
        by_contra hne
        have hpos := hpos_g s (u₁ - u₂) (sub_ne_zero.mpr hne)
        have h1 : limitGlobalBilinG cov ξ_core ξ_end s u₁ (u₁ - u₂) =
            limitGlobalBilinG cov ξ_core ξ_end s u₂ (u₁ - u₂) :=
          DFunLike.congr_fun heq (u₁ - u₂)
        have h0 : limitGlobalBilinG cov ξ_core ξ_end s (u₁ - u₂) (u₁ - u₂) = 0 := by
          rw [map_sub, hsym_g s (u₁ - u₂) u₁, hsym_g s (u₁ - u₂) u₂, h1, sub_self]
        exact hpos.ne' h0 }
  have hK_smooth := contMDiff_bilinearSection_of_cover_charts cov
    (limitGlobalBilinK cov ξ_core ξ_end) hk_core_sm_chart hk_end_sm_chart
  exact ⟨{ metric := g_lim
           positive := hpos_g
           second := limitGlobalBilinK cov ξ_core ξ_end
           second_smooth := hK_smooth
           second_symmetric := hsym_k
           constraints := limitGlobalBilin_satisfiesConstraints g_lim rfl hK_smooth }, rfl, rfl⟩
where
  limitGlobalBilin_satisfiesConstraints
      (g_lim : PseudoRiemannianMetric I₃ S)
      (hg_form : g_lim.form = limitGlobalBilinG cov ξ_core ξ_end)
      (hK_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ, Bilin3)) ∞
        (fun s => TotalSpace.mk' Bilin3 s (limitGlobalBilinK cov ξ_core ξ_end s))) :
      g_lim.SatisfiesVacuumConstraints (limitGlobalBilinK cov ξ_core ξ_end) := by
    classical
    have hcore_lim := limitCoreBilin_smooth_and_jets cov D_seq ξ_core htend_core
    have hend_lim := limitEndBilin_smooth_and_jets E D_seq ξ_end htend_end
    have hchart_core_eq : ∀ (j : Fin cov.L), ∀ y ∈ coreBallSet3 cov j,
        chartBilin3 (cov.c j) g_lim.form y = limitCoreBilinG cov ξ_core j y ∧
        chartBilin3 (cov.c j) (limitGlobalBilinK cov ξ_core ξ_end) y = limitCoreBilinK cov ξ_core j y := by
      intro j y hyK; rw [hg_form]
      exact chartBilin3_limitGlobalBilin_core cov D_seq ξ_core ξ_end htend_core htend_end j hyK
    have hchart_end_eq : ∀ (a : Fin E.numEnds), ∀ y ∈ endDomainSet3 E,
        chartBilin3 (E.endChart a) g_lim.form y = limitEndBilinG E ξ_end a y ∧
        chartBilin3 (E.endChart a) (limitGlobalBilinK cov ξ_core ξ_end) y = limitEndBilinK E ξ_end a y := by
      intro a y hy; rw [hg_form]
      exact chartBilin3_limitGlobalBilin_end cov D_seq ξ_core ξ_end htend_core htend_end a hy
    have hU_end_open := isOpen_strictEndSet3 E
    refine satisfiesVacuumConstraints_of_chart_jet_tendsto
      (fun n => (D_seq n).toVacuumInitialData) g_lim (limitGlobalBilinK cov ξ_core ξ_end) hK_smooth fun s => ?_
    rcases coverPoint3 cov s with ⟨j, hs_src, hs_ball⟩ | ⟨a, hs_src, hs_gt⟩
    · have hy_U : cov.c j s ∈ coreOpenBall3 cov j := by
        change cov.c j s ∈ Metric.ball (cov.y j) (2 * cov.r j)
        rw [Metric.mem_ball] at hs_ball ⊢; linarith [cov.hr j]
      have hy_K : cov.c j s ∈ coreBallSet3 cov j := Metric.ball_subset_closedBall hy_U
      refine ⟨cov.c j, cov.hc j, hs_src, fun m _ => ?_, fun m _ => ?_⟩
      · have hev : Filter.EventuallyEq (𝓝 (cov.c j s))
            (chartBilin3 (cov.c j) g_lim.form) (limitCoreBilinG cov ξ_core j) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_U) fun z hz =>
            (hchart_core_eq j z (Metric.ball_subset_closedBall hz)).1
        have hiter_lim : iteratedFDeriv ℝ m (chartBilin3 (cov.c j) g_lim.form) (cov.c j s) =
            (ξ_core j m ⟨cov.c j s, hy_K⟩).1 := by
          obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev
          rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
            iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m,
            iteratedFDerivWithin_of_isOpen m hW_open hW_x,
            (hcore_lim j).1.2 m (cov.c j s) hy_U]
          simp [limitCoreJetG, hy_K]
        rw [hiter_lim, Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp (htend_core j m)) ε hε] with n hn
        have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨cov.c j s, hy_K⟩)
          (f := coreJetBCF cov j m (D_seq n)) (g := ξ_core j m)
        rw [Prod.dist_eq, max_le_iff, coreJetBCF_fst] at hle
        exact lt_of_le_of_lt hle.1 hn
      · have hev : Filter.EventuallyEq (𝓝 (cov.c j s))
            (chartBilin3 (cov.c j) (limitGlobalBilinK cov ξ_core ξ_end)) (limitCoreBilinK cov ξ_core j) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_U) fun z hz =>
            (hchart_core_eq j z (Metric.ball_subset_closedBall hz)).2
        have hiter_lim : iteratedFDeriv ℝ m (chartBilin3 (cov.c j) (limitGlobalBilinK cov ξ_core ξ_end)) (cov.c j s) =
            (ξ_core j m ⟨cov.c j s, hy_K⟩).2 := by
          obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev
          rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
            iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m,
            iteratedFDerivWithin_of_isOpen m hW_open hW_x,
            (hcore_lim j).2.2 m (cov.c j s) hy_U]
          simp [limitCoreJetK, hy_K]
        rw [hiter_lim, Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp (htend_core j m)) ε hε] with n hn
        have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨cov.c j s, hy_K⟩)
          (f := coreJetBCF cov j m (D_seq n)) (g := ξ_core j m)
        rw [Prod.dist_eq, max_le_iff, coreJetBCF_snd] at hle
        exact lt_of_le_of_lt hle.2 hn
    · have hy_U : E.endChart a s ∈ strictEndSet3 E := hs_gt
      have hy_dom : E.endChart a s ∈ endDomainSet3 E := strictEndSet3_subset_endDomainSet3 E hy_U
      refine ⟨E.endChart a, E.endChart_mem a, hs_src, fun m _ => ?_, fun m _ => ?_⟩
      · have hev : Filter.EventuallyEq (𝓝 (E.endChart a s))
            (fun z => chartBilin3 (E.endChart a) g_lim.form z - euclidBilin3) (limitEndBilinDG E ξ_end a) :=
          Filter.eventually_of_mem (hU_end_open.mem_nhds hy_U) fun z hz => by
            dsimp only
            rw [(hchart_end_eq a z (strictEndSet3_subset_endDomainSet3 E hz)).1]; simp [limitEndBilinG]
        have hiter_dg : iteratedFDeriv ℝ m
            (fun z => chartBilin3 (E.endChart a) g_lim.form z - euclidBilin3) (E.endChart a s) =
            (‖E.endChart a s‖ ^ (m + 1))⁻¹ • (ξ_end a m ⟨E.endChart a s, hy_dom⟩).1 := by
          obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev
          rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
            iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m,
            iteratedFDerivWithin_of_isOpen m hW_open hW_x,
            (hend_lim a).1.2 m (E.endChart a s) hy_U]
          simp [limitEndJetDG, hy_dom]
        have hpow_pos : 0 < ‖E.endChart a s‖ ^ (m + 1) :=
          pow_pos (by linarith [E.hR₀_pos]) (m + 1)
        have hdg_tend : Tendsto
            (fun n => iteratedFDeriv ℝ m
              (fun z => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form z - euclidBilin3)
              (E.endChart a s))
            atTop
            (𝓝 (iteratedFDeriv ℝ m
              (fun z => chartBilin3 (E.endChart a) g_lim.form z - euclidBilin3)
              (E.endChart a s))) := by
          rw [hiter_dg, Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [(Metric.tendsto_nhds.mp (htend_end a m))
            (‖E.endChart a s‖ ^ (m + 1) * ε) (mul_pos hpow_pos hε)] with n hn
          have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨E.endChart a s, hy_dom⟩)
            (f := endJetBCF E a m (D_seq n)) (g := ξ_end a m)
          rw [Prod.dist_eq, max_le_iff] at hle
          have h1 := hle.1
          rw [endJetBCF_fst] at h1
          simp only [dist_eq_norm] at h1
          rw [dist_eq_norm]
          have hscale := norm_mul_sub_inv_smul_jet hpow_pos
            (iteratedFDeriv ℝ m
              (fun z => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form z - euclidBilin3)
              (E.endChart a s))
            (ξ_end a m ⟨E.endChart a s, hy_dom⟩).1
          exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (hscale.trans_le h1) hn) hpow_pos.le
        have hnhds_t : (E.endChart a).target ∈ 𝓝 (E.endChart a s) :=
          (E.endChart a).open_target.mem_nhds (endDomainSet3_subset_target E a hy_dom)
        have hadd_const : ∀ (g' : PseudoRiemannianMetric I₃ S),
            ContDiffOn ℝ ∞ (chartBilin3 (E.endChart a) g'.form) (E.endChart a).target →
            iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) g'.form) (E.endChart a s) =
              iteratedFDeriv ℝ m (fun z => chartBilin3 (E.endChart a) g'.form z - euclidBilin3)
                (E.endChart a s) +
              iteratedFDeriv ℝ m (fun _ : Vec3 => euclidBilin3) (E.endChart a s) := by
          intro g' hg'_sm
          have h1 := (((hg'_sm.sub (contDiffOn_const (c := euclidBilin3))).contDiffAt hnhds_t).of_le
            (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞))
          have h2 : ContDiffAt ℝ m (fun _ : Vec3 => euclidBilin3) (E.endChart a s) :=
            contDiffAt_const
          have heq : chartBilin3 (E.endChart a) g'.form =
              (fun z => chartBilin3 (E.endChart a) g'.form z - euclidBilin3) +
              (fun _ => euclidBilin3) := by
            funext z; simp
          conv_lhs => rw [heq]
          exact iteratedFDeriv_add_apply h1 h2
        have hg_lim_sm : ContDiffOn ℝ ∞ (chartBilin3 (E.endChart a) g_lim.form) (E.endChart a).target :=
          (AtlasChart.metricInChart_smooth g_lim (E.endChart a) (E.endChart_mem a)).congr fun _ hy =>
            chartBilin3_eq_metricInChart g_lim (E.endChart a) (E.endChart_mem a) hy
        rw [hadd_const g_lim hg_lim_sm]
        exact (hdg_tend.add (tendsto_const_nhds
          (x := iteratedFDeriv ℝ m (fun _ : Vec3 => euclidBilin3) (E.endChart a s)))).congr
          fun n => (hadd_const (D_seq n).toVacuumInitialData.metric
            (contDiffOn_chartBilin3_metric (D_seq n).toVacuumInitialData
              (E.endChart a) (E.endChart_mem a))).symm
      · have hev : Filter.EventuallyEq (𝓝 (E.endChart a s))
            (chartBilin3 (E.endChart a) (limitGlobalBilinK cov ξ_core ξ_end)) (limitEndBilinK E ξ_end a) :=
          Filter.eventually_of_mem (hU_end_open.mem_nhds hy_U) fun z hz =>
            (hchart_end_eq a z (strictEndSet3_subset_endDomainSet3 E hz)).2
        have hiter_k : iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) (limitGlobalBilinK cov ξ_core ξ_end))
            (E.endChart a s) =
            (‖E.endChart a s‖ ^ (m + 2))⁻¹ • (ξ_end a m ⟨E.endChart a s, hy_dom⟩).2 := by
          obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev
          rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
            iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m,
            iteratedFDerivWithin_of_isOpen m hW_open hW_x,
            (hend_lim a).2.2 m (E.endChart a s) hy_U]
          simp [limitEndJetK, hy_dom]
        have hpow_pos : 0 < ‖E.endChart a s‖ ^ (m + 2) :=
          pow_pos (by linarith [E.hR₀_pos]) (m + 2)
        rw [hiter_k, Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp (htend_end a m))
          (‖E.endChart a s‖ ^ (m + 2) * ε) (mul_pos hpow_pos hε)] with n hn
        have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨E.endChart a s, hy_dom⟩)
          (f := endJetBCF E a m (D_seq n)) (g := ξ_end a m)
        rw [Prod.dist_eq, max_le_iff] at hle
        have h2 := hle.2
        rw [endJetBCF_snd] at h2
        simp only [dist_eq_norm] at h2
        rw [dist_eq_norm]
        have hscale := norm_mul_sub_inv_smul_jet hpow_pos
          (iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.second)
            (E.endChart a s))
          (ξ_end a m ⟨E.endChart a s, hy_dom⟩).2
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (hscale.trans_le h2) hn) hpow_pos.le

private lemma limitVacuumInitialData_match_jets
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (ξ_core : CoreJetLimit3 cov) (ξ_end : EndJetLimit3 E)
    (htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)))
    (htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)))
    (D_init_lim : VacuumInitialData Vec3 S)
    (hform_eq : D_init_lim.metric.form = limitGlobalBilinG cov ξ_core ξ_end)
    (hsec_eq : D_init_lim.second = limitGlobalBilinK cov ξ_core ξ_end) :
    (∀ (j : Fin cov.L) (m : ℕ) (x : coreBallSet3 cov j),
      (iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D_init_lim.metric.form) x.1,
       iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D_init_lim.second) x.1) =
        ξ_core j m x) ∧
    (∀ (a : Fin E.numEnds) (m : ℕ) (x : endDomainSet3 E),
      (‖(x : Vec3)‖ ^ (m + 1) •
        iteratedFDeriv ℝ m
          (fun y => chartBilin3 (E.endChart a) D_init_lim.metric.form y - euclidBilin3) x.1,
       ‖(x : Vec3)‖ ^ (m + 2) •
        iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) D_init_lim.second) x.1) =
        ξ_end a m x) := by
  classical
  have hcore_lim := limitCoreBilin_smooth_and_jets cov D_seq ξ_core htend_core
  have hend_lim := limitEndBilin_smooth_and_jets E D_seq ξ_end htend_end
  have hchart_core_eq : ∀ (j : Fin cov.L), ∀ y ∈ coreBallSet3 cov j,
      chartBilin3 (cov.c j) D_init_lim.metric.form y = limitCoreBilinG cov ξ_core j y ∧
      chartBilin3 (cov.c j) D_init_lim.second y = limitCoreBilinK cov ξ_core j y := by
    intro j y hyK
    rw [hform_eq, hsec_eq]
    exact chartBilin3_limitGlobalBilin_core cov D_seq ξ_core ξ_end htend_core htend_end j hyK
  have hchart_end_eq : ∀ (a : Fin E.numEnds), ∀ y ∈ endDomainSet3 E,
      chartBilin3 (E.endChart a) D_init_lim.metric.form y = limitEndBilinG E ξ_end a y ∧
      chartBilin3 (E.endChart a) D_init_lim.second y = limitEndBilinK E ξ_end a y := by
    intro a y hy
    rw [hform_eq, hsec_eq]
    exact chartBilin3_limitGlobalBilin_end cov D_seq ξ_core ξ_end htend_core htend_end a hy
  have hU_end_open := isOpen_strictEndSet3 E
  constructor
  · intro j m
    have hopen : IsOpen (cov.c j).target := (cov.c j).open_target
    have hsub : coreBallSet3 cov j ⊆ (cov.c j).target := cov.hball_sub j
    have hcg : ContinuousOn
        (fun y => iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D_init_lim.metric.form) y)
        (coreBallSet3 cov j) :=
      (((contDiffOn_chartBilin3_metric D_init_lim (cov.c j) (cov.hc j)).of_le
        (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
        le_rfl hopen.uniqueDiffOn).mono hsub |>.congr fun y hy =>
          (iteratedFDerivWithin_of_isOpen m hopen (hsub hy)).symm
    have hck : ContinuousOn
        (fun y => iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D_init_lim.second) y)
        (coreBallSet3 cov j) :=
      (((contDiffOn_chartBilin3_second D_init_lim (cov.c j) (cov.hc j)).of_le
        (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
        le_rfl hopen.uniqueDiffOn).mono hsub |>.congr fun y hy =>
          (iteratedFDerivWithin_of_isOpen m hopen (hsub hy)).symm
    let lhs : coreBallSet3 cov j → Jet3 m × Jet3 m := fun x =>
      (iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D_init_lim.metric.form) x.1,
       iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D_init_lim.second) x.1)
    have hlhs_cont : Continuous lhs :=
      (ContinuousOn.comp_continuous hcg continuous_subtype_val fun x => x.2).prodMk
        (ContinuousOn.comp_continuous hck continuous_subtype_val fun x => x.2)
    have hrhs_cont : Continuous (fun x : coreBallSet3 cov j => ξ_core j m x) :=
      (ξ_core j m).continuous
    let S_open : Set (coreBallSet3 cov j) := {x | x.1 ∈ coreOpenBall3 cov j}
    have hS_dense : Dense S_open := by
      intro x
      rw [mem_closure_iff_seq_limit]
      have hr_pos := cov.hr j
      have hx_le : ‖x.1 - cov.y j‖ ≤ 2 * cov.r j := by
        have hmem : x.1 ∈ Metric.closedBall (cov.y j) (2 * cov.r j) := x.2
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        exact hmem
      let seq : ℕ → coreBallSet3 cov j := fun k =>
        ⟨cov.y j + ((k : ℝ) / ((k : ℝ) + 1)) • (x.1 - cov.y j), by
          show cov.y j + ((k : ℝ) / ((k : ℝ) + 1)) • (x.1 - cov.y j) ∈
            Metric.closedBall (cov.y j) (2 * cov.r j)
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs]
          have hfrac_nn : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
          have hfrac_le : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          rw [abs_of_nonneg hfrac_nn]
          calc ((k : ℝ) / ((k : ℝ) + 1)) * ‖x.1 - cov.y j‖
              ≤ 1 * (2 * cov.r j) := mul_le_mul hfrac_le hx_le (norm_nonneg _) zero_le_one
            _ = 2 * cov.r j := one_mul _⟩
      refine ⟨seq, fun k => ?_, ?_⟩
      · show (seq k).1 ∈ Metric.ball (cov.y j) (2 * cov.r j)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hfrac_nn : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
        have hfrac_lt : (k : ℝ) / ((k : ℝ) + 1) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        rw [abs_of_nonneg hfrac_nn]
        by_cases h0 : ‖x.1 - cov.y j‖ = 0
        · rw [h0, mul_zero]; linarith
        · have hpos : 0 < ‖x.1 - cov.y j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          calc ((k : ℝ) / ((k : ℝ) + 1)) * ‖x.1 - cov.y j‖
              < 1 * ‖x.1 - cov.y j‖ := mul_lt_mul_of_pos_right hfrac_lt hpos
            _ ≤ 2 * cov.r j := by linarith
      · have hfrac_t : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
          have heq : (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) =
              fun k : ℕ => 1 - 1 / ((k : ℝ) + 1) := by
            funext k; have hne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
          rw [heq]
          simpa using tendsto_const_nhds.sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hlim : Tendsto (fun k : ℕ => (seq k).1) atTop (𝓝 x.1) := by
          have h1 : Tendsto (fun k : ℕ => cov.y j + ((k : ℝ) / ((k : ℝ) + 1)) • (x.1 - cov.y j))
              atTop (𝓝 (cov.y j + (1 : ℝ) • (x.1 - cov.y j))) :=
            (tendsto_const_nhds (x := cov.y j)).add (hfrac_t.smul_const (x.1 - cov.y j))
          have h2 : cov.y j + (1 : ℝ) • (x.1 - cov.y j) = x.1 := by rw [one_smul, add_sub_cancel]
          rwa [h2] at h1
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with k hk
        exact hk
    have heq_on : ∀ x ∈ S_open, lhs x = ξ_core j m x := by
      intro x hxU
      dsimp [lhs]
      have hev_g : Filter.EventuallyEq (𝓝 x.1)
          (chartBilin3 (cov.c j) D_init_lim.metric.form) (limitCoreBilinG cov ξ_core j) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxU) fun z hz =>
          (hchart_core_eq j z (Metric.ball_subset_closedBall hz)).1
      have hev_k : Filter.EventuallyEq (𝓝 x.1)
          (chartBilin3 (cov.c j) D_init_lim.second) (limitCoreBilinK cov ξ_core j) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxU) fun z hz =>
          (hchart_core_eq j z (Metric.ball_subset_closedBall hz)).2
      have hg_m : iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D_init_lim.metric.form) x.1 =
          (ξ_core j m x).1 := by
        obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev_g
        rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m,
          iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          (hcore_lim j).1.2 m x.1 hxU]
        simp [limitCoreJetG, x.2]
      have hk_m : iteratedFDeriv ℝ m (chartBilin3 (cov.c j) D_init_lim.second) x.1 =
          (ξ_core j m x).2 := by
        obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev_k
        rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m,
          iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          (hcore_lim j).2.2 m x.1 hxU]
        simp [limitCoreJetK, x.2]
      exact Prod.ext hg_m hk_m
    have hcl : IsClosed {x | lhs x = ξ_core j m x} := isClosed_eq hlhs_cont hrhs_cont
    have huniv : closure S_open ⊆ {x | lhs x = ξ_core j m x} := hcl.closure_subset_iff.mpr heq_on
    exact fun x => huniv (hS_dense x)
  · intro a m
    have hopen : IsOpen (E.endChart a).target := (E.endChart a).open_target
    have hsub : endDomainSet3 E ⊆ (E.endChart a).target := endDomainSet3_subset_target E a
    have hg_diff_sm : ContDiffOn ℝ ∞
        (fun y => chartBilin3 (E.endChart a) D_init_lim.metric.form y - euclidBilin3)
        (E.endChart a).target :=
      (contDiffOn_chartBilin3_metric D_init_lim (E.endChart a) (E.endChart_mem a)).sub
        (contDiffOn_const (c := euclidBilin3))
    have hcg : ContinuousOn
        (fun y => iteratedFDeriv ℝ m
          (fun z => chartBilin3 (E.endChart a) D_init_lim.metric.form z - euclidBilin3) y)
        (endDomainSet3 E) :=
      ((hg_diff_sm.of_le (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
        le_rfl hopen.uniqueDiffOn).mono hsub |>.congr fun y hy =>
          (iteratedFDerivWithin_of_isOpen m hopen (hsub hy)).symm
    have hck : ContinuousOn
        (fun y => iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) D_init_lim.second) y)
        (endDomainSet3 E) :=
      (((contDiffOn_chartBilin3_second D_init_lim (E.endChart a) (E.endChart_mem a)).of_le
        (by simp : (↑(m : ℕ∞) : ℕ∞ω) ≤ ∞)).continuousOn_iteratedFDerivWithin
        le_rfl hopen.uniqueDiffOn).mono hsub |>.congr fun y hy =>
          (iteratedFDerivWithin_of_isOpen m hopen (hsub hy)).symm
    let lhs : endDomainSet3 E → Jet3 m × Jet3 m := fun x =>
      (‖(x : Vec3)‖ ^ (m + 1) •
        iteratedFDeriv ℝ m
          (fun y => chartBilin3 (E.endChart a) D_init_lim.metric.form y - euclidBilin3) x.1,
       ‖(x : Vec3)‖ ^ (m + 2) •
        iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) D_init_lim.second) x.1)
    have hlhs_cont : Continuous lhs :=
      (((continuous_norm.comp continuous_subtype_val).pow (m + 1)).smul
        (ContinuousOn.comp_continuous hcg continuous_subtype_val fun x => x.2)).prodMk
      (((continuous_norm.comp continuous_subtype_val).pow (m + 2)).smul
        (ContinuousOn.comp_continuous hck continuous_subtype_val fun x => x.2))
    have hrhs_cont : Continuous (fun x : endDomainSet3 E => ξ_end a m x) :=
      (ξ_end a m).continuous
    let S_open : Set (endDomainSet3 E) := {x | x.1 ∈ strictEndSet3 E}
    have hS_dense : Dense S_open := by
      intro x
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨z, hz_cl, hz_dist⟩ := Metric.mem_closure_iff.mp
        (closure_strictEnd_eq_endDomainSet3 E x.2) ε hε
      exact ⟨⟨z, strictEndSet3_subset_endDomainSet3 E hz_cl⟩, hz_cl, hz_dist⟩
    have heq_on : ∀ x ∈ S_open, lhs x = ξ_end a m x := by
      intro x hxU
      dsimp [lhs]
      have hpow1_pos : 0 < ‖(x : Vec3)‖ ^ (m + 1) :=
        pow_pos (by change E.R₀ + 1 < ‖(x : Vec3)‖ at hxU; linarith [E.hR₀_pos]) (m + 1)
      have hpow2_pos : 0 < ‖(x : Vec3)‖ ^ (m + 2) :=
        pow_pos (by change E.R₀ + 1 < ‖(x : Vec3)‖ at hxU; linarith [E.hR₀_pos]) (m + 2)
      have hev_dg : Filter.EventuallyEq (𝓝 x.1)
          (fun z => chartBilin3 (E.endChart a) D_init_lim.metric.form z - euclidBilin3)
          (limitEndBilinDG E ξ_end a) :=
        Filter.eventually_of_mem (hU_end_open.mem_nhds hxU) fun z hz => by
          dsimp only
          rw [(hchart_end_eq a z (strictEndSet3_subset_endDomainSet3 E hz)).1]
          simp [limitEndBilinG]
      have hev_k : Filter.EventuallyEq (𝓝 x.1)
          (chartBilin3 (E.endChart a) D_init_lim.second) (limitEndBilinK E ξ_end a) :=
        Filter.eventually_of_mem (hU_end_open.mem_nhds hxU) fun z hz =>
          (hchart_end_eq a z (strictEndSet3_subset_endDomainSet3 E hz)).2
      have hdg_m : ‖(x : Vec3)‖ ^ (m + 1) • iteratedFDeriv ℝ m
          (fun z => chartBilin3 (E.endChart a) D_init_lim.metric.form z - euclidBilin3) x.1 =
          (ξ_end a m x).1 := by
        obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev_dg
        rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m,
          iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          (hend_lim a).1.2 m x.1 hxU]
        simp only [limitEndJetDG, x.2, ↓reduceDIte]
        exact smul_inv_smul₀ hpow1_pos.ne' _
      have hk_m : ‖(x : Vec3)‖ ^ (m + 2) • iteratedFDeriv ℝ m
          (chartBilin3 (E.endChart a) D_init_lim.second) x.1 =
          (ξ_end a m x).2 := by
        obtain ⟨W, hW_mem, hW_open, hW_x⟩ := mem_nhds_iff.mp hev_k
        rw [← iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          iteratedFDerivWithin_congr (fun z hz => hW_mem hz) hW_x m,
          iteratedFDerivWithin_of_isOpen m hW_open hW_x,
          (hend_lim a).2.2 m x.1 hxU]
        simp only [limitEndJetK, x.2, ↓reduceDIte]
        exact smul_inv_smul₀ hpow2_pos.ne' _
      exact Prod.ext hdg_m hk_m
    have hcl : IsClosed {x | lhs x = ξ_end a m x} := isClosed_eq hlhs_cont hrhs_cont
    have huniv : closure S_open ⊆ {x | lhs x = ξ_end a m x} := hcl.closure_subset_iff.mpr heq_on
    exact fun x => huniv (hS_dense x)

private lemma rayleigh_inv_eq_of_jet0_tendsto
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E)
    (D_seq : ℕ → AsymptoticallyFlatVacuumData3 E)
    (D_lim : AsymptoticallyFlatVacuumData3 E)
    (ξ_rcore : Fin cov.L → ℝ) (ξ_rend : Fin E.numEnds → ℕ → ℝ)
    (hc0 : ∀ j : Fin cov.L,
      Tendsto (fun n => coreJetBCF cov j 0 (D_seq n)) atTop (𝓝 (coreJetBCF cov j 0 D_lim)))
    (he0 : ∀ a : Fin E.numEnds,
      Tendsto (fun n => endJetBCF E a 0 (D_seq n)) atTop (𝓝 (endJetBCF E a 0 D_lim)))
    (htend_rcore : ∀ j : Fin cov.L,
      Tendsto (fun n => (coreRayleighMin3 cov j (D_seq n))⁻¹) atTop (𝓝 (ξ_rcore j)))
    (htend_rend : ∀ (a : Fin E.numEnds) (N : ℕ),
      Tendsto (fun n => (endRayleighMin3 E a N (D_seq n))⁻¹) atTop (𝓝 (ξ_rend a N))) :
    (fun j => (coreRayleighMin3 cov j D_lim)⁻¹) = ξ_rcore ∧
    (fun a N => (endRayleighMin3 E a N D_lim)⁻¹) = ξ_rend := by
  constructor
  · funext j
    have ht_lim : Tendsto (fun n => (coreRayleighMin3 cov j (D_seq n))⁻¹)
        atTop (𝓝 ((coreRayleighMin3 cov j D_lim)⁻¹)) := by
      refine Tendsto.inv₀ ?_
        (compactRayleighMin3_spec D_lim.toVacuumInitialData (cov.hc j)
          (isCompact_coreBallSet3 cov j) (nonempty_coreBallSet3 cov j) (cov.hball_sub j)).1.ne'
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp (hc0 j)) ε hε] with n hn
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (compactRayleighMin3_abs_sub_le (isCompact_coreBallSet3 cov j)
        (nonempty_coreBallSet3 cov j)
        ((contDiffOn_chartBilin3_metric (D_seq n).toVacuumInitialData (cov.c j) (cov.hc j)).continuousOn.mono (cov.hball_sub j))
        ((contDiffOn_chartBilin3_metric D_lim.toVacuumInitialData (cov.c j) (cov.hc j)).continuousOn.mono (cov.hball_sub j))
        dist_nonneg fun x hx => ?_) hn
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨x, hx⟩)
        (f := coreJetBCF cov j 0 (D_seq n)) (g := coreJetBCF cov j 0 D_lim)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h_1 := hle.1
      rw [coreJetBCF_fst, coreJetBCF_fst, dist_eq_norm] at h_1
      have hnhds := (cov.c j).open_target.mem_nhds (cov.hball_sub j hx)
      have hg1 := ((contDiffOn_chartBilin3_metric (D_seq n).toVacuumInitialData (cov.c j) (cov.hc j)).contDiffAt hnhds).of_le (by simp : (↑(0 : ℕ∞) : ℕ∞ω) ≤ ∞)
      have hg2 := ((contDiffOn_chartBilin3_metric D_lim.toVacuumInitialData (cov.c j) (cov.hc j)).contDiffAt hnhds).of_le (by simp : (↑(0 : ℕ∞) : ℕ∞ω) ≤ ∞)
      rw [← iteratedFDeriv_sub_apply hg1 hg2, norm_iteratedFDeriv_zero] at h_1
      exact h_1
    exact tendsto_nhds_unique ht_lim (htend_rcore j)
  · funext a N
    have hann_sub : endAnnulusSet3 E N ⊆ (E.endChart a).target := fun x hx =>
      endDomainSet3_subset_target E a hx.1
    have ht_lim : Tendsto (fun n => (endRayleighMin3 E a N (D_seq n))⁻¹)
        atTop (𝓝 ((endRayleighMin3 E a N D_lim)⁻¹)) := by
      refine Tendsto.inv₀ ?_
        (compactRayleighMin3_spec D_lim.toVacuumInitialData (E.endChart_mem a)
          (isCompact_endAnnulusSet3 E N) (nonempty_endAnnulusSet3 E N) hann_sub).1.ne'
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hRpos : 0 < E.R₀ + 1 := by linarith [E.hR₀_pos]
      filter_upwards [(Metric.tendsto_nhds.mp (he0 a)) ((E.R₀ + 1) * ε) (mul_pos hRpos hε)] with n hn
      rw [Real.dist_eq]
      have hM : 0 ≤ dist (endJetBCF E a 0 (D_seq n)) (endJetBCF E a 0 D_lim) / (E.R₀ + 1) :=
        div_nonneg dist_nonneg hRpos.le
      refine lt_of_le_of_lt (compactRayleighMin3_abs_sub_le (isCompact_endAnnulusSet3 E N)
        (nonempty_endAnnulusSet3 E N)
        ((contDiffOn_chartBilin3_metric (D_seq n).toVacuumInitialData (E.endChart a) (E.endChart_mem a)).continuousOn.mono hann_sub)
        ((contDiffOn_chartBilin3_metric D_lim.toVacuumInitialData (E.endChart a) (E.endChart_mem a)).continuousOn.mono hann_sub)
        hM fun x hx => ?_) ((div_lt_iff₀ hRpos).mpr (by linarith))
      have hx_dom : x ∈ endDomainSet3 E := hx.1
      have hle := BoundedContinuousFunction.dist_coe_le_dist (x := ⟨x, hx_dom⟩)
        (f := endJetBCF E a 0 (D_seq n)) (g := endJetBCF E a 0 D_lim)
      rw [Prod.dist_eq, max_le_iff] at hle
      have h_1 := hle.1
      rw [endJetBCF_fst, endJetBCF_fst, dist_eq_norm] at h_1
      simp only [zero_add, pow_one] at h_1
      have hsmul : ‖x‖ • iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form y - euclidBilin3) x -
        ‖x‖ • iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) D_lim.toVacuumInitialData.metric.form y - euclidBilin3) x =
        ‖x‖ • (iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form y - euclidBilin3) x -
        iteratedFDeriv ℝ 0
          (fun y => chartBilin3 (E.endChart a) D_lim.toVacuumInitialData.metric.form y - euclidBilin3) x) :=
        (smul_sub _ _ _).symm
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_norm] at h_1
      have hnhds := (E.endChart a).open_target.mem_nhds (hann_sub hx)
      have hg1 := (((contDiffOn_chartBilin3_metric (D_seq n).toVacuumInitialData (E.endChart a) (E.endChart_mem a)).sub (contDiffOn_const (c := euclidBilin3))).contDiffAt hnhds).of_le (by simp : (↑(0 : ℕ∞) : ℕ∞ω) ≤ ∞)
      have hg2 := (((contDiffOn_chartBilin3_metric D_lim.toVacuumInitialData (E.endChart a) (E.endChart_mem a)).sub (contDiffOn_const (c := euclidBilin3))).contDiffAt hnhds).of_le (by simp : (↑(0 : ℕ∞) : ℕ∞ω) ≤ ∞)
      rw [← iteratedFDeriv_sub_apply hg1 hg2, norm_iteratedFDeriv_zero] at h_1
      change ‖x‖ * ‖(chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form x - euclidBilin3) -
        (chartBilin3 (E.endChart a) D_lim.toVacuumInitialData.metric.form x - euclidBilin3)‖ ≤ _ at h_1
      have hcancel : (chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form x - euclidBilin3) -
          (chartBilin3 (E.endChart a) D_lim.toVacuumInitialData.metric.form x - euclidBilin3) =
        chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form x -
          chartBilin3 (E.endChart a) D_lim.toVacuumInitialData.metric.form x := by abel
      rw [hcancel] at h_1
      rw [le_div_iff₀ hRpos]
      calc ‖chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form x -
              chartBilin3 (E.endChart a) D_lim.toVacuumInitialData.metric.form x‖ * (E.R₀ + 1)
          ≤ ‖chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form x -
              chartBilin3 (E.endChart a) D_lim.toVacuumInitialData.metric.form x‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _)
        _ = ‖x‖ * ‖chartBilin3 (E.endChart a) (D_seq n).toVacuumInitialData.metric.form x -
              chartBilin3 (E.endChart a) D_lim.toVacuumInitialData.metric.form x‖ := mul_comm _ _
        _ ≤ dist (endJetBCF E a 0 (D_seq n)) (endJetBCF E a 0 D_lim) := h_1
    exact tendsto_nhds_unique ht_lim (htend_rend a N)

/-- Sequential (hence topological) closedness of `Set.range (jetEmbed3 cov)` in `AmbientJetSpace3 cov`. -/
lemma isClosed_range_jetEmbed3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) :
    IsClosed (Set.range (jetEmbed3 cov)) := by
  obtain ⟨m_amb, hm_amb_eq, _⟩ := (instIsCompletelyMetrizableSpaceAmbientJetSpace3 cov).complete
  have hseq_amb : SequentialSpace (AmbientJetSpace3 cov) := by
    let _ : MetricSpace (AmbientJetSpace3 cov) := m_amb
    have h1 : @SequentialSpace (AmbientJetSpace3 cov) m_amb.toUniformSpace.toTopologicalSpace :=
      inferInstance
    rwa [hm_amb_eq] at h1
  have _ : SequentialSpace (AmbientJetSpace3 cov) := hseq_amb
  apply IsSeqClosed.isClosed
  rintro φ ξ hφ_mem hφ_tend
  classical
  choose D_seq hD_seq using hφ_mem
  have htend : Tendsto (fun n => jetEmbed3 cov (D_seq n)) atTop (𝓝 ξ) := by
    simpa only [hD_seq] using hφ_tend
  rcases ξ with ⟨ξ_core, ξ_end, ξ_rcore, ξ_rend⟩
  have htend_1 := Filter.Tendsto.fst_nhds htend
  have htend_2 := Filter.Tendsto.fst_nhds (Filter.Tendsto.snd_nhds htend)
  have htend_3 := Filter.Tendsto.fst_nhds (Filter.Tendsto.snd_nhds (Filter.Tendsto.snd_nhds htend))
  have htend_4 := Filter.Tendsto.snd_nhds (Filter.Tendsto.snd_nhds (Filter.Tendsto.snd_nhds htend))
  have htend_core : ∀ (j : Fin cov.L) (m : ℕ),
      Tendsto (fun n => coreJetBCF cov j m (D_seq n)) atTop (𝓝 (ξ_core j m)) := fun j m =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend_1 j) m
  have htend_end : ∀ (a : Fin E.numEnds) (m : ℕ),
      Tendsto (fun n => endJetBCF E a m (D_seq n)) atTop (𝓝 (ξ_end a m)) := fun a m =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend_2 a) m
  have htend_rcore : ∀ j : Fin cov.L,
      Tendsto (fun n => (coreRayleighMin3 cov j (D_seq n))⁻¹) atTop (𝓝 (ξ_rcore j)) := fun j =>
    tendsto_pi_nhds.mp htend_3 j
  have htend_rend : ∀ (a : Fin E.numEnds) (N : ℕ),
      Tendsto (fun n => (endRayleighMin3 E a N (D_seq n))⁻¹) atTop (𝓝 (ξ_rend a N)) := fun a N =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend_4 a) N
  obtain ⟨D_init_lim, hform_eq, hsec_eq⟩ := exists_limit_vacuumInitialData3 cov D_seq
    ξ_core ξ_end ξ_rcore ξ_rend htend_core htend_end htend_rcore htend_rend
  obtain ⟨hjet_core_all, hjet_end_all⟩ := limitVacuumInitialData_match_jets cov D_seq
    ξ_core ξ_end htend_core htend_end D_init_lim hform_eq hsec_eq
  have hend_decay_lim : ∀ (a : Fin E.numEnds) (m : ℕ),
      ∃ C_m : ℝ, 0 ≤ C_m ∧
        ∀ x : Vec3, E.R₀ + 1 ≤ ‖x‖ →
          ‖x‖ ^ (m + 1) *
            ‖iteratedFDeriv ℝ m
              (fun y => chartBilin3 (E.endChart a) D_init_lim.metric.form y - euclidBilin3) x‖ ≤ C_m ∧
          ‖x‖ ^ (m + 2) *
            ‖iteratedFDeriv ℝ m (chartBilin3 (E.endChart a) D_init_lim.second) x‖ ≤ C_m := by
    intro a m
    obtain ⟨x₀, hx₀⟩ := nonempty_endAnnulusSet3 E 0
    have hnorm_nn : 0 ≤ ‖ξ_end a m‖ :=
      (norm_nonneg ((ξ_end a m) ⟨x₀, hx₀.1⟩)).trans
        (BoundedContinuousFunction.norm_coe_le_norm (ξ_end a m) ⟨x₀, hx₀.1⟩)
    refine ⟨‖ξ_end a m‖, hnorm_nn, fun x hx => ?_⟩
    have hx_dom : x ∈ endDomainSet3 E := hx
    have hle := BoundedContinuousFunction.norm_coe_le_norm (ξ_end a m) ⟨x, hx_dom⟩
    rw [← hjet_end_all a m ⟨x, hx_dom⟩, Prod.norm_def, max_le_iff] at hle
    simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_norm] at hle
    exact hle
  let D_lim : AsymptoticallyFlatVacuumData3 E :=
    AsymptoticallyFlatVacuumData3.ofEndDecay E D_init_lim hend_decay_lim
  refine ⟨D_lim, ?_⟩
  have h1 : (fun j m => coreJetBCF cov j m D_lim) = ξ_core := by
    funext j m
    apply BoundedContinuousFunction.ext
    intro x
    exact (Prod.ext (coreJetBCF_fst cov j m D_lim x)
      (coreJetBCF_snd cov j m D_lim x)).trans (hjet_core_all j m x)
  have h2 : (fun a m => endJetBCF E a m D_lim) = ξ_end := by
    funext a m
    apply BoundedContinuousFunction.ext
    intro x
    exact (Prod.ext (endJetBCF_fst E a m D_lim x)
      (endJetBCF_snd E a m D_lim x)).trans (hjet_end_all a m x)
  obtain ⟨h3, h4⟩ := rayleigh_inv_eq_of_jet0_tendsto cov D_seq D_lim ξ_rcore ξ_rend
    (fun j => by rw [congrFun (congrFun h1 j) 0]; exact htend_core j 0)
    (fun a => by rw [congrFun (congrFun h2 a) 0]; exact htend_end a 0)
    htend_rcore htend_rend
  dsimp [jetEmbed3]
  rw [h1, h2, h3, h4]

/-- `jetEmbed3 cov` is a closed topological embedding from
`(AsymptoticallyFlatVacuumData3 E, weightedSmoothTopology3 E)` into `AmbientJetSpace3 cov`. -/
theorem isClosedEmbedding_jetEmbed3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {E : AsymptoticallyFlatStructure3 S} (cov : CoreCover3 E) :
    letI : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
    Topology.IsClosedEmbedding (jetEmbed3 cov) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  exact
    { toIsEmbedding := ⟨isInducing_jetEmbed3 cov, jetEmbed3_injective cov⟩
      isClosed_range := isClosed_range_jetEmbed3 cov }

/-! ### 5. Complete Metrizability, Baire Space Property, and Protected Initial-Data Fibers -/

/-- **Complete Metrizability of `(AsymptoticallyFlatVacuumData3 E, weightedSmoothTopology3 E)`**:
For every smooth Hausdorff asymptotically flat 3-manifold `(S, E)`, the all-order symbol-bounded
smooth complete Einstein vacuum initial data space `AsymptoticallyFlatVacuumData3 E` equipped with
`weightedSmoothTopology3 E` is completely metrizable (without assuming separability). -/
theorem isCompletelyMetrizableSpace_weightedSmoothTopology3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) :
    letI : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
    TopologicalSpace.IsCompletelyMetrizableSpace (AsymptoticallyFlatVacuumData3 E) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  obtain ⟨cov⟩ := exists_coreCover3 E
  exact (isClosedEmbedding_jetEmbed3 cov).IsCompletelyMetrizableSpace

/-- **Baire Category Theorem for `(AsymptoticallyFlatVacuumData3 E, weightedSmoothTopology3 E)`**:
Every countable intersection of dense open subsets of `AsymptoticallyFlatVacuumData3 E` in
`weightedSmoothTopology3 E` is dense. -/
theorem baireSpace_weightedSmoothTopology3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) :
    letI : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
    BaireSpace (AsymptoticallyFlatVacuumData3 E) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  have _ := isCompletelyMetrizableSpace_weightedSmoothTopology3 E
  infer_instance


theorem self_mem_protectedFiber3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (C : Set S) (D₀ : AsymptoticallyFlatVacuumData3 E) :
    D₀ ∈ protectedFiber3 E C D₀ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Continuity of pointwise chart evaluation `D ↦ (chartBilin3 c D.metric.form y, chartBilin3 c D.second y)`
at any `y ∈ c.target` (`c ∈ maximalAtlas`) with respect to `weightedSmoothTopology3 E`. -/
lemma continuous_eval_chartBilin3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    {c : OpenPartialHomeomorph S Vec3} (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {y : Vec3} (hy : y ∈ c.target) :
    letI : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
    Continuous (fun D : AsymptoticallyFlatVacuumData3 E =>
      (chartBilin3 c D.toVacuumInitialData.metric.form y,
       chartBilin3 c D.toVacuumInitialData.second y)) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  rw [Metric.continuous_iff']
  intro D₀ ε hε
  have hopen := isOpen_coreSeminormBall3 E hc isCompact_singleton
    (Set.singleton_subset_iff.mpr hy) 0 D₀ hε
  have hmem0 : D₀ ∈ coreSeminormBall3 E c {y} 0 D₀ ε := by
    refine ⟨0, le_rfl, hε, fun x hx => ?_⟩
    rw [Set.mem_singleton_iff.mp hx]
    simp
  filter_upwards [hopen.mem_nhds hmem0] with D hD
  rcases hD with ⟨θ, _, hθε, hb⟩
  obtain ⟨hb1, hb2⟩ := hb y (Set.mem_singleton y)
  rw [norm_iteratedFDeriv_zero] at hb1 hb2
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨lt_of_le_of_lt hb1 hθε, lt_of_le_of_lt hb2 hθε⟩

/-- Every protected initial-data fiber `protectedFiber3 E C D₀` is closed in
`weightedSmoothTopology3 E`. -/
theorem isClosed_protectedFiber3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (C : Set S) (D₀ : AsymptoticallyFlatVacuumData3 E) :
    @IsClosed (AsymptoticallyFlatVacuumData3 E) (weightedSmoothTopology3 E)
      (protectedFiber3 E C D₀) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  have h_eq : protectedFiber3 E C D₀ =
      ⋂ (s : S) (_ : s ∈ C),
        {D : AsymptoticallyFlatVacuumData3 E |
          let c := chartAt Vec3 s
          (chartBilin3 c D.toVacuumInitialData.metric.form (c s),
           chartBilin3 c D.toVacuumInitialData.second (c s)) =
          (chartBilin3 c D₀.toVacuumInitialData.metric.form (c s),
           chartBilin3 c D₀.toVacuumInitialData.second (c s))} := by
    ext D
    simp only [protectedFiber3, Set.mem_iInter, Prod.mk.injEq]; dsimp
    constructor
    · rintro ⟨hg, hk⟩ s hs
      let c := chartAt Vec3 s
      have hs_c : s ∈ c.source := mem_chart_source Vec3 s
      have hsymm : c.symm (c s) = s := c.left_inv hs_c
      constructor
      · ext u v; unfold chartBilin3; dsimp; rw [hsymm, hg s hs]
      · ext u v; unfold chartBilin3; dsimp; rw [hsymm, hk s hs]
    · intro h
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · let c := chartAt Vec3 s
        exact eq_at_of_chartBilin3_eq c (IsManifold.chart_mem_maximalAtlas s)
          (mem_chart_source Vec3 s) (h s hs).1
      · let c := chartAt Vec3 s
        exact eq_at_of_chartBilin3_eq c (IsManifold.chart_mem_maximalAtlas s)
          (mem_chart_source Vec3 s) (h s hs).2
  rw [h_eq]
  refine isClosed_biInter fun s _ => ?_
  let c := chartAt Vec3 s
  exact isClosed_eq
    (continuous_eval_chartBilin3 E (IsManifold.chart_mem_maximalAtlas s)
      (c.map_source (mem_chart_source Vec3 s)))
    continuous_const

/-- Complete metrizability of every protected initial-data fiber `protectedFiber3 E C D₀`. -/
theorem isCompletelyMetrizableSpace_protectedFiber3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (C : Set S) (D₀ : AsymptoticallyFlatVacuumData3 E) :
    letI : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
    TopologicalSpace.IsCompletelyMetrizableSpace (protectedFiber3 E C D₀) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  have _ := isCompletelyMetrizableSpace_weightedSmoothTopology3 E
  exact (isClosed_protectedFiber3 E C D₀).isCompletelyMetrizableSpace

/-- **Baire Category Theorem on Protected Initial-Data Fibers**:
For every subset `C ⊆ S` and every base initial data set `D₀ : AsymptoticallyFlatVacuumData3 E`,
the closed fiber `protectedFiber3 E C D₀ = {D | D|_C = D₀|_C}` equipped with the subspace topology
of `weightedSmoothTopology3 E` is a `BaireSpace`. -/
theorem baireSpace_protectedFiber3
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (C : Set S) (D₀ : AsymptoticallyFlatVacuumData3 E) :
    letI : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
    BaireSpace (protectedFiber3 E C D₀) := by
  let _ : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
  have _ := isCompletelyMetrizableSpace_protectedFiber3 E C D₀
  infer_instance

end TruthMines.Results.CompactPastVacuumCauchyHorizon
