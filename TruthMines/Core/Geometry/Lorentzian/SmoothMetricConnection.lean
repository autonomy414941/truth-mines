module

public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Smoothness of the intrinsic Levi-Civita connection

The metric transported to a genuine chart is an invertible map to the
continuous dual. Koszul's identity and smooth inversion give smoothness
of its actual connection symbol, in arbitrary finite dimension.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle ContinuousLinearMap
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.AtlasChart
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- The true chart metric, with its two arguments transported by the
inverse chart differential. -/
def metricInChart (g : PseudoRiemannianMetric I₀ M) (c : OpenPartialHomeomorph M E) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let p := c.symm y
  let A := (mfderiv I₀ I₀ c p).inverse
  (g.form p).bilinearComp A A

/-- Smooth scalar pairing of two genuine pulled-back constant fields. -/
theorem metricField_smooth (g : PseudoRiemannianMetric I₀ M) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source) (u v : E) :
    ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ (g.pairField (field c u) (field c v)) p := by
  have h : ContMDiffAt I₀ ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (field c u q) (field c v q))) p :=
    (g.smooth_form p).clm_bundle_apply₂ (field_smooth c hc u hp) (field_smooth c hc v hp)
  exact (Bundle.contMDiffAt_section p).mp h

/-- The actual transported metric is smooth on any maximal-atlas chart. -/
theorem metricInChart_smooth (g : PseudoRiemannianMetric I₀ M)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) :
    ContDiffOn ℝ ∞ (metricInChart g c) c.target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v y hy
  exact ((metricField_smooth g c hc (c.map_target hy) u v).comp y
    (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt.contDiffWithinAt

/-- The transported metric is invertible as a map to the continuous dual. -/
theorem metricInChart_invertible (g : PseudoRiemannianMetric I₀ M)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ c.target) :
    (metricInChart g c y).IsInvertible := by
  let p := c.symm y
  obtain ⟨C,hC⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc (c.map_target hy)
  obtain ⟨L,hL⟩ := g.form_isInvertible p
  let Q := C.arrowCongr (1 : ℝ ≃L[ℝ] ℝ)
  refine ⟨C.symm.trans (L.trans Q),?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (L (C.symm u)) (C.symm v) = metricInChart g c y u v
  rw [metricInChart]
  change _ = g.form p ((mfderiv I₀ I₀ c p).inverse u) ((mfderiv I₀ I₀ c p).inverse v)
  have hC' : (C : TangentSpace I₀ p →L[ℝ] E) = mfderiv I₀ I₀ c p := hC
  have hI : (mfderiv I₀ I₀ c p).inverse = (C.symm : E →L[ℝ] TangentSpace I₀ p) := by
    rw [←hC',ContinuousLinearMap.inverse_equiv]
  rw [hI]
  exact DFunLike.congr_fun (DFunLike.congr_fun hL (C.symm u)) (C.symm v)

private def loweredChristoffel (B : E → E →L[ℝ] E →L[ℝ] ℝ) (u v y : E) : E →L[ℝ] ℝ :=
  (1/2 : ℝ) • (((fderiv ℝ B y) v) u + ((fderiv ℝ B y) u).flip v -
    (ContinuousLinearMap.apply ℝ ℝ u).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).comp (fderiv ℝ B y)))

omit [CompleteSpace E] in
private theorem loweredChristoffel_smooth {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (u v : E) :
    ContDiffOn ℝ ∞ (loweredChristoffel B u v) U := by
  apply contDiffOn_clm_apply.mpr
  intro w y hy
  have h := (hB.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞) (by simp)
  have hv (a b c : E) : ContDiffAt ℝ ∞ (fun q => fderiv ℝ B q a b c) y :=
    ((h.clm_apply (contDiffAt_const (c := a))).clm_apply (contDiffAt_const (c := b))).clm_apply
      (contDiffAt_const (c := c))
  show ContDiffWithinAt ℝ ∞ (fun q => (1/2 : ℝ) *
    ((fderiv ℝ B q v u w) + (fderiv ℝ B q u w v) - (fderiv ℝ B q w v u))) U y
  exact (contDiffAt_const.mul (((hv v u w).add (hv u w v)).sub (hv w v u))).contDiffWithinAt

/-- The ordinary chart derivative is the actual metric directional rate. -/
theorem metricRate_chart (g : PseudoRiemannianMetric I₀ M) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ c.target) (u v w : E) :
    g.metricRate (field c u) (field c v) (field c w) (c.symm y) =
      fderiv ℝ (metricInChart g c) y u v w := by
  unfold PseudoRiemannianMetric.metricRate
  rw [rate c hc (c.map_target hy)]
  change fderiv ℝ (fun z => metricInChart g c z v w) (c (c.symm y)) u = _
  rw [c.right_inv hy]
  let P := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  have hd := ((metricInChart_smooth g c hc).contDiffAt (c.open_target.mem_nhds hy)).differentiableAt (by simp)
  exact DFunLike.congr_fun (P.hasFDerivAt.comp y hd.hasFDerivAt).fderiv u

private theorem symbol_eq_raised (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hmet : g.Compatible D) (htor : D.torsion = 0) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ c.target) (u v : E) :
    connectionSymbol (Module.finBasis ℝ E) c D (c.symm y) u v =
      (metricInChart g c y).inverse (loweredChristoffel (metricInChart g c) u v y) := by
  let p := c.symm y
  let Γ := connectionSymbol (Module.finBasis ℝ E) c D p
  let B := metricInChart g c y
  have hp := c.map_target hy
  have hB := metricInChart_invertible g c hc hy
  apply hB.injective
  rw [hB.self_apply_inverse]
  have he : field c (Γ u v) p = D (field c u) p (field c v p) := by
    apply (deriv_invertible c hc hp).injective
    rw [push_field c hc _ hp]
    exact AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) c hc D hp u v
  apply ContinuousLinearMap.ext
  intro w
  change B (Γ u v) w = loweredChristoffel (metricInChart g c) u v y w
  rw [show B (Γ u v) w = g.form p (field c (Γ u v) p) (field c w p) from rfl, he]
  have h := koszul c hc g D hmet htor hp v u w
  rw [metricRate_chart g c hc hy v u w, metricRate_chart g c hc hy u w v,
    metricRate_chart g c hc hy w v u] at h
  simp only [loweredChristoffel, smul_apply, add_apply, sub_apply, comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  linarith

/-- Genuine Christoffel symbols of any metric-compatible torsion-free
connection are smooth on the full chart domain. -/
theorem metricSymbol_smooth (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hmet : g.Compatible D) (htor : D.torsion = 0) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) :
    ContDiffOn ℝ ∞ (fun y => connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)) c.target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  let B := metricInChart g c
  have hB := metricInChart_smooth g c hc
  have hL := loweredChristoffel_smooth c.open_target hB u v
  have hI : ContDiffOn ℝ ∞ (fun y => (B y).inverse) c.target := by
    intro y hy
    exact ((metricInChart_invertible g c hc hy).contDiffAt_map_inverse.comp y
      (hB.contDiffAt (c.open_target.mem_nhds hy))).contDiffWithinAt
  exact (hI.clm_apply hL).congr (fun y hy => symbol_eq_raised g D hmet htor c hc hy u v)

end TruthMines.Core.Geometry.Lorentzian.AtlasChart

namespace TruthMines.Core.Geometry.Lorentzian.AtlasConnection
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- Smooth coefficients in actual charts, representing the action on
all differentiable local tangent fields, give smooth covariant
differentiation on arbitrary open subsets. -/
theorem smooth_of_chartFormula (D : Conn)
    (Γ : OpenPartialHomeomorph M E → M → E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ c, c ∈ IsManifold.maximalAtlas I₀ ∞ M → ∀ p ∈ c.source,
      ContMDiffAt I₀ 𝓘(ℝ,E →L[ℝ] E →L[ℝ] E) ∞ (Γ c) p)
    (hEq : ∀ c, c ∈ IsManifold.maximalAtlas I₀ ∞ M → ∀ p ∈ c.source,
      ∀ Y : PseudoRiemannianMetric.TangentField I₀ M, MDiffAt (T% Y) p →
        D Y p = connectionFromCoefficients c (Γ c) Y p)
    (U : Set M) (hU : IsOpen U) : ContMDiffCovariantDerivativeOn E ∞ D.toFun U := by
  constructor
  intro Y hY p hp
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpc : p ∈ c.source := mem_chart_source E p
  have hYs := (hY p hp).contMDiffAt (hU.mem_nhds hp)
  have h := connectionFromCoefficients_smooth_at p (Γ c) (hΓ c hc p hpc) Y hYs
  have eq : (fun q => TotalSpace.mk' (E →L[ℝ] E) q (D Y q)) =ᶠ[𝓝 p]
      (fun q => TotalSpace.mk' (E →L[ℝ] E) q (connectionFromCoefficients c (Γ c) Y q)) := by
    filter_upwards [hU.mem_nhds hp,c.open_source.mem_nhds hpc] with q hqU hq
    rw [hEq c hc q hq Y (((hY q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))]
  exact (h.congr_of_eventuallyEq eq).contMDiffWithinAt

end TruthMines.Core.Geometry.Lorentzian.AtlasConnection

namespace TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- In every open set, compatibility and vanishing torsion force smooth
covariant differentiation of smooth tangent fields. -/
theorem compatible_torsionFree_smooth (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hmet : g.Compatible D) (htor : D.torsion = 0) (U : Set M) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn E ∞ D.toFun U := by
  let Γ (c : OpenPartialHomeomorph M E) := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D
  apply AtlasConnection.smooth_of_chartFormula D Γ _ _ U hU
  · intro c hc p hpc
    have h := (AtlasChart.metricSymbol_smooth g D hmet htor c hc).contDiffAt
      (c.open_target.mem_nhds (c.map_source hpc))
    have hs := h.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hc hpc)
    apply hs.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hpc] with q hq
    dsimp [Γ]
    rw [c.left_inv hq]
  · intro c hc p hp Y hY
    exact AtlasChart.connection_eq_chart_symbol (Module.finBasis ℝ E) c hc D hp Y hY

end TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
