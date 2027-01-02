/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnectionRegularity
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic

/-! # Smooth Levi-Civita connection in the true boundaryless native model

The intrinsic metric is transported into a genuine smooth local chart.
Its smooth inverse to the continuous dual and the differentiated Koszul
identity identify the actual chart connection symbol, without assuming
its regularity. The native tangent trivialization transfers this
smoothness to the actual covariant derivative on each open domain.
This is the original Core SmoothMetricConnection argument with the
unmodified native model I and genuine charts.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Function ContinuousLinearMap
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChart
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I E (TangentSpace I : M → Type _)

/-- The true chart metric, with its two arguments transported by the
inverse chart differential. -/
def metricInChart (g : PseudoRiemannianMetric I M) (c : OpenPartialHomeomorph M E) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let p := c.symm y
  let A := (mfderiv I IE c p).inverse
  (g.form p).bilinearComp A A

omit [FiniteDimensional ℝ E] in
/-- Smooth scalar pairing of two genuine pulled-back constant fields. -/
theorem metricField_smooth (g : PseudoRiemannianMetric I M) (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c) {p : M} (hp : p ∈ c.source) (u v : E) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (g.pairField (field I c u) (field I c v)) p := by
  have h : ContMDiffAt I (I.prod 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (field I c u q) (field I c v q))) p :=
    (g.smooth_form p).clm_bundle_apply₂ (field_smooth I c hc u hp) (field_smooth I c hc v hp)
  exact (Bundle.contMDiffAt_section p).mp h

/-- The actual transported metric is smooth on any genuine native chart. -/
theorem metricInChart_smooth (g : PseudoRiemannianMetric I M)
    (c : OpenPartialHomeomorph M E) (hc : IsSmoothChart I c) :
    ContDiffOn ℝ ∞ (metricInChart I g c) c.target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v y hy
  exact ((metricField_smooth I g c hc (c.map_target hy) u v).comp y
    (NativeBoundarylessChart.smoothAt_symm I hc hy)).contDiffAt.contDiffWithinAt

omit [CompleteSpace E] in
/-- The transported metric is invertible as a map to the continuous dual. -/
theorem metricInChart_invertible (g : PseudoRiemannianMetric I M)
    (c : OpenPartialHomeomorph M E) (hc : IsSmoothChart I c) {y : E} (hy : y ∈ c.target) :
    (metricInChart I g c y).IsInvertible := by
  let p := c.symm y
  obtain ⟨C,hC⟩ := mvfderiv_chart_isInvertible I c hc (c.map_target hy)
  obtain ⟨L,hL⟩ := g.form_isInvertible p
  let Q := C.arrowCongr (1 : ℝ ≃L[ℝ] ℝ)
  refine ⟨C.symm.trans (L.trans Q),?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (L (C.symm u)) (C.symm v) = metricInChart I g c y u v
  rw [metricInChart]
  change _ = g.form p ((mfderiv I IE c p).inverse u) ((mfderiv I IE c p).inverse v)
  have hC' : (C : TangentSpace I p →L[ℝ] E) = mfderiv I IE c p := hC
  have hI : (mfderiv I IE c p).inverse = (C.symm : E →L[ℝ] TangentSpace I p) := by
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
theorem metricRate_chart (g : PseudoRiemannianMetric I M) (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c) {y : E} (hy : y ∈ c.target) (u v w : E) :
    g.metricRate (field I c u) (field I c v) (field I c w) (c.symm y) =
      fderiv ℝ (metricInChart I g c) y u v w := by
  unfold PseudoRiemannianMetric.metricRate
  rw [rate I c hc (c.map_target hy)]
  change fderiv ℝ (fun z => metricInChart I g c z v w) (c (c.symm y)) u = _
  rw [c.right_inv hy]
  let P := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  have hd := ((metricInChart_smooth I g c hc).contDiffAt (c.open_target.mem_nhds hy)).differentiableAt (by simp)
  exact DFunLike.congr_fun (P.hasFDerivAt.comp y hd.hasFDerivAt).fderiv u

/-- The intrinsic Koszul identity in the actual commuting chart fields. -/
theorem koszul_chart (c:OpenPartialHomeomorph M E)(hc:IsSmoothChart I c)
    (g:PseudoRiemannianMetric I M)(D:Conn)(hmet:g.Compatible D)(htor:D.torsion=0)
    {p:M}(hp:p∈c.source)(u v w:E):
    2*g.form p (D (field I c v) p (field I c u p)) (field I c w p)=
      g.metricRate (field I c u) (field I c v) (field I c w) p+
      g.metricRate (field I c v) (field I c w) (field I c u) p-
      g.metricRate (field I c w) (field I c u) (field I c v) p:=by
  simpa only [field_bracket I c hc _ _ hp,map_zero,zero_apply,sub_zero,add_zero] using
    g.koszul D hmet htor p _ _ _ (field_mdifferentiable I c hc u hp)
      (field_mdifferentiable I c hc v hp) (field_mdifferentiable I c hc w hp)

private theorem symbol_eq_raised (g : PseudoRiemannianMetric I M) (D : Conn)
    (hmet : g.Compatible D) (htor : D.torsion = 0) (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c) {y : E} (hy : y ∈ c.target) (u v : E) :
    connectionSymbol I (Module.finBasis ℝ E) c D (c.symm y) u v =
      (metricInChart I g c y).inverse (loweredChristoffel (metricInChart I g c) u v y) := by
  let p := c.symm y
  let Γ := connectionSymbol I (Module.finBasis ℝ E) c D p
  let B := metricInChart I g c y
  have hp := c.map_target hy
  have hB := metricInChart_invertible I g c hc hy
  apply hB.injective
  rw [hB.self_apply_inverse]
  have he : field I c (Γ u v) p = D (field I c u) p (field I c v p) := by
    apply (deriv_invertible I c hc hp).injective
    rw [push_field I c hc _ hp]
    exact connectionSymbol_apply I (Module.finBasis ℝ E) c hc D hp u v
  apply ContinuousLinearMap.ext
  intro w
  change B (Γ u v) w = loweredChristoffel (metricInChart I g c) u v y w
  rw [show B (Γ u v) w = g.form p (field I c (Γ u v) p) (field I c w p) from rfl, he]
  have h := koszul_chart I c hc g D hmet htor hp v u w
  rw [metricRate_chart I g c hc hy v u w, metricRate_chart I g c hc hy u w v,
    metricRate_chart I g c hc hy w v u] at h
  change g.form p (D (field I c u) p (field I c v p)) (field I c w p) =
    (1/2:ℝ)*((fderiv ℝ (metricInChart I g c) y) v u w+
      (fderiv ℝ (metricInChart I g c) y) u w v-
      (fderiv ℝ (metricInChart I g c) y) w v u)
  linarith

/-- Genuine Christoffel symbols of any metric-compatible torsion-free
connection are smooth on the full chart domain. -/
theorem metricSymbol_smooth (g : PseudoRiemannianMetric I M) (D : Conn)
    (hmet : g.Compatible D) (htor : D.torsion = 0) (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c) :
    ContDiffOn ℝ ∞ (fun y => connectionSymbol I (Module.finBasis ℝ E) c D (c.symm y)) c.target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  let B := metricInChart I g c
  have hB := metricInChart_smooth I g c hc
  have hL := loweredChristoffel_smooth c.open_target hB u v
  have hI : ContDiffOn ℝ ∞ (fun y => (B y).inverse) c.target := by
    intro y hy
    exact ((metricInChart_invertible I g c hc hy).contDiffAt_map_inverse.comp y
      (hB.contDiffAt (c.open_target.mem_nhds hy))).contDiffWithinAt
  exact (hI.clm_apply hL).congr (fun y hy => symbol_eq_raised I g D hmet htor c hc hy u v)



variable [I.Boundaryless]

/-- The true compatible torsion-free connection on a boundaryless
native manifold is smooth on every open subset. -/
theorem compatible_torsionFree_smooth (g:PseudoRiemannianMetric I M)(D:Conn)
    (hmet:g.Compatible D)(htor:D.torsion=0)(U:Set M)(hU:IsOpen U):
    ContMDiffCovariantDerivativeOn E ∞ D.toFun U:=by
  constructor
  intro Y hY p hp
  let c:=nativeChartAt I p
  have hc:IsSmoothChart I c:=nativeChartAt_smooth I p
  have hpc:p∈c.source:=nativeChartAt_mem I p
  let Γ:=connectionSymbol I (Module.finBasis ℝ E) c D
  have hΓ:ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E→L[ℝ]E) ∞ Γ p:=by
    have h:=(metricSymbol_smooth I g D hmet htor c hc).contDiffAt
      (c.open_target.mem_nhds (c.map_source hpc))
    have hs:=h.contMDiffAt.comp p (NativeBoundarylessChart.smoothAt I hc hpc)
    apply hs.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hpc] with q hq
    dsimp [Γ]
    rw [c.left_inv hq]
  have hYs:=(hY p hp).contMDiffAt (hU.mem_nhds hp)
  have h:=connectionFromCoefficients_smooth_at I p Γ hΓ Y hYs
  have eq:(fun q=>TotalSpace.mk' (E→L[ℝ]E) q (D Y q))=ᶠ[𝓝 p]
      (fun q=>TotalSpace.mk' (E→L[ℝ]E) q (connectionFromCoefficients I c Γ Y q)):=by
    filter_upwards [hU.mem_nhds hp,c.open_source.mem_nhds hpc] with q hqU hq
    rw [connection_eq_chart_symbol I (Module.finBasis ℝ E) c hc D hq Y
      (((hY q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))]
  exact (h.congr_of_eventuallyEq eq).contMDiffWithinAt

/-- Genuine compatible, torsion-free and locally smooth tangent
connection for the original native metric. -/
theorem existsSmoothLeviCivita (g:PseudoRiemannianMetric I M):
    ∃D:Conn,g.Compatible D ∧ D.torsion=0 ∧
      ∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U:=by
  obtain ⟨D,hmet,htor⟩:=existsCompatibleTorsionFree I g
  exact ⟨D,hmet,htor,compatible_torsionFree_smooth I g D hmet htor⟩

end TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
