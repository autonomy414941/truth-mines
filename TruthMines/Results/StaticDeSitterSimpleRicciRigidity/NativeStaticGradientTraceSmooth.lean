/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenCurrent
import TruthMines.Core.Analysis.MatrixSmoothness.Manifold
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Smooth gradient and expansion in the actual half-space charts

The inverse matrix is the genuine Gram inverse of the native chart
frame. Differentiating the scalar uses the real tangent map, including
at the boundary. Thus arbitrary smooth scalar gradients and connection
traces have their actual smoothness there, not an interior-only proxy. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

theorem staticScalarRate_smoothAt (f : M → ℝ) (X : Fld) {p : M}
    (hf : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ f p)
    (hX : ContMDiffAt I3 I3.tangent ∞ (T% X) p) :
    ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => mvfderiv I3 f q (X q)) p := by
  have htm := hf.contMDiffAt_tangentMap (X := ⟨p,X p⟩)
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hc := htm.comp p hX
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).contMDiffAt.comp p hc

/-- True inverse-Gram representation of the gradient in a native chart
frame. The components are evaluated by the original manifold differential. -/
theorem staticGrad_eq_chart_sum (g : PseudoRiemannianMetric I3 M) (f : M → ℝ)
    (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) {p : M} (hp : p ∈ e.source) :
    let X := fun i : Fin 3 => staticChartField e (EuclideanSpace.single i 1)
    let G : Matrix (Fin 3) (Fin 3) ℝ := fun i j => g.form p (X i p) (X j p)
    riemannianGrad g f p = ∑ i, (∑ j, G⁻¹ i j * mvfderiv I3 f p (X j p)) • X i p := by
  let b := chartBasis he hp
  let X := fun i : Fin 3 => staticChartField e (EuclideanSpace.single i 1)
  let G : Matrix (Fin 3) (Fin 3) ℝ := fun i j => g.form p (X i p) (X j p)
  let w := riemannianGrad g f p
  change w = ∑ i, (∑ j, G⁻¹ i j * mvfderiv I3 f p (X j p)) • X i p
  have hX (i : Fin 3) : X i p = b i := staticChartField_basis e he hp i
  have hG : G = ChartMetricGram.gram g p b := by
    ext i j
    change g.form p (X i p) (X j p) = g.form p (b i) (b j)
    rw [hX,hX]
  have hc (i : Fin 3) : ∑ j, G⁻¹ i j * mvfderiv I3 f p (X j p) = b.repr w i := by
    have h := congrFun (ChartMetricGram.raise_components g p b w) i
    change ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j *
      g.form p (riemannianGrad g f p) (b j) = b.repr w i at h
    simpa only [hG, hX, riemannianGrad_pair] using h
  calc
    _ = ∑ i, b.repr w i • b i := (b.sum_repr w).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => by rw [hc,hX])

/-- Multifunctional gradient smoothness, even at the true boundary. -/
theorem staticGrad_smoothAt (g : PseudoRiemannianMetric I3 M) (f : M → ℝ) {p : M}
    (hf : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ f p) :
    ContMDiffAt I3 I3.tangent ∞ (T% (riemannianGrad g f)) p := by
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source HalfSpace3 p
  let X := fun i : Fin 3 => staticChartField e (EuclideanSpace.single i 1)
  let G (q : M) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => g.form q (X i q) (X j q)
  let a (i : Fin 3) (q : M) := ∑ j, (G q)⁻¹ i j * mvfderiv I3 f q (X j q)
  have hx (i : Fin 3) := staticChartField_smooth e he (EuclideanSpace.single i 1) hp
  have hg (i j : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => G q i j) p := by
    have hv := (g.smooth_form p).clm_bundle_apply₂ (hx i) (hx j)
    exact (Bundle.contMDiffAt_section p).mp hv
  have hd : (G p).det ≠ 0 := by
    have heq : G p = ChartMetricGram.gram g p (chartBasis he hp) := by
      ext i j
      change g.form p (X i p) (X j p) = _
      rw [show X i p = chartBasis he hp i from staticChartField_basis e he hp i,
        show X j p = chartBasis he hp j from staticChartField_basis e he hp j]
      rfl
    rw [heq]
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartMetricGram.gram_unit g p (chartBasis he hp))))
  have ha (i : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (a i) p := by
    refine ContMDiffAt.sum fun j _ => ?_
    change ContMDiffAt I3 𝓘(ℝ,ℝ) ∞
      ((fun q => (G q)⁻¹ i j) • (fun q => mvfderiv I3 f q (X j q))) p
    exact (TruthMines.Core.Analysis.MatrixSmoothness.contMDiffAt_inv_entry hg hd i j).smul
      (staticScalarRate_smoothAt f (X j) hf (hx j))
  have hs : ContMDiffAt I3 I3.tangent ∞ (T% (fun q => ∑ i, a i q • X i q)) p :=
    ContMDiffAt.sum_section (s := Finset.univ) (t := fun i => a i • X i)
      (fun i _ => (ha i).smul_section (hx i))
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  have h := staticGrad_eq_chart_sum g f e he hq
  change (⟨q,riemannianGrad g f q⟩ : TangentBundle I3 M) = ⟨q,∑ i, a i q • X i q⟩
  rw [h]

theorem staticGrad_smoothOn (g : PseudoRiemannianMetric I3 M) {U : Set M}
    (hU : IsOpen U) (f : M → ℝ) (hf : ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ f U) :
    ContMDiffOn I3 I3.tangent ∞ (T% (riemannianGrad g f)) U :=
  fun p hp => (staticGrad_smoothAt g f ((hf p hp).contMDiffAt
    (hU.mem_nhds hp))).contMDiffWithinAt

/-- The actual connection trace evaluated in the genuine chart basis. -/
theorem staticExpansion_eq_chart_trace (S : CompactOrientedStaticDeSitterTriple M)
    (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) {p : M} (hp : p ∈ e.source) (X : Fld) :
    NullOptics.expansion S.cov X p = ∑ i : Fin 3,
      (staticChartVectorCoord e (along S.cov (staticChartField e (EuclideanSpace.single i 1)) X) p) i := by
  let b := chartBasis he hp
  unfold NullOptics.expansion
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change ∑ i : Fin 3, LinearMap.toMatrix b b (S.cov X p).toLinearMap i i = _
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  change b.repr (S.cov X p (b i)) i = _
  have hrepr (w : TangentSpace I3 p) :
      b.repr w i = (show Euc3 from mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) p w) i := by
    change ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
      (chartCoordEquiv he hp).symm.toLinearEquiv).repr w i = _
    rw [Module.Basis.map_repr]
    change (EuclideanSpace.basisFun (Fin 3) ℝ).repr ((chartCoordEquiv he hp) w) i = _
    rw [EuclideanSpace.basisFun_repr]
    rfl
  rw [hrepr, ← staticChartField_basis e he hp i]
  rfl

theorem staticExpansion_smoothOn (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) (X : Fld) (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U) :
    ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (NullOptics.expansion S.cov X) U := by
  intro p hp
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source HalfSpace3 p
  let A := U ∩ e.source
  have ho : IsOpen A := hU.inter e.open_source
  have hpa : p ∈ A := ⟨hp,hpe⟩
  let Z (i : Fin 3) := along S.cov (staticChartField e (EuclideanSpace.single i 1)) X
  have hz (i : Fin 3) : ContMDiffOn I3 I3.tangent ∞ (T% (Z i)) A :=
    CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth ho _ _
      (fun q hq => (staticChartField_smooth e he _ hq.2).contMDiffWithinAt)
      (hX.mono inter_subset_left)
  have hs (i : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞
      (fun q => (staticChartVectorCoord e (Z i) q) i) p := by
    have hC := staticChartVectorCoord_smoothAt e he hpe (Z i)
      ((hz i p hpa).contMDiffAt (ho.mem_nhds hpa))
    let L : Euc3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) i
    exact L.contDiff.contMDiff.contMDiffAt.comp p hC
  have hsum : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞
      (fun q => ∑ i : Fin 3, (staticChartVectorCoord e (Z i) q) i) p :=
    ContMDiffAt.sum fun i _ => hs i
  have hEq : NullOptics.expansion S.cov X =ᶠ[𝓝 p]
      (fun q => ∑ i : Fin 3, (staticChartVectorCoord e (Z i) q) i) := by
    filter_upwards [e.open_source.mem_nhds hpe] with q hq
    exact staticExpansion_eq_chart_trace S e he hq X
  exact (hsum.congr_of_eventuallyEq hEq).contMDiffWithinAt

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
