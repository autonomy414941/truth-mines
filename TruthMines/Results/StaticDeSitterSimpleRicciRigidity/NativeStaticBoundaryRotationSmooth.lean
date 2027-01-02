/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryRotation
import all TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryHessian
import TruthMines.Core.Analysis.MatrixSmoothness.Manifold

/-! # Smoothness of the actual oriented horizon rotation

The restricted alternating form is smooth on genuine boundary chart
fields by the ambient orientation hypothesis and the already verified
tangent map. Raise in the actual inverse metric, and use the invariant
positive quotient expression for the rotation scale.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M
local notation "BF" => PseudoRiemannianMetric.TangentField I2 H

theorem staticBoundaryOrientation_frame_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (p₀ : H) (a b : Euc2) {p : H} (hp : p∈(staticBoundaryChart p₀).source) :
    ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (fun q => staticBoundaryOrientation S q
      (staticBoundaryFrame p₀ a q) (staticBoundaryFrame p₀ b q)) p := by
  let e := chartAt HalfSpace3 p₀.1
  have hp' : p.1 ∈ e.source := hp
  let N := riemannianGrad S.g S.V
  let A := staticBoundaryAmbientFrame p₀ a
  let B := staticBoundaryAmbientFrame p₀ b
  have hA : ContMDiffOn I3 I3.tangent ∞ (T% A) e.source :=
    fun q hq => (staticBoundaryAmbientFrame_smooth p₀ a hq).contMDiffWithinAt
  have hB : ContMDiffOn I3 I3.tangent ∞ (T% B) e.source :=
    fun q hq => (staticBoundaryAmbientFrame_smooth p₀ b hq).contMDiffWithinAt
  have h := S.volForm_smooth e.source e.open_source N A B S.gradV_smooth.contMDiffOn hA hB
  have hs := ((h p.1 hp').contMDiffAt (e.open_source.mem_nhds hp')).comp p
    (staticBoundaryInclusion_smooth p)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(staticBoundaryChart p₀).open_source.mem_nhds hp] with q hq
  rw [staticBoundaryOrientation_pair,staticBoundaryFrame_push p₀ a hq,staticBoundaryFrame_push p₀ b hq]
  rfl

def staticBoundaryChartVectorCoord (c : OpenPartialHomeomorph H Euc2)
    (X : BF) (p : H) : Euc2 :=
  mfderiv I2 𝓘(ℝ,Euc2) (c.extend I2) p (X p)

theorem staticBoundaryChartVectorCoord_smoothAt (c : OpenPartialHomeomorph H Euc2)
    (hc : c∈IsManifold.maximalAtlas I2 ∞ H) {p : H} (hp : p∈c.source)
    (X : BF) (hX : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% X) p) :
    ContMDiffAt I2 𝓘(ℝ,Euc2) ∞ (staticBoundaryChartVectorCoord c X) p := by
  have htm := ((c.contMDiffOn_extend (I := I2) hc).contMDiffAt
    (c.open_source.mem_nhds hp)).contMDiffAt_tangentMap
    (X := ⟨p,X p⟩) (by simp : (∞:ℕ∞ω)+1≤∞)
  exact (contMDiff_snd_tangentBundle_modelSpace Euc2 𝓘(ℝ,Euc2)).contMDiffAt.comp p
    (htm.comp p hX)

private theorem staticBoundaryChartBasis_repr (c : OpenPartialHomeomorph H Euc2)
    (hc : c∈IsManifold.maximalAtlas I2 ∞ H) {p : H} (hp : p∈c.source)
    (w : TangentSpace I2 p) (i : Fin 2) :
    (chartBasis hc hp).repr w i =
      (show Euc2 from mfderiv I2 𝓘(ℝ,Euc2) (c.extend I2) p w) i := by
  change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (chartCoordEquiv hc hp).symm.toLinearEquiv).repr w i=_
  rw [Module.Basis.map_repr]
  change (EuclideanSpace.basisFun (Fin 2) ℝ).repr ((chartCoordEquiv hc hp) w) i=_
  rw [EuclideanSpace.basisFun_repr]
  rfl

/-- Raising the actual orientation is smooth on every smooth local
tangent field, by coordinate expansion in the genuine boundary chart. -/
theorem staticBoundarySkew_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (X : BF) {p : H} (hX : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% X) p) :
    ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% (fun q => staticBoundarySkew S q (X q))) p := by
  let g := staticBoundaryMetric S
  let c := staticBoundaryChart p
  have hc : c∈IsManifold.maximalAtlas I2 ∞ H := IsManifold.chart_mem_maximalAtlas p
  have hp : p∈c.source := staticBoundaryChart_mem p
  let F (i : Fin 2) := staticBoundaryFrame p (EuclideanSpace.single i 1)
  let G (q : H) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => g.form q (F i q) (F j q)
  let C := staticBoundaryChartVectorCoord c X
  let w (j : Fin 2) (q : H) := ∑ k : Fin 2,C q k*staticBoundaryOrientation S q (F k q) (F j q)
  let a (i : Fin 2) (q : H) := ∑ j,(G q)⁻¹ i j*w j q
  have hF (i : Fin 2) := staticBoundaryFrame_smooth p (EuclideanSpace.single i 1) hp
  have hg (i j : Fin 2) : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (fun q => G q i j) p :=
    (Bundle.contMDiffAt_section p).mp ((g.smooth_form p).clm_bundle_apply₂ (hF i) (hF j))
  have hC := staticBoundaryChartVectorCoord_smoothAt c hc hp X hX
  have hG (q : H) (hq : q∈c.source) : G q=ChartMetricGram.gram g q (chartBasis hc hq) := by
    ext i j
    change g.form q (AtlasChart.field c (EuclideanSpace.single i 1) q)
      (AtlasChart.field c (EuclideanSpace.single j 1) q) = _
    rw [staticBoundary_chartField_basis c hc hq i,staticBoundary_chartField_basis c hc hq j]
    rfl
  have hd : (G p).det≠0 := by
    rw [hG p hp]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartMetricGram.gram_unit g p (chartBasis hc hp)))
  have hw (j : Fin 2) : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (w j) p := by
    apply ContMDiffAt.sum
    intro k _
    let P : Euc2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) k
    exact (P.contDiff.contMDiff.contMDiffAt.comp p hC).mul
      (staticBoundaryOrientation_frame_smoothAt S p (EuclideanSpace.single k 1)
        (EuclideanSpace.single j 1) hp)
  have ha (i : Fin 2) : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (a i) p := by
    apply ContMDiffAt.sum
    intro j _
    exact (TruthMines.Core.Analysis.MatrixSmoothness.contMDiffAt_inv_entry hg hd i j).mul (hw j)
  have hs : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% (fun q => ∑ i,a i q • F i q)) p :=
    ContMDiffAt.sum_section (s := Finset.univ) (t := fun i => a i • F i)
      (fun i _ => (ha i).smul_section (hF i))
  apply hs.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  let b := chartBasis hc hq
  have hFb (i : Fin 2) : F i q=b i := staticBoundary_chartField_basis c hc hq i
  have hbC (i : Fin 2) : b.repr (X q) i=C q i := staticBoundaryChartBasis_repr c hc hq (X q) i
  have heX : X q=∑ k : Fin 2,C q k • F k q := by
    simp only [← hbC,hFb]
    exact (b.sum_repr _).symm
  have hww (j : Fin 2) : w j q=staticBoundaryOrientation S q (X q) (F j q) := by
    calc
      _ = staticBoundaryOrientation S q (∑ k : Fin 2,C q k • F k q) (F j q) := by
        simp [w,Fin.sum_univ_two]
      _ = _ := by rw [← heX]
  have haa (i : Fin 2) : a i q=b.repr (staticBoundarySkew S q (X q)) i := by
    have h := congrFun (ChartMetricGram.raise_components g q b (staticBoundarySkew S q (X q))) i
    change ∑ j,(ChartMetricGram.gram g q b)⁻¹ i j*
      g.form q (staticBoundarySkew S q (X q)) (b j)=b.repr (staticBoundarySkew S q (X q)) i at h
    have hpair (j : Fin 2) : g.form q (staticBoundarySkew S q (X q)) (b j)=
        staticBoundaryOrientation S q (X q) (b j) := staticBoundarySkew_pair S q _ _
    simp_rw [hpair] at h
    simpa only [a,hG q hq,hww,hFb] using h
  change (⟨q,staticBoundarySkew S q (X q)⟩ : TangentBundle I2 H) = ⟨q,∑ i,a i q • F i q⟩
  rw [show staticBoundarySkew S q (X q)=∑ i,a i q • F i q from by
    simp only [haa,hFb]; exact (b.sum_repr _).symm]

private theorem staticBoundaryRotationScaleSq_eq_ratio (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (v : TangentSpace I2 p) (hv : v≠0) :
    staticBoundaryRotationScaleSq S p =
      (staticBoundaryMetric S).form p (staticBoundarySkew S p v) (staticBoundarySkew S p v) /
      (staticBoundaryMetric S).form p v v := by
  obtain ⟨_,hs⟩ := staticBoundaryRotationScaleSq_positive_square S p
  have h := congrArg (fun L : TangentSpace I2 p →ₗ[ℝ] TangentSpace I2 p => L v) hs
  change staticBoundarySkew S p (staticBoundarySkew S p v) =
    (-staticBoundaryRotationScaleSq S p) • v at h
  rw [staticBoundarySkew_antisymmetric,h,map_smul,smul_eq_mul]
  have hp := (staticBoundaryMetric_positive S p v hv).ne'
  field_simp [hp]

theorem staticBoundaryRotationScaleSq_smooth (S : CompactOrientedStaticDeSitterTriple M) :
    ContMDiff I2 𝓘(ℝ,ℝ) ∞ (staticBoundaryRotationScaleSq S) := by
  intro p
  let g := staticBoundaryMetric S
  let c := staticBoundaryChart p
  let F := staticBoundaryFrame p (EuclideanSpace.single 0 1)
  let T := fun q => staticBoundarySkew S q (F q)
  have hp : p∈c.source := staticBoundaryChart_mem p
  have hc : c∈IsManifold.maximalAtlas I2 ∞ H := IsManifold.chart_mem_maximalAtlas p
  have hF := staticBoundaryFrame_smooth p (EuclideanSpace.single 0 1) hp
  have hT := staticBoundarySkew_smoothAt S F hF
  have hnum : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (g.pairField T T) p :=
    (Bundle.contMDiffAt_section p).mp ((g.smooth_form p).clm_bundle_apply₂ hT hT)
  have hden : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (g.pairField F F) p :=
    (Bundle.contMDiffAt_section p).mp ((g.smooth_form p).clm_bundle_apply₂ hF hF)
  have hn (q : H) (hq : q∈c.source) : F q≠0 := by
    have h := AtlasChart.push_field c hc (EuclideanSpace.single 0 1) hq
    change mfderiv I2 I2 c q (F q)=(EuclideanSpace.single (0:Fin 2) (1:ℝ)) at h
    intro hz
    rw [hz,map_zero] at h
    have ht := congrArg (fun z : Euc2 => z 0) h
    simp at ht
  have hd : g.pairField F F p≠0 := (staticBoundaryMetric_positive S p (F p) (hn p hp)).ne'
  have hdiv := hnum.mul (hden.inv₀ hd)
  apply hdiv.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  change staticBoundaryRotationScaleSq S q=g.form q (T q) (T q)*(g.form q (F q) (F q))⁻¹
  simpa only [div_eq_mul_inv] using staticBoundaryRotationScaleSq_eq_ratio S q (F q) (hn q hq)

theorem staticBoundaryRotation_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (X : BF) {p : H} (hX : ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% X) p) :
    ContMDiffAt I2 StaticBoundaryModel.tangent ∞ (T% (fun q => staticBoundaryRotation S q (X q))) p := by
  have hp := (staticBoundaryRotationScaleSq_positive_square S p).1
  have hs := staticBoundaryRotationScaleSq_smooth S p
  have h : ContMDiffAt I2 𝓘(ℝ,ℝ) ∞ (Real.sqrt ∘ staticBoundaryRotationScaleSq S) p :=
    (Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp p hs
  exact (h.inv₀ (Real.sqrt_pos.2 hp).ne').smul_section (staticBoundarySkew_smoothAt S X hX)

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
