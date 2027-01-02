/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticConformalConnection
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smoothness of the genuine conformal connection

The explicit actual conformal correction differentiates smooth local
tangent fields smoothly. To recover smoothness of the full hom-bundle
section, use the genuine extended preferred chart and its three
constant coordinate directions, including at a horizon. -/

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

/-- Smooth action on any pair of actual smooth local tangent fields. -/
theorem staticConformalCov_along_smoothOn (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (X Y : Fld)
    (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U) :
    ContMDiffOn I3 I3.tangent ∞ (T% (along (staticConformalCov S hgap) X Y)) U := by
  let r := staticWeylScale S hgap
  let a := fun q => mvfderiv I3 r q (X q)/r q
  let b := fun q => mvfderiv I3 r q (Y q)/r q
  let c := fun q => S.g.form q (Y q) (X q)/r q
  let B := riemannianGrad S.g r
  have he : along (staticConformalCov S hgap) X Y =
      along S.cov X Y + a • Y + b • X - c • B := by
    funext q
    exact staticConformalCov_eq S hgap Y q (X q)
  rw [he]
  intro p hp
  have hx := (hX p hp).contMDiffAt (hU.mem_nhds hp)
  have hy := (hY p hp).contMDiffAt (hU.mem_nhds hp)
  have hA := (CurvatureHessian.along_contMDiffOn S.cov S.cov_smooth hU X Y hX hY p hp).contMDiffAt (hU.mem_nhds hp)
  have hr : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ r p := staticWeylScale_smooth S hgap p
  have hB : ContMDiffAt I3 I3.tangent ∞ (T% B) p := staticGrad_smoothAt S.g r hr
  have ha : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ a p :=
    (staticScalarRate_smoothAt r X hr hx).div₀ hr (staticWeylScale_pos S hgap p).ne'
  have hb : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ b p :=
    (staticScalarRate_smoothAt r Y hr hy).div₀ hr (staticWeylScale_pos S hgap p).ne'
  have hg : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (S.g.pairField Y X) p :=
    (Bundle.contMDiffAt_section p).mp ((S.g.smooth_form p).clm_bundle_apply₂ hy hx)
  have hc : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ c p :=
    hg.div₀ hr (staticWeylScale_pos S hgap p).ne'
  exact (((hA.add_section (ha.smul_section hy)).add_section (hb.smul_section hx)).sub_section
    (hc.smul_section hB)).contMDiffWithinAt

private theorem nativeChart_inCoordinates_apply (p q : M)
    (hq : q ∈ (chartAt HalfSpace3 p).source) (L : TangentSpace I3 q →L[ℝ] TangentSpace I3 q)
    (v : Euc3) :
    ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3) Euc3 (TangentSpace I3) p q p q L v =
      (show Euc3 from mfderiv I3 𝓘(ℝ,Euc3) ((chartAt HalfSpace3 p).extend I3) q
        (L (staticChartField (chartAt HalfSpace3 p) v q))) := by
  let B := trivializationAt Euc3 (TangentSpace I3) p
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hb : q ∈ B.baseSet := hq
  have he' : B.continuousLinearMapAt ℝ q = mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) q :=
    TangentBundle.continuousLinearMapAt_trivializationAt hq
  have hXq : B.symmL ℝ q v = staticChartField e v q := by
    apply (chartCoordEquiv he hq).injective
    change mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) q (B.symmL ℝ q v) =
      mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) q (staticChartField e v q)
    rw [staticChartField_push e he _ hq, ← he']
    change B.continuousLinearMapAt ℝ q (B.symmL ℝ q v) = v
    exact B.continuousLinearMapAt_symmL (R:=ℝ) hb v
  unfold ContinuousLinearMap.inCoordinates
  change B.continuousLinearMapAt ℝ q (L (B.symmL ℝ q v)) = _
  rw [hXq, he']
  rfl

/-- The hom-bundle section of the constructed compatible torsion-free
conformal connection is actually smooth on every open native set. -/
theorem staticConformalCov_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (U : Set M) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn Euc3 ∞ (staticConformalCov S hgap).toFun U := by
  constructor
  intro Y hY p hp
  let D := staticConformalCov S hgap
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpE : p ∈ e.source := mem_chart_source HalfSpace3 p
  let A := U ∩ e.source
  have hA : IsOpen A := hU.inter e.open_source
  have hpa : p ∈ A := ⟨hp,hpE⟩
  let X (i : Fin 3) := staticChartField e (EuclideanSpace.single i 1)
  let Z (i : Fin 3) := along D (X i) Y
  let W (i : Fin 3) := staticChartVectorCoord e (Z i)
  have hz (i : Fin 3) : ContMDiffOn I3 I3.tangent ∞ (T% (Z i)) A :=
    staticConformalCov_along_smoothOn S hgap hA _ _
      (fun q hq => (staticChartField_smooth e he _ hq.2).contMDiffWithinAt)
      (hY.mono inter_subset_left)
  have hw (i : Fin 3) : ContMDiffAt I3 𝓘(ℝ,Euc3) ∞ (W i) p :=
    staticChartVectorCoord_smoothAt e he hpE (Z i) ((hz i p hpa).contMDiffAt (hA.mem_nhds hpa))
  let P (i : Fin 3) : Euc3 →L[ℝ] ℝ := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 3 => ℝ) i
  let T (q : M) : Euc3 →L[ℝ] Euc3 := ∑ i, (P i).smulRight (W i q)
  have hT : ContMDiffAt I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞ T p := by
    exact ContMDiffAt.sum fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ Euc3 Euc3 (P i)).contDiff.comp_contMDiffAt (hw i)
  have hsum (v : Euc3) : ∑ i : Fin 3, v i • EuclideanSpace.single i 1 = v := by
    ext j
    change (∑ i : Fin 3, (v i) • EuclideanSpace.single i (1:ℝ)).ofLp j = v.ofLp j
    simp [Pi.single_apply]
  have heq : (fun q => ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
      Euc3 (TangentSpace I3) p q p q (D Y q)) =ᶠ[𝓝 p] T := by
    filter_upwards [e.open_source.mem_nhds hpE] with q hq
    have hWi (i : Fin 3) : (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
        Euc3 (TangentSpace I3) p q p q (D Y q)) (EuclideanSpace.single i 1) = W i q := by
      exact nativeChart_inCoordinates_apply p q hq (D Y q) (EuclideanSpace.single i 1)
    apply ContinuousLinearMap.ext
    intro v
    calc
      _ = (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
        Euc3 (TangentSpace I3) p q p q (D Y q)) (∑ i, v i • EuclideanSpace.single i 1) :=
        by rw [hsum]
      _ = ∑ i, v i • W i q := by simp only [map_sum,map_smul,hWi]
      _ = T q v := by
        simp only [T, sum_apply,ContinuousLinearMap.smulRight_apply]
        rfl
  have hcoord : ContMDiffAt I3 𝓘(ℝ,Euc3 →L[ℝ] Euc3) ∞
      (fun q => ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
        Euc3 (TangentSpace I3) p q p q (D Y q)) p :=
    hT.congr_of_eventuallyEq heq
  have hf : ContMDiffAt I3 (I3.prod 𝓘(ℝ,Euc3 →L[ℝ] Euc3)) ∞
      (fun q => TotalSpace.mk' (Euc3 →L[ℝ] Euc3)
        (E := fun q : M => TangentSpace I3 q →L[ℝ] TangentSpace I3 q) q (D Y q)) p := by
    apply (contMDiffAt_hom_bundle (IB:=I3) (IM:=I3)
      (fun q => TotalSpace.mk' (Euc3 →L[ℝ] Euc3)
        (E := fun q : M => TangentSpace I3 q →L[ℝ] TangentSpace I3 q) q (D Y q))).mpr
    exact ⟨contMDiffAt_id,hcoord⟩
  exact hf.contMDiffWithinAt

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
