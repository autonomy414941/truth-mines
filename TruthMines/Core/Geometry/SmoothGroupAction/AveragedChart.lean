/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.SmoothGroupAction.PartialJets
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.SmoothParameterIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The Bochner averaged coordinate map

For the smooth compact-group action at a fixed point, the averaged
coordinate map has identity derivative there and exactly intertwines the
action with its differentiated linear representation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.SmoothGroupAction

variable {G M E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [ChartedSpace F G] [hG : IsManifold (𝓘(ℝ,F)) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M]
  [MulAction G M] [hAct : ContMDiffSMul (𝓘(ℝ,F)) (𝓘(ℝ,E)) ∞ G M]
  [MeasurableSpace G] [BorelSpace G]

/-- The integrand for the canonical Bochner coordinate average. This
left-Haar version is equivalent to averaging the inverse tangent action. -/
def chartAverageIntegrand (p : M) (g : G) (u : E) : E :=
  fixedPointDerivative (E:=E) p g (chartAction p g⁻¹ u - chartAt E p p)

/-- The actual averaged chart, normalized by a probability Haar measure. -/
def averagedChart (μ : Measure G) (p : M) (u : E) : E :=
  ∫ g, chartAverageIntegrand p g u ∂μ

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] hG [MeasurableSpace G] [BorelSpace G] in
include hAct in
private theorem chartAverageIntegrand_smooth (p : M) (g : G) :
    ContDiffOn ℝ ∞ (chartAverageIntegrand (E:=E) p g)
      (chartActionDomain (E:=E) G p) :=
  (fixedPointDerivative (E:=E) p g).contDiff.comp_contDiffOn
    ((contDiffOn_chartAction_section (E:=E) (F:=F) p g⁻¹).sub contDiffOn_const)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G] hG [MeasurableSpace G] [BorelSpace G] in
include hAct in
private theorem averageJet_eq (p : M) (m : ℕ) {u : E}
    (hu : u ∈ chartActionDomain (E:=E) G p) (g : G) :
    iteratedFDeriv ℝ m (chartAverageIntegrand (E:=E) p g) u =
      (fixedPointDerivative (E:=E) p g).compContinuousMultilinearMap
        (chartActionJet p m u g⁻¹ -
          iteratedFDeriv ℝ m (fun _ : E => chartAt E p p) u) := by
  have hc := (contDiffOn_chartAction_section (E:=E) (F:=F) p g⁻¹).contDiffAt
    ((chartActionDomain_open_of_smooth (E:=E) (F:=F) p).mem_nhds hu)
  have hsub : ContDiffAt ℝ ∞ (chartAction p g⁻¹ - fun _ : E => chartAt E p p) u :=
    hc.sub contDiffAt_const
  change iteratedFDeriv ℝ m ((fixedPointDerivative (E:=E) p g) ∘
    (chartAction p g⁻¹ - fun _ : E => chartAt E p p)) u = _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hsub (by simp),
    iteratedFDeriv_sub_apply (hc.of_le (by simp)) contDiffAt_const]
  rfl

omit [FiniteDimensional ℝ E] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
include hAct hG in
private theorem continuousOn_averageJet (p : M) (hfix : ∀ g : G, g • p = p) (m : ℕ) :
    ContinuousOn (fun q : E × G =>
      iteratedFDeriv ℝ m (chartAverageIntegrand (E:=E) p q.2) q.1)
      (chartActionDomain (E:=E) G p ×ˢ (univ : Set G)) := by
  let S := chartActionDomain (E:=E) G p ×ˢ (univ : Set G)
  have hD : Continuous (fun q : E × G => fixedPointDerivative (E:=E) p q.2) :=
    (continuous_fixedPointDerivative (E:=E) (F:=F) p hfix).comp continuous_snd
  have hJ : ContinuousOn (fun q : E × G => chartActionJet p m q.1 q.2⁻¹) S :=
    (continuousOn_chartActionJet (E:=E) (F:=F) p m).comp
      (continuous_fst.prodMk (continuous_inv.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1,mem_univ _⟩)
  have hc : Continuous (fun q : E × G =>
      iteratedFDeriv ℝ m (fun _ : E => chartAt E p p) q.1) :=
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : E => chartAt E p p)).continuous_iteratedFDeriv
      (by simp)).comp continuous_fst
  have hp : ContinuousOn (fun q : E × G =>
      (fixedPointDerivative (E:=E) p q.2).compContinuousMultilinearMap
        (chartActionJet p m q.1 q.2⁻¹ -
          iteratedFDeriv ℝ m (fun _ : E => chartAt E p p) q.1)) S :=
    (isBoundedBilinearMap_compMultilinear
      (𝕜:=ℝ) (F:=E) (G:=E) (ι:=Fin m) (E:=fun _ => E)).continuous.comp_continuousOn
      (hD.continuousOn.prodMk (hJ.sub hc.continuousOn))
  apply hp.congr
  intro q hq
  exact averageJet_eq (F:=F) p m hq.1 q.2

variable (μ : Measure G) [IsProbabilityMeasure μ]

omit [T2Space G] in
include hAct hG in
/-- The averaged chart has genuine smooth jets, obtained by differentiation of the
Bochner integral under locally uniform bounds supplied by compactness. -/
theorem smooth_averagedChart (p : M) (hfix : ∀ g : G, g • p = p) :
    ContDiffOn ℝ ∞ (averagedChart μ (E:=E) p) (chartActionDomain (E:=E) G p) ∧
    ∀ (m : ℕ) (u : E), u ∈ chartActionDomain (E:=E) G p → ∀ w : Fin m → E,
      iteratedFDeriv ℝ m (averagedChart μ (E:=E) p) u w =
        ∫ g, iteratedFDeriv ℝ m (chartAverageIntegrand (E:=E) p g) u w ∂μ := by
  let S := chartActionDomain (E:=E) G p
  have hs : IsOpen S := chartActionDomain_open_of_smooth (F:=F) p
  let J (u : E) (g : G) (m : ℕ) :=
    iteratedFDeriv ℝ m (chartAverageIntegrand (E:=E) p g) u
  have hcont (m : ℕ) : ContinuousOn (fun q : E × G => J q.1 q.2 m) (S ×ˢ univ) :=
    continuousOn_averageJet (F:=F) p hfix m
  refine TruthMines.Core.NumberTheory.Automorphic.Global.contDiffOn_integral_dominatedJets
    hs (fun u g => chartAverageIntegrand (E:=E) p g u) J ?_ ?_ ?_ ?_
  · intro u hu g
    rfl
  · intro m u hu g
    have h := ((chartAverageIntegrand_smooth (F:=F) p g).contDiffAt
      (hs.mem_nhds hu)).iteratedFDeriv_right (m:=1) (i:=m) (by simp)
    have hd := (h.differentiableAt (by simp)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at hd
    exact hd
  · intro m u hu
    have hc : Continuous (fun g => J u g m) :=
      (hcont m).comp_continuous (continuous_const.prodMk continuous_id)
        (fun g => ⟨hu,mem_univ g⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro m u hu
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hu)
    let D := Metric.closedBall u (r/2)
    have hD : IsCompact D := isCompact_closedBall _ _
    have hDs : D ⊆ S := fun v hv =>
      hrsub (Metric.closedBall_subset_ball (by linarith) hv)
    obtain ⟨C,hC⟩ := (hD.prod (isCompact_univ : IsCompact (univ : Set G))).exists_bound_of_continuousOn
      ((hcont (m+1)).mono (prod_mono hDs Subset.rfl))
    refine ⟨D,Metric.closedBall_mem_nhds _ (by positivity),hDs,fun _ => C,
      integrable_const _,Eventually.of_forall fun g v hv => ?_⟩
    exact hC (v,g) ⟨hv,mem_univ g⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [IsManifold (𝓘(ℝ,E)) ∞ M] [BorelSpace G] [IsProbabilityMeasure μ] in
theorem averagedChart_at_fixed (p : M) (hfix : ∀ g : G, g • p = p) :
    averagedChart μ (E:=E) p (chartAt E p p) = 0 := by
  simp [averagedChart,chartAverageIntegrand,chartAction_fixed (E:=E) p hfix]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [T2Space G] hG [MeasurableSpace G] [BorelSpace G] in
include hAct in
private theorem integrand_hasFDerivAt_fixed (p : M) (hfix : ∀ g : G, g • p = p) (g : G) :
    HasFDerivAt (chartAverageIntegrand (E:=E) p g) (ContinuousLinearMap.id ℝ E)
      (chartAt E p p) := by
  have hinner := (hasFDerivAt_chartAction_fixed (E:=E) (F:=F) p hfix g⁻¹).sub_const
    (chartAt E p p)
  have hd := (fixedPointDerivative (E:=E) p g).hasFDerivAt.comp (chartAt E p p) hinner
  have hmul : (fixedPointDerivative (E:=E) p g).comp (fixedPointDerivative (E:=E) p g⁻¹) =
      ContinuousLinearMap.id ℝ E := by
    rw [← fixedPointDerivative_mul (E:=E) (F:=F) p hfix g g⁻¹,
      mul_inv_cancel,fixedPointDerivative_one (E:=E) (F:=F) p hfix]
  rw [hmul] at hd
  exact hd

omit [T2Space G] in
include hAct hG in
/-- The genuine averaged coordinate map has identity derivative at the fixed point. -/
theorem hasFDerivAt_averagedChart_fixed (p : M) (hfix : ∀ g : G, g • p = p) :
    HasFDerivAt (averagedChart μ (E:=E) p) (ContinuousLinearMap.id ℝ E)
      (chartAt E p p) := by
  have hu := chartActionDomain_mem_fixed (E:=E) p hfix
  have hh := smooth_averagedChart (E:=E) (F:=F) μ p hfix
  have hd := (hh.1.contDiffAt ((chartActionDomain_open_of_smooth (F:=F) p).mem_nhds hu)).differentiableAt
    (by simp)
  have hder : fderiv ℝ (averagedChart μ (E:=E) p) (chartAt E p p) =
      ContinuousLinearMap.id ℝ E := by
    ext w
    have he := hh.2 1 (chartAt E p p) hu (fun _ : Fin 1 => w)
    simp only [iteratedFDeriv_one_apply] at he
    rw [he]
    have hg (g : G) : fderiv ℝ (chartAverageIntegrand (E:=E) p g) (chartAt E p p) w = w := by
      rw [(integrand_hasFDerivAt_fixed (E:=E) (F:=F) p hfix g).fderiv]
      rfl
    simp [hg]
  rw [← hder]
  exact hd.hasFDerivAt

variable [Measure.IsMulLeftInvariant μ]

omit [T2Space G] in
include hAct hG in
/-- Exact equivariance of the averaged chart: left Haar invariance gives the
intertwining identity with the actual derivative, for every point in the invariant domain. -/
theorem averagedChart_equivariant (p : M) (hfix : ∀ g : G, g • p = p) (h : G)
    {u : E} (hu : u ∈ chartActionDomain (E:=E) G p) :
    averagedChart μ p (chartAction p h u) =
      fixedPointDerivative (E:=E) p h (averagedChart μ p u) := by
  have ha : Continuous (fun g : G => chartAction p g⁻¹ u) :=
    (contMDiffOn_chartAction (E:=E) (F:=F) p).continuousOn.comp_continuous
      (continuous_inv.prodMk continuous_const) (fun g => ⟨mem_univ _,hu⟩)
  have hc : Continuous (fun g : G => chartAverageIntegrand (E:=E) p g u) :=
    (continuous_fixedPointDerivative (E:=E) (F:=F) p hfix).clm_apply (ha.sub continuous_const)
  have hI : Integrable (fun g : G => chartAverageIntegrand (E:=E) p g u) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    averagedChart μ p (chartAction p h u) =
        ∫ g, chartAverageIntegrand p g (chartAction p h u) ∂μ := rfl
    _ = ∫ g, chartAverageIntegrand p (h*g) (chartAction p h u) ∂μ :=
      (integral_mul_left_eq_self _ h).symm
    _ = ∫ g, fixedPointDerivative (E:=E) p h (chartAverageIntegrand p g u) ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      unfold chartAverageIntegrand
      rw [← chartAction_mul p (h*g)⁻¹ h hu,
        show (h*g)⁻¹*h = g⁻¹ by simp [mul_inv_rev,mul_assoc],
        fixedPointDerivative_mul (E:=E) (F:=F) p hfix h g]
      rfl
    _ = fixedPointDerivative (E:=E) p h (averagedChart μ p u) :=
      (fixedPointDerivative (E:=E) p h).integral_comp_comm hI

end TruthMines.Core.Geometry.SmoothGroupAction
