/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticGlobalEigenCurrent
import all TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Measures
import Mathlib.Tactic.Linarith

/-! # The lower Weyl eigenvalues coincide on the actual shell

The zero integral of the nonnegative continuous global divergence
forces it to vanish, using positive ordinary metric volume of
nonempty open interior regions. Positivity is proved directly from
the same native chart partition and positive metric density as in
the actual divergence theorem. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped ContDiff Manifold Topology BigOperators ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- The actual canonical native metric volume is positive on an open set
containing an actual interior point. The proof uses the genuine finite
partition, a positive partition factor, and a genuine Euclidean ball. -/
theorem staticMetricVolume_open_pos_of_interior (g : PseudoRiemannianMetric I3 M)
    {A : Set M} (hA : IsOpen A) {p : M} (hp : p ∈ A) (hi : p ∈ I3.interior M) :
    0 < metricVolumeMeasure g A := by
  classical
  let hadm := admissibleModel_halfSpace (m := 2) (N := M)
  obtain ⟨ρ,s,hsub,hfin⟩ := exists_finite_chart_partition (I := I3) (M := M)
  let e : M → OpenPartialHomeomorph M HalfSpace3 := fun q => chartAt HalfSpace3 q
  have he (i : M) (_ : i ∈ s) : e i ∈ IsManifold.maximalAtlas I3 ∞ M :=
    IsManifold.chart_mem_maximalAtlas i
  obtain ⟨i,his,hρp⟩ : ∃ i ∈ s, 0 < ρ i p := by
    by_contra! h
    have hz : ∑ i ∈ s, ρ i p = 0 :=
      Finset.sum_eq_zero fun i his => le_antisymm (h i his) (ρ.nonneg i p)
    rw [hfin] at hz
    norm_num at hz
  have hps : p ∈ (e i).source := hsub i (subset_tsupport _ hρp.ne')
  let y := (e i).extend I3 p
  have hpt : y ∈ ((e i).extend I3).target :=
    ((e i).extend I3).map_source (((e i).extend_source (I := I3)).symm ▸ hps)
  have hint : y ∈ interior ((e i).extend I3).target :=
    (e i).mem_interior_extend_target ((e i).map_source hps)
      (extend_mem_interior_range_of_isInteriorPoint hadm (he i his) hps hi)
  have htarget : ((e i).extend I3).target ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hint) interior_subset
  have hsymm : ContinuousAt ((e i).extend I3).symm y :=
    (e i).continuousOn_extend_symm.continuousAt htarget
  have hleft : ((e i).extend I3).symm y = p :=
    ((e i).extend I3).left_inv (((e i).extend_source (I := I3)).symm ▸ hps)
  let f : Euc3 → ℝ := fun z => chartVolumeDensity g (e i) z * ρ i (((e i).extend I3).symm z)
  have hf : ContinuousAt f y :=
    ((chartVolumeDensity_contDiffOn g (he i his)).continuousOn.continuousAt htarget).mul
      ((ρ i).contMDiff.continuous.continuousAt.comp hsymm)
  have hfp : 0 < f y := by
    change 0 < chartVolumeDensity g (e i) y * ρ i (((e i).extend I3).symm y)
    rw [hleft]
    exact mul_pos (chartVolumeDensity_pos g (he i his) hpt) hρp
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem htarget (Filter.inter_mem
      (hsymm.preimage_mem_nhds (by rw [hleft]; exact hA.mem_nhds hp))
      (hf.eventually (Ioi_mem_nhds (show f y/2 < f y by linarith)))))
  let W : Euc3 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (chartVolumeDensity g (e i) z) *
      (ENNReal.ofReal (ρ i (((e i).extend I3).symm z)) *
        A.indicator 1 (((e i).extend I3).symm z))
  have hmono : ∀ z ∈ Metric.ball y ε, ENNReal.ofReal (f y/2) ≤ W z := by
    intro z hz
    obtain ⟨_,hzA,hzf⟩ := hball hz
    change ((e i).extend I3).symm z ∈ A at hzA
    change f y/2 < f z at hzf
    unfold W
    rw [Set.indicator_of_mem hzA, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_mul (chartVolumeDensity_nonneg g (e i) z)]
    exact ENNReal.ofReal_le_ofReal hzf.le
  have hb : Metric.ball y ε ⊆ ((e i).extend I3).target :=
    fun z hz => (hball hz).1
  have hpos : 0 < chartLIntegral g (e i) (fun q => ENNReal.ofReal (ρ i q) * A.indicator 1 q) := by
    change 0 < ∫⁻ z in ((e i).extend I3).target, W z ∂volume
    calc
      0 < ENNReal.ofReal (f y/2) * volume (Metric.ball y ε) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (show 0 < f y/2 by linarith)).ne'
          (Metric.measure_ball_pos volume y hε).ne'
      _ = ∫⁻ z in Metric.ball y ε, ENNReal.ofReal (f y/2) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Metric.ball y ε, W z ∂volume :=
        setLIntegral_mono' measurableSet_ball hmono
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono hb le_rfl) le_rfl
  rw [metricVolumeMeasure_eq_of_partition hadm g he hsub hfin,
    metricVolumeMeasureFrom_apply g e ρ s he hA.measurableSet]
  exact hpos.trans_le (Finset.single_le_sum (f := fun i => chartLIntegral g (e i)
    (fun q => ENNReal.ofReal (ρ i q) * A.indicator 1 q)) (fun _ _ => zero_le) his)

/-- The metric volume has full support on the original manifold, since the
interior is dense and every nonempty open set contains an interior point. -/
theorem staticMetricVolume_open_pos (g : PseudoRiemannianMetric I3 M)
    {A : Set M} (hA : IsOpen A) (hAn : A.Nonempty) : 0 < metricVolumeMeasure g A := by
  obtain ⟨p,hp⟩ := hAn
  have hd := (admissibleModel_halfSpace (m := 2) (N := M)).dense_interior
  obtain ⟨q,hq,hi⟩ := mem_closure_iff_nhds.mp (hd p) A (hA.mem_nhds hp)
  exact staticMetricVolume_open_pos_of_interior g hA hq hi

/-- The genuine continuous nonnegative divergence with zero integral
vanishes at every point, using the actual metric volume. -/
theorem staticGlobalEigenCurrent_expansion_zero
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    NullOptics.expansion S.cov (staticGlobalEigenCurrent S hgap) p = 0 := by
  let f := NullOptics.expansion S.cov (staticGlobalEigenCurrent S hgap)
  have hf : Continuous f := staticGlobalEigenCurrent_expansion_continuous S hgap
  have hn : ∀ q, 0 ≤ f q := staticGlobalEigenCurrent_expansion_nonneg S hgap
  have hi : Integrable f (metricVolumeMeasure S.g) := by
    let _ := isFiniteMeasure_metricVolumeMeasure S.g
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hzero : ∫ q, f q ∂metricVolumeMeasure S.g = 0 :=
    staticGlobalEigenCurrent_integral_zero S hgap
  have ha : f =ᵐ[metricVolumeMeasure S.g] fun _ => 0 :=
    (integral_eq_zero_iff_of_nonneg hn hi).mp hzero
  change f p = 0
  by_contra hp
  let A : Set M := {q | 0 < f q}
  have hA : IsOpen A := isOpen_lt continuous_const hf
  have hAn : A.Nonempty := ⟨p,lt_of_le_of_ne (hn p) (fun h => hp h.symm)⟩
  have hpos := staticMetricVolume_open_pos S.g hA hAn
  rw [Filter.EventuallyEq, ae_iff] at ha
  have hz : metricVolumeMeasure S.g A = 0 :=
    measure_mono_null (fun q hq => (ne_of_gt hq)) ha
  exact hpos.ne' hz

/-- The actual open strict lower-spectrum set is empty, because a genuine
interior point in it would give strictly positive global divergence. -/
theorem staticWeylStrictSet_eq_empty
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S) :
    staticWeylStrictSet S hgap = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have ho := staticWeylStrictSet_open S hgap
  have hd := (admissibleModel_halfSpace (m := 2) (N := M)).dense_interior
  obtain ⟨q,hq,hi⟩ := mem_closure_iff_nhds.mp (hd p) _ (ho.mem_nhds hp)
  exact (staticGlobalEigenCurrent_expansion_pos_strict S hgap hq hi).ne'
    (staticGlobalEigenCurrent_expansion_zero S hgap q)

/-- The actual signed trace-free Ricci tensor has repeated lower
eigenvalues everywhere on the closed shell. -/
theorem staticWeylValues_repeated
    (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    staticWeylValues S hgap p 1 = staticWeylValues S hgap p 2 := by
  have hd : staticWeylDiscriminant S hgap p = 0 := by
    apply le_antisymm _ (staticWeylDiscriminant_nonneg S hgap p)
    apply le_of_not_gt
    intro hp
    have h : p ∈ staticWeylStrictSet S hgap := hp
    rw [staticWeylStrictSet_eq_empty S hgap] at h
    exact h
  obtain ⟨E,_,_,_,_,hD,_,_,_⟩ := staticWeylValues_eigenbasis S hgap p
  rw [hd] at hD
  have h : staticWeylValues S hgap p 1 - staticWeylValues S hgap p 2 = 0 := by
    nlinarith
  exact sub_eq_zero.mp h

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
