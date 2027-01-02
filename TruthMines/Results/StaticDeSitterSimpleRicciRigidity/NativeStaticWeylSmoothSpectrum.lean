/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticWeylSpectrum
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.Linarith

/-! # Smoothness of the actual simple largest Weyl eigenvalue

All matrix entries are evaluated on the genuine extended half-space chart
basis. The only implicit-function theorem is in the ordinary real space of
two polynomial coefficients, which avoids assuming an open chart at a pole.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

/-- Smoothness of the actual metric paired with smooth tangent sections. -/
theorem staticMetric_pair_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (X Y : Fld) (p : M) (hX : ContMDiffAt I3 I3.tangent ∞ (T% X) p)
    (hY : ContMDiffAt I3 I3.tangent ∞ (T% Y) p) :
    ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => S.g.form q (X q) (Y q)) p := by
  have h : ContMDiffAt I3 (I3.prod 𝓘(ℝ,ℝ)) ∞
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (S.g.form q (X q) (Y q))) p :=
    (S.g.smooth_form p).clm_bundle_apply₂ hX hY
  exact (Bundle.contMDiffAt_section p).mp h

theorem staticWeyl_pair_smoothOn (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) (X Y : Fld)
    (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U) :
    ContMDiffOn I3 𝓘(ℝ,ℝ) ∞ (fun p => staticWeyl3 S p (X p) (Y p)) U := by
  intro p hp
  have hG := staticMetric_pair_smoothAt S X Y p
    ((hX p hp).contMDiffAt (hU.mem_nhds hp)) ((hY p hp).contMDiffAt (hU.mem_nhds hp))
  have hR := (staticRicci_eval_smoothOn S hU X Y hX hY p hp).contMDiffAt (hU.mem_nhds hp)
  change ContMDiffWithinAt I3 𝓘(ℝ,ℝ) ∞
    (fun q => 2*S.Λ/3 * S.g.form q (X q) (Y q) - S.ricci q (X q) (Y q)) U p
  exact ((contMDiffAt_const.mul hG).sub hR).contMDiffWithinAt

def staticChartGram (S : CompactOrientedStaticDeSitterTriple M)
    (e : OpenPartialHomeomorph M HalfSpace3) (p : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => S.g.form p (staticChartField e (EuclideanSpace.single i 1) p)
    (staticChartField e (EuclideanSpace.single j 1) p)

def staticChartWeyl (S : CompactOrientedStaticDeSitterTriple M)
    (e : OpenPartialHomeomorph M HalfSpace3) (p : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => staticWeyl3 S p (staticChartField e (EuclideanSpace.single j 1) p)
    (staticChartField e (EuclideanSpace.single i 1) p)

/-- The chart matrix is a matrix of the actual raised tensor. -/
def staticChartWeylSharp (S : CompactOrientedStaticDeSitterTriple M)
    (e : OpenPartialHomeomorph M HalfSpace3) (p : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  (staticChartGram S e p)⁻¹ * staticChartWeyl S e p

theorem staticChartGram_eq (S : CompactOrientedStaticDeSitterTriple M)
    (e : OpenPartialHomeomorph M HalfSpace3) (he : e ∈ IsManifold.maximalAtlas I3 ∞ M)
    {p : M} (hp : p ∈ e.source) :
    staticChartGram S e p = ChartMetricGram.gram S.g p (chartBasis he hp) := by
  ext i j
  simp only [staticChartGram]
  rw [staticChartField_basis e he hp i, staticChartField_basis e he hp j]
  rfl

theorem staticChartWeylSharp_eq_toMatrix (S : CompactOrientedStaticDeSitterTriple M)
    (e : OpenPartialHomeomorph M HalfSpace3) (he : e ∈ IsManifold.maximalAtlas I3 ∞ M)
    {p : M} (hp : p ∈ e.source) :
    staticChartWeylSharp S e p = LinearMap.toMatrix (chartBasis he hp) (chartBasis he hp)
      (staticWeylSharp S p) := by
  let B := chartBasis he hp
  ext i j
  have h := congrFun (ChartMetricGram.raise_components S.g p B
    (staticWeylSharp S p (B j))) i
  rw [LinearMap.toMatrix_apply]
  change _ = B.equivFun (staticWeylSharp S p (B j)) i
  rw [← h]
  simp only [staticChartWeylSharp, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    staticChartGram_eq S e he hp]
  apply Finset.sum_congr rfl
  intro k _
  rw [staticWeylSharp_pair]
  change _ * staticWeyl3 S p (staticChartField e _ p) (staticChartField e _ p) = _
  rw [staticChartField_basis e he hp j, staticChartField_basis e he hp k]

omit [IsManifold I3 ∞ M] in
private theorem staticDet3_smoothAt
    (f : M → Matrix (Fin 3) (Fin 3) ℝ) (p : M)
    (hf : ∀ i j, ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => f q i j) p) :
    ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => (f q).det) p := by
  simp_rw [Matrix.det_fin_three]
  exact ((((( ((hf 0 0).mul (hf 1 1)).mul (hf 2 2)).sub
    (((hf 0 0).mul (hf 1 2)).mul (hf 2 1))).sub
    (((hf 0 1).mul (hf 1 0)).mul (hf 2 2))).add
    (((hf 0 1).mul (hf 1 2)).mul (hf 2 0))).add
    (((hf 0 2).mul (hf 1 0)).mul (hf 2 1))).sub
    (((hf 0 2).mul (hf 1 1)).mul (hf 2 0))

theorem staticChartWeylSharp_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (e : OpenPartialHomeomorph M HalfSpace3) (he : e ∈ IsManifold.maximalAtlas I3 ∞ M)
    {p : M} (hp : p ∈ e.source) (i j : Fin 3) :
    ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => staticChartWeylSharp S e q i j) p := by
  let F (i : Fin 3) := staticChartField e (EuclideanSpace.single i 1)
  let G := staticChartGram S e
  let W := staticChartWeyl S e
  have hg (a b : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => G q a b) p :=
    staticMetric_pair_smoothAt S (F a) (F b) p
      (staticChartField_smooth e he _ hp) (staticChartField_smooth e he _ hp)
  have hw (a b : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => W q a b) p :=
    (staticWeyl_pair_smoothOn S e.open_source (F b) (F a)
      (fun q hq => (staticChartField_smooth e he _ hq).contMDiffWithinAt)
      (fun q hq => (staticChartField_smooth e he _ hq).contMDiffWithinAt)
      p hp).contMDiffAt (e.open_source.mem_nhds hp)
  have hdet : (G p).det ≠ 0 := by
    change (staticChartGram S e p).det ≠ 0
    rw [staticChartGram_eq S e he hp]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartMetricGram.gram_unit S.g p (chartBasis he hp))).ne_zero
  have hdi : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => ((G q).det)⁻¹) p :=
    (contDiffAt_inv ℝ hdet).contMDiffAt.comp p (staticDet3_smoothAt G p hg)
  have ha (a b : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => (G q).adjugate a b) p := by
    simp_rw [Matrix.adjugate_apply]
    apply staticDet3_smoothAt
    intro i j
    by_cases hij : i = b
    · subst i
      simp only [Matrix.updateRow_self]
      exact contMDiffAt_const
    · simpa only [Matrix.updateRow_ne hij] using hg i j
  have hi (a b : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => (G q)⁻¹ a b) p := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hdi.mul (ha a b)
  change ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => ((G q)⁻¹ * W q) i j) p
  simp only [Matrix.mul_apply]
  exact ContMDiffAt.sum fun k _ => (hi i k).mul (hw k j)

theorem staticWeylCubicA_smooth (S : CompactOrientedStaticDeSitterTriple M) :
    ContMDiff I3 𝓘(ℝ,ℝ) ∞ (staticWeylCubicA S) := by
  intro p
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source HalfSpace3 p
  let T := staticChartWeylSharp S e
  have hs : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => (T q * T q).trace / 2) p := by
    change ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => (∑ i, ∑ j, T q i j * T q j i) / 2) p
    simp only [div_eq_mul_inv]
    exact (ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
      (staticChartWeylSharp_smoothAt S e he hp i j).mul
        (staticChartWeylSharp_smoothAt S e he hp j i)).mul contMDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  change staticWeylCubicA S q = (staticChartWeylSharp S e q * staticChartWeylSharp S e q).trace / 2
  rw [staticWeylCubicA, staticChartWeylSharp_eq_toMatrix S e he hq,
    ← LinearMap.toMatrix_mul, ← pow_two, LinearMap.trace_eq_matrix_trace ℝ (chartBasis he hq)]

theorem staticWeylCubicB_smooth (S : CompactOrientedStaticDeSitterTriple M) :
    ContMDiff I3 𝓘(ℝ,ℝ) ∞ (staticWeylCubicB S) := by
  intro p
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source HalfSpace3 p
  have hs := staticDet3_smoothAt (staticChartWeylSharp S e) p
    (staticChartWeylSharp_smoothAt S e he hp)
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  rw [staticWeylCubicB, staticChartWeylSharp_eq_toMatrix S e he hq, LinearMap.det_toMatrix]

/-- Smoothness on the entire actual shell, including boundary points, of
the simple largest eigenvalue. -/
theorem staticWeylLargest_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I3 𝓘(ℝ,ℝ) ∞ (staticWeylLargest S hgap) := by
  intro p
  obtain ⟨hp, hroot, hd, _⟩ := staticWeylLargest_root S hgap p
  obtain ⟨r,hr,_,he⟩ := exists_local_smooth_simple_cubic_largest hp hroot hd
  let AB : M → ℝ × ℝ := fun q => (staticWeylCubicA S q, staticWeylCubicB S q)
  have hAB : ContMDiffAt I3 𝓘(ℝ,ℝ × ℝ) ∞ AB p :=
    (staticWeylCubicA_smooth S p).prodMk_space (staticWeylCubicB_smooth S p)
  have hs : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (r ∘ AB) p :=
    hr.contMDiffAt.comp p hAB
  apply hs.congr_of_eventuallyEq
  filter_upwards [hAB.continuousAt.eventually he] with q hq
  obtain ⟨_,hroot',_,hmax⟩ := staticWeylLargest_root S hgap q
  have hle := hmax (r (AB q)) hq.2.1
  have hge : staticWeylLargest S hgap q ≤ r (AB q) := by
    by_contra! h
    have hpos := hq.2.2 _ h
    change 0 < (staticWeylLargest S hgap q)^3 - staticWeylCubicA S q *
      staticWeylLargest S hgap q - staticWeylCubicB S q at hpos
    linarith
  exact le_antisymm hge hle

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
