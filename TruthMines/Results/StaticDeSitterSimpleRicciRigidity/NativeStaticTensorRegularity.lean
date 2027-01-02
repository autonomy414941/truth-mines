/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticCurvature
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-! # Smooth evaluations of the native Ricci tensor and closed scalar identity

Curvature acts smoothly on smooth native fields. The trace is computed in
the coordinate basis of the genuine extended chart. The metric contraction
uses the actual inverse Gram matrix, so it is continuous at boundary points
as well. Density of the interior then closes the scalar and skew identities. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle Finset
open scoped ContDiff Manifold Topology BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M
local notation "Conn" => CovariantDerivative I3 Euc3 (TangentSpace I3 : M → Type _)

def staticChartVectorCoord (e : OpenPartialHomeomorph M HalfSpace3) (X : Fld) (q : M) : Euc3 :=
  mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) q (X q)

theorem staticChartVectorCoord_smoothAt (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) {p : M} (hp : p ∈ e.source)
    (X : Fld) (hX : ContMDiffAt I3 I3.tangent ∞ (T% X) p) :
    ContMDiffAt I3 𝓘(ℝ, Euc3) ∞ (staticChartVectorCoord e X) p := by
  have htm := ((e.contMDiffOn_extend (I := I3) he).contMDiffAt
    (e.open_source.mem_nhds hp)).contMDiffAt_tangentMap
    (X := ⟨p, X p⟩) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hc := htm.comp p hX
  exact (contMDiff_snd_tangentBundle_modelSpace Euc3 𝓘(ℝ, Euc3)).contMDiffAt.comp p hc

theorem staticRicci_eq_chart_trace (S : CompactOrientedStaticDeSitterTriple M)
    (e : OpenPartialHomeomorph M HalfSpace3) (he : e ∈ IsManifold.maximalAtlas I3 ∞ M)
    {p : M} (hp : p ∈ e.source) (X Y : Fld) :
    S.ricci p (X p) (Y p) =
      ∑ i : Fin 3, (staticChartVectorCoord e
        (riemannOnFields S.cov S.cov_smooth S.cov_torsionFree
          (staticChartField e (EuclideanSpace.single i 1)) Y X) p) i := by
  classical
  let b := chartBasis he hp
  let R := curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
  change LinearMap.trace ℝ (TangentSpace I3 p) ((R.flip (Y p)).flip (X p)).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change (∑ i : Fin 3, LinearMap.toMatrix b b ((R.flip (Y p)).flip (X p)).toLinearMap i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  change b.repr (R (b i) (Y p) (X p)) i = _
  have hi : b i = staticChartField e (EuclideanSpace.single i 1) p :=
    (staticChartField_basis e he hp i).symm
  rw [hi]
  have repr_eq (w : TangentSpace I3 p) :
      b.repr w i = (show Euc3 from mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p w) i := by
    change ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
      (chartCoordEquiv he hp).symm.toLinearEquiv).repr w i = _
    rw [Module.Basis.map_repr]
    change (EuclideanSpace.basisFun (Fin 3) ℝ).repr ((chartCoordEquiv he hp) w) i = _
    rw [EuclideanSpace.basisFun_repr]
    rfl
  rw [repr_eq]
  rfl

/-- Ricci on any two smooth tangent fields is a smooth scalar field, also
in a chart meeting the horizon. This is a trace of actual curvature. -/
theorem staticRicci_eval_smoothOn (S : CompactOrientedStaticDeSitterTriple M)
    {U : Set M} (hU : IsOpen U) (X Y : Fld)
    (hX : ContMDiffOn I3 I3.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I3 I3.tangent ∞ (T% Y) U) :
    ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ (fun q => S.ricci q (X q) (Y q)) U := by
  intro p hp
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source HalfSpace3 p
  let A := U ∩ e.source
  have ho : IsOpen A := hU.inter e.open_source
  have hpa : p ∈ A := ⟨hp, hpe⟩
  let Z (i : Fin 3) := riemannOnFields S.cov S.cov_smooth S.cov_torsionFree
    (staticChartField e (EuclideanSpace.single i 1)) Y X
  have hZ (i : Fin 3) : ContMDiffOn I3 I3.tangent ∞ (T% (Z i)) A :=
    riemannOnFields_contMDiffOn S.cov S.cov_smooth S.cov_torsionFree ho _ _ _
      (fun q hq => (staticChartField_smooth e he _ hq.2).contMDiffWithinAt)
      (hY.mono inter_subset_left) (hX.mono inter_subset_left)
  have hs (i : Fin 3) : ContMDiffAt I3 𝓘(ℝ, ℝ) ∞
      (fun q => (staticChartVectorCoord e (Z i) q) i) p := by
    have hC := staticChartVectorCoord_smoothAt e he hpe (Z i)
      ((hZ i p hpa).contMDiffAt (ho.mem_nhds hpa))
    let L : Euc3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) i
    exact L.contDiff.contMDiff.contMDiffAt.comp p hC
  have hsum : ContMDiffAt I3 𝓘(ℝ, ℝ) ∞
      (fun q => ∑ i : Fin 3, (staticChartVectorCoord e (Z i) q) i) p :=
    ContMDiffAt.sum fun i _ => hs i
  have hEq : (fun q => S.ricci q (X q) (Y q)) =ᶠ[𝓝 p]
      (fun q => ∑ i : Fin 3, (staticChartVectorCoord e (Z i) q) i) := by
    filter_upwards [e.open_source.mem_nhds hpe] with q hq
    exact staticRicci_eq_chart_trace S e he hq X Y
  exact (hsum.congr_of_eventuallyEq hEq).contMDiffWithinAt

/-- The metric trace in any native basis uses the genuine inverse Gram
matrix. This version works on the half-space model. -/
theorem staticMetricTrace_eq_inverseGram_sum (g : PseudoRiemannianMetric I3 M) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I3 p))
    (B : TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ) :
    g.metricTrace p B = ∑ i, ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j * B (b i) (b j) := by
  classical
  let G := ChartMetricGram.gram g p b
  have hG : G.IsSymm := by
    ext i j
    exact g.symmetric p _ _
  have hi (i j : Fin 3) : G⁻¹ j i = G⁻¹ i j := hG.inv.apply i j
  have raise (i : Fin 3) : (g.musical p).symm (b.coord i) = ∑ j, G⁻¹ j i • b j := by
    let w := (g.musical p).symm (b.coord i)
    have pair (v : TangentSpace I3 p) : g.form p w v = b.repr v i :=
      congrArg (fun l : Module.Dual ℝ (TangentSpace I3 p) => l v)
        ((g.musical p).apply_symm_apply (b.coord i))
    have coeff (j : Fin 3) : b.repr w j = G⁻¹ j i := by
      have h := congrFun (ChartMetricGram.raise_components g p b w) j
      change (∑ a, G⁻¹ j a * g.form p w (b a)) = b.repr w j at h
      simp_rw [pair] at h
      simpa [Module.Basis.repr_self, Finsupp.single_apply, mul_ite] using h.symm
    exact (b.sum_repr w).symm.trans (Finset.sum_congr rfl fun j _ =>
      congrArg (· • b j) (coeff j))
  rw [g.metricTrace_in_basis p b]
  apply Finset.sum_congr rfl
  intro i _
  rw [raise i, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * B (b i) (b j)) (hi i j)

/-- The scalar curvature is continuous on the whole native shell, not only
where the static lapse is positive. -/
theorem staticScalar_continuous (S : CompactOrientedStaticDeSitterTriple M) :
    Continuous (fun p => S.g.scalarCurvature p S.cov S.cov_smooth S.cov_torsionFree) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source HalfSpace3 p
  let F (i : Fin 3) := staticChartField e (EuclideanSpace.single i 1)
  let G (q : M) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => S.g.form q (F i q) (F j q)
  let B (q : M) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => S.ricci q (F i q) (F j q)
  have hGij (i j : Fin 3) : ContinuousAt (fun q => G q i j) p :=
    (S.g.pairField_mdifferentiableAt _ _ p
      ((staticChartField_smooth e he _ hp).mdifferentiableAt (by simp))
      ((staticChartField_smooth e he _ hp).mdifferentiableAt (by simp))).continuousAt
  have hG : ContinuousAt G p := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hGij i j
  have hBij (i j : Fin 3) : ContinuousAt (fun q => B q i j) p := by
    have h := staticRicci_eval_smoothOn S e.open_source (F i) (F j)
      (fun q hq => (staticChartField_smooth e he _ hq).contMDiffWithinAt)
      (fun q hq => (staticChartField_smooth e he _ hq).contMDiffWithinAt)
    exact ((h p hp).contMDiffAt (e.open_source.mem_nhds hp)).continuousAt
  have gram (q : M) (hq : q ∈ e.source) :
      G q = ChartMetricGram.gram S.g q (chartBasis he hq) := by
    ext i j
    change S.g.form q (F i q) (F j q) =
      S.g.form q (chartBasis he hq i) (chartBasis he hq j)
    dsimp only [F]
    rw [staticChartField_basis e he hq i, staticChartField_basis e he hq j]
  have hdet : (G p).det ≠ 0 := by
    rw [gram p hp]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (ChartMetricGram.gram_unit S.g p (chartBasis he hp))).ne_zero
  have hinv : ContinuousAt (fun q => (G q)⁻¹) p :=
    (continuousAt_matrix_inv (G p) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)).comp hG
  have hInvij (i j : Fin 3) : ContinuousAt (fun q => (G q)⁻¹ i j) p :=
    continuousAt_pi.mp (continuousAt_pi.mp hinv i) j
  have hv : ContinuousAt (fun q => ∑ i : Fin 3, ∑ j : Fin 3,
      (G q)⁻¹ i j * B q i j) p :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hInvij i j).mul (hBij i j)
  apply hv.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  change S.g.metricTrace q (S.ricci q) =
    (∑ i : Fin 3, ∑ j : Fin 3, (G q)⁻¹ i j * B q i j)
  rw [staticMetricTrace_eq_inverseGram_sum S.g q (chartBasis he hq) (S.ricci q), ← gram q hq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (G q)⁻¹ i j * S.ricci q (chartBasis he hq i) (chartBasis he hq j) =
    (G q)⁻¹ i j * S.ricci q (F i q) (F j q)
  dsimp only [F]
  rw [staticChartField_basis e he hq i, staticChartField_basis e he hq j]

theorem staticScalar_eq (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    S.g.scalarCurvature p S.cov S.cov_smooth S.cov_torsionFree = 2 * S.Λ := by
  have hd : Dense (I3.interior M) := (admissibleModel_halfSpace (m := 2) (N := M)).dense_interior
  exact ((staticScalar_continuous S).continuousAt.continuousWithinAt).eq_const_of_mem_closure
    (hd p) (fun q hq => staticScalar_interior S q hq)

theorem staticTracelessRicci_trace (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    S.g.metricTrace p (S.tracelessRicci p) = 0 := by
  let c := 2 * S.Λ / 3
  have hsub := (S.g.metricTrace p).map_sub (S.ricci p) (c • S.g.form p)
  have hsm := (S.g.metricTrace p).map_smul c (S.g.form p)
  calc
    S.g.metricTrace p (S.tracelessRicci p) =
        S.g.metricTrace p (S.ricci p) - S.g.metricTrace p (c • S.g.form p) := hsub
    _ = S.g.scalarCurvature p S.cov S.cov_smooth S.cov_torsionFree -
        c * (Module.finrank ℝ Euc3 : ℝ) := by
      rw [hsm, PseudoRiemannianMetric.metricTrace_form]
      rfl
    _ = 0 := by
      rw [staticScalar_eq S p, show Module.finrank ℝ Euc3 = 3 by simp [Euc3]]
      dsimp [c]
      ring

/-- Metric skew-adjointness of the true curvature across the entire closed
shell, obtained using smooth native curvature evaluations and density. -/
theorem staticCurvature_metric_skew (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (a b c d : TangentSpace I3 p) :
    S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p a b c) d =
      -S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p a b d) c := by
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source HalfSpace3 p
  let F (u : TangentSpace I3 p) := staticChartField e (mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p u)
  have rev (u : TangentSpace I3 p) : F u p = u := staticChartField_rev e he hp u
  have smooth (u : TangentSpace I3 p) : ContMDiffOn I3 I3.tangent ∞ (T% (F u)) e.source :=
    fun q hq => (staticChartField_smooth e he _ hq).contMDiffWithinAt
  let R (u : TangentSpace I3 p) := riemannOnFields S.cov S.cov_smooth S.cov_torsionFree
    (F a) (F b) (F u)
  have hR (u : TangentSpace I3 p) : ContMDiffOn I3 I3.tangent ∞ (T% (R u)) e.source :=
    riemannOnFields_contMDiffOn S.cov S.cov_smooth S.cov_torsionFree e.open_source _ _ _
      (smooth a) (smooth b) (smooth u)
  let H (q : M) := S.g.form q (R c q) (F d q) + S.g.form q (R d q) (F c q)
  have hpair (u v : TangentSpace I3 p) : ContinuousAt (S.g.pairField (R u) (F v)) p :=
    (S.g.pairField_mdifferentiableAt _ _ p
      (((hR u p hp).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
      ((staticChartField_smooth e he _ hp).mdifferentiableAt (by simp))).continuousAt
  have hc : ContinuousAt H p := (hpair c d).add (hpair d c)
  have hd : Dense (I3.interior M) := (admissibleModel_halfSpace (m := 2) (N := M)).dense_interior
  have hcl : p ∈ closure (I3.interior M ∩ e.source) := by
    rw [inter_comm]
    exact hd.open_subset_closure_inter e.open_source hp
  have hz : H p = 0 := hc.continuousWithinAt.eq_const_of_mem_closure hcl fun q hq => by
    change S.g.form q (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree q
      (F a q) (F b q) (F c q)) (F d q) +
      S.g.form q (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree q
      (F a q) (F b q) (F d q)) (F c q) = 0
    rw [staticCurvature_metric_skew_interior S.g S.cov S.cov_compatible S.cov_smooth
      S.cov_torsionFree q hq.1 (F a q) (F b q) (F c q) (F d q)]
    ring
  change S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
      (F a p) (F b p) (F c p)) (F d p) +
      S.g.form p (curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p
      (F a p) (F b p) (F d p)) (F c p) = 0 at hz
  simp only [rev] at hz
  linarith

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
