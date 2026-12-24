module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.BoundaryFluxDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A genuine flat null boundary with nonzero directed flux

The two-dimensional half-space has the constant Lorentzian metric
`du dv + dv du`. Its boundary is null, but a smooth transverse
coordinate field has directed scalar flux density `-1`. This verifies
locally that the directed flux does not collapse with the induced metric.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Bundle Matrix
open scoped ContDiff Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" => EuclideanHalfSpace 2
local notation "I₂" => modelWithCornersEuclideanHalfSpace 2

private def nullBilin : E₂ →L[ℝ] E₂ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

private theorem nullBilin_apply (u v : E₂) :
    nullBilin u v = u 0 * v 1 + u 1 * v 0 := by
  simp [nullBilin, smul_eq_mul]

private def flatNullMetric : PseudoRiemannianMetric I₂ H₂ where
  form _ := nullBilin
  smooth_form := by
    intro p
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hconst : ContMDiffAt I₂ 𝓘(ℝ, E₂ →L[ℝ] E₂ →L[ℝ] ℝ) ∞
        (fun _ : H₂ => nullBilin) p := contMDiffAt_const
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H₂ p).open_source.mem_nhds (mem_chart_source _ p)] with q hq
    ext u v
    have hbq : q ∈ (trivializationAt E₂ (TangentSpace I₂) p).baseSet := by
      simp [TangentBundle.trivializationAt_baseSet]
    change (ContinuousLinearMap.inCoordinates E₂ (TangentSpace I₂) (E₂ →L[ℝ] ℝ)
      (fun x => TangentSpace I₂ x →L[ℝ] ℝ) p q p q nullBilin) u v = nullBilin u v
    have hbase : q ∈ (trivializationAt (E₂ →L[ℝ] ℝ)
        (fun x => TangentSpace I₂ x →L[ℝ] ℝ) p).baseSet := by
      change q ∈ (trivializationAt E₂ (TangentSpace I₂) p).baseSet ∩
        (trivializationAt ℝ (fun _ => ℝ) p).baseSet
      exact ⟨hbq, mem_univ _⟩
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      hbase, hom_trivializationAt_apply]
    simp only [ite_true, ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply]
    simp
    have hd : fderivWithin ℝ ((I₂ : H₂ → E₂) ∘ (I₂).symm) (range I₂) (I₂ q) =
        ContinuousLinearMap.id ℝ E₂ :=
      fderivWithin_extChartAt_comp_extChartAt_symm_range (I := I₂) (x := q)
    change nullBilin ((fderivWithin ℝ ((I₂ : H₂ → E₂) ∘ (I₂).symm) (range I₂) (I₂ q)) u)
      ((fderivWithin ℝ ((I₂ : H₂ → E₂) ∘ (I₂).symm) (range I₂) (I₂ q)) v) = nullBilin u v
    rw [hd]
    rfl
  symmetric _ u v := by
    change nullBilin u v = nullBilin v u
    rw [nullBilin_apply, nullBilin_apply]
    ring
  nondegenerate _ := by
    intro u v huv
    let u' : E₂ := u
    let v' : E₂ := v
    change u' = v'
    ext i
    fin_cases i
    · have h := congrArg (fun L : E₂ →L[ℝ] ℝ => L (EuclideanSpace.single (1 : Fin 2) 1)) huv
      change nullBilin u' (EuclideanSpace.single (1 : Fin 2) 1) =
        nullBilin v' (EuclideanSpace.single (1 : Fin 2) 1) at h
      simpa [nullBilin_apply, EuclideanSpace.single] using h
    · have h := congrArg (fun L : E₂ →L[ℝ] ℝ => L (EuclideanSpace.single (0 : Fin 2) 1)) huv
      change nullBilin u' (EuclideanSpace.single (0 : Fin 2) 1) =
        nullBilin v' (EuclideanSpace.single (0 : Fin 2) 1) at h
      simpa [nullBilin_apply, EuclideanSpace.single] using h

private def flatNullLorentzian : LorentzianMetric I₂ H₂ where
  toPseudoRiemannianMetric := flatNullMetric
  index_one p := by
    let t : E₂ := EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) (-(1 : ℝ) / 2)
    have ht0 : t 0 = 1 := by norm_num [t, EuclideanSpace.single]
    have ht1 : t 1 = -(1 : ℝ) / 2 := by norm_num [t, EuclideanSpace.single]
    refine ⟨t, ?_, ?_⟩
    · change nullBilin t t = -1
      rw [nullBilin_apply, ht0, ht1]
      norm_num
    · intro u hu hne
      let u' : E₂ := u
      change nullBilin t u' = 0 at hu
      rw [nullBilin_apply, ht0, ht1] at hu
      have heq : u' 1 = u' 0 / 2 := by linarith
      have h0 : u' 0 ≠ 0 := by
        intro hz
        apply hne
        change u' = 0
        ext i
        fin_cases i
        · simpa using hz
        · simp [heq, hz]
      change 0 < nullBilin u' u'
      rw [nullBilin_apply, heq]
      nlinarith [sq_pos_of_ne_zero h0]

/-- An actual null boundary point of the flat Lorentzian half-space: its
induced boundary Gram determinant vanishes, but the directed flux density
of a smooth transverse field is `-1`. This is a local model witness, not a
compact-manifold assertion. -/
theorem null_boundary_flux_witness_halfSpace :
    ∃ (G : LorentzianMetric I₂ H₂) (X : PseudoRiemannianMetric.TangentField I₂ H₂) (p : H₂),
      ContMDiff I₂ (I₂).tangent 1 (T% X) ∧ (I₂).IsBoundaryPoint p ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ boundaryDom (chartAt H₂ p) ∧
      (boundaryGram G.toPseudoRiemannianMetric (chartAt H₂ p) (0 : EuclideanSpace ℝ (Fin 1))).det = 0 ∧
      chartBoundaryFluxDensity G.toPseudoRiemannianMetric (chartAt H₂ p) X (0 : EuclideanSpace ℝ (Fin 1)) = -1 := by
  let p : H₂ := ⟨0, by simp⟩
  let X : PseudoRiemannianMetric.TangentField I₂ H₂ := fun _ => EuclideanSpace.single (0 : Fin 2) 1
  let e := chartAt H₂ p
  let y' : EuclideanSpace ℝ (Fin 1) := 0
  have hpt : e.extend I₂ p = halfSpaceEmbedding 1 y' := by
    change (0 : E₂) = halfSpaceEmbedding 1 0
    rw [map_zero]
  have hps : p ∈ e.source := mem_chart_source H₂ p
  have he : e ∈ IsManifold.maximalAtlas I₂ ∞ H₂ := IsManifold.chart_mem_maximalAtlas p
  have hy' : y' ∈ boundaryDom e := by
    change halfSpaceEmbedding 1 y' ∈ (e.extend I₂).target
    rw [← hpt]
    exact (e.extend I₂).map_source ((e.extend_source (I := I₂)).symm ▸ hps)
  have hbd : (I₂).IsBoundaryPoint p := (isBoundaryPoint_iff_extend_zero he hps).mpr (by
    rw [hpt]; exact halfSpaceEmbedding_zero 1 y')
  have hleft : (e.extend I₂).symm (halfSpaceEmbedding 1 y') = p := by
    rw [← hpt, (e.extend I₂).left_inv ((e.extend_source (I := I₂)).symm ▸ hps)]
  have hdi : mfderiv[range I₂] (e.extend I₂).symm (halfSpaceEmbedding 1 y') =
      ContinuousLinearMap.id ℝ E₂ := by
    rw [← hpt]
    exact mfderivWithin_range_extChartAt_symm (I := I₂)
  have hX : ContMDiff I₂ (I₂).tangent 1 (T% X) := by
    intro s
    rw [contMDiffAt_section]
    have hconst : ContMDiffAt I₂ 𝓘(ℝ, E₂) 1
        (fun _ : H₂ => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) s := contMDiffAt_const
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H₂ s).open_source.mem_nhds (mem_chart_source _ s)] with q _
    change (tangentBundleCore I₂ H₂).coordChange (achart H₂ q) (achart H₂ s) q (X q) = _
    rw [tangentBundleCore_coordChange_model_space]
    rfl
  have hGram : chartGram flatNullMetric e (halfSpaceEmbedding 1 y') = !![0, 1; 1, 0] := by
    ext i j
    rw [chartGram, hdi]
    change nullBilin (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    fin_cases i <;> fin_cases j <;> norm_num [nullBilin_apply, EuclideanSpace.single]
  have hboundary : (boundaryGram flatNullMetric e y').det = 0 := by
    rw [boundaryGram, hGram]
    have hz : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).submatrix Fin.succ Fin.succ) =
        (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j; rfl
    simp [hz]
  have hdensity : chartVolumeDensity flatNullMetric e (halfSpaceEmbedding 1 y') = 1 := by
    rw [chartVolumeDensity, hGram, Matrix.det_fin_two]
    norm_num
  have hcv : chartVecCoord e X (halfSpaceEmbedding 1 y') = EuclideanSpace.single (0 : Fin 2) 1 := by
    unfold chartVecCoord
    rw [hleft]
    change mfderiv I₂ 𝓘(ℝ, E₂) (extChartAt I₂ p) p (X p) = _
    rw [mfderiv_extChartAt_self]
    rfl
  refine ⟨flatNullLorentzian, X, p, hX, hbd, hy', hboundary, ?_⟩
  change chartBoundaryFluxDensity flatNullMetric e X y' = -1
  rw [chartBoundaryFluxDensity, hcv, hdensity]
  norm_num [EuclideanSpace.single]

end TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
