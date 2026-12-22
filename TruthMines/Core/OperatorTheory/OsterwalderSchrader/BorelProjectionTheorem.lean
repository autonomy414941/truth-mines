module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelCountable
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelIntersection

/-! # The global spectral resolution of a representation of C(K) on Hilbert space -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution

open MeasureTheory SpacetimeSpectrum

variable {K H : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Rep" => C(K,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)

theorem projection_diagonal (Φ : Rep) (x : H) (b : Event K) :
    inner ℂ x (projection Φ b x) = (((vectorMeasure Φ x) b.val).toReal : ℂ) := by
  let μ := vectorMeasure Φ x
  let W := stateEmbedding Φ x
  let q := ContinuousMap.toLp 2 μ ℂ (1 : C(K,ℂ))
  have hq : W q = x := by change stateEmbedding Φ x (ContinuousMap.toLp 2 _ ℂ 1) = x; rw [stateEmbedding_test,map_one]; rfl
  calc
    _ = inner ℂ (W q) (W (indicatorVector μ b)) := by rw [hq]; rfl
    _ = inner ℂ q (indicatorVector μ b) := W.inner_map_map q _
    _ = ∫ k, b.val.indicator (fun _ => (1:ℂ)) k ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [indicatorVector_ae μ b,ContinuousMap.coeFn_toLp (p:=2) μ (𝕜:=ℂ) (1:C(K,ℂ))]
        with k hb he
      change inner ℂ ((ContinuousMap.toLp 2 μ ℂ (1:C(K,ℂ))) k) ((indicatorVector μ b) k) = _
      rw [hb,he]
      simp [RCLike.inner_apply]
    _ = _ := by rw [integral_indicator b.property]; simp [μ,Measure.real]

private theorem empty_projection (Φ : Rep) : projection Φ ⟨∅,MeasurableSet.empty⟩ = 0 := by
  ext x
  let μ := vectorMeasure Φ x
  have h : indicatorVector μ ⟨∅,MeasurableSet.empty⟩ = 0 := by
    apply Lp.ext
    filter_upwards [indicatorVector_ae μ ⟨∅,MeasurableSet.empty⟩,Lp.coeFn_zero ℂ 2 μ] with k a z
    have ha : (indicatorVector μ ⟨∅,MeasurableSet.empty⟩) k = 0 := by simpa using a
    exact ha.trans (by simpa using z.symm)
  change stateEmbedding Φ x (indicatorVector μ _) = 0
  rw [h,map_zero]

private theorem univ_projection (Φ : Rep) : projection Φ ⟨Set.univ,MeasurableSet.univ⟩ = 1 := by
  ext x
  let μ := vectorMeasure Φ x
  have h : indicatorVector μ ⟨Set.univ,MeasurableSet.univ⟩ = ContinuousMap.toLp 2 μ ℂ (1:C(K,ℂ)) := by
    apply Lp.ext
    filter_upwards [indicatorVector_ae μ ⟨Set.univ,MeasurableSet.univ⟩,
      ContinuousMap.coeFn_toLp (p:=2) μ (𝕜:=ℂ) (1:C(K,ℂ))] with k ha hb
    have ha₁ : (indicatorVector μ ⟨Set.univ,MeasurableSet.univ⟩) k = 1 := by simpa using ha
    exact ha₁.trans (by simpa using hb.symm)
  change stateEmbedding Φ x (indicatorVector μ _) = x
  rw [h,stateEmbedding_test,map_one]; rfl

/-- The commutative spectral theorem in normalized, *strongly* countably additive
projection-valued form. There is no cyclicity or separability assumption on H. -/
theorem existsUnique_spectral_resolution (Φ : Rep) :
    ∃! P : Family K H, IsResolution (vectorMeasure Φ) P := by
  let P := projection Φ
  have a : ∀ (x : H) (b : Event K), inner ℂ x ((P b).adjoint x) =
      (((vectorMeasure Φ x) b.val).toReal : ℂ) := by
    intro x b
    rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (P b x) x]
    change starRingEnd ℂ (inner ℂ x (projection Φ b x)) = _
    rw [projection_diagonal]; simp
  have h := eq_of_diagonal (vectorMeasure Φ) a (projection_diagonal Φ)
  refine ⟨P,⟨empty_projection Φ,univ_projection Φ,fun b => ?_,projection_inter Φ,?_,projection_diagonal Φ⟩,?_⟩
  · exact congrFun h b
  · intro b hd x
    exact (stateEmbedding Φ x).toContinuousLinearMap.hasSum
      (hasSum_indicatorVector (vectorMeasure Φ x) b hd)
  · intro Q hQ
    exact eq_of_diagonal (vectorMeasure Φ) hQ.diagonal (projection_diagonal Φ)

/-- The unique PVM recovers all continuous matrix coefficients of the representation. -/
theorem continuous_representation_spectral_theorem (Φ : Rep) : HasProjectionCalculus Φ :=
  ⟨existsUnique_spectral_resolution Φ,integral_vectorMeasure Φ⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution
