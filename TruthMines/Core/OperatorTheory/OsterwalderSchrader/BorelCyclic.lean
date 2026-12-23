module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelIndicator
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicGram
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeIntertwining

/-!
# Realizing every vector-state L² space in the original Hilbert space

The existing Gram-extension argument is applied to all continuous functions on
an arbitrary compact metric space. This needs neither a countable eigenbasis nor
a distinguished cyclic state in the physical Hilbert space.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution

open MeasureTheory SpacetimeSpectrum
open scoped ENNReal

variable {K H : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Rep" => C(K,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)

/-- A global resolution with exact diagonal event weights and all continuous
matrix coefficients. Packaging the interface also permits direct specializations
to large concrete Hilbert types without re-elaborating the entire construction. -/
def HasProjectionCalculus (Φ : Rep) : Prop :=
  (∃! P : Family K H, IsResolution (vectorMeasure Φ) P) ∧
    ∀ (x : H) (g : C(K,ℂ)), (∫ k, g k ∂(vectorMeasure Φ x)) = inner ℂ x (Φ g x)

/-- Every scalar spectral L² space embeds isometrically through its original vector. -/
theorem exists_state_embedding (Φ : Rep) (x : H) :
    ∃ W : Lp ℂ 2 (vectorMeasure Φ x) →ₗᵢ[ℂ] H,
      ∀ f : C(K,ℂ), W (ContinuousMap.toLp 2 (vectorMeasure Φ x) ℂ f) = Φ f x := by
  classical
  let ν := vectorMeasure Φ x
  let u := fun f : C(K,ℂ) => ContinuousMap.toLp 2 ν ℂ f
  let v := fun f : C(K,ℂ) => Φ f x
  have h : DenseRange u := ContinuousMap.toLp_denseRange ℂ ν ℂ (by norm_num)
  have hu : DenseRange (Finsupp.linearCombination ℂ u) := by
    apply h.mono
    rintro _ ⟨f,rfl⟩
    exact ⟨Finsupp.single f 1,by simp⟩
  obtain ⟨V,hV⟩ := CyclicSpectrum.exists_gram_equivalence u v hu (vectorMeasure_gram Φ x)
  let E := (Submodule.span ℂ (Set.range v)).topologicalClosure
  let L : Lp ℂ 2 ν →L[ℂ] H := E.subtypeL.comp V.toLinearIsometry.toContinuousLinearMap
  let W : Lp ℂ 2 ν →ₗᵢ[ℂ] H := ⟨L.toLinearMap, fun g => V.norm_map g⟩
  exact ⟨W,hV⟩

/-- The evaluation of an arbitrary square-integrable function in one vector state. -/
def stateEmbedding (Φ : Rep) (x : H) : Lp ℂ 2 (vectorMeasure Φ x) →ₗᵢ[ℂ] H :=
  (exists_state_embedding Φ x).choose

@[simp] theorem stateEmbedding_test (Φ : Rep) (x : H) (f : C(K,ℂ)) :
    stateEmbedding Φ x (ContinuousMap.toLp 2 (vectorMeasure Φ x) ℂ f) = Φ f x :=
  (exists_state_embedding Φ x).choose_spec f

/-- This is still only a vector assignment. Its linearity in x is proved using simultaneous
indicator approximation rather than assumed for the independently constructed embeddings. -/
def projectedVector (Φ : Rep) (b : Event K) (x : H) : H :=
  stateEmbedding Φ x (indicatorVector (vectorMeasure Φ x) b)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution
