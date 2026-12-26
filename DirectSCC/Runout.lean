module

public import DirectSCC.Trace
import TruthMines.Results.AsymptoticallyKasnerInextendibility.BoundaryBoxChart

/-! # The intrinsic timelike curve determined by an exit -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.WeakNullPatchEnergy
open TruthMines.Results.NullFaceAttachment

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
  [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {G : LorentzianMetric I₄ M} {T : TimeOrientation G}
  {G' : ContinuousLorentzianMetric4 N} {ι : M → N} {γ : ℝ → N}

open AsymptoticallyKasnerInextendibility in
lemma smooth_lift (h : IsProperC0W12LocExtension4 G G' ι)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ) {x : ℝ → M} {s : ℝ} (he : ι ∘ x =ᶠ[𝓝 s] γ) :
    ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ x s := by
  let c := chartAt Vec4 (γ s)
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ N := IsManifold.chart_mem_maximalAtlas (γ s)
  let e := pullbackChart4 (proper h) c hc (x s)
  have he' : x s ∈ e.source := by
    change ι (x s) ∈ c.source
    rw [show ι (x s) = γ s from he.self_of_nhds]
    exact mem_chart_source _ _
  have hs : γ s ∈ c.source := mem_chart_source _ _
  have ht : c (γ s) ∈ e.target := by
    rw [← he.self_of_nhds]
    exact e.map_source he'
  apply ((contMDiffAt_symm_of_mem_maximalAtlas
    (pullbackChart4_mem_maximalAtlas (proper h) c hc (x s)) ht).comp s
      ((contMDiffAt_of_mem_maximalAtlas hc hs).comp s hγ.contMDiffAt)).congr_of_eventuallyEq
  filter_upwards [he, hγ.continuous.continuousAt.eventually (c.open_source.eventually_mem hs)]
    with t ht ht'
  dsimp only [comp_apply] at *
  rw [← ht]
  exact (e.left_inv (x := x t) (show ι (x t) ∈ c.source from ht.symm ▸ ht')).symm

lemma escape (h : IsProperC0W12LocExtension4 G G' ι)
    (hγ : Continuous γ) (ho : γ 1 ∉ range ι) {x : ℝ → M}
    (he : ∀ᶠ s in 𝓝[<] (1:ℝ), ι (x s) = γ s) :
    Tendsto x (𝓝[<] 1) (cocompact M) := by
  intro U hU
  change ∀ᶠ s in 𝓝[<] (1:ℝ), x s ∈ U
  obtain ⟨K, hK, hKU⟩ := mem_cocompact.mp hU
  have hi : γ 1 ∈ (ι '' K)ᶜ := fun h => ho (image_subset_range _ _ h)
  filter_upwards [he, (hγ.continuousWithinAt (s := Iio 1)).tendsto.eventually
    ((hK.image h.smooth_emb.continuous).isClosed.isOpen_compl.eventually_mem hi)] with s hs hs'
  exact hKU fun h => hs' ⟨x s,h,hs⟩

lemma lift_timelike (h : IsProperC0W12LocExtension4 G G' ι)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ) {x : ℝ → M} {s : ℝ} (he : ι ∘ x =ᶠ[𝓝 s] γ)
    (ht : G'.form (γ s) (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s) < 0)
    (hf : G'.form (ι (x s)) (mfderiv I₄ I₄ ι (x s) (T.field (x s)))
      (curveVelocity (I := I₄) γ s) < 0) :
    G.form (x s) (curveVelocity (I := I₄) x s) (curveVelocity (I := I₄) x s) < 0 ∧
      G.form (x s) (T.field (x s)) (curveVelocity (I := I₄) x s) < 0 := by
  have heq := he.symm.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := I₄)
  have hc := mfderiv_comp s (h.smooth_emb.contMDiffAt.mdifferentiableAt (by simp))
    ((smooth_lift h hγ he).mdifferentiableAt (by simp))
  rw [hc] at heq
  unfold curveVelocity at *
  rw [heq, ← he.self_of_nhds] at ht
  rw [heq] at hf
  rw [← h.isometry, ← h.isometry]
  exact ⟨ht,hf⟩

end Direct
end TruthMines.Results.StrongCosmicCensorship
