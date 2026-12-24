module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Separability of full Schwartz test spaces in finite dimension

On each fixed compact support the genuine Schwartz topology is induced
by the countable sequence of restricted weighted derivative maps.
These are maps to continuous functions on a compact metrizable space
with finite-dimensional range. Compact cutoffs exhaust the full space.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology TopologicalSpace
open scoped SchwartzMap Topology ContDiff

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration

open WeightedJet CompactCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [HasContDiffBump E]

/-- The actual carrier of the fixed-support Schwartz tests. -/
abbrev supportedTestsSet (K : Set E) : Set 𝓢(E,ℂ) :=
  {f | tsupport (f : E → ℂ) ⊆ K}

abbrev SupportedTests (K : Set E) := ↥(supportedTestsSet K)

/-- On a closed support the same carrier is a complex submodule.
This is used for continuous-linear tested analytic cut distributions. -/
def supportedTestsSubmodule (K : Set E) (hK : IsClosed K) : Submodule ℂ (𝓢(E,ℂ)) where
  carrier := supportedTestsSet K
  zero_mem' := by
    apply closure_minimal ?_ hK
    simp
  add_mem' {a b} ha hb := by
    apply closure_minimal ?_ hK
    intro x hx
    by_contra hk
    have h₁ : a x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hk (ha h))
    have h₂ : b x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hk (hb h))
    exact hx (by change a x+b x=0; rw [h₁,h₂,add_zero])
  smul_mem' c x hx := by
    apply closure_minimal ?_ hK
    intro t ht
    by_contra hnot
    have h0 : x t = 0 := image_eq_zero_of_notMem_tsupport (fun hb => hnot (hx hb))
    exact ht (by change c • x t = 0; rw [h0,smul_zero])

private def compactJets (K : Set E) (f : SupportedTests K) :
    ∀ i : ℕ×ℕ, BoundedContinuousFunction K (Jet E i.2) :=
  fun i => (weightedJet i.1 i.2 f.val).domRestrict K

private theorem jet_zero_outside {K : Set E} (f : SupportedTests K) (k n : ℕ)
    {x : E} (hx : x ∉ K) : weightedJet k n f.val x = 0 := by
  rw [weightedJet_apply]
  have he : iteratedFDeriv ℝ n (f.val : E → ℂ) x = 0 := by
    by_contra hn
    exact hx (f.property (support_iteratedFDeriv_subset n hn))
  rw [he, smul_zero]

private theorem compactJets_continuous (K : Set E) : Continuous (compactJets K) := by
  apply continuous_pi
  intro i
  exact (BoundedContinuousFunction.continuous_compContinuous
    ((ContinuousMap.id E).restrict K)).comp ((continuous_weightedJet i.1 i.2).comp continuous_subtype_val)

private theorem compactJets_inducing (K : Set E) : IsInducing (compactJets K) := by
  apply isInducing_iff_nhds.mpr
  intro f
  apply le_antisymm
  · exact ((compactJets_continuous K).tendsto f).le_comap
  · have h : Tendsto (compactJets K) (comap (compactJets K) (𝓝 (compactJets K f)))
        (𝓝 (compactJets K f)) := tendsto_comap
    apply tendsto_id'.mp
    change Tendsto (fun g : SupportedTests K => g) _ (𝓝 f)
    rw [tendsto_subtype_rng]
    apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ f.val).2
    rintro ⟨k,n⟩ ε hε
    filter_upwards [Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 h (k,n)) ε hε] with g hg
    change SchwartzMap.seminorm ℂ k n (g.val-f.val) < ε
    refine (seminorm_le_weightedJet k n _).trans_lt ?_
    apply lt_of_le_of_lt _ hg
    change ‖weightedJet k n (g.val-f.val)‖ ≤ dist (compactJets K g (k,n)) (compactJets K f (k,n))
    apply BoundedContinuousFunction.norm_le (by positivity) |>.2
    intro x
    have hx : weightedJet k n (g.val-f.val) x =
        weightedJet k n g.val x - weightedJet k n f.val x := congrArg
      (fun u : BoundedContinuousFunction E (Jet E n) => u x) (map_sub (weightedJetLinearMap k n) g.val f.val)
    rw [hx]
    by_cases hxK : x ∈ K
    · simpa [compactJets, dist_eq_norm] using
        (BoundedContinuousFunction.dist_coe_le_dist (f:=compactJets K g (k,n))
          (g:=compactJets K f (k,n)) ⟨x,hxK⟩)
    · rw [jet_zero_outside g k n hxK, jet_zero_outside f k n hxK, sub_zero, norm_zero]
      exact dist_nonneg

private theorem supportedTests_secondCountable (K : Set E) (hK : IsCompact K) :
    SecondCountableTopology (SupportedTests K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI (n : ℕ) : FiniteDimensional ℝ (Jet E n) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear : Jet E n →ₗ[ℝ]
        MultilinearMap ℝ (fun _ : Fin n => E) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  letI (i : ℕ×ℕ) : SecondCountableTopology (BoundedContinuousFunction K (Jet E i.2)) := by
    let u := ContinuousMap.equivBoundedOfCompact K (Jet E i.2)
    have hu : IsEmbedding u := (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact K (Jet E i.2)).isEmbedding
    exact (hu.toHomeomorphOfSurjective u.surjective).symm.isEmbedding.secondCountableTopology
  exact (compactJets_inducing K).secondCountableTopology

/-- The actual finite-dimensional Schwartz Fréchet space is separable. -/
theorem schwartz_separable : SeparableSpace 𝓢(E,ℂ) := by
  let S (j : ℕ) : Set 𝓢(E,ℂ) := supportedTestsSet (Metric.closedBall 0 (j:ℝ))
  have hS (j : ℕ) : IsSeparable (S j) := by
    letI : SecondCountableTopology (S j) := supportedTests_secondCountable _ (isCompact_closedBall (0:E) (j:ℝ))
    exact IsSeparable.of_subtype _
  have hU : IsSeparable (⋃ j, S j) := IsSeparable.iUnion hS
  apply isSeparable_univ_iff.mp
  apply hU.closure.mono
  intro f _
  let b : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩
  let c : E → ℂ := fun x => b x
  have hs : HasCompactSupport c := by
    refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport ?_
    intro x hx
    apply subset_closure
    simpa [c, Function.mem_support] using hx
  have hd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff
  have h0 : c 0 = 1 := by
    simp [c, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))]
  have ht := (dilationSchwartzCutoff_tendsto c hs hd h0 f).mono_left
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hcs := compactSupport_dilationSchwartzCutoff c hs hd f ht
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hcs.isBounded
  obtain ⟨j,hj⟩ := exists_nat_ge r
  exact mem_iUnion.mpr ⟨j, hr.trans (Metric.closedBall_subset_closedBall hj)⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration
