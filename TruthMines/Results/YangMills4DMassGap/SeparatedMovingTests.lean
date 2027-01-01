/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Statement
public import TruthMines.Results.YangMills4DMassGap.SchwartzFrechet

/-! # Moving Schwartz tests in the true separated-support topology
The fixed closed support subspace is complete. Pointwise convergence on
it yields Banach--Steinhaus, without a bound on the running observable norms. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped SchwartzMap Topology BoundedContinuousFunction Uniformity
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet

namespace TruthMines.Results.YangMills4DMassGap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The genuine Schwartz functions vanishing off a prescribed set. -/
def supportSubmodule (s : Set E) : Submodule ℂ 𝓢(E, ℂ) where
  carrier := {f | ∀ x ∉ s, f x = 0}
  zero_mem' := by simp
  add_mem' hf hg := by intro x hx; simp [hf x hx, hg x hx]
  smul_mem' c _ hf := by intro x hx; simp [hf x hx]

theorem mem_supportSubmodule_iff {s : Set E} (hs : IsClosed s)
    (f : 𝓢(E, ℂ)) : f ∈ supportSubmodule s ↔ tsupport (f : E → ℂ) ⊆ s := by
  constructor
  · intro h
    apply closure_minimal _ hs
    intro x hx
    by_contra hn
    exact hx (h x hn)
  · intro h x hx
    by_contra hn
    exact hx (h (subset_tsupport _ hn))

private theorem supportSubmodule_closed (s : Set E) :
    IsClosed (supportSubmodule s : Set 𝓢(E, ℂ)) := by
  have hEval (x : E) : Continuous (fun f : 𝓢(E, ℂ) => f x) := by
    have h := (continuous_eval_const x).comp (continuous_weightedJet 0 0)
    have hc := (continuousMultilinearCurryFin0 ℝ E ℂ).continuous.comp h
    convert hc using 1
    funext f
    change f x = continuousMultilinearCurryFin0 ℝ E ℂ (weightedJet 0 0 f x)
    simp [weightedJet_apply, iteratedFDeriv_zero_eq_comp]
  rw [show (supportSubmodule s : Set 𝓢(E, ℂ)) =
      ⋂ x : E, ⋂ (_ : x ∉ s), {f : 𝓢(E, ℂ) | f x = 0} by
    ext f; simp [supportSubmodule]]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hEval x) continuous_const

/-- A moving-test limit from pointwise convergence solely on the closed
support submodule. The moving tests need only eventually lie in it. -/
theorem moving_supported_test_tendsto (s : Set E)
    (K : ℕ → 𝓢(E, ℂ) →L[ℂ] ℂ) (L : 𝓢(E, ℂ) →L[ℂ] ℂ)
    (hK : ∀ f ∈ supportSubmodule s, Tendsto (fun n => K n f) atTop (𝓝 (L f)))
    (f : 𝓢(E, ℂ)) (hf : f ∈ supportSubmodule s) (g : ℕ → 𝓢(E, ℂ))
    (hg : Tendsto g atTop (𝓝 f))
    (hgs : ∀ᶠ n in atTop, g n ∈ supportSubmodule s) :
    Tendsto (fun n => K n (g n)) atTop (𝓝 (L f)) := by
  classical
  let _ := actualSchwartz_complete (E := E)
  let S := supportSubmodule s
  let _ : CompleteSpace S := (supportSubmodule_closed s).completeSpace_coe
  let _ : IsUniformAddGroup S := S.toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology (𝓢(E, ℂ)) :=
    (schwartz_withSeminorms ℂ E ℂ).firstCountableTopology
  let _ : (uniformity (𝓢(E, ℂ))).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let _ : (uniformity S).IsCountablyGenerated := by
    rw [← isUniformEmbedding_subtype_val.comap_uniformity]
    infer_instance
  let F : ℕ → S →L[ℂ] ℂ := fun n => (K n).comp S.subtypeL
  have hF (x : S) : Tendsto (fun n => F n x) atTop (𝓝 (L x)) := hK x x.property
  have hEq : UniformEquicontinuous (fun n => (F n : S → ℂ)) :=
    PolynormableSpace.banach_steinhaus (fun x => (hF x).isVonNBounded_range ℂ)
  let fS : S := ⟨f,hf⟩
  let gS (n : ℕ) : S := if h : g n ∈ S then ⟨g n,h⟩ else fS
  have hgf : ∀ᶠ n in atTop, (gS n : 𝓢(E, ℂ)) = g n := by
    filter_upwards [hgs] with n hn
    simp [gS, S, hn]
  have hgS : Tendsto gS atTop (𝓝 fS) := by
    apply tendsto_subtype_rng.mpr
    exact hg.congr' (hgf.mono fun _ h => h.symm)
  have ht : Tendsto (fun n => F n (gS n) - F n fS) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hb := (Metric.equicontinuousAt_iff_right.mp (hEq.equicontinuous fS)) ε hε
    filter_upwards [hgS.eventually hb] with n hn
    simpa [dist_eq_norm, norm_sub_rev] using hn n
  have ht' := ht.add (hF fS)
  simp only [sub_add_cancel, zero_add] at ht'
  apply ht'.congr'
  filter_upwards [hgf] with n hn
  change K n (gS n : 𝓢(E, ℂ)) = K n (g n)
  rw [hn]

/-- Actual cones of uniformly noncoincident tuples. -/
def separatedTuples (n : ℕ) (δ : ℝ) : Set (Fin n → Euclidean4) :=
  {x | ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖}

theorem separatedTuples_closed (n : ℕ) (δ : ℝ) : IsClosed (separatedTuples n δ) := by
  rw [show separatedTuples n δ = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
      {x | δ ≤ ‖x i - x j‖} by ext x; simp [separatedTuples]]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_apply i).sub (continuous_apply j)).norm

/-- The moving-test assertion of the floor-sampling proof: independent
vanishing translations of the insertion arguments preserve the limit. -/
theorem separated_moving_test_tendsto {n : ℕ}
    (K : ℕ → Test n →L[ℂ] ℂ) (L : Test n →L[ℂ] ℂ)
    (hK : ∀ f, UniformlyNonCoincident f → Tendsto (fun k => K k f) atTop (𝓝 (L f)))
    (f : Test n) (hf : UniformlyNonCoincident f)
    (a : ℕ → Fin n → Euclidean4) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => K k (f.compSubConstCLM ℂ (a k))) atTop (𝓝 (L f)) := by
  obtain ⟨δ,hδ,hf⟩ := hf
  let s := separatedTuples n (δ/2)
  have hs : IsClosed s := separatedTuples_closed n _
  have hf' : f ∈ supportSubmodule s := (mem_supportSubmodule_iff hs f).2 (fun x hx i j hij => by
    exact (by linarith : δ/2 ≤ δ).trans (hf x hx i j hij))
  have hsmall : ∀ᶠ k in atTop, ‖a k‖ < δ/4 := by
    have h : Tendsto (fun k=>‖a k‖) atTop (𝓝 0) := by simpa only [norm_zero] using ha.norm
    exact h.eventually_lt_const (by linarith : 0 < δ/4)
  have ht : Tendsto (fun k=>f.compSubConstCLM ℂ (a k)) atTop (𝓝 f) := by
    simpa only [Function.comp_def, SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply]
      using ((translation_parameter_continuous f).continuousAt (x:=0)).tendsto.comp ha
  refine moving_supported_test_tendsto s K L ?_ f hf' _ ht ?_
  · intro g hg
    exact hK g ⟨δ/2,by positivity,(mem_supportSubmodule_iff hs g).1 hg⟩
  · filter_upwards [hsmall] with k hk
    intro x hx
    change f (x-a k) = 0
    by_contra hn
    apply hx
    intro i j hij
    have h := hf (x-a k) (subset_tsupport _ hn) i j hij
    have hi := norm_le_pi_norm (a k) i
    have hj := norm_le_pi_norm (a k) j
    have htri := norm_sub_le (a k i) (a k j)
    have hh := norm_sub_le (x i-x j) (a k i-a k j)
    change δ ≤ ‖(x i-a k i)-(x j-a k j)‖ at h
    rw [show (x i-a k i)-(x j-a k j) = (x i-x j)-(a k i-a k j) by abel] at h
    linarith

end
end TruthMines.Results.YangMills4DMassGap