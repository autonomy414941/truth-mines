/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Completeness for the actual weighted Schwartz test space

The standard closed-jet proof of Schwartz completeness, used for the
uniform boundedness argument on the separated test subspaces in
the continuum floor/reflection passage. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped SchwartzMap Topology ContDiff BoundedContinuousFunction Uniformity
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet

namespace TruthMines.Results.YangMills4DMassGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Completeness in the original topology, rather than a replacement norm. -/
theorem actualSchwartz_complete : CompleteSpace (𝓢(E, ℂ)) := by
  classical
  constructor
  intro l hl
  let _ : l.NeBot := hl.1
  have hlim (k n : ℕ) : ∃ g : E →ᵇ Jet E n,
      Tendsto (weightedJet k n) l (𝓝 g) := by
    have hu : UniformContinuous (weightedJet k n : 𝓢(E, ℂ) → E →ᵇ Jet E n) := by
      apply Metric.uniformity_basis_dist.tendsto_right_iff.2
      intro ε hε
      rw [uniformity_eq_comap_nhds_zero]
      have hb : {f : 𝓢(E, ℂ) | SchwartzMap.seminorm ℂ k n f < ε} ∈ 𝓝 0 := by
        have ht := ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k,n)).tendsto
          (0 : 𝓢(E, ℂ))
        exact ht.eventually (Iio_mem_nhds (by simpa using hε))
      filter_upwards [preimage_mem_comap hb] with q hq
      change dist (weightedJet k n q.1) (weightedJet k n q.2) < ε
      change SchwartzMap.seminorm ℂ k n (q.2-q.1) < ε at hq
      rw [dist_comm]
      apply lt_of_le_of_lt _ hq
      apply (BoundedContinuousFunction.dist_le (apply_nonneg _ _)).2
      intro x
      rw [dist_eq_norm]
      have hjet := congrArg (fun v : E →ᵇ Jet E n => v x)
        (map_sub (weightedJetLinearMap k n) q.2 q.1)
      change weightedJet k n (q.2-q.1) x =
        weightedJet k n q.2 x - weightedJet k n q.1 x at hjet
      rw [← hjet]
      exact ((weightedJet k n (q.2-q.1)).norm_coe_le_norm x).trans
        (weightedJet_norm_le_seminorm k n (q.2-q.1))
    exact CompleteSpace.complete (hl.map hu)
  choose g hg using hlim
  have hgu (k n : ℕ) : TendstoUniformly
      (fun (f : 𝓢(E, ℂ)) x => weightedJet k n f x) (fun x => g k n x) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hg k n)
  let p : E → FormalMultilinearSeries ℝ E ℂ := fun x n => g 0 n x
  let f : E → ℂ := fun x => (p x 0).curry0
  have hp : HasFTaylorSeriesUpTo ∞ f p := by
    constructor
    · intro x
      rfl
    · intro n hn x
      let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ
      have hder := C.isometry.uniformContinuous.comp_tendstoUniformly (hgu 0 (n+1))
      have hv : TendstoUniformly
          (fun (u : 𝓢(E, ℂ)) y => iteratedFDeriv ℝ n (u : E → ℂ) y)
          (fun y => p y n) l := by
        simpa [p] using hgu 0 n
      have hder' : TendstoUniformly
          (fun (u : 𝓢(E, ℂ)) y => C (iteratedFDeriv ℝ (n+1) (u : E → ℂ) y))
          (fun y => C (p y (n+1))) l := by
        simpa [Function.comp_def, p] using hder
      exact hasFDerivAt_of_tendstoUniformly hder'
        (fun u y => u.smooth'.ftaylorSeries.fderiv n hn y)
        (fun y => hv.tendsto_at y) x
    · intro n _
      exact (g 0 n).continuous
  have he (k n : ℕ) (x : E) : g k n x = ‖x‖^k • p x n := by
    apply tendsto_nhds_unique ((hgu k n).tendsto_at x)
    simpa [p, weightedJet_apply] using ((hgu 0 n).tendsto_at x).const_smul (‖x‖^k)
  let F : 𝓢(E, ℂ) :=
    { toFun := f
      smooth' := hp.contDiff
      decay' := fun k n => ⟨‖g k n‖, fun x => by
        have hb := (g k n).norm_coe_le_norm x
        rw [he, hp.eq_iteratedFDeriv (by simp), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)] at hb
        exact hb⟩ }
  have hF (k n : ℕ) : weightedJet k n F = g k n := by
    ext x
    rw [weightedJet_apply, he, hp.eq_iteratedFDeriv (by simp)]
    rfl
  refine ⟨F, (schwartz_withSeminorms ℂ E ℂ).tendsto_nhds id F |>.2 ?_⟩
  rintro ⟨k,n⟩ ε hε
  filter_upwards [(Metric.tendsto_nhds.1 (hg k n) ε hε)] with u hu
  change SchwartzMap.seminorm ℂ k n (u-F) < ε
  apply lt_of_le_of_lt (seminorm_le_weightedJet k n (u-F))
  change ‖weightedJetLinearMap k n (u-F)‖ < ε
  rw [map_sub]
  change ‖weightedJet k n u - weightedJet k n F‖ < ε
  rw [hF]
  apply lt_of_le_of_lt _ hu
  apply (BoundedContinuousFunction.norm_le (dist_nonneg)).2
  intro x
  change ‖weightedJet k n u x - g k n x‖ ≤ _
  rw [← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist x

end TruthMines.Results.YangMills4DMassGap