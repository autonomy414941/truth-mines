/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Local factorial bounds imply real analyticity

The general Taylor criterion is shared with the Euclidean analytic
representative construction. The proof uses the native integral
Taylor remainder and the actual formal multilinear series.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal NNReal

namespace TruthMines.Core.Analysis.AnalyticJetBounds

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Uniform factorial bounds for the actual derivatives on an open set
imply a genuine convergent real Taylor series at every point. -/
theorem analyticOnNhd_of_local_jet_bound {f : E → G} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A)
    (hD : ∀ k (x : E), x ∈ U → ‖iteratedFDeriv ℝ k f x‖ ≤ C*A^k*(k.factorial : ℝ)) :
    AnalyticOnNhd ℝ f U := by
  intro x hx
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU x hx
  let ρ : ℝ≥0 := ⟨min (ε/2) (1/(4*A)), le_min (by positivity) (by positivity)⟩
  have hρ : 0 < (ρ : ℝ) := lt_min (by positivity) (by positivity)
  have hρe : (ρ : ℝ) ≤ ε/2 := min_le_left _ _
  have hρA : (ρ : ℝ) ≤ 1/(4*A) := min_le_right _ _
  have hρA' : 2*A*(ρ : ℝ) ≤ 1/2 := by
    have he := (le_div_iff₀ (show 0 < 4*A by positivity)).mp hρA
    linarith
  let p : FormalMultilinearSeries ℝ E G := fun k => ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f x
  have hp (k : ℕ) : ‖p k‖ ≤ C*A^k := by
    have hpos : 0 < (k.factorial : ℝ) := by positivity
    change ‖((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, div_le_iff₀ hpos]
    exact hD k x hx
  have hpρ : (ρ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound C fun k => ?_
    calc
      _ ≤ (C*A^k)*(ρ : ℝ)^k := mul_le_mul_of_nonneg_right (hp k) (by positivity)
      _ = C*(A*(ρ : ℝ))^k := by rw [mul_pow,mul_assoc]
      _ ≤ C := by
        apply mul_le_of_le_one_right hC
        exact pow_le_one₀ (by positivity) (by nlinarith [hρA',mul_nonneg hA.le hρ.le])
  refine ⟨p,ρ,⟨hpρ,by exact_mod_cast hρ,?_⟩⟩
  intro y hy
  have hny : ‖y‖ < (ρ : ℝ) := by
    simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
  let u := 2*A*‖y‖
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp only [u]
    have he := mul_le_mul_of_nonneg_left hny.le (show 0 ≤ 2*A by positivity)
    linarith
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x+t•y ∈ U := by
    apply hεU
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (by linarith)
  have hJ (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ k f (x+t•y) (fun _ => y)‖ ≤ C*A^k*(k.factorial : ℝ)*‖y‖^k := by
    refine ((iteratedFDeriv ℝ k f (x+t•y)).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hD k _ (hz t ht)) (by positivity)
  have hrem (n : ℕ) :
      ‖f (x+y) - ∑ k ∈ Finset.range (n+1), p k (fun _ => y)‖ ≤ C*u^(n+1) := by
    let Q := fun t : ℝ => (1-t)^n • iteratedFDeriv ℝ (n+1) f (x+t•y) (fun _ => y)
    rw [map_add_eq_sum_add_integral_iteratedFDeriv (n := n)
      (fun t ht => (hf.contDiffAt (hU.mem_nhds (hz t ht))).of_le (by simp))]
    simp only [p, smul_apply]
    change ‖(_ + (n.factorial : ℝ)⁻¹ • (∫ t in (0:ℝ)..1, Q t)) - _‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    let D := C*A^(n+1)*((n+1).factorial : ℝ)*‖y‖^(n+1)
    have hQ : ∀ t ∈ Icc (0:ℝ) 1, ‖Q t‖ ≤ D := by
      intro t ht
      dsimp only [Q]
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by linarith [ht.2])
        (by linarith [ht.1]))).trans (hJ _ _ ht)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := Q) (a := (0:ℝ)) (b := 1) (C := D) (fun t ht => hQ t (by simpa only [uIcc_of_le zero_le_one] using (uIoc_subset_uIcc ht)))
    rw [sub_zero,abs_one,mul_one] at hi
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * D := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (n+1 : ℝ)*(C*(A*‖y‖)^(n+1)) := by
        dsimp only [D]
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
        field_simp
      _ ≤ (2:ℝ)^(n+1)*(C*(A*‖y‖)^(n+1)) := by
        have ht (j : ℕ) : (j:ℝ) ≤ (2:ℝ)^j := by
          exact_mod_cast j.lt_two_pow_self.le
        exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_succ] using ht (n+1)) (by positivity)
      _ = C*u^(n+1) := by dsimp only [u]; simp only [mul_pow]; ring
  have hyA : A*‖y‖ < 1 := by dsimp [u] at hu1; nlinarith [mul_nonneg hA.le (norm_nonneg y)]
  have habs : Summable (fun k => ‖p k (fun _ => y)‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hyA).mul_left C).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun k => ?_)
    calc
      _ ≤ ‖p k‖*‖y‖^k := by simpa using (p k).le_opNorm (fun _ => y)
      _ ≤ (C*A^k)*‖y‖^k := mul_le_mul_of_nonneg_right (hp k) (by positivity)
      _ = _ := by rw [mul_pow,mul_assoc]
  let S := fun n => ∑ k ∈ Finset.range (n+1), p k (fun _ => y)
  have hS₁ : Tendsto S atTop (𝓝 (∑' k, p k (fun _ => y))) :=
    ((hasSum_iff_tendsto_nat_of_summable_norm habs).mp habs.of_norm.hasSum).comp
      (tendsto_add_atTop_nat 1)
  have hS₂ : Tendsto S atTop (𝓝 (f (x+y))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht : Tendsto (fun n : ℕ => C*u^(n+1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hu hu1).comp
        (tendsto_add_atTop_nat 1)).const_mul C
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
    rw [norm_sub_rev]
    exact hrem n
  rw [← tendsto_nhds_unique hS₁ hS₂]
  exact habs.of_norm.hasSum

end TruthMines.Core.Analysis.AnalyticJetBounds
