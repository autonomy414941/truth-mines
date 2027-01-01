/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.LowerCompact
public import TruthMines.Core.Analysis.HolderSpaces.CompactSupportJets
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Ehrling interpolation for Hölder functions with common compact support -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped ContDiff NNReal Topology BoundedContinuousFunction

namespace TruthMines.Core.Analysis.HolderSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} {α : ℝ≥0}

omit [FiniteDimensional ℝ E] in
/-- The ordinary supremum norm of the underlying function, expressed
using its zeroth genuine derivative jet. -/
def BoundedHolder.uniformNorm (u : BoundedHolder E ℝ m α) : ℝ := ‖u.val.1 0‖

omit [FiniteDimensional ℝ E] in
theorem BoundedHolder.uniformNorm_nonneg (u : BoundedHolder E ℝ m α) : 0 ≤ u.uniformNorm :=
  norm_nonneg (u.val.1 0)

omit [FiniteDimensional ℝ E] in
theorem BoundedHolder.norm_apply_le_uniformNorm (u : BoundedHolder E ℝ m α) (x : E) :
    ‖u x‖ ≤ u.uniformNorm := by
  have h := BoundedContinuousFunction.norm_coe_le_norm (u.val.1 0) x
  rw [← u.iteratedFDeriv_eq_jet] at h
  change ‖iteratedFDeriv ℝ 0 (u : E → ℝ) x‖ ≤ _ at h
  rw [norm_iteratedFDeriv_zero] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem BoundedHolder.uniformNorm_smul_le (c : ℝ) (u : BoundedHolder E ℝ m α) :
    (c • u).uniformNorm ≤ ‖c‖*u.uniformNorm := by
  rw [BoundedHolder.uniformNorm]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) u.uniformNorm_nonneg)).2
  intro x
  rw [← (c • u).iteratedFDeriv_eq_jet]
  change ‖iteratedFDeriv ℝ 0 ((c • u) : E → ℝ) x‖ ≤ _
  rw [norm_iteratedFDeriv_zero,Pi.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (u.norm_apply_le_uniformNorm x) (norm_nonneg _)

/-- Compactly supported big Hölder functions satisfy the small-constant
interpolation estimate uniformly for a fixed compact support. -/
theorem compactSupport_Ehrling (hα : 0 < α) (hα₁ : α < 1)
    {ε : ℝ} (hε : 0 < ε) (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BoundedHolder E ℝ (m+1) α, (∀ x∉K,u x=0) →
      ‖u.lowerHolder (Nat.le_succ m) hα₁.le‖ ≤ ε*‖u‖+C*u.uniformNorm := by
  by_contra! h
  have he (n : ℕ) := h ((n:ℝ)+1) (by positivity)
  choose f hs hf using he
  let a (n : ℕ) := ‖(f n).lowerHolder (Nat.le_succ m) hα₁.le‖
  have ha (n : ℕ) : 0 < a n :=
    (add_nonneg (mul_nonneg hε.le (norm_nonneg _))
      (mul_nonneg (by positivity) ((f n).uniformNorm_nonneg))).trans_lt (hf n)
  let u : ℕ → BoundedHolder E ℝ (m+1) α := fun n => (a n)⁻¹ • f n
  have hnorm (n : ℕ) : ‖(u n).lowerHolder (Nat.le_succ m) hα₁.le‖ = 1 := by
    change ‖BoundedHolder.lowerCLM (Nat.le_succ m) hα₁.le (u n)‖ = 1
    rw [show u n = (a n)⁻¹ • f n from rfl,map_smul,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ha n).le)]
    exact inv_mul_cancel₀ (ha n).ne'
  have hu (n : ℕ) : ‖u n‖ ≤ ε⁻¹ := by
    dsimp only [u]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (ha n).le)]
    have h := hf n
    change ε*‖f n‖+((n:ℝ)+1)*(f n).uniformNorm<a n at h
    have h' : ε*‖f n‖ ≤ a n := by nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) ((f n).uniformNorm_nonneg)]
    rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ (ha n)]
    apply (mul_le_mul_iff_right₀ hε).1
    calc
      _ ≤ a n := by simpa only [mul_comm] using h'
      _ = ε*(ε⁻¹*a n) := by field_simp
  have hup (n : ℕ) : (u n).uniformNorm ≤ ((n:ℝ)+1)⁻¹ := by
    dsimp only [u]
    refine (BoundedHolder.uniformNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha n).le),mul_comm,← div_eq_mul_inv]
    have h := hf n
    change ε*‖f n‖+((n:ℝ)+1)*(f n).uniformNorm<a n at h
    have h' : ((n:ℝ)+1)*(f n).uniformNorm ≤ a n := by
      nlinarith [mul_nonneg hε.le (norm_nonneg (f n))]
    apply (div_le_iff₀ (ha n)).2
    have hn : 0 < (n:ℝ)+1 := by positivity
    apply (mul_le_mul_iff_right₀ hn).1
    calc
      _ ≤ a n := by simpa only [mul_comm] using h'
      _ = ((n:ℝ)+1)*(((n:ℝ)+1)⁻¹*a n) := by field_simp
  let C := ε⁻¹.toNNReal
  have hC : (C:ℝ) = ε⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hε.le)
  obtain ⟨v,φ,hφ,hv,hlim⟩ := exists_subseq_compactSupportJets hα hα₁.le u C
    (by simpa only [hC] using hu) K hK (by intro n x hx; simp [u,BoundedHolder.smul_apply,hs n x hx])
  have hvzero : v=0 := by
    ext z
    have heval := BoundedHolder.tendsto_eval_from_zeroJet (hlim 0) z
    have hlim' : Tendsto (fun n => ‖u (φ n) z‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        ((u (φ n)).norm_apply_le_uniformNorm z).trans (hup (φ n)))
      have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop))
      exact ht.comp hφ.tendsto_atTop
    have hz : ‖v z‖ = 0 := tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp heval) hlim'
    exact norm_eq_zero.mp hz
  have hl := lowerHolder_tendsto_zero (m := m) hα₁ (fun n => u (φ n)) C
    (fun n => by rw [hC]; exact hu _) (fun j => by simpa [hvzero] using hlim j.castSucc)
  have hz := continuous_norm.continuousAt.tendsto.comp hl
  have hone : Tendsto (fun n : ℕ => ‖(u (φ n)).lowerHolder (Nat.le_succ m) hα₁.le‖) atTop (𝓝 1) := by
    simpa only [hnorm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  have hz' : Tendsto (fun n : ℕ => ‖(u (φ n)).lowerHolder (Nat.le_succ m) hα₁.le‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero] using hz
  exact one_ne_zero (tendsto_nhds_unique hone hz')

end TruthMines.Core.Analysis.HolderSpaces
end
