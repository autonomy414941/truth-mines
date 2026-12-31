/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.LowerCompact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Ehrling interpolation on genuine even periodic Hölder spaces -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped ContDiff NNReal Topology BoundedContinuousFunction

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {m : ℕ} {α : ℝ≥0}

/-- The ordinary supremum norm of the underlying function, expressed
using its zeroth genuine derivative jet. -/
def EvenPeriodic2.uniformNorm (u : EvenPeriodic2 m α) : ℝ := ‖u.val.val.1 0‖

theorem EvenPeriodic2.uniformNorm_nonneg (u : EvenPeriodic2 m α) : 0 ≤ u.uniformNorm :=
  norm_nonneg (u.val.val.1 0)

theorem EvenPeriodic2.norm_apply_le_uniformNorm (u : EvenPeriodic2 m α) (x : ℝ × ℝ) :
    ‖u x‖ ≤ u.uniformNorm := by
  have h := BoundedContinuousFunction.norm_coe_le_norm (u.val.val.1 0) x
  rw [← u.val.iteratedFDeriv_eq_jet] at h
  change ‖iteratedFDeriv ℝ 0 (u.val : ℝ × ℝ → ℝ) x‖ ≤ _ at h
  rw [norm_iteratedFDeriv_zero] at h
  exact h

theorem EvenPeriodic2.uniformNorm_smul_le (c : ℝ) (u : EvenPeriodic2 m α) :
    (c • u).uniformNorm ≤ ‖c‖*u.uniformNorm := by
  rw [EvenPeriodic2.uniformNorm]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) u.uniformNorm_nonneg)).2
  intro x
  rw [← (c • u).val.iteratedFDeriv_eq_jet]
  change ‖iteratedFDeriv ℝ 0 ((c • u).val : ℝ × ℝ → ℝ) x‖ ≤ _
  rw [norm_iteratedFDeriv_zero,EvenPeriodic2.coe_val,EvenPeriodic2.smul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (u.norm_apply_le_uniformNorm x) (norm_nonneg _)

/-- True one-order lower Hölder inclusion. On compact even periodic
functions the loss of one derivative is compact, including for big
Hölder spaces. This is the small-constant interpolation inequality. -/
theorem evenPeriodic_Ehrling (hα : 0 < α) (hα₁ : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EvenPeriodic2 (m+1) α,
      ‖u.val.lowerHolder (Nat.le_succ m) hα₁.le‖ ≤ ε*‖u‖+C*u.uniformNorm := by
  by_contra! h
  have he (n : ℕ) := h ((n:ℝ)+1) (by positivity)
  choose f hf using he
  let a (n : ℕ) := ‖(f n).val.lowerHolder (Nat.le_succ m) hα₁.le‖
  have ha (n : ℕ) : 0 < a n :=
    (add_nonneg (mul_nonneg hε.le (norm_nonneg _))
      (mul_nonneg (by positivity) ((f n).uniformNorm_nonneg))).trans_lt (hf n)
  let u : ℕ → EvenPeriodic2 (m+1) α := fun n => (a n)⁻¹ • f n
  have hnorm (n : ℕ) : ‖(u n).val.lowerHolder (Nat.le_succ m) hα₁.le‖ = 1 := by
    change ‖BoundedHolder.lowerCLM (Nat.le_succ m) hα₁.le (u n).val‖ = 1
    rw [show (u n).val = (a n)⁻¹ • (f n).val from rfl,map_smul,norm_smul,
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
    refine (EvenPeriodic2.uniformNorm_smul_le _ _).trans ?_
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
  obtain ⟨v,φ,hφ,hv,hlim⟩ := exists_subseq_evenPeriodicJets hα hα₁.le u C
    (by simpa only [hC] using hu)
  have hvzero : v=0 := by
    ext z
    have heval := tendsto_eval_of_tendsto_jet0 (hlim 0) z
    have hlim' : Tendsto (fun n => ‖u (φ n) z‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        ((u (φ n)).norm_apply_le_uniformNorm z).trans (hup (φ n)))
      have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop))
      exact ht.comp hφ.tendsto_atTop
    have hz : ‖v z‖ = 0 := tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp heval) hlim'
    exact norm_eq_zero.mp hz
  have hl := lowerHolder_tendsto_zero (m := m) hα₁ (fun n => (u (φ n)).val) C
    (fun n => by rw [hC]; exact hu _) (fun j => by simpa [hvzero] using hlim j.castSucc)
  have hz := continuous_norm.continuousAt.tendsto.comp hl
  have hone : Tendsto (fun n : ℕ => ‖(u (φ n)).val.lowerHolder (Nat.le_succ m) hα₁.le‖) atTop (𝓝 1) := by
    simpa only [hnorm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  have hz' : Tendsto (fun n : ℕ => ‖(u (φ n)).val.lowerHolder (Nat.le_succ m) hα₁.le‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero] using hz
  exact one_ne_zero (tendsto_nhds_unique hone hz')

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
