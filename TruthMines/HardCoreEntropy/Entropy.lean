module

public import TruthMines.HardCoreEntropy.Tiling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Four-dimensional hard-core entropy at activity one

The per-site logarithm converges to its infimum. A positive integer
majorant on a single periodic cross-section bounds this limit from above.
The finite premise of `kappa_four_le` is checked separately.
-/

@[expose] public section

namespace TruthMines.HardCoreEntropy

open Filter Topology

noncomputable section

theorem Layer.count_pos (L : Layer) : 0 < L.count :=
  Fintype.card_pos_iff.mpr ⟨L.blank⟩

/-- Natural logarithm of the number of independent sets per site. -/
def rate (n : ℕ) : ℝ := Real.log (box false n).count / (n+1 : ℝ)^4

/-- Growth constant of the hard-core model on the four-dimensional lattice. -/
def entropyConstant : ℝ := Real.exp (⨅ n, rate n)

theorem inf_le_rate (n : ℕ) : (⨅ m, rate m) ≤ rate n := by
  refine ciInf_le ⟨0, ?_⟩ n
  rintro _ ⟨m, rfl⟩
  exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)

theorem rate_tiling (n m : ℕ) :
    rate n ≤ Real.log (box false m).count *
      (1 / (m+1 : ℝ) + 1 / (n+1 : ℝ))^4 := by
  have hc : 0 < ((box false n).count : ℝ) := Nat.cast_pos.mpr (Layer.count_pos _)
  have he := Real.log_le_log hc (Nat.cast_le (α := ℝ) |>.mpr (box_tiling n m))
  rw [Nat.cast_pow, Real.log_pow] at he
  have hp : (↑(n / (m+1)) : ℝ) * (m+1) ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (m+1)
  have hu : (↑(n / (m+1)) + 1 : ℝ) / (n+1) ≤ 1 / (m+1 : ℝ) + 1 / (n+1 : ℝ) := by
    rw [add_div]
    refine add_le_add_left ?_ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc
    _ ≤ _ := div_le_div_of_nonneg_right he (show 0 ≤ (n+1 : ℝ)^4 by positivity)
    _ = Real.log (box false m).count * ((↑(n / (m+1)) + 1 : ℝ) / (n+1))^4 := by
      push_cast
      rw [div_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _)
      (Real.log_natCast_nonneg _)

theorem rate_tendsto : Tendsto rate atTop (𝓝 (⨅ n, rate n)) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n => h.trans_le (inf_le_rate n),
    fun b hb => ?_⟩
  obtain ⟨m,hm⟩ := exists_lt_of_ciInf_lt hb
  have h : Tendsto (fun n : ℕ => Real.log (box false m).count *
      (1 / (m+1 : ℝ) + 1 / (n+1 : ℝ))^4) atTop (𝓝 (rate m)) := by
    have hu : Tendsto (fun n : ℕ => 1 / (n+1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero, div_pow, one_pow, mul_one_div, rate] using
      ((hu.const_add (1/(m+1 : ℝ))).pow 4).const_mul (Real.log (box false m).count)
  exact (h.eventually_lt_const hm).mono fun n hn => (rate_tiling n m).trans_lt hn

theorem entropy_tendsto :
    Tendsto (fun n : ℕ => Real.exp (Real.log (box false n).count / (n+1 : ℝ)^4))
      atTop (𝓝 entropyConstant) :=
  Real.continuous_exp.continuousAt.tendsto.comp rate_tendsto

theorem rate_bound {b : ℕ} (h : Majorant torus.transfer b) (hb : 0 < b) (k : ℕ) :
    rate (4*k+2) ≤ (Real.log torus.count * (1 / (k+1 : ℝ)) + 4 * Real.log b) /
      (4 - 1 / (k+1 : ℝ))^4 := by
  have hc : 0 < ((box false (4*k+2)).count : ℝ) := Nat.cast_pos.mpr (Layer.count_pos _)
  have he := Real.log_le_log hc (Nat.cast_le (α := ℝ) |>.mpr (box_bound h k))
  have ht : 0 < (torus.count : ℝ) := Nat.cast_pos.mpr (Layer.count_pos _)
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul ht.ne' (by positivity), Nat.cast_pow, Real.log_pow] at he
  refine (div_le_div_of_nonneg_right he (show 0 ≤ ((↑(4*k+2) : ℝ)+1)^4 by positivity)).trans ?_
  push_cast
  apply le_of_eq
  rw [show 4 - 1 / (k+1 : ℝ) = (4*k+2+1) / (k+1 : ℝ) by field_simp; ring]
  field_simp

theorem entropy_bound {b : ℕ} (h : Majorant torus.transfer b) (hb : 0 < b) :
    (⨅ n, rate n) ≤ Real.log b / 64 := by
  have hu : Tendsto (fun k : ℕ => 1 / (k+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun k : ℕ =>
      (Real.log torus.count * (1 / (k+1 : ℝ)) + 4 * Real.log b) /
      (4 - 1 / (k+1 : ℝ))^4) atTop (𝓝 (Real.log b / 64)) := by
    rw [show Real.log b / 64 = (Real.log torus.count * 0 + 4 * Real.log b) /
      (4 - 0 : ℝ)^4 by ring]
    exact ((hu.const_mul _).add_const _).div ((hu.const_sub _).pow 4) (by norm_num)
  exact ge_of_tendsto he (Eventually.of_forall fun k => (inf_le_rate _).trans (rate_bound h hb k))

/-- The remaining premise concerns only independent sets of the 4 × 4 × 4 torus. -/
theorem kappa_four_le (h : Majorant torus.transfer 5027694421) :
    entropyConstant ≤ 141769852873 / 100000000000 := by
  have hn : (5027694421 : ℕ) * 100000000000^64 ≤ 141769852873^64 := by decide
  have hr : (5027694421 : ℝ) ≤ (141769852873 / 100000000000 : ℝ)^64 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hn
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  refine (entropy_bound h (by decide)).trans ?_
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast hl

end
end TruthMines.HardCoreEntropy
