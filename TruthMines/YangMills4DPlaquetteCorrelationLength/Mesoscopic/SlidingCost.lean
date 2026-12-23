module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.EnergyComparison
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Interior

/-!
# Mean squared error on a growing observation window

For any collection of plaquettes, choose one common translation so the
average curvature error is small. Keeping the two factors of the error
separate absorbs the logarithmic energy cutoff in the covariance bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {n : ℕ} {β C : ℝ} {b m : Fin 4 → ℕ}

/-- The natural error in the energy and connected two-point comparisons. -/
def rate (β : ℝ) : ℝ := Real.log β / β ^ ((1 : ℝ) / 48)

theorem rate_tendsto : Tendsto rate atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 48 by norm_num)).tendsto_div_nhds_zero

theorem rate_scale {β : ℝ} (hβ : 0 < β) :
    (β ^ ((1 : ℝ) / 48)) ^ 2 = β ^ ((1 : ℝ) / 24) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
  norm_num

theorem rate_positive (hβ : Real.exp 1 < β) : 0 < rate β := by
  have hb := (Real.exp_pos 1).trans hβ
  have hl := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hβ)
  unfold rate
  positivity

theorem scale_le_rate (hβ : Real.exp 1 < β) :
    1 / β ^ ((1 : ℝ) / 48) ≤ rate β := by
  have hb := (Real.exp_pos 1).trans hβ
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using Real.log_le_log (Real.exp_pos 1) hβ.le

/-- Average a nonnegative cost over all placements of a smaller box.
The same translation is used for every observation, including repetitions. -/
theorem exists_low_cost {ι : Type} [Fintype ι] (p : ι → BoxPlaquette b)
    (hb : ∀ i, 2 * b i ≤ n) (hm : ∀ i, n ≤ m i)
    (hn : 4 ≤ n) (hl : (1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24) ≤ (n : ℝ))
    (hβ : Real.exp 1 < β) (hC : 0 ≤ C)
    {f : BoxPlaquette m → ℝ} (hf : ∀ q, 0 ≤ f q)
    (hsum : ∑ q, f q ≤ C * (n : ℝ) ^ 3 * Real.log β) :
    ∃ x : Shifts n, ∑ i, f (inside hb hm x (p i)) ≤
      (Fintype.card ι : ℝ) * (1 / β ^ ((1 : ℝ) / 48) * (162 * C * rate β)) := by
  have hβp := (Real.exp_pos 1).trans hβ
  have hlog := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hβ)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsize := shifts_card hn
  have hsc : 1 / β ^ ((1 : ℝ) / 48) * (162 * C * rate β) =
      (162 * C * Real.log β) / β ^ ((1 : ℝ) / 24) := by
    rw [← rate_scale hβp]
    unfold rate
    ring
  have hmain : C * (n : ℝ) ^ 3 * Real.log β ≤
      (Fintype.card (Shifts n) : ℝ) * (1 / β ^ ((1 : ℝ) / 48) * (162 * C * rate β)) := by
    rw [hsc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hp := mul_le_mul_of_nonneg_left
      (show β ^ ((1 : ℝ) / 24) ≤ 2 * (n : ℝ) from by linarith only [hl])
      (show 0 ≤ C * (n : ℝ) ^ 3 * Real.log β from by positivity)
    have hc := mul_le_mul_of_nonneg_left hsize
      (show 0 ≤ 2 * C * Real.log β from by positivity)
    linarith only [hp, hc]
  have htot : (∑ x, ∑ i, f (inside hb hm x (p i))) ≤
      ∑ _x : Shifts n, (Fintype.card ι : ℝ) *
        (1 / β ^ ((1 : ℝ) / 48) * (162 * C * rate β)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => ((sum_inside_le hb hm hf (p i)).trans hsum).trans
      hmain).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (mul_left_comm _ _ _)
  have hne : Nonempty (Shifts n) := ⟨fun _ => ⟨0, by omega⟩⟩
  by_contra! h
  exact (not_lt_of_ge htot)
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => h x)

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
