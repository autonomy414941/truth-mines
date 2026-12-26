module

public import TruthMines.Results.MycielskiHaemers.Widths
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Block proportions and continuity of the predicted increment. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers


def series (r : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin (r+1), (x-1)^i.val

theorem series_pos (r : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 < series r x := by
  have h := sub_nonneg.mpr hx
  exact lt_of_lt_of_le (show 0 < (x-1)^(0 : Fin (r+1)).val by simp)
    (single_le_sum (f := fun i : Fin (r+1) => (x-1)^i.val)
      (fun _ _ => pow_nonneg h _) (mem_univ _))

theorem increment_continuous (r : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ContinuousAt (fun t => 1 / series r t) x := by
  have h : Continuous (series r) :=
    continuous_finsetSum _ fun i _ => (continuous_id.sub continuous_const).pow i.val
  exact continuousAt_const.div h.continuousAt (series_pos r hx).ne'

variable {a b : ℕ}

theorem size_series (ha : 0 < a) (hab : a ≤ b) (r : ℕ) :
    (Fintype.card (Slot (width a b r)) : ℝ) = (a : ℝ)^r * series r (b / (a : ℝ)) := by
  have ha' : (a : ℝ) ≠ 0 := by positivity
  have ab : (b : ℝ)/a - 1 = ((b : ℝ)-a)/a := by field_simp
  rw [card_slot, Nat.cast_sum, series, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [width, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hab,
    pow_sub₀ _ ha' (show i.val ≤ r by omega), ab, div_pow]
  ring

theorem fraction_first (ha : 0 < a) (hab : a ≤ b) (r : ℕ) :
    (width a b r 0 : ℝ) / Fintype.card (Slot (width a b r)) =
      1 / series r (b / (a : ℝ)) := by
  rw [first_width, Nat.cast_pow, size_series ha hab]
  have h : (a : ℝ)^r ≠ 0 := by positivity
  rw [← mul_div_mul_left 1 _ h, mul_one]

variable {V : Type} {G : SimpleGraph V} {K : Type*} [Field K]

theorem one_le_bound (G : SimpleGraph V) (K : Type*) [Field K] [Fintype V] [Nonempty V] :
    1 ≤ bound G K := by
  apply le_csInf (costs_nonempty G K)
  rintro _ ⟨A, B, _, _, _, ha, ⟨R⟩, rfl⟩
  rw [le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast R.card_le

open Filter Topology

theorem bound_approx [Fintype V] (G : SimpleGraph V) (K : Type*) [Field K] :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (bound G K)) ∧ ∀ n, u n ∈ costs G K := by
  obtain ⟨u, _, hu, h⟩ := exists_seq_tendsto_sInf (costs_nonempty G K) costs_bdd
  exact ⟨u, hu, h⟩

end TruthMines.Results.MycielskiHaemers
