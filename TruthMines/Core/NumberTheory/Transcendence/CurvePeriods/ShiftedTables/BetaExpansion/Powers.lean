module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Transfer
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Comparing powers at two contracting places

At any two places where a fixed element contracts, the logarithms of
the absolute values of its powers are positively proportional. Multiplying
a power by a block changes this identity by at most a constant times the
block height.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Sampling] {α : K}

/-- The moderate shifts taking values among nonnegative powers of `α`. -/
def powers (α : K) : Submonoid (ℕ → K) where
  carrier := {u | u ∈ shifts K ∧ ∀ n, ∃ k : ℕ, u n = α ^ k}
  one_mem' := ⟨(shifts K).one_mem, fun _ => ⟨0, (pow_zero α).symm⟩⟩
  mul_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    refine ⟨(shifts K).mul_mem hu hv, fun n => ?_⟩
    obtain ⟨i,hi⟩ := hu' n
    obtain ⟨j,hj⟩ := hv' n
    exact ⟨i+j, by rw [Pi.mul_apply, hi, hj, pow_add]⟩

theorem powers_le : powers α ≤ shifts K := fun _ h => h.1

theorem mem_powers (hα : α ≠ 0) {k : ℕ → ℕ} {B : ℕ}
    (hk : ∀ᶠ n in along, k n ≤ B * n) : (fun n => α ^ k n) ∈ powers α := by
  refine ⟨⟨moderate_iff.mpr ⟨B * height α + 1, by have := height_nonneg α; positivity, ?_⟩,
    fun _ => pow_ne_zero _ hα, ?_⟩, fun n => ⟨k n,rfl⟩⟩
  · filter_upwards [hk] with n hn
    rw [height_pow]
    have hn' : (k n : ℝ) ≤ B * (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right hn' (height_nonneg α), Nat.cast_nonneg (α := ℝ) n]
  · filter_upwards [Place.eventually_one hα] with v hv n
    rw [map_pow, hv, one_pow]

theorem compare_power {v w : Place K} {c : ℝ} (hc : localSize w α = c * localSize v α)
    {t : ℕ → K} (ht : t ∈ powers α) (n : ℕ) :
    localSize w (t n) = c * localSize v (t n) := by
  obtain ⟨m,hm⟩ := ht.2 n
  rw [hm, localSize_pow, localSize_pow, hc, mul_left_comm]

theorem compare_block {v w : Place K} {c : ℝ} (hc : localSize w α = c * localSize v α)
    (hc' : 0 < c) {t : ℕ → K} (ht : t ∈ powers α) (x : K) (n : ℕ) :
    localSize w (x * t n) ≤ c * localSize v (x * t n) + (1 + c) * height x := by
  by_cases hx : x = 0
  · simp [hx, localSize]
  have hn := ht.1.2.1 n
  rw [localSize_mul w hx hn, localSize_mul v hx hn, compare_power hc ht n]
  linarith only [(localSize_height w x).2,
    mul_le_mul_of_nonneg_left (localSize_height v x).1 hc'.le]

omit [Sampling] in
theorem contracting_height [Algebra K ℂ] (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1) :
    0 < height α := by
  let v : Place K := .inf (.mk (algebraMap K ℂ))
  have hneg : localSize v α < 0 :=
    mul_neg_of_pos_of_neg v.weight_pos (log_neg (v.abv.pos ha) hα)
  exact neg_neg_iff_pos.mp ((localSize_height v α).1.trans_lt hneg)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
