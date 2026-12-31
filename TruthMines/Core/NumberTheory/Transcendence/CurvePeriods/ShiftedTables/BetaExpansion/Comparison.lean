module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Powers
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Comparing restrictions at two places

The ordering of the rows by the size of their shifts is the same at
both places. In the ordering of the columns, each shift is multiplied
by one block. A buffer proportional to the block height is enough to
apply the independence theorem at the second place to restrictions
defined using the first.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K A I J : Type} [Field K] [NumberField K] [Algebra K ℂ]
  [Fintype I] [Fintype J] [Fintype A] [Sampling] {α : K}

/-- The shift parameters have no effect on the size of the buffer. -/
theorem compare_restrictions {w : Place K} {c : ℝ} (hc : 0 < c)
    (heq : localSize w α = c * logSize K (algebraMap K ℂ α))
    {u : I → ℕ → K} (hu : ∀ i, u i ∈ powers α) (hi : LinearIndependent K (atScale ∘ u))
    {v : J → ℕ → K} {x : A → ℕ → K} (a : J → A)
    {t : J → ℕ → K} (ht : ∀ j, t j ∈ powers α) (hv : ∀ j, v j = x (a j) * t j)
    {H : ℝ} (hh : ∀ᶠ n in along, (∑ i, height (x i n)) ≤ H * n)
    (M : I → J → ℂ) (f : ℂ →ₗ[K] K) (p : ℕ → K) {R : ℝ}
    (hp : ∀ᶠ n in along, p n ≠ 0 ∧ -(R * n) ≤ localSize w (p n))
    (he : ∀ᶠ n in along, ∀ i, (∑ j, f (M i j) * v j n) = p n * u i n) :
    ∀ᶠ n in along, ∀ (X : Set I) (Y : Set J) (r : ℝ),
      (∀ i ∈ X, r < logSize K (algebraMap K ℂ (u i n)) -
        ((R + 2 + (1 + c) * H) / c) * n) →
      (∀ j ∉ Y, logSize K (algebraMap K ℂ (v j n)) ≤ r) →
      LinearIndependent K (fun i : X => fun j : Y => M i j) := by
  let z : Place K := .inf (.mk (algebraMap K ℂ))
  have heq' : localSize w α = c * localSize z α := heq
  have hr := independent_at w (fun i => powers_le (hu i)) hi M f v p hp he
  filter_upwards [hr,hh] with n hn hh' X Y r hX hY
  apply hn X Y (c * r + (1 + c) * (H * n))
  · intro i hi'
    rw [compare_power heq' (hu i)]
    have hl : r < localSize z (u i n) - (R + 2 + (1 + c) * H) / c * n := hX i hi'
    have h := mul_lt_mul_of_pos_left hl hc
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h
    linarith only [h]
  · intro j hj
    have hl : localSize z (v j n) ≤ r := hY j hj
    rw [hv j, Pi.mul_apply] at hl ⊢
    have hj' : height (x (a j) n) ≤ H * n := le_trans
      (Finset.single_le_sum (f := fun i => height (x i n)) (fun _ _ => height_nonneg _)
        (Finset.mem_univ _)) hh'
    exact (compare_block heq' hc (ht j) (x (a j) n) n).trans
      (add_le_add (mul_le_mul_of_nonneg_left hl hc.le)
        (mul_le_mul_of_nonneg_left hj' (by positivity)))

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
