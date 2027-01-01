module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Adelic
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Independence after removing small coordinates

Project the coefficients onto the number field. A dependence after
restriction would give a linear combination of shifts that is both
too large (by the single-form theorem) and too small (by the triangle
inequality). There are only finitely many restrictions to consider,
even though the threshold varies continuously.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory Arith Filter Real
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable {K I J : Type} [Field K] [NumberField K] [Algebra K ℂ]
  [Fintype I] [Fintype J] [Sampling]

omit [Sampling] in
theorem logSize_le_iff {z : ℂ} (hz : z ≠ 0) {r : ℝ} :
    logSize K z ≤ r ↔ ‖z‖ ≤ exp (r / mass K) := by
  rw [logSize, ← le_div_iff₀' (mass_pos K), log_le_iff_le_exp (norm_pos_iff.mpr hz)]

omit [Algebra K ℂ] [Sampling] in
theorem localSize_le_iff (w : Place K) {x : K} (hx : x ≠ 0) {r : ℝ} :
    localSize w x ≤ r ↔ w.abv x ≤ exp (r / w.weight) := by
  rw [localSize, ← le_div_iff₀' w.weight_pos, log_le_iff_le_exp (w.abv.pos hx)]

omit [Algebra K ℂ] in
private theorem sum_bound (w : Place K) (c : J → K) :
    ∀ᶠ n : ℕ in along, ∀ (v : J → K) (r : ℝ),
      (∀ j, c j ≠ 0 → localSize w (v j) ≤ r) →
      (∑ j, c j * v j) ≠ 0 → localSize w (∑ j, c j * v j) ≤ r + n := by
  have ht := (eventually_le_scale (one_div_pos.mpr w.weight_pos)
    (∑ j, w.abv (c j))).filter_mono along_le
  filter_upwards [ht] with n hn v r h hne
  apply (localSize_le_iff w hne).mpr
  rw [add_div, add_comm, exp_add]
  have hn' : (∑ j, w.abv (c j)) ≤ exp (n / w.weight) := by
    simpa [scale, div_eq_mul_inv, mul_comm] using hn
  refine (w.abv.sum_le _ _).trans ((le_trans ?_
    (mul_le_mul_of_nonneg_right hn' (exp_pos (r / w.weight)).le)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : c j = 0
  · simp [hc]
  rw [map_mul]
  refine mul_le_mul_of_nonneg_left ?_ (w.abv.nonneg _)
  by_cases hz : v j = 0
  · rw [hz, map_zero]
    exact (exp_pos _).le
  exact (localSize_le_iff w hz).mp (h j hc)

omit [Algebra K ℂ] in
theorem independent_at_image {L : Type} [AddCommGroup L] [Module K L]
    (w : Place K) {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K)
    (hi : LinearIndependent K (atScale ∘ u)) (M : I → J → L) (f : J → L →ₗ[K] K)
    (v : J → ℕ → K) (p : ℕ → K) {R : ℝ}
    (hp : ∀ᶠ n in along, p n ≠ 0 ∧ -(R * n) ≤ localSize w (p n))
    (he : ∀ᶠ n in along, ∀ i, (∑ j, f j (M i j) * v j n) = p n * u i n) :
    ∀ᶠ n in along, ∀ (X : Set I) (Y : Set J) (r : ℝ),
      (∀ i ∈ X, r < localSize w (u i n) - (R + 2) * n) →
      (∀ j ∉ Y, localSize w (v j n) ≤ r) →
      LinearIndependent K (fun i : X => fun j : Y => M i j) := by
  refine eventually_all.mpr fun X => eventually_all.mpr fun Y => ?_
  by_cases hind : LinearIndependent K (fun i : X => fun j : Y => M i j)
  · exact Eventually.of_forall fun _ _ _ _ => hind
  rw [Fintype.linearIndependent_iff] at hind
  push Not at hind
  obtain ⟨b,hb,i,hi'⟩ := hind
  let c (j : J) := ∑ k : X, b k * f j (M k j)
  have hc (j : J) (hj : j ∈ Y) : c j = 0 := by
    have hz := congrFun hb ⟨j,hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hz
    simpa only [c, map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (f j) hz
  have hlow := shift_lower_at w (u := fun k : X => u k) (fun k => hu k)
    (hi.comp _ Subtype.val_injective) b i hi'
  filter_upwards [hlow, sum_bound w c, hp, he] with n hl hsum hp' he' r hX hY
  have hid : (∑ j, c j * v j n) = p n * (∑ k : X, b k * u k n) := by
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, he']
    ring
  have h' := hsum (fun j => v j n) r
    (fun j hj => hY j fun h => hj (hc j h)) (hid.symm ▸ mul_ne_zero hp'.1 hl.1)
  rw [hid, localSize_mul w hp'.1 hl.1] at h'
  exfalso
  linarith only [h', hp'.2, hl.2, hX i i.property]

theorem independent_at (w : Place K) {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K)
    (hi : LinearIndependent K (atScale ∘ u)) (M : I → J → ℂ) (f : ℂ →ₗ[K] K)
    (v : J → ℕ → K) (p : ℕ → K) {R : ℝ}
    (hp : ∀ᶠ n in along, p n ≠ 0 ∧ -(R * n) ≤ localSize w (p n))
    (he : ∀ᶠ n in along, ∀ i, (∑ j, f (M i j) * v j n) = p n * u i n) :
    ∀ᶠ n in along, ∀ (X : Set I) (Y : Set J) (r : ℝ),
      (∀ i ∈ X, r < localSize w (u i n) - (R + 2) * n) →
      (∀ j ∉ Y, localSize w (v j n) ≤ r) →
      LinearIndependent K (fun i : X => fun j : Y => M i j) := by
  exact independent_at_image w hu hi M (fun _ => f) v p hp he

theorem independent_restrictions {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K)
    (hi : LinearIndependent K (atScale ∘ u)) (M : I → J → ℂ) (f : ℂ →ₗ[K] K)
    (v : J → ℕ → K) (p : ℕ → K)
    (hp : ∀ᶠ n in along, p n ≠ 0 ∧ -(n : ℝ) ≤ logSize K (algebraMap K ℂ (p n)))
    (he : ∀ᶠ n in along, ∀ i, (∑ j, f (M i j) * v j n) = p n * u i n) :
    ∀ᶠ n in along, ∀ (X : Set I) (Y : Set J) (r : ℝ),
      (∀ i ∈ X, r < logSize K (algebraMap K ℂ (u i n)) - 3 * n) →
      (∀ j ∉ Y, logSize K (algebraMap K ℂ (v j n)) ≤ r) →
      LinearIndependent K (fun i : X => fun j : Y => M i j) := by
  have hp' : ∀ᶠ n in along, p n ≠ 0 ∧ -(1 * (n : ℝ)) ≤
      localSize (.inf (.mk (algebraMap K ℂ))) (p n) := by
    simp only [one_mul]
    exact hp
  have h := independent_at _ hu hi M f v p hp' he
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at h
  exact h

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
