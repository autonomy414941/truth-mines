module

public import TruthMines.Results.TorusShaping.Moments
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Counting equal values in the kernel and the grid

The same Cauchy–Schwarz inequality controls both counts.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex

open scoped ComplexConjugate

variable {ι : Type}

/-- Number of ordered pairs with equal values. -/
def collisions (s : Finset ι) (f : ι → ℕ) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ s, if f i = f j then 1 else 0

theorem collisions_bound {s : Finset ι} {t : Finset ℕ} {f : ι → ℕ}
    (ht : ∀ i ∈ s, f i ∈ t) : s.card ^ 2 ≤ t.card * collisions s f := by
  let m := fun k => (s.filter fun i => f i = k).card
  have h1 : ∑ k ∈ t, m k = s.card := by
    simpa only [sum_const, smul_eq_mul, mul_one, Nat.cast_id] using
      sum_fiberwise_of_maps_to (g := f) ht (fun _ => (1 : ℕ))
  have h2 : ∑ k ∈ t, m k ^ 2 = collisions s f := by
    calc
      _ = ∑ k ∈ t, ∑ i ∈ s with f i = k, m (f i) := by
        apply sum_congr rfl
        intro k _
        conv_lhs => rw [sq]
        rw [show m k * m k = ∑ _i ∈ s with f _i = k, m k by
          rw [sum_const, smul_eq_mul]]
        exact sum_congr rfl fun i hi => congrArg m (mem_filter.mp hi).2.symm
      _ = ∑ i ∈ s, m (f i) := sum_fiberwise_of_maps_to ht (fun i => m (f i))
      _ = collisions s f := by
        unfold collisions m
        apply sum_congr rfl
        intro i _
        simp [eq_comm]
  have h := sq_sum_le_card_mul_sum_sq (s := t) (f := m)
  rwa [h1, h2, Nat.cast_id] at h

/-- Positive powers in the real Fourier expansion of the squared modulus
of a power sum. -/
def upperPart (s : Finset ι) (f : ι → ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s with f j < f i, z ^ (f i - f j)

lemma upperPart_freq {s : Finset ι} {f : ι → ℕ} {d : ℕ}
    (hf : ∀ i ∈ s, f i ≤ d) (u : ℂ) :
    PositiveFreq d (fun z => upperPart s f (u*z)) := by
  unfold upperPart
  apply PositiveFreq.sum
  intro i hi
  apply PositiveFreq.sum
  intro j hj
  exact PositiveFreq.term _ (Nat.sub_pos_of_lt (mem_filter.mp hj).2)
    ((Nat.sub_le _ _).trans (hf _ hi))

private lemma mono_re {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ} (hab : b ≤ a) :
    (z ^ a * conj z ^ b).re = (z ^ (a-b)).re := by
  calc
    _ = (z ^ (a-b+b) * conj z ^ b).re := by rw [Nat.sub_add_cancel hab]
    _ = _ := by rw [pow_add, mul_assoc, conj_cancel_pow hz, mul_one]

private lemma pair_re {z : ℂ} (hz : ‖z‖ = 1) (a b : ℕ) :
    (z ^ a * conj z ^ b).re = (if a = b then (1 : ℝ) else 0) +
      (if b < a then (z ^ (a-b)).re else 0) + (if a < b then (z ^ (b-a)).re else 0) := by
  rcases lt_trichotomy a b with hab|hab|hab
  · have hh := congrArg Complex.re (show conj (z ^ a * conj z ^ b) = z ^ b * conj z ^ a by
      rw [map_mul, map_pow, map_pow, starRingEnd_self_apply, mul_comm])
    rw [conj_re, mono_re hz hab.le] at hh
    simp [hh,hab.ne,hab,hab.not_gt]
  · subst b
    simp [conj_cancel_pow hz]
  · simp [mono_re hz hab.le,hab.ne',hab,hab.not_gt]

theorem upperPart_identity (s : Finset ι) (f : ι → ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ i ∈ s, z ^ f i‖ ^ 2 = (collisions s f : ℝ) + 2 * (upperPart s f z).re := by
  have hm : ∀ w : ℂ, ‖w‖ ^ 2 = (w * conj w).re := by
    intro w
    rw [Complex.mul_conj, ofReal_re, Complex.sq_norm]
  rw [hm, map_sum, sum_mul]
  simp_rw [map_pow, mul_sum, Complex.re_sum, pair_re hz, sum_add_distrib]
  have he : ∑ i ∈ s, ∑ j ∈ s, (if f i < f j then (z ^ (f j - f i)).re else 0) =
      ∑ i ∈ s, ∑ j ∈ s, (if f j < f i then (z ^ (f i - f j)).re else 0) := sum_comm
  rw [he]
  simp only [collisions, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    upperPart, Complex.re_sum, sum_filter, apply_ite Complex.re, Complex.zero_re, two_mul, add_assoc]

lemma upperPart_norm (s : Finset ι) (f : ι → ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖upperPart s f z‖ ≤ (s.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _i ∈ s, (s.card : ℝ) := by
      apply norm_sum_le_of_le
      intro i _
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_pow, hz, one_pow, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (filter_subset _ s)
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq]

end TruthMines.Results.TorusShaping

end
