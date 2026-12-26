module

public import Mathlib.NumberTheory.Chebyshev

/-!
# An interval of primes for the energy estimate

Only elementary Chebyshev bounds are needed. We use a large fixed
multiple `m` of the support size, and take primes in `(m, m² log m]`.
-/

@[expose] public section

namespace TruthMines.Results.SparseLehmer

open Real Finset

lemma log_two_lower : 1 / 2 ≤ log 2 := by
  have h := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at h
  linarith

lemma one_le_log_large {m : ℝ} (hm : 100 ≤ m) : 1 ≤ log m := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
    (show (2 : ℝ) ^ 2 ≤ m by linarith)
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_lower]

private lemma count_primes {m : ℝ} (hm : 100 ≤ m) :
    m ^ 2 / 8 ≤ (Nat.primeCounting ⌊m ^ 2 * log m⌋₊ : ℝ) := by
  have hlog := one_le_log_large hm
  let x := m ^ 2 * log m
  have hm0 : 0 < m := by linarith
  have hm2 : 100 ≤ m ^ 2 := by nlinarith
  have hxlow : 100 * log m ≤ x := mul_le_mul_of_nonneg_right hm2 (by linarith)
  have hx : 1 < x := by linarith
  have hxhi : x ≤ m ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hm0]) (by positivity)
  have hxhi' : x + 2 ≤ m ^ 4 := by
    rw [pow_succ]
    nlinarith
  have h₁ := log_le_log (by linarith : 0 < x) hxhi
  have h₂ := log_le_log (by linarith : 0 < x + 2) hxhi'
  rw [log_pow] at h₁ h₂
  norm_num at h₁ h₂
  refine le_trans ?_ (Chebyshev.pi_ge' hx)
  rw [le_div_iff₀ (log_pos hx)]
  calc
    m ^ 2 / 8 * log x ≤ 3 * x / 8 := by
      unfold x
      linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg m)]
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left log_two_lower (sub_nonneg.mpr hx.le)]

theorem select_primes {m : ℕ} (hm : 100 ≤ (m : ℝ)) :
    ∃ S : Finset ℕ, (m : ℝ) ^ 2 / 16 ≤ #S ∧
      ∀ p ∈ S, p.Prime ∧ m < p ∧ (p : ℝ) ≤ m ^ 2 * log m := by
  let x := (m : ℝ) ^ 2 * log m
  let T := Nat.primesLE ⌊x⌋₊
  let U := range (m + 1)
  have hlog := one_le_log_large hm
  have hx : 0 ≤ x := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨T \ U, ?_, ?_⟩
  · have hT : (m : ℝ) ^ 2 / 8 ≤ #T := by
      rw [show T = Nat.primesLE ⌊x⌋₊ from rfl, Nat.primesLE_card_eq_primeCounting]
      exact count_primes hm
    have hu : #T ≤ #(T \ U) + (m + 1) := by
      have hh := card_sdiff_add_card_inter T U
      have hi : #(T ∩ U) ≤ m + 1 := (card_le_card inter_subset_right).trans_eq (card_range _)
      omega
    have hu' : (#T : ℝ) ≤ #(T \ U) + (m + 1 : ℝ) := by exact_mod_cast hu
    nlinarith
  · intro p hp
    obtain ⟨hpT, hpU⟩ := mem_sdiff.mp hp
    obtain ⟨hpx, hpp⟩ := Nat.mem_primesLE.mp hpT
    exact ⟨hpp, Nat.lt_of_not_ge (fun h ↦ hpU (mem_range.mpr (Nat.lt_succ_of_le h))),
      (Nat.cast_le.mpr hpx).trans (Nat.floor_le hx)⟩

end TruthMines.Results.SparseLehmer
