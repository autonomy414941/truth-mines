module

public import TruthMines.Results.PositiveTwists.LocalVariation

/-! # The first two cancellations give a separable bound on the logarithm -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

def fixed (b : ℕ) : ℝ := (2*(b:ℝ))^2 + 2*b + 1

theorem fixed_pos (b : ℕ) : 0 < fixed b := by unfold fixed; positivity

theorem at_origin (Q : Quadratic ℓ) (S : Cutoff b ℓ R) (i : Idx ℓ) (hk : 1 ≤ k) :
    ‖residual Q S t i p 0 k‖ ≤ fixed b * k * saving ℓ p k := by
  have hf := fixed_pos b
  have hs := saving_pos ℓ p k
  by_cases h : 3 ≤ k ∨ p = ℓ
  · have hl := full_saving h
    rw [raw Q S _ (h.imp_left (by omega))]
    apply (norm_sub_le _ _).trans
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact (add_le_add (feed_size _ _ _ _ _ _) (reference_size _ _ _ _)).trans
      ((le_mul_of_one_le_right hf.le hk').trans (le_mul_of_one_le_right (by positivity) hl))
  push Not at h
  have hu := h.1
  interval_cases k
  · rw [first_residual Q S i h.2 (by simp [bothReal]) (by rw [norm_zero]; exact zero_le_one.trans S.pos)]
    simp only [Prod.fst_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, ite_self, norm_zero]
    positivity
  rw [second_origin Q S i h.2, norm_zero]
  positivity

structure Envelope (Q : Quadratic ℓ) (S : Cutoff b ℓ R) (K : ℝ) : Prop where
  pos : 0 < K
  size : ∀ (t : Free b) (i : Idx ℓ) (p : Nat.Primes) (a : ℂ × ℂ) (k : ℕ), 1 ≤ k →
    bothReal a → ‖a‖ ≤ R → ‖residual Q S t i p a k‖ ≤ K * k * saving ℓ p k
  lip : ∀ (t u : Free b) (i : Idx ℓ) (p : Nat.Primes) (a a' : ℂ × ℂ) (k : ℕ), 1 ≤ k →
    bothReal a → ‖a‖ ≤ R → bothReal a' → ‖a'‖ ≤ R →
    ‖residual Q S t i p a k - residual Q S u i p a' k‖ ≤
      K * k * saving ℓ p k * (dist t u + ‖a-a'‖)

theorem envelope (Q : Quadratic ℓ) (S : Cutoff b ℓ R) : ∃ K, Envelope Q S K := by
  obtain ⟨A,h⟩ := variation Q S
  have hA := h.pos
  have hR := zero_lt_one.trans_le S.pos
  have hf := fixed_pos b
  refine ⟨A*R + fixed b, by positivity, ?_, ?_⟩
  · intro t i p a k hk hra ha
    have hs := saving_pos ℓ p k
    have hh := h.lip (t := t) (u := t) (p := p) i hk hra ha
      (show bothReal 0 by simp [bothReal]) (by rw [norm_zero]; exact hR.le)
    rw [dist_self, zero_add, sub_zero] at hh
    have h1 := hh.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    apply (norm_le_norm_sub_add (residual Q S t i p a k) (residual Q S t i p 0 k)).trans
    exact (add_le_add h1 (at_origin Q S i hk)).trans_eq (by ring)
  intro t u i p a a' k hk hra ha hr' ha'
  have hs := saving_pos ℓ p k
  apply (h.lip i hk hra ha hr' ha').trans
  have he := (le_mul_of_one_le_right hA.le S.pos).trans (le_add_of_nonneg_right hf.le)
  gcongr

end Local

end TruthMines.Results.PositiveTwists
