module

public import TruthMines.Results.PositiveTwists.PrimeWeights
public import TruthMines.Results.PositiveTwists.Residual

/-! # A simultaneous Lipschitz constant including the independent middle coefficient -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

structure Variation (Q : Quadratic ℓ) (S : Cutoff b ℓ R) (K : ℝ) : Prop where
  pos : 0 < K
  bound : 3200*R ≤ K
  control : ∀ (c d : Box b) (i : Idx ℓ) (p : Nat.Primes) (k : ℕ),
    ‖feed Q S.large c i p k - feed Q S.large d i p k‖ ≤ K/40 * k * dist c d

theorem variation (Q : Quadratic ℓ) (S : Cutoff b ℓ R) : ∃ K, Variation Q S K := by
  obtain ⟨A,hA,h⟩ := feed_lip Q S.large
  have hR := zero_lt_one.trans_le S.pos
  refine ⟨40*A + 3200*R, by positivity, by linarith, ?_⟩
  intro c d i p k
  exact (h c d i p k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) dist_nonneg)

variable {K : ℝ} {Q : Quadratic ℓ} {S : Cutoff b ℓ R} (h : Variation Q S K)
include h

theorem Variation.first (i : Idx ℓ) (hp : p ≠ ℓ) (hra : bothReal a) (ha : ‖a‖ ≤ R)
    (hr' : bothReal a') (ha' : ‖a'‖ ≤ R) :
    ‖residual Q S t i p a 1 - residual Q S u i p a' 1‖ ≤
      K * (1:ℕ) * saving ℓ p 1 * (dist t u + ‖a-a'‖) := by
  rw [first_residual Q S i hp hra ha, first_residual Q S i hp hr' ha']
  have hK := h.pos
  have hv := saving_pos ℓ p 1
  have hR := zero_lt_one.trans_le S.pos
  split
  · rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (i.2.η.norm_le_one _)).trans ?_
    rw [mul_pow, mul_pow, ← mul_sub, norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (S.nonneg _), saving, ite_eq_right hp, add_zero, Nat.cast_one, mul_one]
    have hsq := (sq_distance ((coordinate_one a).trans ha) ((coordinate_one a').trans ha')).trans
      (mul_le_mul_of_nonneg_left (coordinate_one (a-a')) (by positivity))
    have hs := pow_le_pow_left₀ (S.nonneg p) ((S.upper p).trans (step_bound p)) 2
    apply (mul_le_mul hs hsq (norm_nonneg _) (sq_nonneg _)).trans
    have he : (40 * pweight p (7/20)) ^ 2 * (2*R*‖a-a'‖) =
        3200*R * pweight p (7/20) ^ 2 * ‖a-a'‖ := by ring
    rw [he]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h.bound (sq_nonneg _))
      (le_add_of_nonneg_left dist_nonneg) (norm_nonneg _) (mul_nonneg hK.le (sq_nonneg _))
  · rw [sub_self, norm_zero]; positivity

theorem Variation.second (i : Idx ℓ) (hp : p ≠ ℓ) (ha : ‖a‖ ≤ R) (ha' : ‖a'‖ ≤ R) :
    ‖residual Q S t i p a 2 - residual Q S u i p a' 2‖ ≤
      K * (2:ℕ) * saving ℓ p 2 * (dist t u + ‖a-a'‖) := by
  have hK := h.pos
  rw [raw Q S _ (.inl (by decide)), raw Q S _ (.inl (by decide)), sub_sub_sub_cancel_right,
    agree_second Q S i p ha t u]
  have hd := S.motion p u u ha ha'
  rw [dist_self, add_zero] at hd
  refine (h.control _ _ _ _ _).trans ((mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_right (step_bound p) (norm_nonneg _))) (by positivity)).trans ?_)
  rw [saving, ite_eq_right hp, add_zero, show 3-2 = (1:ℕ) by rfl, pow_one]
  have := pw_pos p (7/20)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg) (by positivity))
  exact le_of_eq (by ring)

theorem Variation.rest (i : Idx ℓ) (ha : ‖a‖ ≤ R) (ha' : ‖a'‖ ≤ R) (hk : 3 ≤ k ∨ p = ℓ) :
    ‖residual Q S t i p a k - residual Q S u i p a' k‖ ≤
      K * k * saving ℓ p k * (dist t u + ‖a-a'‖) := by
  have hs := full_saving hk
  have hK := h.pos
  have hm : k ≠ 1 ∨ p = ℓ := hk.imp_left (by omega)
  rw [raw Q S _ hm, raw Q S _ hm, sub_sub_sub_cancel_right]
  have hd := S.motion p t u ha ha'
  have hw : stepSize p ≤ 40 :=
    (step_bound _).trans (mul_le_of_le_one_right (by norm_num) (pw_le _ (by norm_num)))
  have hh := hd.trans (add_le_add (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) le_rfl)
  refine (h.control _ _ _ _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hs)
    (by positivity))
  have he : 40 * ‖a-a'‖ + dist t u ≤ 40 * (dist t u + ‖a-a'‖) := by linarith [dist_nonneg (x:=t) (y:=u)]
  exact (mul_le_mul_of_nonneg_left (hh.trans he) (by positivity)).trans_eq (by ring)

theorem Variation.lip (i : Idx ℓ) (hk : 1 ≤ k) (hra : bothReal a) (ha : ‖a‖ ≤ R)
    (hr' : bothReal a') (ha' : ‖a'‖ ≤ R) :
    ‖residual Q S t i p a k - residual Q S u i p a' k‖ ≤
      K * k * saving ℓ p k * (dist t u + ‖a-a'‖) := by
  by_cases hm : 3 ≤ k ∨ p = ℓ
  · exact h.rest i ha ha' hm
  push Not at hm
  have hu := hm.1
  interval_cases k
  · exact h.first i hm.2 hra ha hr' ha'
  · exact h.second i hm.2 ha ha'

end Local

end TruthMines.Results.PositiveTwists
