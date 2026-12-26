module

public import TruthMines.Results.PositiveTwists.TraceBounds

/-! # Simultaneous variation estimates for both square characters -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

theorem sq_distance {u v : ℂ} {D : ℝ} (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D) :
    ‖u^2-v^2‖ ≤ (2*D)*‖u-v‖ := by
  rw [sq_sub_sq, norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    ((add_le_add hu hv).trans_eq (two_mul D).symm)) (norm_nonneg _)

theorem square_size {a y : ℂ} {D : ℝ} (ha : ‖a‖ ≤ D) (hy : ‖y‖ ≤ D) :
    ‖(a^2+y)/2‖ ≤ D^2 + D := by
  rw [norm_div, norm_ofNat]
  have he := norm_add_le (a^2) y
  rw [norm_pow] at he
  linarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, norm_nonneg (a^2+y)]

theorem square_lip {a y a' y' : ℂ} {D L : ℝ} (ha : ‖a‖ ≤ D) (ha' : ‖a'‖ ≤ D)
    (he : ‖a-a'‖ ≤ L) (hf : ‖y-y'‖ ≤ 2*L) :
    ‖(a^2+y)/2 - (a'^2+y')/2‖ ≤ (2*D+2)*L := by
  rw [← sub_div, add_sub_add_comm, norm_div, norm_ofNat]
  have hs := (sq_distance ha ha').trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans ha)))
  have h := (norm_add_le _ _).trans (add_le_add hs hf)
  linarith [norm_nonneg (a^2-a'^2+(y-y'))]

theorem trace_size (hb : 7 ≤ b) (c : Box b) (t : Test) (k : ℕ) :
    ‖t.trace (spectrum hb c) k‖ ≤ (2*(b:ℝ))^2+2*b := by
  have ha := power_size hb c k
  have hy := power_size hb c (2*k)
  cases t
  · exact ha.trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact square_size ha hy
  · rw [Test.trace, sub_eq_add_neg]
    exact square_size ha (by rwa [norm_neg])

theorem trace_lip (hb : 7 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c d : Box b) (t : Test) (k : ℕ),
      ‖t.trace (spectrum hb c) k - t.trace (spectrum hb d) k‖ ≤
        K * k * dist c d := by
  obtain ⟨K,hK,h⟩ := power_lip hb
  refine ⟨(2*(2*b)+2)*K, by positivity, ?_⟩
  intro c d t k
  have ha := power_size hb c k
  have ha' := power_size hb d k
  have he := h c d k
  have hf := h c d (2*k)
  push_cast at hf
  rw [show K * (2*k) * dist c d = 2*(K*k*dist c d) by ring] at hf
  rw [mul_assoc, mul_assoc, ← mul_assoc K]
  cases t
  · exact he.trans (le_mul_of_one_le_left (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) b)]))
  · exact square_lip ha ha' he hf
  · rw [Test.trace, Test.trace, sub_eq_add_neg (_^2), sub_eq_add_neg (_^2)]
    exact square_lip ha ha' he (by rw [neg_sub_neg, norm_sub_rev]; exact hf)

end Local

end TruthMines.Results.PositiveTwists
