/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Loss

/-!
# The margin for a change within the first quarter
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

/-- The uniform error in the renewal estimate. -/
def tolerance (k : ℕ) : ℝ := 20*(4/5:ℝ)^k

/-- Agreement through the first quarter of the overlap cutoff. -/
def agrees (D : ℕ → ℕ) (z k : ℕ) := ∀ i, 1 ≤ i → i ≤ k/4 → D i = initial z i

namespace Family
variable (p : Family z k d t)
include p

lemma accuracy : 4*tolerance k ≤ d^3*(1/2:ℝ)^(k/4)/16 := by
  let j := k/4
  have hh : 10*(4*(z+1)) ≤ j := by unfold j; have := p.room; omega
  have hl : (4/5:ℝ)^k ≤ (1/2:ℝ)^j*(9/10:ℝ)^j := by
    rw [← mul_pow]
    have hu : 4*j ≤ k := by unfold j; omega
    refine le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hs : (9/10:ℝ)^j ≤ d^4 := by
    have hu := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) hh
    rw [pow_mul,mul_comm 4 (z+1),pow_mul] at hu
    refine hu.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
    rw [← p.root]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [p.t_lo]) _
  have hd := p.pos
  have hu := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (1/2:ℝ)^j)
  have he := mul_le_mul_of_nonneg_left p.tiny (by positivity : 0 ≤ (1/2:ℝ)^j*d^3)
  change 4*(20*(4/5:ℝ)^k) ≤ d^3*(1/2:ℝ)^j/16
  linarith only [hl,hu,he,show 0 ≤ (1/2:ℝ)^j*d^3 by positivity]

lemma error_small : tolerance k ≤ 1/2 := by
  have hu := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
    (show 20 ≤ k by have := p.room; omega)
  unfold tolerance
  linarith only [hu]

lemma change (f : AtRoot D k u y) (hl : d/10^4 ≤ y) (hh : y ≤ 10^4*d)
    (hn : ¬agrees D z k) :
    4*tolerance k ≤ price z k d t y * mean D k u - share D k := by
  refine p.accuracy.trans ?_
  have hd := p.pos
  by_cases he : ∀ i, 1 ≤ i → i ≤ z → D i = 1
  · unfold agrees at hn
    push Not at hn
    obtain ⟨i,hi,hu,hx⟩ := hn
    have h : z < i := by
      by_contra! h
      exact hx (by simp [initial,h,he i hi h])
    have hv : D i = 1 := by
      rw [initial,ite_eq_right h.not_ge] at hx
      have := f.cap i
      omega
    refine le_trans ?_ (p.extra_digit f hl hh he h (by omega) hv)
    have hu' := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hu
    have hh' : d^3 ≤ d := pow_le_of_le_one hd.le (by linarith [p.tiny]) (by decide)
    exact div_le_div_of_nonneg_right (mul_le_mul hh' hu' (by positivity) hd.le) (by norm_num)
  push Not at he
  obtain ⟨i,hi,hu,hx⟩ := he
  have hv : D i = 0 := by have := f.cap i; omega
  refine le_trans ?_ (p.lost_digit f hl hh hu hi hv)
  have hpow := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := k/4)
  linarith only [mul_le_mul_of_nonneg_left hpow (pow_nonneg hd.le 3),pow_nonneg hd.le 3]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
