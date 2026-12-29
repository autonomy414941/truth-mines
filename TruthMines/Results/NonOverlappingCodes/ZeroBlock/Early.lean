/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Precision

/-!
# The exact comparison when the first quarter changes
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

private lemma compare_errors {P V M S X : ℝ} (hs : 0 ≤ S) (hs' : S ≤ 1)
    (hm : 0 < M) (hV : M*V-1 ≤ X) (hx : 0 ≤ X) (hx' : X ≤ 1/2) (he : 4*X ≤ P*M-S) :
    S*V ≤ P*(1-X) := by
  apply le_of_mul_le_mul_left _ hm
  have hh := mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ 1-X)
  linarith only [hh,mul_le_mul_of_nonneg_left hV hs,mul_le_mul_of_nonneg_right hs' hx,
    mul_le_mul_of_nonneg_left hx' hx]

namespace Family
variable (p : Family z k d t)
include p

lemma early_scaled (f : AtRoot D k u y) (hn : ¬agrees D z k) :
    share D k * renew D u k ≤ price z k d t y * (1-tolerance k) := by
  have hd := p.pos
  have hp := p.price_pos f.pos.le
  have hs : 0 ≤ share D k := le_trans (by positivity) f.share_bounds.1
  by_cases h : d/10^4 ≤ y ∧ y ≤ 10^4*d
  · have hh := p.upper_y h.2
    exact compare_errors hs f.share_bounds.2
      (by linarith [(f.mean_bounds hh).1] : 0 < mean D k u)
      (abs_le.mp (f.plateau hh le_rfl)).2
      (by unfold tolerance; positivity) p.error_small (p.change f h.1 h.2 hn)
  have he := p.outside f.pos.le (by
    push Not at h
    rcases lt_or_ge y (d/10^4) with hu|hu
    · exact Or.inl hu
    exact Or.inr (h hu))
  have hv := mul_le_of_le_one_right hs (f.value le_rfl)
  linarith only [he,hv,f.small_share,mul_le_mul_of_nonneg_left p.error_small hp.le]

lemma early (f : Bits D k) (hn : ¬agrees D z k) :
    share D k * (count D k:ℝ) ≤ share (initial z) k * (count (initial z) k:ℝ) := by
  obtain ⟨u,y,h⟩ := f.exists_root
  have he : price z k d t y*(1-tolerance k) ≤
      share (initial z) k * factor k d y * renew (initial z) t k := by
    have hv := (abs_le.mp (p.at_root.plateau p.micro le_rfl)).1
    have hl : 1-tolerance k ≤ mean (initial z) k t * renew (initial z) t k := by
      unfold tolerance; linarith
    refine (mul_le_mul_of_nonneg_left hl (p.price_pos h.pos.le).le).trans_eq ?_
    have := p.mean_pos
    unfold price
    field_simp
  have hx := (p.early_scaled h hn).trans he
  have ht := p.t_pos
  have hu := h.t_pos
  have hr : factor k d y * t^k = u^k := by
    rw [factor,← mul_pow,← p.eq,← h.eq]
    field_simp
  apply le_of_mul_le_mul_right _ (pow_pos hu k)
  unfold renew scaled at hx
  linarith only [hx,congrArg (fun x => share (initial z) k * count (initial z) k * x) hr]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
