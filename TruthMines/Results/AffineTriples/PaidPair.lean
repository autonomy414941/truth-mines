module

public import TruthMines.Results.AffineTriples.Doubling

/-! # Controlling both directions between two different residue classes -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

namespace Charge

theorem bounded {W Z E : ℝ} (hw : 0 ≤ W) (hz : 0 ≤ Z) (h : Charge W Z E) :
    E ≤ ceiling := by
  rcases h.2 with hm | h'
  · exact hm.trans (by unfold moderate ceiling; norm_num)
  · linarith only [h'.2, mul_nonneg hw hz]

theorem saving {W Z E : ℝ} (hw : 0 ≤ W) (hz : 1 ≤ Z) (h : Charge W Z E) :
    E ≤ ceiling - moderate := by
  rcases h.2 with hm | h'
  · exact hm.trans (by unfold moderate ceiling; norm_num)
  · unfold ceiling moderate
    unfold ceiling at h'
    linarith only [h'.2, h.1, mul_le_mul_of_nonneg_left hz hw]

end Charge

theorem stable_saving {X : ISet} (h : GoodD X) :
    -defect X/2 - 3*missing X/2 ≤ ceiling - moderate := by
  rcases le_total (missing X) moderate with hm | hm
  · have hs := pow_le_pow_left₀ (show 0 ≤ missing X + 2 by linarith only [missing_nonneg X])
      (add_le_add_left hm 2) 2
    unfold moderate at hs
    unfold moderate ceiling
    linarith only [hs,defect_stability X,missing_nonneg X]
  · linarith only [h.1,hm,missing_nonneg X]

/-- An unordered interaction between two classes. -/
def Bill (X Y : ISet) (u : ℝ) : Prop :=
  ∃ d e : ℤ, d%3 ≠ 0 ∧ e%3 ≠ 0 ∧ GoodE X Y d ∧ GoodE Y X e ∧
    u = extra X Y d + extra Y X e

namespace Bill

variable {X Y : ISet} {u : ℝ} (h : Bill X Y u)

include h

theorem flip : Bill Y X u := by
  obtain ⟨d,e,hd,he,h₁,h₂,rfl⟩ := h
  exact ⟨e,d,he,hd,h₂,h₁,add_comm _ _⟩

theorem linear (hy : wt Y ≤ wt X) : u ≤ 100 * wt X := by
  obtain ⟨d,e,_,he,h₁,_,rfl⟩ := h
  linarith only [h₁.1,extra_up he hy,missing_nonneg Y]

theorem bounded (hy : wt Y ≤ wt X) : u ≤ ceiling := by
  obtain ⟨d,e,_,he,h₁,_,rfl⟩ := h
  linarith only [Charge.bounded (wt_nonneg _) (wt_nonneg _) h₁,extra_up he hy,missing_nonneg Y]

theorem saving (hy : wt Y ≤ wt X) (hn : 1 ≤ wt Y) : u ≤ ceiling - moderate := by
  obtain ⟨d,e,_,he,h₁,_,rfl⟩ := h
  linarith only [Charge.saving (wt_nonneg _) hn h₁,extra_up he hy,missing_nonneg Y]

theorem large (hy : wt Y ≤ wt X) (hn : (10:ℝ)^16 ≤ wt Y) :
    u ≤ moderate - 3*missing Y/2 := by
  obtain ⟨d,e,_,he,h₁,_,rfl⟩ := h
  linarith only [Charge.large_partner (wt_nonneg _) hn h₁,extra_up he hy]

theorem with_reverse (hy : wt Y ≤ wt X) (hx : GoodD X) :
    u - 3*missing X/2 ≤ ceiling - moderate := by
  rcases Y.eq_empty_or_nonempty with hem | hn
  · subst Y
    obtain ⟨d,e,_,he,_,_,rfl⟩ := h
    rw [extra_empty]
    linarith only [stable_saving hx,extra_up he hy,missing_nonneg ∅]
  · linarith only [h.saving hy (wt_pos hn),missing_nonneg X]

end Bill

end TruthMines.Results.AffineTriples
