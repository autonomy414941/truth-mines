module

public import TruthMines.Results.AffineTriples.CloseBalance

/-! # From a linear allowance to a uniform low-price bound -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

theorem low_rough {X Y : ISet} {p q s d : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 1 ≤ wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : wt Y ≤ wt X) (hl : 2*(wt X - wt Y) ≤ 3 * wt (slice X 2 p))
    (hD : GoodD X) (h₁ : GoodD (slice X 2 p)) (h₂ : GoodD (slice X 2 q)) :
    extra X Y d ≤ 100 * wt X - (wt X - wt Y)^2/2250 := by
  have P := parities X hop
  have hpos : 0 < wt (slice X 2 p) := zero_lt_one.trans_le hx
  have nx : X.Nonempty := by
    have H : 0 < wt X := by linarith only [P.weight,hx,hxy]
    exact card_pos.mp (by exact_mod_cast (show 0 < (X.card:ℝ) from H))
  have n₁ : (slice X 2 p).Nonempty :=
    card_pos.mp (by unfold wt at hpos; exact_mod_cast hpos)
  have n₂ : (slice X 2 q).Nonempty := by
    have hh := hpos.trans_le hxy
    unfold wt at hh
    exact card_pos.mp (by exact_mod_cast hh)
  have h := low_block X Y hop hs hd he hpos hxy hz hl
  have g : max 0 (gap (bins (slice X 2 p) s) (bins (slice X 2 q) s)
      (wt (slice X 2 p)) (wt (slice X 2 q))) - defect X/2 ≤ 100*wt X - 25 := by
    rw [sub_le_iff_le_add, max_le_iff]
    exact ⟨by linarith only [hD.2 nx],by linarith only [h₁.2 n₁,h₂.2 n₂,P.weight,parity_gap X hop hs]⟩
  rw [extra,budget_small hz]
  linarith only [h,g]

theorem low_step {X Y : ISet} {p q s d : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 1 ≤ wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : wt Y ≤ wt X) (hl : 2*(wt X - wt Y) ≤ 3 * wt (slice X 2 p))
    (hD : GoodD X) (h₁ : GoodD (slice X 2 p)) (h₂ : GoodD (slice X 2 q)) :
    GoodE X Y d := by
  have hr := low_rough hop hs hd he hx hxy hz hl hD h₁ h₂
  have lin : extra X Y d ≤ 100 * wt X := by linarith only [hr,sq_nonneg (wt X - wt Y)]
  rcases le_total (wt X) cutoff with hw | hw
  · exact Charge.of_small hw lin
  rcases le_total (extra X Y d) 0 with hn | hn
  · exact Charge.cheap (wt_nonneg _) hn
  have sq : (wt X-wt Y)^2 ≤ 1000000*wt X := by linarith only [hr,hn,wt_nonneg X]
  have hc := extra_direct X Y (d := d) (by unfold Turn at hs; omega)
  rw [max_eq_left (sub_nonneg.mpr hz)] at hc
  have hm : missing X ≤ 1000000*wt X := by linarith only [sq,hc,hn,wt_nonneg X]
  have hu := trit_large hs hw hm hD
  apply Charge.plain lin
  unfold moderate
  rcases le_total (100*wt (slice X 2 p)) (36*wt X) with h | h
  · have hm' := minority_size X hs hop hw hm hu h h₁ h₂
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hz)
      (show wt X-wt Y ≤ 60000000 by linarith only [hl,hm']) 2
    linarith only [hc,hsq,missing_nonneg X]
  · have hq : 36*wt X ≤ 100*wt (slice X 2 q) := by linarith only [h,hxy]
    have h' := even_close X Y hs hd hop (by omega) hz hw hm hu h hq sq
    linarith only [h',sq_nonneg (wt X-wt Y),missing_nonneg X]

end TruthMines.Results.AffineTriples
