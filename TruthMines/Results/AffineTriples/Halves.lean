module

public import TruthMines.Results.AffineTriples.Scale
public import TruthMines.Results.AffineTriples.Parity
public import TruthMines.Results.AffineTriples.Decay

/-! # Halving the endpoint set and projecting the middle set -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

theorem order_halves (X : ISet) :
    ∃ p q, Opp p q ∧ wt (slice X 2 p) ≤ wt (slice X 2 q) := by
  rcases le_total (wt (slice X 2 0)) (wt (slice X 2 1)) with h | h
  · exact ⟨0,1,.inl ⟨rfl,rfl⟩,h⟩
  · exact ⟨1,0,.inr ⟨rfl,rfl⟩,h⟩

theorem single_half {X : ISet} {p q : ℤ} (hop : Opp p q) (hp : slice X 2 p = ∅) :
    slice X 2 q = X := by
  ext i
  have hh := (parities X hop).mem i
  simpa only [hp,notMem_empty,false_or] using hh.symm

theorem strictly_smaller {X : ISet} {p q : ℤ} (hop : Opp p q)
    (hp : 1 ≤ wt (slice X 2 p)) :
    (slice X 2 q).card < X.card := by
  have h : wt (slice X 2 q) < wt X := by linarith only [hp,(parities X hop).weight]
  unfold wt at h
  exact_mod_cast h

theorem half_descent {X : ISet} {q : ℤ} (h : slice X 2 q = X) (hx : 1 < X.card) :
    (lowerSet X 2 q).card = X.card ∧ diam (lowerSet X 2 q) < diam X := by
  have e : liftSet (lowerSet X 2 q) 2 q = X := (lift_lower X 2 q).trans h
  have hc := card_lift (lowerSet X 2 q) (by decide : (2:ℤ) ≠ 0) q
  rw [e] at hc
  have hh := diam_lift (lowerSet X 2 q) (by decide : (2:ℤ) ≤ 2) q (hc ▸ hx)
  rw [e] at hh
  exact ⟨hc.symm,hh⟩

theorem half_pairs (X Y : ISet) (q : ℤ) {d e : ℤ} (hd : d=2*e) :
    hits (slice X 2 q) (slice Y 2 q) (slice X 2 q) d =
      hits (lowerSet X 2 q) (lowerSet Y 2 q) (lowerSet X 2 q) e := by
  have h := hits_lift (lowerSet X 2 q) (lowerSet Y 2 q) (lowerSet X 2 q)
    (by decide : (2:ℤ) ≠ 0) (i := q) (j := q) (l := q) (d := d) (e := e) (by omega)
  rwa [lift_lower,lift_lower] at h

theorem all_one_half {X : ISet} (Y : ISet) {q d e : ℤ} (h : slice X 2 q = X) (hd : d=2*e) :
    hits X Y X d = hits (lowerSet X 2 q) (lowerSet Y 2 q) (lowerSet X 2 q) e := by
  have he : hits X Y X d = hits X (slice Y 2 q) X d := by
    apply keep_middle
    intro x _ y _ z hz eq
    have := parity_slice X q z (h.symm ▸ hz)
    omega
  rw [he, ← half_pairs X Y q hd,h]

theorem half_transfer {X Y : ISet} {q d e : ℤ} (h : slice X 2 q = X)
    (hd : d=2*e) (hz : wt Y ≤ wt X) (H : GoodE (lowerSet X 2 q) (lowerSet Y 2 q) e) : GoodE X Y d := by
  have g := goodE_lift _ _ (by decide : (2:ℤ) ≠ 0)
    (i := q) (j := q) (d := d) (by omega) H
  rw [lift_lower,lift_lower,h] at g
  have hy : wt (slice Y 2 q) ≤ wt Y := by
    unfold wt
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hh : hits X Y X d = hits X (slice Y 2 q) X d := by
    rw [all_one_half Y h hd, ← half_pairs X Y q hd,h]
  have hm : extra X Y d ≤ extra X (slice Y 2 q) d := by
    rw [extra, extra, hh]
    linarith only [budget_mono (W := wt X) hy]
  have hl := hm.trans g.1
  rcases le_total (wt X) cutoff with hw | hw
  · exact Charge.of_small hw hl
  rcases le_total (wt X) (2*wt (slice Y 2 q)) with hp | hp
  · have hb : (10:ℝ)^16 ≤ wt (slice Y 2 q) := by
      unfold cutoff at hw
      linarith only [hw,hp]
    exact Charge.plain hl (hm.trans (Charge.large_partner (wt_nonneg _) hb g))
  rcases g.2 with hg | ⟨hg,hc⟩
  · exact Charge.plain hl (hm.trans hg)
  have drop : extra X Y d + wt X * wt Y / 100000000000000 ≤
      extra X (slice Y 2 q) d + wt X * wt (slice Y 2 q) / 100000000000000 := by
    rw [extra, extra, hh, budget_small hz, budget_small (hy.trans hz)]
    have hh' : wt X/100000000000000 ≤ 2*wt X-wt Y-wt (slice Y 2 q) := by
      linarith only [hp,hz,wt_nonneg X]
    linarith only [mul_le_mul_of_nonneg_left hh' (sub_nonneg.mpr hy)]
  exact ⟨hl,Or.inr ⟨drop.trans hg, drop.trans hc⟩⟩

end TruthMines.Results.AffineTriples
