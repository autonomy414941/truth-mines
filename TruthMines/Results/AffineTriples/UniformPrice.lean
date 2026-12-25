module

public import TruthMines.Results.AffineTriples.LocalLoss

/-! # One price in every trit when all cells are large -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

theorem price_shift (X Y V : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s)
    {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, r ≤ bins X s i) (hb : ∀ i, r ≤ bins V s i) :
    hits X Y V d ≤ cyc (bins X s) (bins V s) -
      r * (wt X + wt V - 3*wt Y - 3*r) + 3/4 := by
  have hp (i j : Fin 3) : hits (slice X 3 (residue s i)) Y (slice V 3 (residue s j)) d ≤
      r * wt Y + (bins X s i - r)*(bins V s j - r) + 1/4 := by
    have h := ha i
    have g := hb j
    rw [bins_at] at h g
    rw [bins_at, bins_at]
    exact priced _ _ _ _ hr h g
  have h0 := hp 0 1
  have h1 := hp 1 2
  have h2 := hp 2 0
  have e0 : residue s 0 = 0 := rfl
  have e1 : residue s 1 = s := rfl
  have e2 : residue s 2 = 3-s := rfl
  rw [e0,e1] at h0
  rw [e1,e2] at h1
  rw [e2,e0] at h2
  rw [shifted_thirds X Y V hs hd, ← bins_tot X hs, ← bins_tot V hs]
  unfold tot cyc
  linarith only [h0,h1,h2]

set_option maxHeartbeats 500000 in
theorem uniform_price (X Y : ISet) {s d p q : ℤ} (hs : Turn s) (hd : d%3 = s)
    (hop : Opp p q) (he : d%2 = 0) (hz : wt Y ≤ wt X)
    {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, r ≤ bins X s i)
    (hp : ∀ i, r ≤ bins (slice X 2 p) s i) (hq : ∀ i, r ≤ bins (slice X 2 q) s i) :
    extra X Y d ≤ (wt X-wt Y)^2 - 9*r*(wt X-wt Y-2*r) + 9/2 - 3*missing X/2 := by
  have h₁ := price_shift X (slice Y 2 p) _ hs hd hr ha hp
  have h₂ := price_shift X (slice Y 2 q) _ hs hd hr ha hq
  have tr := trit_balance (bins X s)
  rw [bins_tot X hs] at tr
  have e : cyc (bins X s) (bins X s) = cyc (bins X s) (bins (slice X 2 p) s) +
      cyc (bins X s) (bins (slice X 2 q) s) := by
    rw [(parities X hop).bins_add s]
    simp only [cyc, Pi.add_apply]
    ring
  rw [extra,budget_small hz,defect,missing_eq X hs,both_parts X Y X hop he]
  have hw : r*wt X = r*(wt (slice X 2 p) + wt (slice X 2 q)) := by rw [(parities X hop).weight]
  have hv : r*wt Y = r*(wt (slice Y 2 p) + wt (slice Y 2 q)) := by rw [(parities Y hop).weight]
  linarith only [h₁,h₂,hw,hv,tr,e]

theorem even_close (X Y : ISet) {s d p q : ℤ} (hs : Turn s) (hd : d%3 = s)
    (hop : Opp p q) (he : d%2 = 0) (hz : wt Y ≤ wt X)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X)
    (hu : ∀ i, 332*wt X ≤ 1000*bins X s i)
    (h₁ : 36*wt X ≤ 100*wt (slice X 2 p)) (h₂ : 36*wt X ≤ 100*wt (slice X 2 q))
    (hr : (wt X-wt Y)^2 ≤ 1000000*wt X) :
    extra X Y d ≤ 9/2 - (wt X-wt Y)^2/8 - 3*missing X/2 := by
  have hh : (wt X-wt Y)/4 ≤ wt X/100 := by
    by_contra! h
    linarith only [hr,hw,mul_le_mul_of_nonneg_left hw (wt_nonneg X),
      pow_le_pow_left₀ (by linarith only [hw]) h.le 2]
  have G := uniform_price X Y hs hd hop he hz
    (show 0 ≤ (wt X-wt Y)/4 by linarith only [hz])
    (fun i => by linarith only [hu i,hh,hw])
    (fun i => hh.trans (six_lower X hs hop hw hm h₁ hu i))
    (fun i => hh.trans (six_lower X hs hop.rev hw hm h₂ hu i))
  linarith only [G]

end TruthMines.Results.AffineTriples
