module

public import TruthMines.Results.AffineTriples.Mixed
public import TruthMines.Results.AffineTriples.Pool

/-! # Paying for parity imbalance with the unshifted deficit -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

/-- The signed gap leaves both internal deficits available. -/
theorem parity_gap (X : ISet) {p q s : ℤ} (hop : Opp p q) (hs : Turn s) :
    let A := slice X 2 p
    let B := slice X 2 q
    defect A + defect B + 2 * gap (bins A s) (bins B s) (wt A) (wt B) ≤ defect X := by
  dsimp only
  have P := parities X hop
  unfold defect gap
  rw [both_parts X X X hop (by decide), P.left, P.left (slice X 2 q), P.weight]
  linarith only [unshifted_cap (slice X 2 p) (slice X 2 q) (slice X 2 q) hs,
    opposite_cap (parity_slice X q) (parity_slice X p) hop.rev]

theorem low_block (X Y : ISet) {p q d s : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 0 < wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : wt Y ≤ wt X) (hl : 2*(wt X - wt Y) ≤ 3 * wt (slice X 2 p)) :
    let A := slice X 2 p
    let B := slice X 2 q
    3 * hits X Y X d ≤ 2*wt X*wt Y - wt Y^2 +
      max 0 (gap (bins A s) (bins B s) (wt A) (wt B)) - (wt X - wt Y)^2/2250 + 9/2 := by
  dsimp only
  have P := parities X hop
  have Q := parities Y hop
  have eh : (2:ℝ)*(wt X-wt Y)/3 =
      2*(wt (slice X 2 p)+wt (slice X 2 q)-(wt (slice Y 2 p)+wt (slice Y 2 q)))/3 := by
    rw [P.weight, Q.weight]
  have h := pool_low (bins_nn _ s) (bins_nn _ s) (bins_tot _ hs) (bins_tot _ hs)
    hx hxy (wt_nonneg _) (wt_nonneg _) (by linarith only [hz]) (by linarith only [hl]) eh
  rw [← P.weight, ← Q.weight, ← P.bins_add s] at h
  rw [both_parts X Y X hop (by omega)]
  linarith only [h, shifted_area X (slice Y 2 p) (slice X 2 p) hs hd,
    shifted_area X (slice Y 2 q) (slice X 2 q) hs hd]

end TruthMines.Results.AffineTriples
