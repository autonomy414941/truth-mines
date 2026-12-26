module

public import TruthMines.Results.BlackwellInterleave.Estimates

/-!
# Score per zero of the opening AND

First select a type for the combinations. At the same scale require
all three shortage probabilities to be small. Apply both rearrangement
bounds and divide by the raw length.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

open Lists Tags

private theorem from_profile {n : ℕ} {h : Fin (combos n + 1)}
    (hh : Around (portion paired) slack h) (hn : Nonempty (Marked h))
    (p : Profit (piece (level paired) h (block (combos n) tx))
      (piece (level paired) h (block (combos n) ty)) (combos n * 0.1143236))
    (hp : shortage inPair (pairs n) slack ≤ slack)
    (hs : shortage inSpot (singles n) slack ≤ slack) :
    Profit (read (pairs n) (singles n) px (nx : Spot → _))
      (read (pairs n) (singles n) py ny) (claimed n * (1-2*slack)) := by
  rw [tag_rate] at hh
  apply Profit.flip
  apply use_lists inPair inSpot (Second.rule h (gaps n))
    joint_pair.swap joint_light.swap local_pair local_spot (Second.sizes h)
    (Second.positive h _ (plain_nonempty hn)) _ (pair_room hh) (single_room hh)
    hp hs (claimed_nonneg n)
  exact (Second.earn h (gaps n) hn p).flip.mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left gap_estimate (Nat.cast_nonneg _)))

theorem bend_profit : Profit (lx : Bend → _) ly 0.0446255 := by
  obtain ⟨c,hc,hr⟩ := trio_plan
  have hc' : Tendsto combos atTop atTop := growing (d := 14000000) (by decide)
  have hp : Tendsto pairs atTop atTop := growing (d := 14000014) (by decide)
  have hs : Tendsto singles atTop atTop := growing (d := 21000021) (by decide)
  have hm : Tendsto raw atTop atTop := growing (d := 49000098) (by decide)
  obtain ⟨n,⟨⟨⟨hn,hs₁⟩,hs₂⟩,hs₃⟩,h,hh,hw,ha⟩ := (((((eventually_gt_atTop 0).and
    (hp.eventually (rare inPair slack_pos slack_pos))).and
    (hs.eventually (rare inSpot slack_pos slack_pos))).and
    (hm.eventually (rare (heavy : Bend → Prop) slack_pos slack_pos))).and
    (hc'.eventually (hc.select paired slack_pos slack_pos))).exists
  have h₁ := from_profile hh hw (ha.mono (mul_le_mul_of_nonneg_left
    (trio_estimate.trans (sub_le_sub hr le_rfl)) (Nat.cast_nonneg _)))
    hs₁.le hs₂.le
  have h₀ : 0 ≤ claimed n * (1-2*slack) :=
    mul_nonneg (claimed_nonneg _) (by norm_num [slack])
  have h₂ := First.form h₀ slack_pos.le (raw_room n) hs₃.le h₁
  exact (h₂.unblock (by unfold raw; positivity)).mono (estimate hn)

end TruthMines.BMC.Corner.Interleave
