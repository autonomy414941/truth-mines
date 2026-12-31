module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.BandTail
public import TruthMines.Results.DistributedReadoutBarrier.TwistBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A uniform bound on all remaining clock sectors, including partial walks. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Band Real

private theorem middle {d t : ℕ} (hd : 0 < d) (ht : 0 < t) {u h : ℝ} (hh : 0 ≤ h)
    (hu : |u-1/2| ≤ 2*(1/t:ℝ)) (x : ℕ → ℝ) :
    (gap (d+t) - h/2) * size d x ≤ chain d u h x + 2*Band.border d x / t := by
  have hc : ∀ i < d, √(1-level u h i)*√(level u h (i+1)) ≤ 1/2 + h/2 := by
    intro i _
    rcases root_product (level u h i) (level u h (i+1)) with h1 | h1
    · rw [level_next] at h1 ⊢
      linarith
    · linarith
  let y i := |x i|
  have hsize : size d y = size d x := by simp [y,size,sq_abs]
  have hb : (y 0 + y d)^2 ≤ 2*Band.border d x := by
    unfold Band.border y
    nlinarith only [sq_nonneg (|x 0|-|x d|),sq_abs (x 0),sq_abs (x d)]
  have he : (y 0 + y d)^2 / (4*(t:ℝ)) ≤ (1/(t:ℝ)) * Band.border d x := by
    have hn := border_pos d x
    field_simp
    linarith only [hb,hn]
  have hl : gap (d+t) * size d y ≤ linear d y + (y 0 + y d)^2 / (4*(t:ℝ)) :=
    Band.line hd ht y
  rw [hsize] at hl
  have hg : 0 ≤ linear d y := by unfold linear; positivity
  have hd' := diagonal_bound x hc
  rw [abs_le] at hu
  have h1 := mul_le_mul_of_nonneg_right (show u ≤ 1/2 + 2*(1/t:ℝ) by linarith)
    (sq_nonneg (x 0))
  have h2 := mul_le_mul_of_nonneg_right (show 1-level u h d ≤ 1/2 + 2*(1/t:ℝ) from by
    unfold level
    linarith [show 0 ≤ d*h by positivity]) (sq_nonneg (x d))
  have h3 := mul_nonneg hh (border_pos d x)
  have h4 := mul_nonneg hh hg
  have h5 : 2 * Band.border d x / t = 2*(1/t:ℝ)*Band.border d x := by ring
  rw [h5]
  unfold Band.border at hd' he h3 ⊢
  unfold y at hl he h4
  linarith only [hd',he,hl,h1,h2,h3,h4]

public theorem other_bands_verified : Claim.other_bands := by
  intro d t hd ht u h hh hdh hs hu0 hu1 x
  rcases le_or_gt |u-1/2| (2*(1/t:ℝ)) with hm | hm
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (size_pos d x)).trans (middle hd ht hh hm x)
  · have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
    have ha : 1/(t:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hb := Band.tail (by positivity) ha hh hdh hs hu0 hu1 hm x
    rw [show 2*Band.border d x / t = 2*(1/t:ℝ)*Band.border d x by ring]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (size_pos d x)).trans hb

end
end TruthMines.Results.DistributedReadoutBarrier
