module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.BandCenter
public import TruthMines.Results.DistributedReadoutBarrier.BandPin
public import TruthMines.Results.DistributedReadoutBarrier.TwistBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The selected symmetric sectors have a small YES trial cost and a sharp NO lower bound. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Band

public theorem selected_bands_verified : Claim.selected_bands := by
  intro d t hd ht α _ u a b h e r hc hp
  have htp : (0:ℝ) < t := by exact_mod_cast ht
  constructor
  · intro x c
    have hl (j : α) : (gap (d+t) - 2*e) * size d (x j) ≤
        chain d (u j) h (x j) + (x j 0+x j d)^2 / (4*(t:ℝ)) := by
      have h1 : gap (d+t) * size d (x j) ≤ linear d (x j) +
          (x j 0+x j d)^2 / (4*(t:ℝ)) := Band.line hd ht (x j)
      have h2 := (abs_le.mp (chain_close hc.1 hc.2.1 (hc.2.2 j) (x j))).1
      linarith only [h1,h2]
    have hsum := sum_le_sum (s:=univ) fun j _ => hl j
    rw [← mul_sum,sum_add_distrib,← Finset.sum_div] at hsum
    have hb := div_le_div_of_nonneg_right (pin_sum (d:=d) hp x c) (by positivity : 0 ≤ 4*(t:ℝ))
    have he : (8 * penalty d a b x c + 4 * r * ∑ j, size d (x j)) / (4 * (t:ℝ)) =
        2 * penalty d a b x c / t + r / t * ∑ j, size d (x j) := by
      field_simp
      ring
    rw [he] at hb
    unfold selected
    linarith only [hsum,hb]
  · refine ⟨fun j _ => a j,?_,?_⟩
    · rw [constant_size hp]
      positivity
    have hq (j : α) :
        chain d (u j) h (fun _ => a j) ≤ 2 * e * size d (fun _ => a j) := by
      have hr := (abs_le.mp (chain_close hc.1 hc.2.1 (hc.2.2 j) (fun _ => a j))).2
      simpa [linear] using hr
    have hs := sum_le_sum (s:=univ) fun j _ => hq j
    rw [← mul_sum,constant_size hp] at hs
    rw [selected,constant_size hp]
    have he : (2*e+2*r/((t:ℝ)*((d:ℝ)+1))) * ((d:ℝ)+1) =
        2*e*((d:ℝ)+1) + 2*r/t := by
      field_simp
    rw [he]
    exact add_le_add hs (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (constant_penalty hp d) (by norm_num)) htp.le)

end
end TruthMines.Results.DistributedReadoutBarrier
