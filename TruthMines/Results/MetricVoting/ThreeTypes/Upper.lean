module

public import TruthMines.Results.MetricVoting.ThreeTypes.Types
import TruthMines.Results.MetricVoting.ThreeTypes.Reduce
import TruthMines.Results.MetricVoting.TwoLevel.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform upper bound for arbitrary weakly consistent metrics -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {D L : ℝ}

private theorem from_bound (hc : Certificate) (hf : TwoLevel.Family 0 (1+2*L))
    (hL : ref ≤ L) (hl : L ≤ 0.557) (le : 1+2*L ≤ D) : WeaklyAttainable D := by
  have hn : 0 ≤ L := le_trans (by norm_num [ref]) hL
  intro C V _ _ _ _ P hP small
  obtain ⟨Q,g,he,hinj,_⟩ := types hP small
  obtain ⟨a,ha,hs,freq⟩ := frequencies g
  obtain ⟨p,hp⟩ := good_exists hc hf hL hl hinj ha hs
  exact ⟨p,metric_lift hn le hP he freq hp⟩

theorem sufficient (hc : Certificate) (h : TwoLevel.Family 0 D) :
    WeaklyAttainable D := by
  have existsL : ∃ L, TwoLevel.Family 0 (1+2*L) ∧ ref ≤ L ∧ L ≤ 0.557 ∧ 1+2*L ≤ D := by
    rcases le_total D 2.11263538 with hd|hd
    · have lo := TwoLevel.lower_decimal h
      refine ⟨(D-1)/2,by rwa [show 1+2*((D-1)/2) = D by ring],?_,?_,?_⟩ <;>
        norm_num [ref] <;> linarith
    refine ⟨0.55631769,?_,by norm_num [ref],by norm_num,by linarith⟩
    convert TwoLevel.upper_decimal using 1
    norm_num
  obtain ⟨l,hf,hL,hl,le⟩ := existsL
  exact from_bound hc hf hL hl le

end TruthMines.MetricVoting.ThreeTypes
