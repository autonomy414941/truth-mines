module

public import TruthMines.Results.AdderCorner.Query

/-!
# Entropy and distance in a query

Split the entropy exactly into the old log loss minus the change of
log likelihood. The distance penalty is log 4 on the unequal bits.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Real TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (b : Ω → Bool)

def penalty (z x : Bool) : ℝ := if z = x then 0 else 2 * log 2

def charge (z x : Bool) : ℝ := ratio p b z x * (log (ratio p b z x) + penalty z x)

private theorem paid (z : Bool) (g : Ω → ℝ) :
    (query p b z).entropy + (query p b z).mean (fun a ↦ g a - penalty z (b a)) =
      (query p b z).mean (fun a ↦ -log (p.w a) + g a) -
      p.mean (fun a ↦ charge p b z (b a)) := by
  rw [Law.entropy,← Law.add,query_mean,query_mean,← Law.sub]
  apply p.congr
  intro a ha
  change ratio p b z (b a) * (-log (p.w a * ratio p b z (b a)) + _) = _
  rw [log_mul ha.ne' (ratio_pos p b z ha).ne',charge]
  ring

private theorem average_charge :
    (p.mean (fun a ↦ charge p b true (b a)) + p.mean (fun a ↦ charge p b false (b a)))/2 =
      loss (p.cell b false) + 2 * log 2 * (1/2 - p.cell b false*(1-p.cell b false)) := by
  rw [mean_bit,mean_bit]
  simp [charge,ratio,penalty,eq_sub_of_add_eq (split_cell p b),loss,
    show 1 - p.cell b false + 1 = 2 - p.cell b false by ring,
    show p.cell b false + 1 = 1 + p.cell b false by ring]
  ring

theorem balance (g : Ω → ℝ) :
    2 * (p.entropy + p.mean g - 0.76134) + 0.8 * p.info b ≤
      ((query p b true).entropy + (query p b true).mean (fun a ↦ g a - penalty true (b a))) +
      ((query p b false).entropy + (query p b false).mean (fun a ↦ g a - penalty false (b a))) := by
  have hc := cost_bound (p.cell_nonneg b false)
    (by linarith only [split_cell p b,p.cell_nonneg b true])
  have ha := query_average p b (fun a ↦ -log (p.w a) + g a)
  rw [p.add] at ha
  rw [p.info_bool,paid,paid,Law.entropy]
  linarith only [ha,hc,average_charge p b]

end TruthMines.AdderCorner
