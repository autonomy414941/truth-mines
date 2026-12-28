module

public import TruthMines.Results.VacuumPastContinuation.Optics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # A time dependent reserve of speed with small total cost -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

namespace Travel

variable {O : Optics} (S : Stage O) {a b t s : ℝ} {v : ℝ → Space} {x y e : Space}

theorem Stage.local_cts (ha : 0 < a) (ht : t ≤ S.T) :
    ContinuousOn S.cost (Icc a t) :=
  S.cts.mono fun _ hr => ⟨ha.trans_le hr.1,hr.2.trans ht⟩

theorem Stage.local_weight (hv : Control a t v) (ha : 0 < a) (ht : t ≤ S.T) :
    IntervalIntegrable (fun r => S.cost r • v r) volume a t := by
  refine hv.int.continuousOn_smul ?_
  rw [uIcc_of_le hv.le]
  exact S.local_cts ha ht

/-- Mean correction needed when the spatial variation cost is paid at
every instant. -/
def Stage.tax (a : ℝ) (v : ℝ → Space) (s : ℝ) :=
  (4*S.K) • (∫ r in a..s, S.cost r • v r)

theorem Stage.tax_small (ha : 0 < a) (ht : t ≤ S.T) (hv : Run O a t v)
    (hs : s ∈ Icc a t) : 8*S.K*‖S.tax a v s‖ ≤ 1 := by
  have hp := S.kpos
  have hi := (S.local_cts ha (hs.2.trans ht)).intervalIntegrable_of_Icc (μ := volume) hs.1
  have h : ‖∫ r in a..s, S.cost r • v r‖ ≤ ∫ r in a..s, S.cost r * S.K := by
    refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (Eventually.of_forall fun r hr => ?_)
      (hi.mul_const _)
    have hn := S.nn r ⟨ha.trans hr.1,hr.2.trans (hs.2.trans ht)⟩
    rw [norm_smul,Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hv.slow S ha ht r ⟨hr.1.le,hr.2.trans hs.2⟩) hn
  rw [intervalIntegral.integral_mul_const] at h
  rw [tax,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*S.K)) (by positivity : 0 ≤ 8*S.K)) ?_
  convert S.small a s ha hs.1 (hs.2.trans ht) using 1
  ring

theorem Stage.correction_small (ha : 0 < a) (ht : t ≤ S.T) (hv : Run O a t v)
    (he : 4*S.K*‖e‖ ≤ 1) : 2*S.K*‖e + S.tax a v t‖ ≤ 1 := by
  have hp := S.kpos
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ 2*S.K)).trans ?_
  linarith [S.tax_small ha ht hv (right_mem_Icc.mpr hv.1.le)]

theorem Stage.small_to_k {x : Space} (hx : 2*S.K*‖x‖ ≤ 1) : ‖x‖ ≤ S.K/2 := by
  nlinarith [S.large,norm_nonneg x]

def Stage.adjust (a t : ℝ) (v : ℝ → Space) (c : Space) (d s : ℝ) : Space :=
  (1-d) • v s - (d*(t-a)*(4*S.K)) • (S.cost s • v s) + d • c

theorem Stage.adjust_eq (a t : ℝ) (v : ℝ → Space) (c : Space) (d s : ℝ) :
    S.adjust a t v c d s =
    (1-d-d*(t-a)*(4*S.K)*S.cost s) • v s + (d/2) • ((2:ℝ) • c) := by
  unfold adjust
  module

theorem Stage.walk_adjust (ha : 0 < a) (ht : t ≤ S.T) (hv : Control a t v)
    (hs : s ∈ Icc a t) (c : Space) (d : ℝ) :
    walk a (S.adjust a t v c d) s =
    (1-d) • walk a v s - (d*(t-a)) • S.tax a v s + (s-a) • (d • c) := by
  have hv' := hv.short hs
  have hi : IntervalIntegrable (fun r => (1-d) • v r) volume a s := hv'.int.smul (1-d)
  have hj : IntervalIntegrable (fun r => (d*(t-a)*(4*S.K)) • (S.cost r • v r)) volume a s :=
    (S.local_weight hv' ha (hs.2.trans ht)).smul (d*(t-a)*(4*S.K))
  unfold walk adjust tax
  rw [intervalIntegral.integral_add (hi.sub hj) intervalIntegrable_const,
    intervalIntegral.integral_sub hi hj,intervalIntegral.integral_smul,
    intervalIntegral.integral_smul,intervalIntegral.integral_const,← smul_smul]

end Travel

end TruthMines.Results.VacuumPastContinuation
