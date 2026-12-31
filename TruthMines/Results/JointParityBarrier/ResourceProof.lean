module
public import TruthMines.Results.JointParityBarrier.Statement
public import TruthMines.Results.JointParityBarrier.Budget
public import TruthMines.Results.JointParityBarrier.OverlapProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Low-energy weight decays exponentially in the largest affordable degree. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

omit [CompleteSpace E] in
public theorem mass_nonneg (F : Label n → Label n → E →L[ℂ] E) (u : E) :
    0 ≤ mass F u := by
  unfold mass
  exact sum_nonneg fun s _ => sum_nonneg fun t _ =>
    ite_nonneg (sq_nonneg _) le_rfl

public theorem small_cost_bound {k w j n : ℕ} {a b c M D : ℝ}
    (hc : 0 ≤ c) (hw : c+2 ≤ 2^w) (hd : 0 ≤ D)
    (hu : (1 + growth (b-a) (j+1)) * M ≤
      (1 + budget k c (j+1) / Real.sqrt (2^n)) * D)
    (hn : 2^(j+2) * (w+2+(j+1)*k) ≤ n) :
    (1 + growth (b-a) (j+1)) * M ≤ (5/4) * D := by
  have hb := budget_small (k := k) (j := j+1) hc hw hn
  exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hb]) hd)

public theorem force_linear {k w j n : ℕ} {a b c M D : ℝ}
    (hc : 0 ≤ c) (hw : c+2 ≤ 2^w) (hd : 0 < D)
    (hu : (1 + growth (b-a) (j+1)) * M ≤
      (1 + budget k c (j+1) / Real.sqrt (2^n)) * D)
    (hm : D ≤ 8*M) (hg : 8 < 4^(j+1) * (b-a)) :
    n < 2^(j+2) * (w+2+(j+1)*k) := by
  by_contra! hn
  have h := small_cost_bound hc hw hd.le hu hn
  have hp : 0 < M := by linarith only [hm, hd]
  have hr : 10 < 1 + growth (b-a) (j+1) := by
    linarith only [growth_quad (b-a) (j+1), hg]
  linarith only [mul_lt_mul_of_pos_right hr hp, hm, h]

public theorem decay_verified : Claim.decay := by
  intro n k w j E _ _ _ H F u c a b hc hw ha hab hb h hs hf hu he hn
  have hr := overlap_verified n k E H F u c a b hc ha hab hb h hs hf hu he j
  have hl := growth_power (sub_nonneg.mpr hab) (j+1)
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hl) (mass_nonneg F u)).trans
    (small_cost_bound hc hw (sq_nonneg _) hr hn)

public theorem linear_verified : Claim.linear := by
  intro n k w j E _ _ _ H F u c a b hc hw ha hab hb h hs hf hu he hm hg
  have hr := overlap_verified n k E H F u c a b hc ha hab hb h hs hf hu he j
  exact force_linear hc hw (by positivity) hr hm hg

end
end TruthMines.Results.JointParityBarrier
