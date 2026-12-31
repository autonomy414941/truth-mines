module

public import TruthMines.Results.HyperDeck.Marks
public import TruthMines.Results.HyperTrace.Model
public import TruthMines.Results.MatrixTrace.Seed

/-!
# Paying for approximation and normalization on each axis
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

variable {n R : ℕ} {S E L : ℝ} {u v w z : ℂ}
open AverageTrace
variable {p : Parameter}

lemma norm_cost (h : Horizon p n R S) : base n^R ≤ exp (2*S^5) := by
  have hn : 4 ≤ (n:ℝ) := by linarith [h.self,h.large]
  have hb : base n ≤ exp (2*S) := by
    have hh := h.exponent 2
    rw [Nat.cast_ofNat] at hh
    rw [hh,base]
    nlinarith
  refine (pow_le_pow_left₀ (base_pos n).le hb R).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h.cost_rank h.pos.le,h.pos]

lemma cover (h : Horizon p n R S) (he : 1 ≤ E) (hl : E*S^132 ≤ L) :
    exp (-(E*S^132))*base n^R + 2*(R*exp (-L)*base n^R) ≤ exp (-(E*S^131)) := by
  have hb : 1+2*(R:ℝ) ≤ exp (2*S^5) := by
    linarith [h.cost_rank,h.power (show 4 ≤ 5 by decide),add_one_le_exp (2*S^5)]
  have hs := h.pos
  have hc := base_pos n
  have ht := exp_le_exp.mpr (neg_le_neg hl)
  refine le_trans (b := (1+2*(R:ℝ))*exp (-(E*S^132))*base n^R) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg R)) (by positivity : 0 ≤ base n^R)]
  have hn := norm_cost h
  refine le_trans (b := exp (2*S^5)*exp (-(E*S^132))*exp (2*S^5)) (by gcongr) ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  have hh : 5*S^131 ≤ S^132 := by
    rw [pow_succ S 131]
    exact mul_le_mul_of_nonneg_right (by linarith [h.large] : 5 ≤ S)
      (by positivity : 0 ≤ S^131) |>.trans_eq (mul_comm _ _)
  linarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans he),
    le_mul_of_one_le_left (by positivity : 0 ≤ S^131) he,h.power (show 5 ≤ 131 by decide)]

lemma preserve (h : Horizon p n R S) (he : 1 ≤ E) (hl : E*S^132 ≤ L)
    (hu : Near L R (base n^R) u v) (hw : Near L R (base n^R) w z)
    (hg : exp (-(E*S^131)) ≤ ‖u-w‖) :
    exp (-(E*S^132)) ≤ ‖v/↑(base n^R) - z/↑(base n^R)‖ := by
  have hc := base_pos n
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    le_div_iff₀ (by positivity)]
  have ht : ‖u-w‖ ≤ ‖u-v‖ + ‖v-z‖ + ‖w-z‖ := by
    rw [norm_sub_rev w z]
    exact (norm_sub_le_norm_sub_add_norm_sub u z w).trans
      (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub u v z) _)
  linarith only [ht,hu.error,hw.error,hg,cover h he hl]

end

end TruthMines.Results.HyperDeck
