module

public import TruthMines.Results.StrictStability.JetEval
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Logarithmic Taylor expansion with an error at order nine. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability.Fits

open Filter Asymptotics Topology

variable {f : ℂ → ℂ} {p : Jet}

private theorem taylor (h : Fits f p) :
    Fits (fun u => -840 * Complex.logTaylor 9 (-f u)) p.series := by
  have t8 := h.mul (const 105)
  have t7 := h.mul ((const 120).add t8)
  have t6 := h.mul ((const 140).add t7)
  have t5 := h.mul ((const 168).add t6)
  have t4 := h.mul ((const 210).add t5)
  have t3 := h.mul ((const 280).add t4)
  have t2 := h.mul ((const 420).add t3)
  have t1 := h.mul ((const 840).add t2)
  have hw : (fun u => -840 * Complex.logTaylor 9 (-f u)) =
      (fun u => f u * (840 + f u * (420 + f u * (280 + f u * (210 + f u *
        (168 + f u * (140 + f u * (120 + f u * 105)))))))) := by
          funext u
          norm_num [Complex.logTaylor, Finset.sum_range_succ]
          ring
  rw [hw]
  norm_num only [Int.cast_ofNat] at t1
  exact t1

theorem lg (h : Fits f p) (hp : p.a0 = 1) :
    Fits (fun u => -840 * Complex.log (f u)) p.lg := by
  have ht := h.lim
  have ho := h.order
  rw [hp,Int.cast_one] at ht ho
  have h₀ : Tendsto (fun u => f u - 1) (𝓝 0) (𝓝 0) := by
    simpa using ht.sub_const 1
  have he : (fun u => Complex.log (f u) - Complex.logTaylor 9 (f u - 1)) =O[𝓝 0]
      (fun u => (f u - 1)^9) := by
    apply IsBigO.of_bound 2
    filter_upwards [h₀.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1/2 by norm_num))] with u hu
    change ‖f u - 1‖ < 1/2 at hu
    have hh := Complex.norm_log_sub_logTaylor_le 8 (show ‖f u - 1‖ < 1 by linarith)
    rw [add_sub_cancel] at hh
    refine hh.trans ?_
    rw [norm_pow]
    have hi : (1 - ‖f u - 1‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    norm_num
    nlinarith [show 0 ≤ ‖f u - 1‖ ^ 9 by positivity]
  have hl := taylor ((const 1).add (scale (-1) h))
  simp only [Int.cast_one,Int.cast_neg,neg_one_mul,←sub_eq_add_neg,neg_sub] at hl
  refine (((he.trans (ho.pow 9)).const_mul_left (-840:ℂ)).add hl).congr'
    (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  unfold Jet.lg
  ring

end TruthMines.Results.StrictStability.Fits
