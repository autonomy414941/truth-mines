module

public import TruthMines.Results.SubWeyl.Absolute
public import TruthMines.Results.SubWeyl.Normal

/-!
# Restoring the zero frequency

We compute the series first by summing over lattice points, then by
summing the translates of the window. The change of order takes place
only in the half-plane of absolute convergence.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory

variable (A : Angle) {u : ℝ} (hu : 1 < u) {j : ℤ} (hj : j ≠ 0) (s : ℂ)

include hj in
theorem shell_restore (n : ℕ) :
    (∑' z, rawTerm A hu j s n z) =
      shellSum A hu j s n + (ratio u j s)^n *
        ((1-ratio u j s) * (correction hu j s / ((2*A.d : ℝ) : ℂ))) := by
  have hp := zero_lt_one.trans hu
  have hr : (ratio u j s)^n = (u^n:ℝ)*absPower (second u j s) (u^n) := by
    rw [ratio,← absPower_pow,shift_one _ (pow_pos hp n)]
  unfold rawTerm shellSum centered removed mean
  rw [tsum_mul_left,frame_volume hu,hr,← mul_div_assoc (1-ratio u j s),
    cancel_geometric hu hj]
  unfold mellinInt
  ring

include hj in
theorem band_series (hs : 1 < s.re) :
    HasSum (withBand A hu j s) (2*continuation A hu j s) := by
  have hr : ‖ratio u j s‖ < 1 := by
    rw [ratio_norm hu]
    exact Real.rpow_lt_one_of_one_lt_of_neg hu (sub_neg.mpr hs)
  have hn : 1-ratio u j s ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h,norm_one] at hr
    exact lt_irrefl _ hr)
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_right
    ((1-ratio u j s) * (correction hu j s / ((2*A.d : ℝ) : ℂ)))
  rw [inv_mul_cancel_left₀ hn] at hg
  have hi : HasSum (fun n => ∑' z, rawTerm A hu j s n z) (2*continuation A hu j s) := by
    rw [continuation,mul_div_cancel₀ _ (show (2:ℂ) ≠ 0 by norm_num)]
    exact ((shell_summable A hu j s).hasSum.add hg).congr_fun (shell_restore A hu hj s)
  have hs' := raw_summable A hu j s hs
  have ht : HasSum (fun p : Points × ℕ => rawTerm A hu j s p.2 p.1)
      (2*continuation A hu j s) := by
    apply hs'.prod_symm.hasSum_iff.mpr
    rw [hs'.prod_symm.tsum_prod]
    exact hs'.tsum_comm.trans hi.tsum_eq
  exact ht.prod_fiberwise (raw_fiber A hu j s)


end TruthMines.Results.SubWeyl
