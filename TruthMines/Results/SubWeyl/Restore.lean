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

open Ray

variable (c : Ray.Coeff) {u : ℝ} (hu : 1 < u) {j : ℤ} (hj : j ≠ 0) (s : ℂ)

def correctionTerm (j : ℤ) :=
  c.avg * (correction hu j s / ((2*fieldAngle.d : ℝ) : ℂ))

def rawWeighted (j : ℤ) (n : ℕ) (z : Points) := c.val z * rawTerm fieldAngle hu j s n z

def bandWeighted (j : ℤ) (z : Points) := c.val z * withBand fieldAngle hu j s z

include hj in
theorem shell_restore (n : ℕ) :
    (∑' z, rawWeighted c hu s j n z) =
      shellSum c hu j s n + (ratio u j s)^n *
        ((1-ratio u j s) * correctionTerm c hu s j) := by
  have hp := zero_lt_one.trans hu
  have hr : (ratio u j s)^n = (u^n:ℝ)*absPower (second u j s) (u^n) := by
    rw [ratio,← absPower_pow,shift_one _ (pow_pos hp n)]
  have hc := cancel_geometric hu hj s
  unfold mellinInt at hc
  unfold rawWeighted rawTerm shellSum excess weighted removed mean correctionTerm
  simp_rw [mul_left_comm (c.val _) (absPower _ _),tsum_mul_left,frame_volume hu,hr]
  rw [← hc]
  ring

include hj in
theorem sum_rows (hs : 1 < s.re) :
    HasSum (fun n => ∑' z, rawWeighted c hu s j n z) (2*continuation c hu j s) := by
  have hr : ‖ratio u j s‖ < 1 := by
    rw [ratio_norm hu]
    exact Real.rpow_lt_one_of_one_lt_of_neg hu (sub_neg.mpr hs)
  have hn : 1-ratio u j s ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h,norm_one] at hr
    exact lt_irrefl _ hr)
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_right
    ((1-ratio u j s) * correctionTerm c hu s j)
  rw [inv_mul_cancel_left₀ hn] at hg
  rw [continuation,mul_div_cancel₀ _ (show (2:ℂ) ≠ 0 by norm_num)]
  exact ((shell_summable c hu j s).hasSum.add hg).congr_fun (shell_restore c hu hj s)

theorem double_sum (j : ℤ) (hs : 1 < s.re) :
    Summable (Function.uncurry (rawWeighted c hu s j)) := by
  apply summable_scale (raw_summable fieldAngle hu j s hs)
    (g := fun p : ℕ × Points => c.val p.2) (√(Q c.modl))
  exact fun _ => c.point_bound _

theorem sum_column (j : ℤ) (z : Points) :
    HasSum (fun n => rawWeighted c hu s j n z) (bandWeighted c hu s j z) :=
  (raw_fiber fieldAngle hu j s z).mul_left (c.val z)

include hj in
theorem band_series (hs : 1 < s.re) :
    HasSum (bandWeighted c hu s j) (2*continuation c hu j s) := by
  have hi := sum_rows c hu hj s hs
  have hs' := double_sum c hu s j hs
  have ht : HasSum (fun p : Points × ℕ => rawWeighted c hu s j p.2 p.1)
      (2*continuation c hu j s) := by
    apply hs'.prod_symm.hasSum_iff.mpr
    rw [hs'.prod_symm.tsum_prod]
    exact hs'.tsum_comm.trans hi.tsum_eq
  exact ht.prod_fiberwise (sum_column c hu s j)

end TruthMines.Results.SubWeyl
