module

public import TruthMines.Results.HadwigerNelson.RowCost

/-!
# Saving angular mass across a row

At each height choose a cut `r` and count the first choice to its left,
the second to its right. We keep the saving from using the joint test.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.Results.HadwigerNelson

def saved (S : Finset ℝ) (w t r : ℝ) : ℝ :=
  ∫ x in w - 1..r, saving S w t r x

theorem ii_saving (S : Finset ℝ) (w t r a b : ℝ) :
    IntervalIntegrable (saving S w t r) volume a b :=
  ((Continuous.intervalIntegrable (continuous_price w t) a b).const_mul
    (S.card : ℝ)).sub (ii_cost S w t r a b)

theorem ii_slice (S : Finset ℝ) (w t r a b : ℝ) :
    IntervalIntegrable (fun u => saving S w t r (r - u)) volume a b := by
  simpa only [sub_sub_cancel] using (ii_saving S w t r (r - a) (r - b)).comp_sub_left r

theorem saved_eq (S : Finset ℝ) (w t r : ℝ) :
    saved S w t r = S.card * (∫ x in w - 1..r, price w t x) -
      ∫ x in w - 1..r, cost S w t r x := by
  unfold saved saving
  rw [intervalIntegral.integral_sub
    (((continuous_price w t).intervalIntegrable _ _).const_mul _) (ii_cost S w t r _ _),
    intervalIntegral.integral_const_mul]

theorem row_estimate (W : Wave) (S : Finset ℝ) {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 3 / 8) :
    W.row S t + saved S W.w t (W.r t) + saved S W.w (3/4-t) (W.w-W.r t) ≤
      S.card * baseline W.w t (W.r t) := by
  rw [Wave.row, W.ledger_eq S (show t ∈ Icc (0:ℝ) (1/2) from ⟨by linarith, by linarith⟩),
    W.ledger_eq S (show 3/4-t ∈ Icc (0:ℝ) (1/2) from ⟨by linarith, by linarith⟩),
    W.other ht (by linarith), saved_eq, saved_eq]
  have hc := W.cut t ⟨ht, ht'⟩
  linarith [mul_le_mul_of_nonneg_left (integral_prices ht ht' hc) (Nat.cast_nonneg (α := ℝ) S.card)]

theorem saved_slice (S : Finset ℝ) {w t r b : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hc : 867 / 1000 ≤ w - r) (hb : 0 ≤ b) (hr : w - 1 ≤ r - b) :
    (∫ u in (0 : ℝ)..b, saving S w t r (r - u)) ≤ saved S w t r := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  unfold saved
  refine intervalIntegral.integral_mono_interval hr (by linarith) le_rfl ?_ (ii_saving S w t r _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact saving_nonneg S r ht ht' (by linarith [hx.2] : 867 / 1000 ≤ w - x)

end TruthMines.Results.HadwigerNelson
