module

public import TruthMines.Results.SpherePackingArc.Unrestricted

public section

open Filter Real MeasureTheory SpherePackingPW

namespace SpherePackingArc

/-- The strict unrestricted rate in the usual base-two convention. -/
theorem strict_exponent :
    Real.logb 2 (2 * Real.pi / Real.exp 1) / 2 <
    liminf (fun n : ℕ => -Real.logb 2
      (sSup {d : ℝ | ∃ (r : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))),
        (0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ ‖x-y‖) ∧
        d = limsup (fun R : ℝ =>
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
            ⋃ x ∈ X, Metric.ball x (r/2)) /
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) atTop})
      / (n : ℝ)) atTop := by
  change Real.logb 2 (2 * Real.pi / Real.exp 1) / 2 <
    liminf (fun n : ℕ => -Real.logb 2 (DeltaPacking n) / (n : ℝ)) atTop
  let a (n : ℕ) := DeltaPacking n ^ (2 / (n : ℝ))
  have pos {n : ℕ} (hn : 1 ≤ n) : 0 < DeltaPacking n :=
    lt_of_lt_of_le (by positivity) (deltaPacking_ge_inv_three_pow hn)
  have upper : IsBoundedUnder (· ≤ ·) atTop a := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_one (pos hn).le (deltaPacking_le_one n) (by positivity)
  obtain ⟨R,hR,hR'⟩ := exists_between
    (show limsup a atTop < Real.exp 1 / (2 * Real.pi) from unrestricted)
  have small := eventually_lt_of_limsup_lt hR upper
  have hr : 0 < R := by
    obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop 1).and small).exists
    exact lt_trans (Real.rpow_pos_of_pos (pos hn) _) h
  apply lt_of_lt_of_le (b := -Real.logb 2 R / 2)
  · have hlog : Real.logb 2 R < Real.logb 2 (Real.exp 1 / (2 * Real.pi)) :=
      div_lt_div_of_pos_right (Real.log_lt_log hr hR') (Real.log_pos one_lt_two)
    rw [← inv_div, Real.logb_inv] at hlog
    linarith
  have cob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => -Real.logb 2 (DeltaPacking n) / (n : ℝ)) := by
    refine isCoboundedUnder_le_of_eventually_le (α := ℝᵒᵈ)
      atTop (x := (Real.logb 2 3 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    change -Real.logb 2 (DeltaPacking n) / (n : ℝ) ≤ Real.logb 2 3
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (deltaPacking_ge_inv_three_pow hn)
    rw [Real.logb_pow, one_div, Real.logb_inv] at h
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).2
    linarith
  refine le_liminf_of_le cob ?_
  filter_upwards [eventually_ge_atTop 1, small] with n hn h
  have hlog := Real.logb_le_logb_of_le one_lt_two
    (Real.rpow_pos_of_pos (pos hn) _) h.le
  rw [Real.logb_rpow_eq_mul_logb_of_pos (pos hn)] at hlog
  have hmul : (2 / (n : ℝ)) * Real.logb 2 (DeltaPacking n) =
      -(2 * (-Real.logb 2 (DeltaPacking n) / n)) := by ring
  rw [hmul] at hlog
  linarith

end SpherePackingArc
