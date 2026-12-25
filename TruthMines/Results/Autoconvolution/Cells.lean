module

public import TruthMines.Results.Autoconvolution.Smoothing

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

open Finset (range sum_range_succ)

def cell (d : ℝ) (i : ℕ) := Ioc ((i:ℝ)*d) ((i:ℝ)*d+d)

lemma cell_meas (d : ℝ) (i : ℕ) : MeasurableSet (cell d i) := measurableSet_Ioc

lemma cell_size (hd : 0 < d) (i : ℕ) : volume.real (cell d i) = d := by
  rw [cell, Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hd.le]

lemma cell_pos {i : ℕ} (hd : 0 < d) (hx : x ∈ cell d i) : 0 < x :=
  lt_of_le_of_lt (by positivity) hx.1

lemma cell_unique {i j : ℕ} (hd : 0 < d) (hi : x ∈ cell d i) (hj : x ∈ cell d j) :
    i = j := by
  have cmp (a b : ℕ) (ha : x ∈ cell d a) (hb : x ∈ cell d b) : b ≤ a := by
    by_contra! h
    have hl : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right hl hd.le, ha.2, hb.1]
  exact le_antisymm (cmp j i hj hi) (cmp i j hi hj)

private lemma grid_integral (hf : Integrable f) (hd : 0 < d) (n : ℕ) :
    ∑ i ∈ range n, (∫ x in cell d i, f x) = ∫ x in Ioc 0 ((n:ℝ)*d), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, cell, ← setIntegral_union _ measurableSet_Ioc hf.integrableOn
      hf.integrableOn, Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith),
      Nat.cast_succ, add_mul, one_mul]
    exact Ioc_disjoint_Ioc.mpr ((min_le_left ..).trans (le_max_right ..))

private lemma half_mass (hf : Prob f 1) (he : Function.Even f) :
    (∫ x in Ioc 0 1, f x) = 1/2 := by
  have ha : (∫ x in Ioc (-1) 0, f x) = ∫ x in Ioc 0 1, f x := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc.symm, ← integral_indicator measurableSet_Ico,
      ← integral_indicator measurableSet_Ioc, ← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with x
    simp [indicator, he x, and_comm]
  have hb : (∫ x in Ioc (-1) 0, f x) + (∫ x in Ioc 0 1, f x) = 1 := by
    have hs : Disjoint (Ioc (-1:ℝ) 0) (Ioc 0 1) := Ioc_disjoint_Ioc.mpr (by norm_num)
    rw [← setIntegral_union hs measurableSet_Ioc hf.int.integrableOn hf.int.integrableOn,
      Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-1) 1) (fun t ht =>
        hf.supp t (lt_of_not_ge (mt abs_le.mp ht))), hf.mass]
  linarith only [ha, hb]

/-- At every point in a cell, the smoothed function sees the whole cell. -/
lemma see_cell (hf : Prob f 1) (hd : 0 < d) {i : ℕ} (hx : x ∈ cell d i) :
    (∫ t in cell d i, f t) / (4*d) ≤ conv f (box d) x / 2 := by
  have ha : (∫ t in cell d i, f t) * (2*d)⁻¹ ≤ conv f (box d) x := by
    rw [← integral_indicator (cell_meas d i), ← integral_mul_const]
    apply integral_mono ((hf.int.indicator (cell_meas d i)).mul_const _) (hf.pair (box_prob hd).toGood _)
    intro t
    change (cell d i).indicator f t * (2*d)⁻¹ ≤ f t * box d (x-t)
    by_cases ht : t ∈ cell d i
    · have hlt : |x-t| ≤ d := abs_le.mpr
        ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩
      rw [indicator_of_mem ht, box_val, ite_eq_left hlt]
    rw [indicator_of_notMem ht, zero_mul]
    exact mul_nonneg (hf.nn _) ((box_prob hd).nn _)
  rw [show (∫ t in cell d i, f t)/(4*d) = (∫ t in cell d i, f t)*(2*d)⁻¹/2 by field_simp; ring]
  exact div_le_div_of_nonneg_right ha (by norm_num)

/-- A cap on each amplitude limits concentrations in the error terms. -/
def amp (f : ℝ → ℝ) (d M : ℝ) (i : ℕ) :=
  min ((∫ t in cell d i, f t)/(4*d)) (4*M)

lemma amp_nn (hf : Prob f 1) (hd : 0 < d) (hM : 0 < M) (i : ℕ) : 0 ≤ amp f d M i :=
  le_min (div_nonneg (integral_nonneg hf.nn) (by positivity)) (by positivity)

private lemma cell_loss (hf : Prob f 1) (hd : 0 < d) (hM : 0 < M) (i : ℕ) :
    4*M*((∫ t in cell d i, f t)-4*d*amp f d M i) ≤
      ∫ t in cell d i, conv f (box d) t ^ 2 := by
  let a := (∫ t in cell d i, f t)/(4*d)
  have he : 4*M*((∫ t in cell d i, f t)-4*d*amp f d M i) =
      ∫ _t in cell d i, 16*M*(a-amp f d M i) := by
    rw [setIntegral_const, cell_size hd, smul_eq_mul]
    unfold a
    field_simp
    ring
  rw [he]
  refine setIntegral_mono_on (integrableOn_const (by simp [cell, Real.volume_Ioc]))
    (hf.convolve (box_prob hd)).sq.int.integrableOn (cell_meas d i) ?_
  intro t ht
  change 16*M*(a - min a (4*M)) ≤ conv f (box d) t ^ 2
  rcases le_total a (4*M) with ha|ha
  · rw [min_eq_left ha, sub_self, mul_zero]; exact sq_nonneg _
  rw [min_eq_right ha]
  have hu : a ≤ conv f (box d) t / 2 := see_cell hf hd ht
  linarith only [mul_le_mul_of_nonneg_left hu hM.le, sq_nonneg (conv f (box d) t - 4*M), sq_nonneg M]

/-- Capping still leaves enough total squared mass for the negative variation
to beat the support cost. -/
lemma amp_sq {n : ℕ} (hf : Prob f 1) (he : Function.Even f) (hd : 0 < d)
    (hn : (n:ℝ)*d = 1) (hM : 0 < M) (hM' : (∫ t, conv f (box d) t ^ 2) = M) :
    d/256 ≤ ∑ i ∈ range n, (d * amp f d M i)^2 := by
  have hc := Finset.sum_le_sum (s := range n) (fun i _ => cell_loss hf hd hM i)
  have ih := (hf.convolve (box_prob hd)).sq.int
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, grid_integral hf.int hd n,
    grid_integral ih hd n, hn, half_mass hf he] at hc
  have hi : (∫ t in Ioc 0 1, conv f (box d) t ^ 2) ≤ M :=
    (setIntegral_le_integral ih (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).trans_eq hM'
  have hu : 1/16 ≤ d * ∑ i ∈ range n, amp f d M i := by
    apply le_of_mul_le_mul_left _ hM
    linarith only [hc, hi]
  have hv := Finset.sum_le_sum (s := range n) (fun i _ =>
    show d*(d*amp f d M i) ≤ 8*(d*amp f d M i)^2 + d^2/32 by
      linarith only [sq_nonneg (16*(d*amp f d M i)-d)])
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hv
  linarith only [hv, mul_le_mul_of_nonneg_left hu hd.le, congrArg (fun z => z*d) hn]

end TruthMines.Results.Autoconvolution
