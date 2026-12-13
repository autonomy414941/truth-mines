module

public import TruthMines.SlicingSharpness.Pile

/-!
# Uniform weak moment bounds and the total sliced cost
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m N i : ℕ} [NeZero d] {q t : ℝ}

private lemma account (d m : ℕ) [NeZero d] (hq : 1 < q) (hi : i < N) (b : Bool)
    (ht : 0 < t) :
    mass q i * (component d m q N i b).real {x | t ≤ ‖x‖} ≤
      min (residue q i) (extent (2*m)^q/t^q) -
        min (residue q (i+1)) (extent (2*m)^q/t^q) := by
  have hw := mass_pos hq i
  have hl : residue q (i+1) ≤ residue q i := by rw [mass_eq] at hw; linarith
  by_cases hh : t ≤ extent (2*m) * radius i
  · have hr := radius_pos' i
    have hc := extent_pos (2*m)
    have h : residue q i ≤ extent (2*m)^q/t^q := by
      rw [residue,Real.rpow_neg hr.le,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
        one_mul,← Real.mul_rpow hc.le hr.le]
      exact Real.rpow_le_rpow ht.le hh (by linarith)
    rw [min_eq_left h,min_eq_left (hl.trans h),← mass_eq]
    exact mul_le_of_le_one_right hw.le measureReal_le_one
  have h0 : (component d m q N i b) {x | t ≤ ‖x‖} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp (component_inside d m hq hi b))
    exact fun hb => hh (le_trans hx hb)
  rw [Measure.real_def,h0,ENNReal.toReal_zero,mul_zero]
  exact sub_nonneg.mpr (min_le_min hl le_rfl)

theorem pile_tails (d m : ℕ) [NeZero d] (hq : 1 < q) (N : ℕ) (b : Bool) :
    Tails (pile d m q N b) q (extent (2*m)^q) := by
  intro t ht
  rw [pile_real m N hq b _ (by simpa using ht.not_ge),← le_div_iff₀' (by positivity)]
  let F (i : ℕ) := min (residue q i) (extent (2*m)^q/t^q)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (F i - F (i+1)) :=
      Finset.sum_le_sum fun i hi => account d m hq (Finset.mem_range.mp hi) b ht
    _ = _ := Finset.sum_range_sub' F N
    _ ≤ _ := (sub_le_self _ (le_min (residue_pos ..).le
      (div_nonneg (Real.rpow_nonneg (extent_pos _).le _) (by positivity)))).trans (min_le_right ..)

variable (V : Submodule ℝ (Space d))

lemma pile_direction (m N : ℕ) (hq : 1 < q) (g : Orth d) :
    direction (pile d m q N true) (pile d m q N false) V g ≤
      ∑ i ∈ Finset.range N, mass q i *
        direction (component d m q N i true) (component d m q N i false) V g := by
  refine ciSup_le fun p => ?_
  have hc : Continuous (fun x => p.f (project V g x)) := by fun_prop
  rw [mean,mean,pile_integral m N hq true hc,pile_integral m N hq false hc,
    add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_sub]
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (le_ciSup (pair_bdd V
    (component_inside d m hq hi' true).first (component_inside d m hq hi' false).first g) p)
    (mass_pos hq i).le

theorem pile_average (hm : 0 < m) (hv : Module.finrank ℝ V = m) (hq : 1 < q) (N : ℕ) :
    average (pile d m q N true) (pile d m q N false) V ≤
      bandCost V m * share q * (N:ℝ) * level m q N := by
  have hμ := pile_prob d m hq N true
  have hν := pile_prob d m hq N false
  let D (i : ℕ) := direction (component d m q N i true) (component d m q N i false) V
  have hi (i : ℕ) (hi : i ∈ Finset.range N) :
      Integrable (fun g => mass q i * D i g) (orthHaar d) :=
    (direction_int V (component_inside d m hq (Finset.mem_range.mp hi) true).first
      (component_inside d m hq (Finset.mem_range.mp hi) false).first).const_mul _
  have ha := direction_int V (pile_inside d m hq N true).first (pile_inside d m hq N false).first
  refine (integral_mono ha (integrable_finsetSum _ hi) (pile_direction V m N hq)).trans ?_
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ _i ∈ Finset.range N, bandCost V m * (share q * level m q N) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_const_mul,← balance_slice m q N i,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (band_average V hm hv (radius_pos' _) (spacing_pos ..))
        (mass_pos hq _).le
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end TruthMines.SlicingSharpness
