module

public import TruthMines.Results.CramerWold.Weights

/-!
# Charge all dyadic tail terms to one moment
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {B q : ℝ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]

def charge (q B : ℝ) (i : ℕ) (x : Space d) :=
  {y : Space d | radius B i ≤ ‖y‖}.indicator (fun _ => (radius B i)^q) x

lemma charge_int (μ : Measure (Space d)) [IsProbabilityMeasure μ] (q B : ℝ) (i : ℕ) :
    Integrable (charge q B i) μ := (integrable_const _).indicator
  (measurableSet_le measurable_const (by fun_prop))

lemma charge_eq (μ : Measure (Space d)) [IsProbabilityMeasure μ] (q B : ℝ) (i : ℕ) :
    (∫ x, charge q B i x ∂μ) = (radius B i)^q * massBeyond μ (radius B i) := by
  unfold charge
  rw [integral_indicator_const _ (measurableSet_le measurable_const
    (measurable_id'.norm)),smul_eq_mul,mul_comm]
  rfl

lemma charge_le (hB : 0 < B) (hq : 1 < q) (i : ℕ) :
    B^q * shellMass μ B (dilation q) i ≤ ∫ x, charge q B i x ∂μ := by
  rw [charge_eq,radius_power hB,← dilation_scale,shellMass,← mul_assoc]
  have hn := mass_nonneg μ (radius B i)
  gcongr
  exact dilation_ge hq i
  decide

private lemma geo (hB : 0 < B) (hq : 1 ≤ q) (i : ℕ) :
    (∑ j ∈ Finset.range (i+1), (radius B j)^q) ≤ 2*(radius B i)^q := by
  have ha : 2 ≤ (2:ℝ)^q := (Real.rpow_one 2).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq)
  simp_rw [radius_power hB]
  rw [← Finset.mul_sum,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [geom_sum_eq (by linarith : (2:ℝ)^q ≠ 1),div_le_iff₀ (by linarith),pow_succ]
  nlinarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ (2:ℝ)^q) i) (sub_nonneg.mpr ha)]

lemma charge_pointwise (hB : 0 < B) (hq : 1 ≤ q) (x : Space d) (N : ℕ) :
    (∑ i ∈ Finset.range N, charge q B i x) ≤ 2 * ‖x‖^q := by
  induction N with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; positivity
  | succ N ih =>
    by_cases h : radius B N ≤ ‖x‖
    · refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((geo hB hq N).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_pos hB _).le h
          (by linarith : 0 ≤ q)) (by norm_num)))
      exact indicator_le_self' (fun y _ => (Real.rpow_nonneg (radius_pos hB i).le q)) x
    rw [Finset.sum_range_succ,charge,
      indicator_of_notMem (show x ∉ {y : Space d | radius B N ≤ ‖y‖} from h),add_zero]
    exact ih

theorem moment_total (hB : 0 < B) (hq : 1 < q)
    (hi : Integrable (fun x : Space d => ‖x‖^q) μ) (hm : ∫ x, ‖x‖^q ∂μ ≤ B^q) (N : ℕ) :
    (∑ i ∈ Finset.range N, shellMass μ B (dilation q) i) ≤ 2 := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hB q)
  rw [Finset.mul_sum,mul_comm (B^q)]
  refine (Finset.sum_le_sum fun i _ => charge_le hB hq i).trans ?_
  rw [← integral_finsetSum _ (fun i _ => charge_int μ q B i)]
  refine (integral_mono (integrable_finsetSum _ fun i _ => charge_int μ q B i)
    (hi.const_mul 2) (fun x => charge_pointwise hB hq.le x N)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

end TruthMines.CramerWold
