module

public import TruthMines.WeakSlicing.RadialLaw
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cancellation in the extra variable

The difference of the two square-root kernels has total variation at most
four times the square root of the step. The estimate is independent of the support.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar

open Finset

private lemma even_reduce (F : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t, L^2 < t → F t = 0) :
    (∫ x : ℝ, F (x^2)) = 2 * ∫ x in (0:ℝ)..L, F (x^2) := by
  have he := integral_comp_abs (f := fun x => F (x^2))
  simp only [sq_abs] at he
  rw [he, intervalIntegral.integral_of_le hL,
    ← Measure.restrict_restrict_of_subset (μ := (volume : Measure ℝ))
      (show Ioc (0:ℝ) L ⊆ Ioi 0 from fun _ hz => hz.1)]
  refine congrArg _ (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  intro hx'
  have e := lt_of_not_ge (fun u => hx' ⟨hx,u⟩)
  exact h _ (by nlinarith)

private lemma jacobian_error {h L M : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hM : 0 ≤ M) {F : ℝ → ℝ} (hf : Continuous F) (hb : ∀ t, 0 ≤ t → |F t| ≤ M) :
    |(∫ x in (0:ℝ)..L, F (h+x^2)) -
     (∫ x in √h..√(h+L^2), F (x^2))| ≤ M * √h := by
  let v (x : ℝ) := √(h+x^2)
  let w (x : ℝ) := x / v x
  have vp (x : ℝ) : 0 < v x := by unfold v; positivity
  have wc : Continuous w := continuous_id.div (by unfold v; fun_prop) fun x => (vp x).ne'
  have v0 : v 0 = √h := by simp [v]
  have vw (x : ℝ) : HasDerivAt v (w x) x := by
    have e := (((hasDerivAt_id' x).fun_pow 2).const_add h).sqrt
      (by positivity)
    convert e using 1
    unfold w v
    push_cast
    ring
  have e := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := L)
    (g := fun x => F (x^2)) (fun x _ => vw x) wc.continuousOn (by fun_prop)
  have f (x : ℝ) : (v x)^2 = h+x^2 := sq_sqrt (by positivity)
  simp only [Function.comp_apply,f,v0] at e
  have fc : Continuous (fun x : ℝ => F (h+x^2)) := by fun_prop
  have vl (x : ℝ) : x ≤ v x := Real.le_sqrt_of_sq_le (by linarith)
  change |(∫ x in (0:ℝ)..L, F (h+x^2)) - (∫ x in √h..v L, F (x^2))| ≤ _
  rw [← e, ← intervalIntegral.integral_sub (fc.intervalIntegrable ..)
    ((fc.fun_mul wc).intervalIntegrable ..)]
  refine (intervalIntegral.abs_integral_le_integral_abs hL).trans ?_
  have h1 := (continuous_const (y := (1:ℝ))).sub wc
  refine (intervalIntegral.integral_mono_on hL
    ((fc.fun_sub (fc.fun_mul wc)).abs.intervalIntegrable ..)
    ((continuous_const.fun_mul h1).intervalIntegrable ..) (g := fun x => M * (1-w x)) ?_).trans ?_
  · intro x _
    have hw : w x ≤ 1 := (div_le_iff₀ (vp _)).mpr (by simpa using vl x)
    rw [← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw)]
    exact mul_le_mul_of_nonneg_right (hb _ (by positivity)) (sub_nonneg.mpr hw)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hasDerivAt_id' x).fun_sub (vw x)) (h1.intervalIntegrable ..), v0]
  exact mul_le_mul_of_nonneg_left (by linarith [vl L]) hM

lemma abel_bound {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    {F : ℝ → ℝ} (hf : Continuous F) (hb : ∀ t, 0 ≤ t → |F t| ≤ M)
    {B : ℝ} (hB : ∀ t, B < t → F t = 0) :
    |(∫ x : ℝ, F (x^2)) - (∫ x : ℝ, F (h+x^2))| ≤ 4 * √h * M := by
  let L := √(max 0 B)
  have hl : 0 ≤ L := sqrt_nonneg _
  have hs : B ≤ L^2 := by rw [show L = _ from rfl, sq_sqrt (le_max_left ..)]; exact le_max_right ..
  rw [even_reduce F (sqrt_nonneg (h+L^2)) (fun t ht => hB t (by
        rw [sq_sqrt (by positivity)] at ht; linarith)),
    even_reduce (fun u => F (h+u)) hl (fun u hu => hB _ (by linarith))]
  have c : Continuous (fun x : ℝ => F (x^2)) := by fun_prop
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c.intervalIntegrable (0:ℝ) (√h)) (c.intervalIntegrable _ (√(h+L^2)))
  have a : |∫ x in (0:ℝ)..√h, F (x^2)| ≤ M * √h := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg (sqrt_nonneg h)] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := √h) (f := fun x => F (x^2))
        (fun x _ => by rw [Real.norm_eq_abs]; exact hb _ (sq_nonneg _))
  have b := jacobian_error hh hl hM hf hb
  rw [abs_le] at a b ⊢
  constructor <;> linarith

theorem abel_sum (n : ℕ) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    {F : ℝ → ℝ} (hf : Continuous F) (hb : ∀ t, 0 ≤ t → |F t| ≤ M)
    {B : ℝ} (hB : ∀ t, B < t → F t = 0) :
    |∑ i ∈ range (n+1+1), signBin (n+1) i * ∫ a : ℝ, F (i*h+a^2)| ≤
      2^n * (4 * √h * M) := by
  let G (t : ℝ) := ∫ a : ℝ, F (t+a^2)
  have he (i : ℕ) : |G (i*h) - G (h+i*h)| ≤ 4 * √h * M := by
    have e := abel_bound hh hM (F := fun u => F (i*h+u)) (by fun_prop)
      (fun t ht => hb _ (by positivity)) (B := B) (fun u hu => hB _
        (hu.trans_le (le_add_of_nonneg_left (by positivity))))
    simpa only [add_assoc,add_left_comm,add_comm,G] using e
  have e := changeSum_step n h G 0
  rw [changeSum_eq,changeSum_eq,changeSum_eq] at e
  simp only [zero_add,← Finset.sum_sub_distrib,← mul_sub] at e
  refine e ▸ ?_
  rw [← signBin_mass n,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _))

end TruthMines.WeakSlicing
