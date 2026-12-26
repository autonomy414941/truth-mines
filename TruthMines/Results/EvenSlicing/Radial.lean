module

public import TruthMines.Results.EvenSlicing.Differences
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Even-dimensional fibers and the square of the radius
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open Finset

section
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def unitVolume := (volume : Measure V).real (ball 0 1)

lemma unitVolume_pos : 0 < unitVolume V :=
  ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1)).ne'
    measure_ball_lt_top.ne

lemma ball_real (x : V) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ Module.finrank ℝ V * unitVolume V := by
  rw [Measure.real_def, Measure.addHaar_ball_of_pos _ x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

private lemma substitution (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    {B t : ℝ} (ht : t ≤ B) (hB : ∀ s, B < s → f s = 0) :
    2 * (∫ y in Ioi (0 : ℝ), y^(2*(n+1)-1) * f (t + y^2)) =
      ∫ u in t..B, (u-t)^n * f u := by
  let b := √(B-t)
  have hb : 0 ≤ b := sqrt_nonneg _
  have hb' : t + b^2 = B := by rw [show b = √(B-t) from rfl, sq_sqrt (by linarith)]; ring
  have he : (∫ y in (0:ℝ)..b, y^(2*(n+1)-1) * f (t + y^2)) =
      ∫ y in Ioi (0:ℝ), y^(2*(n+1)-1) * f (t + y^2) := by
    rw [intervalIntegral.integral_of_le hb,
      ← Measure.restrict_restrict_of_subset (μ := (volume : Measure ℝ))
        (show Ioc (0:ℝ) b ⊆ Ioi 0 from fun _ hz => hz.1)]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro hy'
    have hby := lt_of_not_ge (fun e => hy' ⟨hy,e⟩)
    rw [hB _ (by nlinarith), mul_zero]
  have sub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := b)
    (f := fun y => t + y^2) (f' := fun y => 2*y) (g := fun u => (u-t)^n * f u)
    (fun x _ => by simpa using ((hasDerivAt_id' x).fun_pow 2).const_add t)
    (by fun_prop) (by fun_prop)
  rw [hb', zero_pow (by decide : 2 ≠ 0), add_zero] at sub
  rw [← he, ← intervalIntegral.integral_const_mul, ← sub]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Function.comp_apply, add_sub_cancel_left,
    show 2*(n+1)-1 = 2*n+1 by omega, pow_succ]
  ring

lemma radial_primitive {j : ℕ} (hj : 0 < j) (hv : Module.finrank ℝ V = 2*j)
    {f : ℝ → ℝ} (hf : Continuous f) {B t : ℝ}
    (ht : t ≤ B) (hB : ∀ s, B < s → f s = 0) :
    (∫ z : V, f (t + ‖z‖^2)) =
      unitVolume V * (j.factorial : ℝ) * (primitive B)^[j] f t := by
  have : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have eq := substitution n hf ht hB
  rw [primitive_formula hf] at eq
  rw [integral_fun_norm_addHaar (volume : Measure V) (fun y => f (t+y^2)), hv]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_succ, Nat.cast_mul,
    Nat.factorial_succ]
  rw [← unitVolume]
  linear_combination ((↑n+1:ℝ) * unitVolume V) * eq

/-- After averaging the directions, the signed combination of integrals over parallel
fibers collapses to a positive multiple of a value inside the indicated small interval. -/
theorem radial_mean {j : ℕ} (hj : 0 < j) (hv : Module.finrank ℝ V = 2*j)
    {f : ℝ → ℝ} (hf : Continuous f) {B h : ℝ} (hh : 0 ≤ h)
    (ht : j*h ≤ B) (hB : ∀ s, B < s → f s = 0) :
    ∃ c ∈ Icc 0 (j*h),
      (∑ i ∈ range (j+1), signBin j i * ∫ z : V, f (i*h + ‖z‖^2)) =
        unitVolume V * (j.factorial : ℝ) * h^j * f c := by
  obtain ⟨c, hc, e⟩ := primitive_mean hf B j hh 0
  rw [zero_add] at hc
  rw [changeSum_eq] at e
  simp only [zero_add] at e
  refine ⟨c,hc,?_⟩
  rw [mul_assoc (_ * _) (h^j), ← e, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : (i:ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [radial_primitive V hj hv hf ((mul_le_mul_of_nonneg_right hi' hh).trans ht) hB]
  ring

end

end TruthMines.EvenSlicing
