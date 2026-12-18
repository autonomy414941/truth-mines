import TruthMines.HigherMahlerMeasure.OuterDilogBound
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Circle Fourier–Parseval Variance Identity and Jensen Power Bounds for Higher Mahler Measures

This module establishes:
1. `IntervalIntegrable` of `θ ↦ (Real.log ‖p.eval (circleMap 0 1 θ)‖) ^ k` on `[0, 2π]` for every
   complex polynomial `p : ℂ[X]` and every `k : ℕ`, together with the Jensen power bound
   `(higherMahlerMeasure 2 p) ^ h ≤ higherMahlerMeasure (2 * h) p` for all `1 ≤ h`.
2. The unit-disk Blaschke root reflection `diskRoot α` (`α` if `‖α‖ ≤ 1`, `(conj α)⁻¹` if
   `1 < ‖α‖`) and the exact circle Fourier coefficient formula
   `fourierCoeffOn (0 < 2π) (log ‖e^{iθ} - α‖) (n + 1) = - (conj (diskRoot α))^{n+1} / (2(n + 1))`
   for every `α ∈ ℂ` (including unit-circle roots `‖α‖ = 1`).
3. The exact Parseval–Blaschke variance decomposition
   `higherMahlerMeasure 2 p = p.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy d (diskRoot ∘ α)`
   for every factored polynomial `p = C a * ∏ j : Fin d, (X - C (α j))` (`a ≠ 0`), and hence for
   every nonzero complex polynomial `p : ℂ[X]`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Finset Filter MeasureTheory
open scoped Topology

/-! ## `L^k` integrability on the unit circle and Jensen's inequality for even moments -/

lemma abs_log_pow_le_one_add_rpow (k : ℕ) {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) :
    |Real.log u| ^ k ≤ 1 + (2 * (k : ℝ)) ^ k * u ^ (-(1 / 2 : ℝ)) := by
  have hrpow_nonneg : 0 ≤ (2 * (k : ℝ)) ^ k * u ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hu0.le _)
  rcases le_or_gt 1 u with hu1 | hu_lt1
  · have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hlog_le1 : Real.log u ≤ 1 := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
    rw [abs_of_nonneg hlog_nonneg]
    have hpow1 : (Real.log u) ^ k ≤ 1 := pow_le_one₀ hlog_nonneg hlog_le1
    linarith
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp; positivity
    · have hlog_neg : Real.log u < 0 := Real.log_neg hu0 hu_lt1
      rw [abs_of_neg hlog_neg]
      have hk_r : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      let x : ℝ := (-Real.log u) / (2 * (k : ℝ))
      have hx_le : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hmul : -Real.log u ≤ (2 * (k : ℝ)) * Real.exp x := by
        have : -Real.log u = (2 * (k : ℝ)) * x := by
          dsimp [x]; field_simp [hk_r.ne']
        rw [this]
        exact mul_le_mul_of_nonneg_left hx_le hk_r.le
      have hpow : (-Real.log u) ^ k ≤ ((2 * (k : ℝ)) * Real.exp x) ^ k :=
        pow_le_pow_left₀ (by linarith) hmul k
      rw [mul_pow, ← Real.exp_nat_mul] at hpow
      have hexp_eq : Real.exp ((k : ℕ) * x) = u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_def_of_pos hu0]
        congr 1
        dsimp [x]
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk_ne]
      rw [hexp_eq] at hpow
      linarith

lemma norm_circleMap_sub_one_sq (x : ℝ) :
    ‖circleMap 0 1 x - 1‖ ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  calc
    Complex.normSq (circleMap 0 1 x - 1)
      = (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x := by
          simp [circleMap, Complex.normSq_apply]
    _ = Real.sin x ^ 2 + Real.cos x ^ 2 + 1 - 2 * Real.cos x := by ring
    _ = 2 - 2 * Real.cos (2 * (x / 2)) := by
          have hcos : Real.cos x = Real.cos (2 * (x / 2)) := by congr 1; ring
          rw [Real.sin_sq_add_cos_sq, ← hcos]
          ring
    _ = 4 - 4 * Real.cos (x / 2) ^ 2 := by rw [Real.cos_two_mul]; ring
    _ = 4 * Real.sin (x / 2) ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq (x / 2)
          linarith

lemma norm_circleMap_sub_one (x : ℝ) :
    ‖circleMap 0 1 x - 1‖ = 2 * |Real.sin (x / 2)| := by
  have hsq : ‖circleMap 0 1 x - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    rw [norm_circleMap_sub_one_sq, mul_pow, sq_abs]
    ring
  have h0 : 0 ≤ ‖circleMap 0 1 x - 1‖ := norm_nonneg _
  have h1 : 0 ≤ 2 * |Real.sin (x / 2)| := by positivity
  nlinarith [sq_abs (Real.sin (x / 2))]

lemma intervalIntegrable_abs_log_circleMap_sub_one_pow (k : ℕ) :
    IntervalIntegrable (fun x ↦ |Real.log ‖circleMap 0 1 x - 1‖| ^ k) volume 0 (2 * Real.pi) := by
  have hmeas : Measurable (fun x : ℝ ↦ |Real.log ‖circleMap 0 1 x - 1‖| ^ k) := by
    fun_prop
  have h0_pi : IntervalIntegrable (fun x ↦ |Real.log ‖circleMap 0 1 x - 1‖| ^ k) volume 0 Real.pi := by
    let dom : ℝ → ℝ := fun x ↦
      1 + (2 * (k : ℝ)) ^ k * ((2 / Real.pi) ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))
    have hdom_int : IntervalIntegrable dom volume 0 Real.pi := by
      refine intervalIntegrable_const.add ?_
      have hr : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 Real.pi :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact (hr.const_mul _).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hdom_int ⊢
    refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
    have hpi_null : volume ({Real.pi} : Set ℝ) = 0 := by simp
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpi_null] with x hx_ne hx_mem
    have hx0 : 0 < x := hx_mem.1
    have hx_lt_pi : x < Real.pi := lt_of_le_of_ne hx_mem.2 hx_ne
    have hsin_pos : (2 / Real.pi) * x ≤ 2 * Real.sin (x / 2) := by
      have h1 := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith)
      linarith
    have hu_pos : 0 < ‖circleMap 0 1 x - 1‖ := by
      rw [norm_circleMap_sub_one]
      have hxp : 0 < (2 / Real.pi) * x := mul_pos (div_pos zero_lt_two Real.pi_pos) hx0
      have hsin0 : 0 < Real.sin (x / 2) := by linarith
      rw [abs_of_pos hsin0]
      linarith
    have hu_le2 : ‖circleMap 0 1 x - 1‖ ≤ 2 := by
      calc
        ‖circleMap 0 1 x - 1‖ ≤ ‖circleMap 0 1 x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_circleMap_zero, abs_one, norm_one]; norm_num
    have hbase := abs_log_pow_le_one_add_rpow k hu_pos hu_le2
    have hu_ge : (2 / Real.pi) * x ≤ ‖circleMap 0 1 x - 1‖ := by
      rw [norm_circleMap_sub_one]
      have hxp : 0 < (2 / Real.pi) * x := mul_pos (div_pos zero_lt_two Real.pi_pos) hx0
      rw [abs_of_pos (by linarith : 0 < Real.sin (x / 2))]
      exact hsin_pos
    have hrpow_le : ‖circleMap 0 1 x - 1‖ ^ (-(1 / 2 : ℝ)) ≤
        ((2 / Real.pi) * x) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos
        (mul_pos (div_pos zero_lt_two Real.pi_pos) hx0) hu_ge (by norm_num)
    have hmul_rpow : ((2 / Real.pi) * x) ^ (-(1 / 2 : ℝ)) =
        (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) :=
      Real.mul_rpow (by positivity) hx0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp [dom]
    have hmul_le : (2 * (k : ℝ)) ^ k * ‖circleMap 0 1 x - 1‖ ^ (-(1 / 2 : ℝ)) ≤
        (2 * (k : ℝ)) ^ k * ((2 / Real.pi) ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) := by
      rw [← hmul_rpow]
      exact mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg (by positivity) k)
    linarith
  have hpi_2pi :
      IntervalIntegrable (fun x ↦ |Real.log ‖circleMap 0 1 x - 1‖| ^ k) volume Real.pi (2 * Real.pi) := by
    have hcomp := h0_pi.comp_sub_left (2 * Real.pi)
    have hsub1 : 2 * Real.pi - 0 = 2 * Real.pi := sub_zero _
    have hsub2 : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [hsub1, hsub2] at hcomp
    have hsymm := hcomp.symm
    refine hsymm.congr fun x _ ↦ ?_
    congr 3
    have hrefl : ‖circleMap 0 1 (2 * Real.pi - x) - 1‖ = ‖circleMap 0 1 x - 1‖ := by
      rw [norm_circleMap_sub_one, norm_circleMap_sub_one]
      have harg : (2 * Real.pi - x) / 2 = Real.pi - x / 2 := by ring
      rw [harg, Real.sin_pi_sub]
    exact hrefl
  exact h0_pi.trans hpi_2pi

lemma intervalIntegrable_abs_log_circleMap_sub_pow (k : ℕ) (α : ℂ) :
    IntervalIntegrable (fun x ↦ |Real.log ‖circleMap 0 1 x - α‖| ^ k) volume 0 (2 * Real.pi) := by
  by_cases hα : ‖α‖ = 1
  · let θ0 : ℝ := Complex.arg α
    have hα_eq : α = circleMap 0 1 θ0 := by
      have hp := (Complex.norm_mul_exp_arg_mul_I α).symm
      rw [hα, Complex.ofReal_one, one_mul] at hp
      simpa [circleMap, θ0] using hp
    have hper : Function.Periodic (fun x : ℝ ↦ |Real.log ‖circleMap 0 1 x - 1‖| ^ k) (2 * Real.pi) := by
      intro x
      dsimp only
      rw [periodic_circleMap 0 1 x]
    have hshift : IntervalIntegrable
        (fun x ↦ |Real.log ‖circleMap 0 1 (x - θ0) - 1‖| ^ k) volume 0 (2 * Real.pi) := by
      have h1 := hper.intervalIntegrable₀ Real.two_pi_pos.ne'
        (intervalIntegrable_abs_log_circleMap_sub_one_pow k) (-θ0) (2 * Real.pi - θ0)
      have h2 := h1.comp_sub_right θ0
      simpa [sub_eq_add_neg, add_assoc] using h2
    refine hshift.congr fun x _ ↦ ?_
    congr 3
    rw [hα_eq]
    have hfactor : circleMap 0 1 x - circleMap 0 1 θ0 =
        circleMap 0 1 θ0 * (circleMap 0 1 (x - θ0) - 1) := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, mul_sub, mul_one,
        ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [hfactor, norm_mul, norm_circleMap_zero, abs_one, one_mul]
  · have hcont : Continuous (fun x : ℝ ↦ |Real.log ‖circleMap 0 1 x - α‖| ^ k) := by
      have hne : ∀ x : ℝ, ‖circleMap 0 1 x - α‖ ≠ 0 := by
        intro x h0
        rw [norm_eq_zero, sub_eq_zero] at h0
        have hn := congr_arg norm h0
        simp [circleMap] at hn
        exact hα hn.symm
      exact ((Real.continuousOn_log.comp_continuous
        (by fun_prop) hne).abs).pow k
    exact hcont.intervalIntegrable 0 (2 * Real.pi)

lemma abs_add_pow_le_two_pow_mul_add (k : ℕ) (u v : ℝ) :
    |u + v| ^ k ≤ (2 : ℝ) ^ k * (|u| ^ k + |v| ^ k) := by
  rcases le_total |u| |v| with huv | hvu
  · have h1 : |u + v| ≤ 2 * |v| := (abs_add_le u v).trans (by linarith)
    calc
      |u + v| ^ k ≤ (2 * |v|) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
      _ = (2 : ℝ) ^ k * |v| ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (|u| ^ k + |v| ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have h1 : |u + v| ≤ 2 * |u| := (abs_add_le u v).trans (by linarith)
    calc
      |u + v| ^ k ≤ (2 * |u|) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
      _ = (2 : ℝ) ^ k * |u| ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (|u| ^ k + |v| ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private lemma measure_Ioc_eval_circleMap_eq_zero {p : ℂ[X]} (hp : p ≠ 0) :
    volume {x : ℝ | x ∈ Set.Ioc 0 (2 * Real.pi) ∧ p.eval (circleMap 0 1 x) = 0} = 0 := by
  refine Set.Finite.measure_zero ?_ volume
  refine Set.Finite.of_finite_image (f := circleMap 0 1)
    (p.roots.finite_toSet.subset ?_) ?_
  · intro z hz
    let ⟨θ, hθ, hθz⟩ := hz
    rw [← hθz]
    exact (Polynomial.mem_roots hp).mpr hθ.2
  · refine (injOn_circleMap_of_abs_sub_le (c := 0) (a := 0) (b := 2 * Real.pi)
      one_ne_zero (by simp)).mono fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact hθ.1

private lemma intervalIntegrable_abs_log_multiset_prod_pow (k : ℕ) (s : Multiset ℂ) :
    IntervalIntegrable
      (fun x ↦ |Real.log ‖(s.map fun a ↦ X - C a).prod.eval (circleMap 0 1 x)‖| ^ k)
      volume 0 (2 * Real.pi) := by
  induction s using Multiset.induction_on with
  | empty =>
      simp [intervalIntegrable_const]
  | cons a s ih =>
      let q : ℂ[X] := (s.map fun b ↦ X - C b).prod
      have hq_ne : q ≠ 0 := by
        dsimp [q]
        clear ih
        induction s using Multiset.induction_on with
        | empty => simp
        | cons b t iht =>
            simp only [Multiset.map_cons, Multiset.prod_cons]
            exact mul_ne_zero (Polynomial.X_sub_C_ne_zero b) iht
      have hp_ne : (X - C a) * q ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hq_ne
      have hdom : IntervalIntegrable
          (fun x ↦ (2 : ℝ) ^ k *
            (|Real.log ‖circleMap 0 1 x - a‖| ^ k +
              |Real.log ‖q.eval (circleMap 0 1 x)‖| ^ k))
          volume 0 (2 * Real.pi) :=
        ((intervalIntegrable_abs_log_circleMap_sub_pow k a).add ih).const_mul ((2 : ℝ) ^ k)
      have hmeas : Measurable
          (fun x : ℝ ↦ |Real.log ‖(((X - C a) * q).eval (circleMap 0 1 x))‖| ^ k) := by
        fun_prop
      have hnull := measure_Ioc_eval_circleMap_eq_zero hp_ne
      simp only [Multiset.map_cons, Multiset.prod_cons]
      change IntervalIntegrable
        (fun x ↦ |Real.log ‖(((X - C a) * q).eval (circleMap 0 1 x))‖| ^ k)
        volume 0 (2 * Real.pi)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at hdom ⊢
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx_not hx_mem
      have hev_ne : ((X - C a) * q).eval (circleMap 0 1 x) ≠ 0 := fun h0 ↦ hx_not ⟨hx_mem, h0⟩
      rw [eval_mul] at hev_ne ⊢
      have h1_ne : (X - C a).eval (circleMap 0 1 x) ≠ 0 := left_ne_zero_of_mul hev_ne
      have h2_ne : q.eval (circleMap 0 1 x) ≠ 0 := right_ne_zero_of_mul hev_ne
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h1_ne) (norm_ne_zero_iff.mpr h2_ne),
        eval_sub, eval_X, eval_C, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact abs_add_pow_le_two_pow_mul_add k _ _

/-- For every complex polynomial `p : ℂ[X]` and every `k : ℕ`,
`θ ↦ (Real.log ‖p.eval (circleMap 0 1 θ)‖) ^ k` is interval-integrable on `[0, 2π]`. -/
theorem intervalIntegrable_higherMahlerMeasure (k : ℕ) (p : ℂ[X]) :
    IntervalIntegrable
      (fun x ↦ (Real.log ‖p.eval (circleMap 0 1 x)‖) ^ k) volume 0 (2 * Real.pi) := by
  by_cases hp : p = 0
  · subst hp; simp [intervalIntegrable_const]
  have hmeas : Measurable (fun x : ℝ ↦ (Real.log ‖p.eval (circleMap 0 1 x)‖) ^ k) := by
    fun_prop
  let q : ℂ[X] := (p.roots.map fun a ↦ X - C a).prod
  have hdom : IntervalIntegrable
      (fun x ↦ (2 : ℝ) ^ k *
        (|Real.log ‖p.leadingCoeff‖| ^ k +
          |Real.log ‖q.eval (circleMap 0 1 x)‖| ^ k))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_const.add
      (intervalIntegrable_abs_log_multiset_prod_pow k p.roots)).const_mul ((2 : ℝ) ^ k)
  have hnull := measure_Ioc_eval_circleMap_eq_zero hp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at hdom ⊢
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx_not hx_mem
  have hev_ne : p.eval (circleMap 0 1 x) ≠ 0 := fun h0 ↦ hx_not ⟨hx_mem, h0⟩
  have hsplit : p = C p.leadingCoeff * q := (IsAlgClosed.splits p).eq_prod_roots
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hq_ev_ne : q.eval (circleMap 0 1 x) ≠ 0 := by
    intro h0
    apply hev_ne
    conv_lhs => rw [hsplit]
    simp [h0]
  rw [Real.norm_eq_abs, abs_pow]
  conv_lhs => rw [hsplit]
  rw [eval_mul, eval_C, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) (norm_ne_zero_iff.mpr hq_ev_ne)]
  exact abs_add_pow_le_two_pow_mul_add k _ _

theorem higherMahlerMeasure_two_nonneg (p : ℂ[X]) : 0 ≤ higherMahlerMeasure 2 p := by
  rw [higherMahlerMeasure, Real.circleAverage_def, smul_eq_mul]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _

/-- **Jensen's power inequality for even higher Mahler measures**: for every `p : ℂ[X]` and
`1 ≤ h`, `(higherMahlerMeasure 2 p) ^ h ≤ higherMahlerMeasure (2 * h) p`. -/
theorem higherMahlerMeasure_two_pow_le (p : ℂ[X]) {h : ℕ} (_hh : 1 ≤ h) :
    (higherMahlerMeasure 2 p) ^ h ≤ higherMahlerMeasure (2 * h) p := by
  have huIoc : Set.uIoc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 (2 * Real.pi) :=
    Set.uIoc_of_le Real.two_pi_pos.le
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    rw [huIoc]; infer_instance
  have : NeZero (volume (Set.uIoc 0 (2 * Real.pi))) := ⟨by simp [Real.pi_pos]⟩
  rw [higherMahlerMeasure, higherMahlerMeasure,
    Real.circleAverage_eq_intervalAverage, Real.circleAverage_eq_intervalAverage]
  have h2 := (intervalIntegrable_higherMahlerMeasure 2 p).1
  have h2h := (intervalIntegrable_higherMahlerMeasure (2 * h) p).1
  have hconv := (convexOn_pow h).map_average_le (continuousOn_pow h) isClosed_Ici
    (μ := volume.restrict (Set.uIoc 0 (2 * Real.pi)))
    (f := fun θ : ℝ ↦ (Real.log ‖p.eval (circleMap 0 1 θ)‖) ^ 2)
    (by filter_upwards with θ; exact Set.mem_Ici.mpr (sq_nonneg _))
    (by rwa [huIoc])
    (by
      rw [huIoc]
      exact h2h.congr_fun (fun θ _ ↦ by simp [← pow_mul]) measurableSet_Ioc)
  simpa [Function.comp_def, ← pow_mul] using hconv

/-! ## Blaschke root reflection and single-factor circle Fourier coefficients -/

/-- Blaschke reflection of a root `α : ℂ` into the closed unit disk: `α` if `‖α‖ ≤ 1`, and
`(conj α)⁻¹` if `1 < ‖α‖`. -/
noncomputable def diskRoot (α : ℂ) : ℂ :=
  if ‖α‖ ≤ 1 then α else (starRingEnd ℂ α)⁻¹

lemma norm_diskRoot_le_one (α : ℂ) : ‖diskRoot α‖ ≤ 1 := by
  dsimp [diskRoot]
  split_ifs with h
  · exact h
  · rw [norm_inv, RingHomIsometric.norm_map]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)

lemma norm_diskRoot_mul_max_sq (α : ℂ) :
    ‖diskRoot α‖ * (max (1 : ℝ) ‖α‖) ^ 2 = ‖α‖ := by
  dsimp [diskRoot]
  split_ifs with h
  · rw [max_eq_left h, one_pow, mul_one]
  · have h1 : 1 < ‖α‖ := lt_of_not_ge h
    have hne : ‖α‖ ≠ 0 := by positivity
    rw [max_eq_right h1.le, norm_inv, RingHomIsometric.norm_map]
    field_simp [hne]

lemma fourierCoeffOn_two_pi_eq (f : ℝ → ℂ) (j : ℤ) :
    fourierCoeffOn Real.two_pi_pos f j =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-((j : ℂ) * (x : ℂ) * Complex.I)) * f x := by
  rw [fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]
  congr 1
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hpi]

lemma integral_exp_int_mul_I (m : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)) =
      if m = 0 then (2 * (Real.pi : ℂ)) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [intervalIntegral.integral_const, Complex.real_smul]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := (m : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ)) / c
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x :=
        (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
      have h3 : HasDerivAt F ((Complex.exp (c * (x : ℂ)) * c) / c) x := h2.div_const c
      have hsimp : (Complex.exp (c * (x : ℂ)) * c) / c =
          Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) := by
        rw [mul_div_cancel_right₀ _ hc_ne]
        dsimp [c]; congr 1; ring
      rwa [hsimp] at h3
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp [F]
    have hexp_2pi : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      dsimp [c]; ring
    push_cast
    rw [hexp_2pi]
    simp

private lemma fourierCoeffOn_log_circleMap_sub_of_lt_one {α : ℂ} (hα : ‖α‖ < 1) (n : ℕ) :
    fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)) (n + 1 : ℤ) =
      -(starRingEnd ℂ α) ^ (n + 1) / (2 * (n + 1 : ℂ)) := by
  let target : ℂ := -(starRingEnd ℂ α) ^ (n + 1) / (2 * (n + 1 : ℂ))
  let w : ℝ → ℂ := fun θ ↦ α * Complex.exp (-((θ : ℂ) * Complex.I))
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ = ‖α‖ := fun θ ↦ by
    dsimp [w]
    have hrw : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [norm_mul, hrw, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlog_eq : ∀ θ : ℝ,
      Real.log ‖circleMap 0 1 θ - α‖ =
        -(∑' k : ℕ, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) := by
    intro θ
    have hfactor : circleMap 0 1 θ - α = circleMap 0 1 θ * (1 - w θ) := by
      dsimp [circleMap, w]
      simp only [zero_add, one_mul]
      rw [mul_sub, mul_one]
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) *
          (α * Complex.exp (-((θ : ℂ) * Complex.I))) = α := by
        calc
          Complex.exp ((θ : ℂ) * Complex.I) * (α * Complex.exp (-((θ : ℂ) * Complex.I)))
            = α * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
          _ = α * 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          _ = α := mul_one α
      rw [hexp]
    rw [hfactor, norm_mul, norm_circleMap_zero, abs_one, one_mul]
    have h1w_ne : 1 - w θ ≠ 0 := by
      intro h0
      have h1 : w θ = 1 := (sub_eq_zero.mp h0).symm
      have hn := congr_arg norm h1
      rw [hw_norm θ, norm_one] at hn
      linarith
    have hts := Complex.hasSum_taylorSeries_neg_log' (z := w θ) (by rw [hw_norm]; exact hα)
    have hre := (Complex.reCLM.hasSum hts).tsum_eq
    change (∑' k : ℕ, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) = (-Complex.log (1 - w θ)).re at hre
    rw [Complex.neg_re, Complex.log_re] at hre
    linarith
  let partSum : ℕ → ℝ → ℂ := fun M θ ↦
    -∑ k ∈ Finset.range M,
      (((w θ) ^ (k + 1) / (k + 1 : ℂ) + starRingEnd ℂ ((w θ) ^ (k + 1) / (k + 1 : ℂ))) / 2)
  have hpart_real : ∀ (M : ℕ) (θ : ℝ),
      partSum M θ = (((-∑ k ∈ Finset.range M, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) : ℝ) : ℂ) := by
    intro M θ
    dsimp [partSum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set z := (w θ) ^ (k + 1) / (k + 1 : ℂ)
    rw [Complex.add_conj]
    push_cast
    ring
  have htail_bound : ∀ (M : ℕ) (θ : ℝ),
      ‖(((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)) - partSum M θ‖ ≤
        ‖α‖ ^ (M + 1) / (1 - ‖α‖) := by
    intro M θ
    rw [hpart_real M θ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hlog_eq θ]
    have hts := Complex.hasSum_taylorSeries_neg_log' (z := w θ) (by rw [hw_norm]; exact hα)
    have hre_sum : Summable (fun k : ℕ ↦ ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) :=
      Complex.reCLM.summable hts.summable
    have htail_hs : HasSum (fun s : ℕ ↦ ((w θ) ^ (s + M + 1) / ((s + M + 1 : ℕ) : ℂ)).re)
        ((∑' k : ℕ, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) -
          ∑ k ∈ Finset.range M, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) := by
      have h1 := (hasSum_nat_add_iff' M).mpr hre_sum.hasSum
      exact h1.congr_fun fun s ↦ by push_cast; ring_nf
    have hsub_eq : -(∑' k : ℕ, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) -
        (-∑ k ∈ Finset.range M, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) =
        -((∑' k : ℕ, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) -
          ∑ k ∈ Finset.range M, ((w θ) ^ (k + 1) / (k + 1 : ℂ)).re) := by ring
    rw [hsub_eq, abs_neg, ← htail_hs.tsum_eq, ← Real.norm_eq_abs]
    have hgeom : Summable (fun s : ℕ ↦ ‖α‖ ^ (M + 1) * ‖α‖ ^ s) :=
      (summable_geometric_of_lt_one (norm_nonneg α) hα).mul_left (‖α‖ ^ (M + 1))
    have hterm_le : ∀ s : ℕ,
        ‖((w θ) ^ (s + M + 1) / ((s + M + 1 : ℕ) : ℂ)).re‖ ≤ ‖α‖ ^ (M + 1) * ‖α‖ ^ s := by
      intro s
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_pow, hw_norm θ, Complex.norm_natCast]
      have hden1 : (1 : ℝ) ≤ ((s + M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s + M + 1)
      calc
        ‖α‖ ^ (s + M + 1) / ((s + M + 1 : ℕ) : ℝ) ≤ ‖α‖ ^ (s + M + 1) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
        _ = ‖α‖ ^ (M + 1) * ‖α‖ ^ s := by rw [div_one, pow_add, pow_add]; ring
    have hnorm_sum : Summable (fun s : ℕ ↦ ‖((w θ) ^ (s + M + 1) / ((s + M + 1 : ℕ) : ℂ)).re‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
    calc
      ‖∑' s : ℕ, ((w θ) ^ (s + M + 1) / ((s + M + 1 : ℕ) : ℂ)).re‖
        ≤ ∑' s : ℕ, ‖((w θ) ^ (s + M + 1) / ((s + M + 1 : ℕ) : ℂ)).re‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' s : ℕ, ‖α‖ ^ (M + 1) * ‖α‖ ^ s := hnorm_sum.tsum_le_tsum hterm_le hgeom
      _ = ‖α‖ ^ (M + 1) / (1 - ‖α‖) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg α) hα, div_eq_mul_inv]
  have hpart_int : ∀ M : ℕ, n + 1 ≤ M →
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * partSum M θ) =
        target := by
    intro M hMn
    have hrew : ∀ θ : ℝ,
        Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * partSum M θ =
          ∑ k ∈ Finset.range M,
            (-(α ^ (k + 1) / (2 * (k + 1 : ℂ))) *
                Complex.exp (((-((n + 1 : ℤ) + (k + 1 : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) -
              ((starRingEnd ℂ α) ^ (k + 1) / (2 * (k + 1 : ℂ))) *
                Complex.exp (((-(n + 1 : ℤ) + (k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
      intro θ
      dsimp [partSum, w]
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconj_exp : starRingEnd ℂ (Complex.exp (-((θ : ℂ) * Complex.I))) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj]
        simp
      have hconj_k : starRingEnd ℂ (k + 1 : ℂ) = (k + 1 : ℂ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, map_natCast]
      rw [mul_pow, map_div₀, map_mul, map_pow, map_pow, hconj_exp, hconj_k,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have he1 : Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (((k + 1 : ℕ) : ℂ) * (-((θ : ℂ) * Complex.I))) =
          Complex.exp (((-((n + 1 : ℤ) + (k + 1 : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have he2 : Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp (((-(n + 1 : ℤ) + (k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        -(Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
            ((α ^ (k + 1) * Complex.exp (((k + 1 : ℕ) : ℂ) * (-((θ : ℂ) * Complex.I))) / (k + 1 : ℂ) +
              (starRingEnd ℂ α) ^ (k + 1) * Complex.exp (((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) /
                (k + 1 : ℂ)) / 2))
          = -(α ^ (k + 1) / (2 * (k + 1 : ℂ))) *
              (Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
                Complex.exp (((k + 1 : ℕ) : ℂ) * (-((θ : ℂ) * Complex.I)))) -
            ((starRingEnd ℂ α) ^ (k + 1) / (2 * (k + 1 : ℂ))) *
              (Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
                Complex.exp (((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I))) := by
              have hk1_ne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
              field_simp [hk1_ne]; ring
        _ = _ := by rw [he1, he2]
    have hint_congr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * partSum M θ) =
        ∑ k ∈ Finset.range M,
          (-(α ^ (k + 1) / (2 * (k + 1 : ℂ))) *
              (∫ θ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (((-((n + 1 : ℤ) + (k + 1 : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) -
            ((starRingEnd ℂ α) ^ (k + 1) / (2 * (k + 1 : ℂ))) *
              (∫ θ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (((-(n + 1 : ℤ) + (k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) := by
      simp_rw [hrew]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hi1 : IntervalIntegrable
            (fun θ : ℝ ↦ -(α ^ (k + 1) / (2 * (k + 1 : ℂ))) *
              Complex.exp (((-((n + 1 : ℤ) + (k + 1 : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
            volume 0 (2 * Real.pi) :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hi2 : IntervalIntegrable
            (fun θ : ℝ ↦ ((starRingEnd ℂ α) ^ (k + 1) / (2 * (k + 1 : ℂ))) *
              Complex.exp (((-(n + 1 : ℤ) + (k + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
            volume 0 (2 * Real.pi) :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · intro k _
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [hint_congr]
    simp_rw [integral_exp_int_mul_I]
    rw [Finset.sum_eq_single n]
    · have hne1 : (-((n + 1 : ℤ) + (n + 1 : ℤ)) : ℤ) ≠ 0 := by omega
      have heq2 : (-(n + 1 : ℤ) + (n + 1 : ℤ) : ℤ) = 0 := by omega
      simp only [hne1, heq2, ↓reduceIte]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      dsimp [target]
      push_cast
      field_simp [hpi]
      ring
    · intro k _ hkn
      have hne1 : (-((n + 1 : ℤ) + (k + 1 : ℤ)) : ℤ) ≠ 0 := by omega
      have hne2 : (-(n + 1 : ℤ) + (k + 1 : ℤ) : ℤ) ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      ring
    · intro hnot
      exact absurd (Finset.mem_range.mpr hMn) hnot
  have hdiff_le : ∀ m : ℕ,
      ‖fourierCoeffOn Real.two_pi_pos
          (fun θ ↦ ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)) (n + 1 : ℤ) - target‖ ≤
        ‖α‖ ^ (n + 1 + m + 1) / (1 - ‖α‖) := by
    intro m
    let M : ℕ := n + 1 + m
    rw [← hpart_int M (by omega), fourierCoeffOn_two_pi_eq, ← mul_sub]
    have hi_full : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ))
        volume 0 (2 * Real.pi) := by
      have hne : ∀ θ : ℝ, ‖circleMap 0 1 θ - α‖ ≠ 0 := by
        intro θ h0
        rw [norm_eq_zero, sub_eq_zero] at h0
        have hn := congr_arg norm h0
        simp [circleMap] at hn
        linarith
      have hc : Continuous (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 θ - α‖) :=
        Real.continuousOn_log.comp_continuous (by fun_prop) hne
      have hc_prod : Continuous
          (fun θ : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
            ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)) := by fun_prop
      exact hc_prod.intervalIntegrable _ _
    have hi_part : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * partSum M θ)
        volume 0 (2 * Real.pi) :=
      (by dsimp [partSum, w]; fun_prop : Continuous _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi_full hi_part, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ) -
          Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * partSum M θ)‖ ≤
        (‖α‖ ^ (M + 1) / (1 - ‖α‖)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      rw [← mul_sub, norm_mul]
      have hexp1 : ‖Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
        have hrw : -(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
            (((-((n + 1 : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [hrw]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, one_mul]
      exact htail_bound M θ
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
    calc
      (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
            ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ) -
            Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * partSum M θ)‖
        ≤ (2 * Real.pi)⁻¹ * ((‖α‖ ^ (M + 1) / (1 - ‖α‖)) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ‖α‖ ^ (M + 1) / (1 - ‖α‖) := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
          field_simp [h2pi]
  have htend0 : Tendsto (fun m : ℕ ↦ ‖α‖ ^ (n + 1 + m + 1) / (1 - ‖α‖)) atTop (𝓝 0) := by
    have hrw : (fun m : ℕ ↦ ‖α‖ ^ (n + 1 + m + 1) / (1 - ‖α‖)) =
        fun m : ℕ ↦ (‖α‖ ^ (n + 2) / (1 - ‖α‖)) * ‖α‖ ^ m := by
      ext m
      have hexp : n + 1 + m + 1 = (n + 2) + m := by omega
      rw [hexp, pow_add]; ring
    rw [hrw, ← mul_zero (‖α‖ ^ (n + 2) / (1 - ‖α‖))]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα).const_mul _
  have hle0 : ‖fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)) (n + 1 : ℤ) - target‖ ≤ 0 :=
    ge_of_tendsto htend0 (Eventually.of_forall hdiff_le)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

private lemma fourierCoeffOn_log_circleMap_sub_of_eq_one {α : ℂ} (hα : ‖α‖ = 1) (n : ℕ) :
    fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)) (n + 1 : ℤ) =
      -(starRingEnd ℂ α) ^ (n + 1) / (2 * (n + 1 : ℂ)) := by
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 4)
  have hr_half : ∀ k : ℕ, (1 / 2 : ℝ) ≤ r k := fun k ↦ by
    dsimp [r]
    have h4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hdiv : 1 / ((k : ℝ) + 4) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
    linarith
  have hr_lt1 : ∀ k : ℕ, r k < 1 := fun k ↦ by
    dsimp [r]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
    linarith
  have hr_tend : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    dsimp [r]
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
      ((Real.log ‖circleMap 0 1 θ - ((r k : ℝ) : ℂ) * α‖ : ℝ) : ℂ)
  let F_lim : ℝ → ℂ := fun θ ↦
    Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
      ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun θ ↦ Real.log 2 + |Real.log ‖circleMap 0 1 θ - α‖|
  have hnull : volume {θ : ℝ | circleMap 0 1 θ = α} = 0 :=
    (Set.countable_singleton α).preimage_circleMap 0 one_ne_zero |>.measure_zero volume
  have hint_tend : Tendsto (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), F_lim θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_) ?_ ?_
    · have hmeas : Measurable (F k) := by dsimp [F]; fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with θ hθ_ne _
      have hexp1 : ‖Complex.exp (-(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
        have hrw : -(((n + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
            (((-((n + 1 : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [hrw]; exact Complex.norm_exp_ofReal_mul_I _
      dsimp [F, bound]
      rw [norm_mul, hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs]
      set z : ℂ := circleMap 0 1 θ
      have hz1 : ‖z‖ = 1 := by simp [z, circleMap]
      have hza_pos : 0 < ‖z - α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hθ_ne)
      have hrk0 : 0 ≤ r k := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hr_half k)
      have hsq_id : ‖z - ((r k : ℝ) : ℂ) * α‖ ^ 2 =
          (1 - r k) ^ 2 + r k * ‖z - α‖ ^ 2 := by
        have h1 := complex_norm_add_sq z (-(((r k : ℝ) : ℂ) * α))
        have h2 := complex_norm_add_sq z (-α)
        simp only [← sub_eq_add_neg, hz1, one_pow, norm_neg, norm_mul, hα, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrk0] at h1 h2
        have hre_r : (starRingEnd ℂ z * -(((r k : ℝ) : ℂ) * α)).re =
            r k * (starRingEnd ℂ z * -α).re := by
          have : starRingEnd ℂ z * -(((r k : ℝ) : ℂ) * α) =
              ((r k : ℝ) : ℂ) * (starRingEnd ℂ z * -α) := by ring
          rw [this, Complex.re_ofReal_mul]
        rw [hre_r] at h1
        nlinarith [h1, h2]
      have hlow_sq : (‖z - α‖ / 2) ^ 2 ≤ ‖z - ((r k : ℝ) : ℂ) * α‖ ^ 2 := by
        rw [hsq_id]
        have hk_half := hr_half k
        have hza_le2 : ‖z - α‖ ≤ 2 := (norm_sub_le z α).trans (by rw [hz1, hα]; norm_num)
        nlinarith [sq_nonneg (1 - r k), sq_nonneg ‖z - α‖]
      have hlow : ‖z - α‖ / 2 ≤ ‖z - ((r k : ℝ) : ℂ) * α‖ := by
        nlinarith [norm_nonneg (z - ((r k : ℝ) : ℂ) * α), hza_pos]
      have hhigh : ‖z - ((r k : ℝ) : ℂ) * α‖ ≤ 2 := by
        calc
          ‖z - ((r k : ℝ) : ℂ) * α‖ ≤ ‖z‖ + ‖((r k : ℝ) : ℂ) * α‖ := norm_sub_le _ _
          _ = 1 + r k := by
              rw [hz1, norm_mul, hα, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hrk0]
          _ ≤ 2 := by linarith [hr_lt1 k]
      have hzr_pos : 0 < ‖z - ((r k : ℝ) : ℂ) * α‖ := by linarith
      have hlog_up : Real.log ‖z - ((r k : ℝ) : ℂ) * α‖ ≤ Real.log 2 :=
        Real.log_le_log hzr_pos hhigh
      have hlog_dn : Real.log ‖z - α‖ - Real.log 2 ≤ Real.log ‖z - ((r k : ℝ) : ℂ) * α‖ := by
        have h1 := Real.log_le_log (by positivity) hlow
        rwa [Real.log_div hza_pos.ne' two_ne_zero] at h1
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log ‖z - α‖)]
      · linarith [abs_nonneg (Real.log ‖z - α‖)]
    · refine intervalIntegrable_const.add ?_
      simpa using intervalIntegrable_abs_log_circleMap_sub_pow 1 α
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with θ hθ_ne _
      dsimp [F, F_lim]
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
      have hne0 : ‖circleMap 0 1 θ - α‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hθ_ne)
      refine (Real.continuousAt_log hne0).tendsto.comp ?_
      have harg_t : Tendsto (fun k : ℕ ↦ circleMap 0 1 θ - ((r k : ℝ) : ℂ) * α) atTop
          (𝓝 (circleMap 0 1 θ - α)) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((r k : ℝ) : ℂ) * α) atTop (𝓝 (((1 : ℝ) : ℂ) * α)) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend).mul tendsto_const_nhds
        simpa using tendsto_const_nhds.sub h1
      exact continuous_norm.continuousAt.tendsto.comp harg_t
  have hfc_tend : Tendsto
      (fun k : ℕ ↦ fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ ((Real.log ‖circleMap 0 1 θ - ((r k : ℝ) : ℂ) * α‖ : ℝ) : ℂ)) (n + 1 : ℤ))
      atTop
      (𝓝 (fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)) (n + 1 : ℤ))) := by
    simp_rw [fourierCoeffOn_two_pi_eq]
    exact tendsto_const_nhds.mul hint_tend
  have hfc_eval : ∀ k : ℕ,
      fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ ((Real.log ‖circleMap 0 1 θ - ((r k : ℝ) : ℂ) * α‖ : ℝ) : ℂ)) (n + 1 : ℤ) =
        -(starRingEnd ℂ (((r k : ℝ) : ℂ) * α)) ^ (n + 1) / (2 * (n + 1 : ℂ)) := by
    intro k
    refine fourierCoeffOn_log_circleMap_sub_of_lt_one ?_ n
    have hrk0 : 0 ≤ r k := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hr_half k)
    rw [norm_mul, hα, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrk0]
    exact hr_lt1 k
  have hrhs_tend : Tendsto
      (fun k : ℕ ↦ -(starRingEnd ℂ (((r k : ℝ) : ℂ) * α)) ^ (n + 1) / (2 * (n + 1 : ℂ)))
      atTop
      (𝓝 (-(starRingEnd ℂ α) ^ (n + 1) / (2 * (n + 1 : ℂ)))) := by
    have h1 : Tendsto (fun k : ℕ ↦ starRingEnd ℂ (((r k : ℝ) : ℂ) * α)) atTop
        (𝓝 (starRingEnd ℂ α)) := by
      have hr_c : Tendsto (fun k : ℕ ↦ ((r k : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
      have hm := hr_c.mul (tendsto_const_nhds (x := starRingEnd ℂ α))
      simp only [Complex.ofReal_one, one_mul] at hm
      exact hm.congr fun k ↦ by simp
    exact ((h1.pow (n + 1)).neg).div_const _
  simp_rw [hfc_eval] at hfc_tend
  exact tendsto_nhds_unique hfc_tend hrhs_tend

/-- Exact circle Fourier coefficient of `θ ↦ log ‖e^{iθ} - α‖` at mode `n + 1 ≥ 1` for every
`α : ℂ` (inside, on, or outside the unit circle). -/
theorem fourierCoeffOn_log_circleMap_sub (α : ℂ) (n : ℕ) :
    fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ)) (n + 1 : ℤ) =
      -(starRingEnd ℂ (diskRoot α)) ^ (n + 1) / (2 * (n + 1 : ℂ)) := by
  rcases lt_trichotomy ‖α‖ 1 with hlt | heq | hgt
  · have hd : diskRoot α = α := by simp [diskRoot, hlt.le]
    rw [hd]
    exact fourierCoeffOn_log_circleMap_sub_of_lt_one hlt n
  · have hd : diskRoot α = α := by simp [diskRoot, heq.le]
    rw [hd]
    exact fourierCoeffOn_log_circleMap_sub_of_eq_one heq n
  · have hd : diskRoot α = (starRingEnd ℂ α)⁻¹ := by simp [diskRoot, not_le_of_gt hgt]
    have hα_pos : 0 < ‖α‖ := zero_lt_one.trans hgt
    have hd_lt1 : ‖diskRoot α‖ < 1 := by
      rw [hd, norm_inv, RingHomIsometric.norm_map]
      exact inv_lt_one_of_one_lt₀ hgt
    have hblaschke : ∀ θ : ℝ,
        ‖circleMap 0 1 θ - α‖ = ‖α‖ * ‖circleMap 0 1 θ - diskRoot α‖ := by
      intro θ
      set z : ℂ := circleMap 0 1 θ
      have hz1 : ‖z‖ = 1 := by simp [z, circleMap]
      have hsq : ‖z - α‖ ^ 2 = (‖α‖ * ‖z - diskRoot α‖) ^ 2 := by
        rw [hd, mul_pow]
        have h1 := complex_norm_add_sq z (-α)
        have h2 := complex_norm_add_sq z (-(starRingEnd ℂ α)⁻¹)
        simp only [← sub_eq_add_neg, hz1, one_pow, norm_neg, norm_inv,
          RingHomIsometric.norm_map] at h1 h2
        have hinv_eq : (starRingEnd ℂ α)⁻¹ = α / (((‖α‖ ^ 2 : ℝ) : ℂ)) := by
          have hconj_ne : starRingEnd ℂ α ≠ 0 :=
            norm_ne_zero_iff.mp (by rw [RingHomIsometric.norm_map]; exact hα_pos.ne')
          have hnorm_ne : (((‖α‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
            exact_mod_cast (pow_ne_zero 2 hα_pos.ne')
          rw [eq_div_iff hnorm_ne, inv_mul_eq_iff_eq_mul₀ hconj_ne]
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hre_id : ‖α‖ ^ 2 * (starRingEnd ℂ z * -(starRingEnd ℂ α)⁻¹).re =
            (starRingEnd ℂ z * -α).re := by
          rw [hinv_eq]
          have : starRingEnd ℂ z * -(α / (((‖α‖ ^ 2 : ℝ) : ℂ))) =
              (((‖α‖ ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ z * -α) := by
            push_cast; ring
          rw [this, Complex.re_ofReal_mul]
          have hne : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 hα_pos.ne'
          field_simp [hne]
        rw [h1, h2]
        have hne : ‖α‖ ≠ 0 := hα_pos.ne'
        have hmul_inv : ‖α‖ ^ 2 * (‖α‖⁻¹) ^ 2 = 1 := by field_simp [hne]
        calc
          1 + 2 * (starRingEnd ℂ z * -α).re + ‖α‖ ^ 2
            = ‖α‖ ^ 2 + 2 * (‖α‖ ^ 2 * (starRingEnd ℂ z * -(starRingEnd ℂ α)⁻¹).re) +
                ‖α‖ ^ 2 * (‖α‖⁻¹) ^ 2 := by rw [hre_id, hmul_inv]; ring
          _ = ‖α‖ ^ 2 * (1 + 2 * (starRingEnd ℂ z * -(starRingEnd ℂ α)⁻¹).re + (‖α‖⁻¹) ^ 2) := by
              ring
      have h0 : 0 ≤ ‖z - α‖ := norm_nonneg _
      have h1 : 0 ≤ ‖α‖ * ‖z - diskRoot α‖ := by positivity
      nlinarith
    have hlog_split : ∀ θ : ℝ,
        ((Real.log ‖circleMap 0 1 θ - α‖ : ℝ) : ℂ) =
          ((Real.log ‖α‖ : ℝ) : ℂ) +
            ((Real.log ‖circleMap 0 1 θ - diskRoot α‖ : ℝ) : ℂ) := by
      intro θ
      have hzd_ne : ‖circleMap 0 1 θ - diskRoot α‖ ≠ 0 := by
        intro h0
        rw [norm_eq_zero, sub_eq_zero] at h0
        have hn := congr_arg norm h0
        simp [circleMap] at hn
        linarith
      rw [hblaschke θ, Real.log_mul hα_pos.ne' hzd_ne, Complex.ofReal_add]
    rw [fourierCoeffOn_two_pi_eq]
    have hint_split : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          ((Real.log ‖circleMap 0 1 x - α‖ : ℝ) : ℂ)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) * ((Real.log ‖α‖ : ℝ) : ℂ) +
            Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
              ((Real.log ‖circleMap 0 1 x - diskRoot α‖ : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [hlog_split x, mul_add]
    rw [hint_split]
    have hi1 : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          ((Real.log ‖α‖ : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          ((Real.log ‖circleMap 0 1 x - diskRoot α‖ : ℝ) : ℂ))
        volume 0 (2 * Real.pi) := by
      have hne : ∀ x : ℝ, ‖circleMap 0 1 x - diskRoot α‖ ≠ 0 := by
        intro x h0
        rw [norm_eq_zero, sub_eq_zero] at h0
        have hn := congr_arg norm h0
        simp [circleMap] at hn
        linarith
      have hc : Continuous (fun x : ℝ ↦ Real.log ‖circleMap 0 1 x - diskRoot α‖) :=
        Real.continuousOn_log.comp_continuous (by fun_prop) hne
      have hc_prod : Continuous
          (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
            ((Real.log ‖circleMap 0 1 x - diskRoot α‖ : ℝ) : ℂ)) := by fun_prop
      exact hc_prod.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, mul_add]
    have hconst0 : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          ((Real.log ‖α‖ : ℝ) : ℂ)) = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have hexp_rw : (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I))) =
          fun x : ℝ ↦ Complex.exp (((-(n + 1 : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
        ext x; congr 1; push_cast; ring
      have hne0 : (-(n + 1 : ℤ) : ℤ) ≠ 0 := by omega
      rw [hexp_rw, integral_exp_int_mul_I]
      simp only [hne0, ↓reduceIte, zero_mul]
    rw [hconst0, mul_zero, zero_add, ← fourierCoeffOn_two_pi_eq]
    exact fourierCoeffOn_log_circleMap_sub_of_lt_one hd_lt1 n

/-! ## Exact Parseval–Blaschke variance decomposition of `higherMahlerMeasure 2` -/

lemma fourierCoeffOn_real_neg (g : ℝ → ℝ) (j : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ ((g θ : ℝ) : ℂ)) (-j) =
      starRingEnd ℂ (fourierCoeffOn Real.two_pi_pos (fun θ ↦ ((g θ : ℝ) : ℂ)) j) := by
  rw [fourierCoeffOn_two_pi_eq, fourierCoeffOn_two_pi_eq, map_mul, Complex.conj_ofReal]
  congr 1
  have hcomm : starRingEnd ℂ
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((j : ℂ) * (x : ℂ) * Complex.I)) * ((g x : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (Complex.exp (-((j : ℂ) * (x : ℂ) * Complex.I)) * ((g x : ℝ) : ℂ)) :=
    (Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume) _).symm
  rw [hcomm]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp

private lemma fourierCoeffOn_factored_poly_pos {d : ℕ} {a : ℂ} (ha : a ≠ 0)
    (α : Fin d → ℂ) {p : ℂ[X]} (hp_eq : p = C a * ∏ j : Fin d, (X - C (α j)))
    (hp_ne : p ≠ 0) (n : ℕ) :
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ ((Real.log ‖p.eval (circleMap 0 1 θ)‖ : ℝ) : ℂ)) (n + 1 : ℤ) =
      -starRingEnd ℂ (powerSum d (fun j ↦ diskRoot (α j)) (n + 1)) / (2 * (n + 1 : ℂ)) := by
  let f : ℝ → ℂ := fun θ ↦ ((Real.log ‖p.eval (circleMap 0 1 θ)‖ : ℝ) : ℂ)
  let f_sum : ℝ → ℂ := fun θ ↦
    ((Real.log ‖a‖ : ℝ) : ℂ) +
      ∑ j : Fin d, ((Real.log ‖circleMap 0 1 θ - α j‖ : ℝ) : ℂ)
  have hae_eq : f =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] f_sum := by
    have hnull := measure_Ioc_eval_circleMap_eq_zero hp_ne
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with θ hθ_not hθ_mem
    have hev_ne : p.eval (circleMap 0 1 θ) ≠ 0 := fun h0 ↦ hθ_not ⟨hθ_mem, h0⟩
    dsimp [f, f_sum]
    rw [hp_eq, eval_mul, eval_C, Polynomial.eval_prod] at hev_ne ⊢
    have hprod_ne : (∏ j : Fin d, (circleMap 0 1 θ - α j)) ≠ 0 := by
      simpa [eval_sub, eval_X, eval_C] using right_ne_zero_of_mul hev_ne
    have hfac_ne : ∀ j : Fin d, ‖circleMap 0 1 θ - α j‖ ≠ 0 := fun j ↦
      norm_ne_zero_iff.mpr ((Finset.prod_ne_zero_iff.mp hprod_ne) j (Finset.mem_univ j))
    have hprod_norm_ne : (∏ j : Fin d, ‖circleMap 0 1 θ - α j‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne j
    simp only [eval_sub, eval_X, eval_C]
    rw [norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.mpr ha) hprod_norm_ne,
      Real.log_prod fun j _ ↦ hfac_ne j, Complex.ofReal_add, Complex.ofReal_sum]
  let lam : Fin d → ℂ := fun j ↦ diskRoot (α j)
  have hcongr := congr_fun (fourierCoeffOn_congr_ae Real.two_pi_pos hae_eq) (n + 1 : ℤ)
  change fourierCoeffOn Real.two_pi_pos f (n + 1 : ℤ) = _
  rw [hcongr, fourierCoeffOn_two_pi_eq]
  have hint_split : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) * f_sum x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) * ((Real.log ‖a‖ : ℝ) : ℂ) +
          ∑ j : Fin d,
            Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
              ((Real.log ‖circleMap 0 1 x - α j‖ : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp [f_sum]; rw [mul_add, Finset.mul_sum]
  rw [hint_split]
  have hi_const : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
        ((Real.log ‖a‖ : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_j : ∀ j : Fin d, IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
        ((Real.log ‖circleMap 0 1 x - α j‖ : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := by
    intro j
    have hmeas : Measurable
        (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          ((Real.log ‖circleMap 0 1 x - α j‖ : ℝ) : ℂ)) := by
      fun_prop
    have hdom := intervalIntegrable_abs_log_circleMap_sub_pow 1 (α j)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at hdom ⊢
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
      have hrw : -(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I) =
          (((-((n + 1 : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hrw]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_one]
  have hi_sum : IntervalIntegrable
      (fun x : ℝ ↦ ∑ j : Fin d,
        Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          ((Real.log ‖circleMap 0 1 x - α j‖ : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    (IntervalIntegrable.sum Finset.univ fun j _ ↦ hi_j j).congr fun x _ ↦ by
      simp [Finset.sum_apply]
  rw [intervalIntegral.integral_add hi_const hi_sum,
    intervalIntegral.integral_finsetSum fun j _ ↦ hi_j j, mul_add, Finset.mul_sum]
  have hconst0 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
        ((Real.log ‖a‖ : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have hexp_rw : (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I))) =
        fun x : ℝ ↦ Complex.exp (((-(n + 1 : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
      ext x; congr 1; push_cast; ring
    have hne0 : (-(n + 1 : ℤ) : ℤ) ≠ 0 := by omega
    rw [hexp_rw, integral_exp_int_mul_I]
    simp only [hne0, ↓reduceIte, zero_mul]
  rw [hconst0, mul_zero, zero_add]
  have hsum_fc : (∑ j : Fin d,
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
            ((Real.log ‖circleMap 0 1 x - α j‖ : ℝ) : ℂ)) =
      ∑ j : Fin d, -(starRingEnd ℂ (lam j)) ^ (n + 1) / (2 * (n + 1 : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← fourierCoeffOn_two_pi_eq]
    exact fourierCoeffOn_log_circleMap_sub (α j) n
  rw [hsum_fc]
  dsimp [powerSum, lam]
  rw [map_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_pow]

private lemma tsum_int_of_zero_and_symm {F : ℤ → ℝ} {c : ℝ} {u : ℕ → ℝ}
    (h0 : F 0 = c)
    (hpos : ∀ n : ℕ, F ((n + 1 : ℕ) : ℤ) = (1 / 4) * u n)
    (hneg : ∀ n : ℕ, F (-((n : ℤ) + 1)) = (1 / 4) * u n)
    (hu : Summable u) :
    (∑' i : ℤ, F i) = c + (1 / 2) * ∑' n : ℕ, u n := by
  have hsum_quarter : Summable (fun n : ℕ ↦ (1 / 4) * u n) := hu.mul_left (1 / 4)
  have hsum_neg : Summable (fun n : ℕ ↦ F (-((n : ℤ) + 1))) :=
    hsum_quarter.congr fun n ↦ (hneg n).symm
  have hsum_pos_shift : Summable (fun n : ℕ ↦ F ((n + 1 : ℕ) : ℤ)) :=
    hsum_quarter.congr fun n ↦ (hpos n).symm
  have hsum_nat : Summable (fun m : ℕ ↦ F (m : ℤ)) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ F (m : ℤ)) 1).mp hsum_pos_shift
  rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg, hsum_nat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, h0]
  simp_rw [hpos, hneg, tsum_mul_left]
  ring

/-- **Exact Parseval–Blaschke variance identity for a factored complex polynomial**:
if `p = C a * ∏ j : Fin d, (X - C (α j))` (`a ≠ 0`), then
`higherMahlerMeasure 2 p = p.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy d (diskRoot ∘ α)`. -/
theorem higherMahlerMeasure_two_of_eq_prod_roots {d : ℕ} {a : ℂ} (ha : a ≠ 0)
    (α : Fin d → ℂ) {p : ℂ[X]} (hp_eq : p = C a * ∏ j : Fin d, (X - C (α j))) :
    higherMahlerMeasure 2 p =
      p.logMahlerMeasure ^ 2 +
        (1 / 2) * outerPowerSumEnergy d (fun j ↦ diskRoot (α j)) := by
  have hp_ne : p ≠ 0 := by
    rw [hp_eq]
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr ha) ?_
    rw [Finset.prod_ne_zero_iff]
    exact fun j _ ↦ Polynomial.X_sub_C_ne_zero (α j)
  let g : ℝ → ℝ := fun θ ↦ Real.log ‖p.eval (circleMap 0 1 θ)‖
  let f : ℝ → ℂ := fun θ ↦ ((g θ : ℝ) : ℂ)
  have hf_meas : Measurable f := by dsimp [f, g]; fun_prop
  have hL2 : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable]
    have hint2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (intervalIntegrable_higherMahlerMeasure 2 p)
    refine hint2.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioc
    dsimp [f, g]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hparseval := tsum_sq_fourierCoeffOn Real.two_pi_pos hL2
  have hrhs_eq : (2 * Real.pi - 0)⁻¹ • (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2) =
      higherMahlerMeasure 2 p := by
    rw [sub_zero, smul_eq_mul, higherMahlerMeasure, Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [f, g]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hrhs_eq] at hparseval
  have hfc0 : fourierCoeffOn Real.two_pi_pos f 0 = ((p.logMahlerMeasure : ℝ) : ℂ) := by
    rw [fourierCoeffOn_two_pi_eq]
    have h1 : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((0 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) * f x) =
        (((∫ x in (0 : ℝ)..(2 * Real.pi), g x) : ℝ) : ℂ) := by
      simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
      exact intervalIntegral.integral_ofReal
    rw [h1, ← Complex.ofReal_mul]
    simp [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, g]
  let lam : Fin d → ℂ := fun j ↦ diskRoot (α j)
  have hfc_pos : ∀ n : ℕ,
      fourierCoeffOn Real.two_pi_pos f (n + 1 : ℤ) =
        -starRingEnd ℂ (powerSum d lam (n + 1)) / (2 * (n + 1 : ℂ)) :=
    fourierCoeffOn_factored_poly_pos ha α hp_eq hp_ne
  have hsq_pos : ∀ n : ℕ,
      ‖fourierCoeffOn Real.two_pi_pos f ((n + 1 : ℕ) : ℤ)‖ ^ 2 =
        (1 / 4) * (‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
    intro n
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
    rw [hcast, hfc_pos n, norm_div, norm_neg, RingHomIsometric.norm_map, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hn_norm : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
    have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [hn_norm, div_pow, mul_pow]
    field_simp [hn_ne]
    ring
  have hsq_neg : ∀ n : ℕ,
      ‖fourierCoeffOn Real.two_pi_pos f (-((n : ℤ) + 1))‖ ^ 2 =
        (1 / 4) * (‖powerSum d lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
    intro n
    have hsym := fourierCoeffOn_real_neg g ((n : ℤ) + 1)
    change fourierCoeffOn Real.two_pi_pos f (-((n : ℤ) + 1)) =
      starRingEnd ℂ (fourierCoeffOn Real.two_pi_pos f ((n : ℤ) + 1)) at hsym
    rw [hsym, RingHomIsometric.norm_map]
    have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hsq_pos n]
  have hle1 : ∀ j : Fin d, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one (α j)
  have hfc0_sq : ‖fourierCoeffOn Real.two_pi_pos f 0‖ ^ 2 = p.logMahlerMeasure ^ 2 := by
    rw [hfc0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hparseval]
  exact tsum_int_of_zero_and_symm hfc0_sq hsq_pos hsq_neg
    (summable_outerPowerSumEnergy_term d lam hle1)

/-- Enumeration of the `p.natDegree` complex roots of a polynomial `p : ℂ[X]`, counted
with multiplicity. -/
noncomputable def polyRoots (p : ℂ[X]) : Fin p.natDegree → ℂ :=
  fun j ↦ p.roots.toList.get
    (j.cast (by
      rw [Multiset.length_toList]
      exact (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)).symm))

lemma eq_C_leadingCoeff_mul_prod_polyRoots {p : ℂ[X]} (_hp : p ≠ 0) :
    p = C p.leadingCoeff * ∏ j : Fin p.natDegree, (X - C (polyRoots p j)) := by
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  conv_lhs => rw [hsplit]
  congr 1
  have hlen : p.roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
  conv_lhs => rw [← List.ofFn_get p.roots.toList]
  rw [List.map_ofFn, Fin.prod_ofFn]
  have hcongr := Fin.prod_congr' (M := ℂ[X])
    (fun j : Fin p.natDegree ↦ X - C (polyRoots p j)) hlen
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans hcongr
  dsimp [polyRoots]

lemma prod_norm_diskRoot_polyRoots_mul_mahlerMeasure_sq {p : ℂ[X]} (hp : p ≠ 0) :
    (∏ j : Fin p.natDegree, ‖diskRoot (polyRoots p j)‖) * p.mahlerMeasure ^ 2 =
      ‖p.leadingCoeff‖ * ‖p.coeff 0‖ := by
  have hlen : p.roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  have hmahler : p.mahlerMeasure =
      ‖p.leadingCoeff‖ * ∏ j : Fin p.natDegree, max (1 : ℝ) ‖polyRoots p j‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    congr 1
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
    conv_lhs => rw [← List.ofFn_get p.roots.toList]
    rw [List.map_ofFn, Fin.prod_ofFn]
    have hcongr := Fin.prod_congr' (M := ℝ)
      (fun j : Fin p.natDegree ↦ max (1 : ℝ) ‖polyRoots p j‖) hlen
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans hcongr
    dsimp [polyRoots]
  have hcoeff0 : ‖p.coeff 0‖ =
      ‖p.leadingCoeff‖ * ∏ j : Fin p.natDegree, ‖polyRoots p j‖ := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_polyRoots hp]
    simp only [eval_mul, eval_C, Polynomial.eval_prod, eval_sub, eval_X, zero_sub,
      norm_mul, norm_prod, norm_neg]
  rw [hmahler, hcoeff0, mul_pow, ← Finset.prod_pow]
  calc
    (∏ j : Fin p.natDegree, ‖diskRoot (polyRoots p j)‖) *
        (‖p.leadingCoeff‖ ^ 2 * ∏ j : Fin p.natDegree, (max (1 : ℝ) ‖polyRoots p j‖) ^ 2)
      = ‖p.leadingCoeff‖ ^ 2 *
          ((∏ j : Fin p.natDegree, ‖diskRoot (polyRoots p j)‖) *
            ∏ j : Fin p.natDegree, (max (1 : ℝ) ‖polyRoots p j‖) ^ 2) := by ring
    _ = ‖p.leadingCoeff‖ ^ 2 *
          ∏ j : Fin p.natDegree,
            (‖diskRoot (polyRoots p j)‖ * (max (1 : ℝ) ‖polyRoots p j‖) ^ 2) := by
          rw [← Finset.prod_mul_distrib]
    _ = ‖p.leadingCoeff‖ ^ 2 * ∏ j : Fin p.natDegree, ‖polyRoots p j‖ := by
          simp_rw [norm_diskRoot_mul_max_sq]
    _ = ‖p.leadingCoeff‖ * (‖p.leadingCoeff‖ * ∏ j : Fin p.natDegree, ‖polyRoots p j‖) := by ring

/-- **Exact Parseval–Blaschke variance decomposition for every nonzero complex polynomial**:
`higherMahlerMeasure 2 p = p.logMahlerMeasure ^ 2 + (1 / 2) * outerPowerSumEnergy d (diskRoot ∘ polyRoots)`. -/
theorem higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy {p : ℂ[X]} (hp : p ≠ 0) :
    higherMahlerMeasure 2 p =
      p.logMahlerMeasure ^ 2 +
        (1 / 2) * outerPowerSumEnergy p.natDegree (fun j ↦ diskRoot (polyRoots p j)) :=
  higherMahlerMeasure_two_of_eq_prod_roots
    (Polynomial.leadingCoeff_ne_zero.mpr hp) (polyRoots p)
    (eq_C_leadingCoeff_mul_prod_polyRoots hp)

end TruthMines.HigherMahlerMeasure
