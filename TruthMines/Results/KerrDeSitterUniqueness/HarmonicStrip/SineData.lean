module

public import Mathlib.Analysis.Fourier.AddCircle
public import TruthMines.Core.Analysis.FourierWeights
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Smooth odd periodic data and sine expansion

The coefficients are the native circle Fourier coefficients on the
interval of length \(2\pi\). Integration by parts controls every weighted
norm. Taking the odd part of complex Fourier inversion gives the
real sine expansion without choosing representatives of paired frequencies.
-/

@[expose] public noncomputable section
open scoped ContDiff BigOperators
open Set Filter Function MeasureTheory Complex AddCircle

namespace TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip

private def period : ℝ := 2 * Real.pi

private theorem period_pos : 0 < period := by unfold period; positivity

private instance periodFact : Fact (0 < period) := ⟨period_pos⟩

/-- Both signs of a nonzero integer are assigned the same positive frequency.
The zero index is harmless and is assigned frequency one. -/
def frequency (n : ℤ) : ℕ := max 1 n.natAbs

theorem frequency_pos (n : ℤ) : 0 < frequency n := by
  unfold frequency
  omega

private theorem frequency_eq {n : ℤ} (hn : n ≠ 0) : frequency n = n.natAbs := by
  unfold frequency
  have h : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  omega

private def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn (a := 0) (b := period) period_pos f n

private theorem coeff_lift (f : ℝ → ℂ) (hp : Periodic f period) (n : ℤ) :
    coeff f n = fourierCoeff hp.lift n := by
  rw [coeff, fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [sub_zero, zero_add, Periodic.lift_coe, fourier_coe_apply]

private theorem iterated_periodic {f : ℝ → ℂ} (hp : Periodic f period) (k : ℕ) :
    Periodic (iteratedDeriv k f) period := by
  intro x
  have h : (fun y => f (y + period)) = f := funext hp
  have hh := congrFun (iteratedDeriv_comp_add_const k f period) x
  rw [h] at hh
  exact hh.symm

private theorem coeff_bound {f : ℝ → ℂ} (hf : Continuous f) (hp : Periodic f period) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖coeff f n‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hp.isBounded_of_continuous period_pos.ne' hf)
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC _ (mem_range_self 0))
  refine ⟨C, hC0, fun n => ?_⟩
  rw [coeff, fourierCoeffOn_eq_integral]
  simp only [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr period_pos)]
  have H : ‖∫ x in 0..period, fourier (-n) (x : AddCircle (period - 0)) • f x‖ ≤
      C * period := by
    simpa only [sub_zero, abs_of_pos period_pos] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := period) (C := C)
        (f := fun x => fourier (-n) (x : AddCircle (period - 0)) • f x)
        (fun x _ => by
          rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
          exact hC _ (mem_range_self x)))
  calc
    _ ≤ (1 / period) * (C * period) :=
      mul_le_mul_of_nonneg_left H (one_div_nonneg.mpr period_pos.le)
    _ = C := by field_simp [period_pos.ne']

private theorem coeff_deriv {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hdf : Continuous (deriv f)) (hp : Periodic f period) {n : ℤ} (hn : n ≠ 0) :
    coeff (iteratedDeriv 1 f) n = (Complex.I * (n : ℂ)) * coeff f n := by
  have H := fourierCoeffOn_of_hasDerivAt (a := 0) (b := period)
    (f := f) (f' := deriv f) period_pos hn
    (fun x _ => (hf x).hasDerivAt) (hdf.intervalIntegrable 0 period)
  have he : f period = f 0 := by simpa using hp 0
  simp only [he, sub_self, mul_zero, zero_sub] at H
  change coeff f n = _ at H
  have hI : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
  rw [iteratedDeriv_one]
  change coeff f n = 1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
    -(((period : ℂ) - (0 : ℝ)) * coeff (deriv f) n) at H
  have hperiod : ((period : ℂ) - (0 : ℝ)) = 2 * (Real.pi : ℂ) := by simp [period]
  rw [hperiod] at H
  rw [H]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, (show (n : ℂ) ≠ 0 by exact_mod_cast hn)]

private theorem coeff_iterated {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f period) {n : ℤ} (hn : n ≠ 0) (k : ℕ) :
    coeff (iteratedDeriv k f) n = (Complex.I * (n : ℂ)) ^ k * coeff f n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ, ← iteratedDeriv_one (f := iteratedDeriv k f)]
      have hs : Differentiable ℝ (iteratedDeriv k f) := ContDiff.differentiable_iteratedDeriv k hf (by exact_mod_cast ENat.natCast_lt_top k)
      have hs' : Continuous (deriv (iteratedDeriv k f)) := by
        rw [← iteratedDeriv_succ]
        exact hf.continuous_iteratedDeriv (k+1) (by simp)
      rw [coeff_deriv hs hs' (iterated_periodic hp k) hn, ih, pow_succ]
      ring

private theorem coeff_rapid {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f period) (k : ℕ) :
    Summable (fun n : ℤ => (frequency n : ℝ)^k * ‖coeff f n‖) := by
  obtain ⟨C0, hC0, h0⟩ := coeff_bound hf.continuous hp
  obtain ⟨C, hC, h⟩ := coeff_bound
    (hf.continuous_iteratedDeriv (k+2) (by simp)) (iterated_periodic hp (k+2))
  let B := max C0 C
  have hB : 0 ≤ B := hC0.trans (le_max_left _ _)
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    ((TruthMines.Core.Analysis.summable_integerFourierWeight).mul_left (4*B))
  intro n
  have hfreq : 0 < (frequency n : ℝ) := by exact_mod_cast frequency_pos n
  have hwn : 1 + (n.natAbs : ℝ) ≤ 2 * (frequency n : ℝ) := by
    unfold frequency
    have h1 : (1 : ℝ) ≤ (max 1 n.natAbs : ℕ) := by exact_mod_cast le_max_left 1 n.natAbs
    have h2 : (n.natAbs : ℝ) ≤ (max 1 n.natAbs : ℕ) := by exact_mod_cast le_max_right 1 n.natAbs
    linarith
  have hh : (frequency n : ℝ)^(k+2) * ‖coeff f n‖ ≤ B := by
    by_cases hz : n = 0
    · subst n
      have H0 : ‖coeff f 0‖ ≤ B := (h0 0).trans (le_max_left C0 C)
      simpa only [frequency, Int.natAbs_zero, max_eq_left (by omega : 0 ≤ 1), Nat.cast_one, one_pow, one_mul] using H0
    · have H := h n
      rw [coeff_iterated hf hp hz, norm_mul, norm_pow, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, ← frequency_eq hz] at H
      exact H.trans (le_max_right C0 C)
  unfold TruthMines.Core.Analysis.integerFourierWeight
  rw [mul_one_div]
  apply (le_div_iff₀ (by positivity : 0 < (1 + (n.natAbs : ℝ))^2)).2
  calc
    _ ≤ ((frequency n : ℝ)^k * ‖coeff f n‖) * (2*(frequency n : ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwn _) (by positivity)
    _ = 4 * ((frequency n : ℝ)^(k+2) * ‖coeff f n‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)

private theorem coeff_inversion {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f period) (y : ℝ) :
    HasSum (fun n : ℤ => coeff f n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ))) (f y) := by
  let F : C(AddCircle period, ℂ) :=
    ⟨hp.lift, (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples period)).continuous_iff.2 hf.continuous⟩
  have hs : Summable (fun n => ‖coeff f n‖) := by simpa using coeff_rapid hf hp 0
  have h := has_pointwise_sum_fourier_series_of_summable (f := F)
    (show Summable (fourierCoeff F) by
      have he : fourierCoeff F = coeff f := funext fun n => (coeff_lift f hp n).symm
      rw [he]; exact hs.of_norm) (y : AddCircle period)
  convert h using 1
  · funext n
    rw [smul_eq_mul]
    change _ = fourierCoeff hp.lift n * _
    rw [← coeff_lift f hp n, fourier_coe_apply]
    congr 1
    unfold period
    push_cast
    field_simp [Real.pi_ne_zero, (show (Real.pi : ℂ) ≠ 0 from ofReal_ne_zero.mpr Real.pi_ne_zero)]
  · exact (hp.lift_coe y).symm

/-- Smooth real odd periodic data admit an absolutely convergent sine expansion,
with summable coefficients after multiplication by every polynomial frequency
weight. The integer index avoids a separate positive/negative reindexing. -/
theorem exists_sine_expansion {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) (ho : ∀ y, f (-y) = -f y) :
    ∃ a : ℤ → ℝ, (∀ k : ℕ, Summable (fun n => (frequency n : ℝ)^k * |a n|)) ∧
      ∀ y, HasSum (fun n => a n * Real.sin ((frequency n : ℝ)*y)) (f y) := by
  let g : ℝ → ℂ := fun y => f y
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hgp : Periodic g period := fun y => by change (f (y + 2 * Real.pi) : ℂ) = (f y : ℂ); rw [hp y]
  let a : ℤ → ℝ := fun n =>
    if n = 0 then 0 else if n < 0 then (coeff g n).im else -(coeff g n).im
  have ha : ∀ n, |a n| ≤ ‖coeff g n‖ := by
    intro n
    by_cases hn : n = 0
    · simp [a,hn]
    · by_cases hs : n < 0 <;> simp [a,hn,hs, abs_im_le_norm]
  refine ⟨a, fun k => Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (ha n) (by positivity)) (coeff_rapid hg hgp k),
    fun y => ?_⟩
  have h := (coeff_inversion hg hgp y).sub (coeff_inversion hg hgp (-y))
  have hr := Complex.reCLM.hasSum h
  have hz : (g y - g (-y)).re = 2 * f y := by simp [g, ho]; ring
  simp only [Complex.reCLM_apply] at hr
  rw [hz] at hr
  have hr' := hr.mul_left (1/2 : ℝ)
  convert hr' using 1
  · funext n
    have H (y : ℝ) : Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) =
        (Real.cos ((n : ℝ)*y) : ℂ) + (Real.sin ((n : ℝ)*y) : ℂ) * Complex.I := by
      rw [show Complex.I * (n : ℂ) * (y : ℂ) = ((n : ℝ)*y : ℝ) * Complex.I by push_cast; ring]
      simpa using Complex.exp_mul_I ((↑((n : ℝ)*y)) : ℂ)
    simp only [H, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero, zero_add]
    rw [mul_neg, Real.cos_neg, Real.sin_neg]
    by_cases hn : n = 0
    · subst n; simp [a, frequency]
    · rw [frequency_eq hn]
      by_cases hs : n < 0
      · have he : (n.natAbs : ℝ) = -(n : ℝ) := by
          rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hs)]
        simp only [a, hn, ite_false, hs, ite_true, he, neg_mul, Real.sin_neg]
        ring
      · have he : (n.natAbs : ℝ) = (n : ℝ) := by
          rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast le_of_not_gt hs)]
        simp only [a, hn, ite_false, hs, he]
        ring
  · ring

end TruthMines.Results.KerrDeSitterUniqueness.HarmonicStrip
