module

public import TruthMines.Results.MontgomeryPairs.Positivity
public import TruthMines.Results.MontgomeryPairs.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone primitives and smoothed endpoints

The primitives in this file are unnormalized. Smoothing a primitive
changes each wave into the previously bounded product of sinc factors.
-/

@[expose] public section

noncomputable section

open Finset Real MeasureTheory

namespace TruthMines.Results.MontgomeryPairs.Spectrum

def primitiveSum (z : Spectrum) (T t : ℝ) : ℝ :=
  ∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), z.weight i j * wave (z.freq T i j) t

def damped (z : Spectrum) (T r t : ℝ) : ℝ :=
  ∑ i ∈ range (z.n T), ∑ j ∈ range (z.n T), z.weight i j * smooth (z.freq T i j) r t

variable (z : Spectrum) {T r : ℝ}

theorem primitive_zero (T : ℝ) : z.primitiveSum T 0 = 0 := by
  have eq (x : ℝ) : wave x 0 = 0 := by simp [wave]
  simp [primitiveSum, eq]

private theorem primitive_cont (T : ℝ) : Continuous (z.primitiveSum T) :=
  continuous_finsetSum _ (fun _ _ => continuous_finsetSum _ (fun _ _ =>
    continuous_const.mul (wave_cont _)))

theorem integral_statistic (T a b : ℝ) :
    (∫ t in a..b, z.statistic T t) =
      (z.primitiveSum T b - z.primitiveSum T a) / mainTerm T := by
  let s := range (z.n T)
  let f (i j : ℕ) (t : ℝ) := z.weight i j * cos (t * z.freq T i j)
  have hc (i j : ℕ) : Continuous (f i j) := by unfold f; fun_prop
  have hh (i : ℕ) : Continuous (fun t => ∑ j ∈ s, f i j t) :=
    continuous_finsetSum _ (fun _ _ => hc _ _)
  have he (i : ℕ) := intervalIntegral.integral_finsetSum
    (μ := volume) (a := a) (b := b) (s := s) (fun j _ => (hc i j).intervalIntegrable a b)
  change (∫ t in a..b, (∑ i ∈ s, ∑ j ∈ s, f i j t) / mainTerm T) = _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (s := s) (fun i _ => (hh i).intervalIntegrable _ _)]
  simp only [he,f,intervalIntegral.integral_const_mul,integral_cosine,mul_sub,
    sum_sub_distrib,primitiveSum,s]

theorem primitive_mono (hT : 1 < T) : Monotone (z.primitiveSum T) := by
  intro a b hab
  have he := intervalIntegral.integral_nonneg (μ := volume) hab
    (f := z.statistic T) (fun t _ => z.statistic_nonneg hT t)
  rw [integral_statistic, le_div_iff₀ (mainTerm_pos hT), zero_mul] at he
  exact sub_nonneg.mp he

private theorem integral_primitive (T t : ℝ) (hr : 0 < r) :
    (∫ u in t-r..t+r, z.primitiveSum T u) = (2*r) * z.damped T r t := by
  let s := range (z.n T)
  let f (i j : ℕ) (u : ℝ) := z.weight i j * wave (z.freq T i j) u
  have hc (i j : ℕ) : Continuous (f i j) := continuous_const.mul (wave_cont _)
  have hh (i : ℕ) : Continuous (fun t => ∑ j ∈ s, f i j t) :=
    continuous_finsetSum _ (fun _ _ => hc _ _)
  have he (i : ℕ) := intervalIntegral.integral_finsetSum
    (μ := volume) (a := t-r) (b := t+r) (s := s) (fun j _ => (hc i j).intervalIntegrable _ _)
  change (∫ u in t-r..t+r, ∑ i ∈ s, ∑ j ∈ s, f i j u) = _
  rw [intervalIntegral.integral_finsetSum (s := s) (fun i _ => (hh i).intervalIntegrable _ _)]
  simp only [he,f,intervalIntegral.integral_const_mul,integral_wave _ _ hr,
    mul_left_comm (z.weight _ _) (2*r),← mul_sum,damped,s]

private theorem bracket (hT : 1 < T) (hr : 0 < r) (t : ℝ) :
    z.primitiveSum T (t-r) ≤ z.damped T r t ∧ z.damped T r t ≤ z.primitiveSum T (t+r) := by
  have hb : t-r ≤ t+r := by linarith
  have hi := (z.primitive_cont T).intervalIntegrable (μ := volume) (t-r) (t+r)
  have h₁ := intervalIntegral.integral_mono_on hb intervalIntegrable_const hi
    (fun _ h => z.primitive_mono hT h.1)
  have h₂ := intervalIntegral.integral_mono_on hb hi intervalIntegrable_const
    (fun _ h => z.primitive_mono hT h.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_primitive _ _ _ hr,
    show t+r-(t-r) = 2*r by ring] at h₁ h₂
  exact ⟨le_of_mul_le_mul_left h₁ (by positivity),le_of_mul_le_mul_left h₂ (by positivity)⟩

theorem upper_smoothing (hT : 1 < T) (hr : 0 < r) (a b : ℝ) :
    z.primitiveSum T b - z.primitiveSum T a ≤ z.damped T r (b+r) - z.damped T r (a-r) := by
  have hl := (z.bracket hT hr (b+r)).1
  have hu := (z.bracket hT hr (a-r)).2
  rw [add_sub_cancel_right] at hl
  rw [sub_add_cancel] at hu
  exact sub_le_sub hl hu

theorem lower_smoothing (hT : 1 < T) (hr : 0 < r) (t : ℝ) :
    z.damped T r (t-r) ≤ z.primitiveSum T t := by
  simpa only [sub_add_cancel] using (z.bracket hT hr (t-r)).2

end TruthMines.Results.MontgomeryPairs.Spectrum
