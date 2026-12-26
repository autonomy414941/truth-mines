module

public import TruthMines.Core.NumberTheory.MahlerMeasure.AngularBessel
public import TruthMines.Results.SparseLehmer.Transfer
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An angular energy bound depending on the support

First use the squared angular moments at smoothing scale `k/d`, then
transfer to the small common scale used for taking prime powers.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Core.NumberTheory.MahlerMeasure.LogKernel Real Polynomial Finset Filter

variable {ι : Type*} {s : Finset ι} {f : ι → ℂ} {k : ℕ}

private lemma moment_bound {t : ℝ} (ht : 0 < t) (z : ℂ) (n : ℕ) :
    ‖z‖ ^ 2 * exp (-(2 * t * n)) / n ≤ (1 / t) * ‖z / (n : ℂ)‖ ^ 2 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : t * n * exp (-(2 * t * n)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    nlinarith [add_one_le_exp (2 * t * n)]
  rw [norm_div, Complex.norm_natCast, div_pow]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖z‖)]

private lemma coarse_energy (hf : ∀ x ∈ s, f x ≠ 0)
    (hk : #(∏ x ∈ s, (X - C (f x))).support ≤ k) {t : ℝ} (ht : 0 < t) :
    circleEnergy s (phase ∘ f) t ≤ 1 / t * ((k + 1 : ℝ) * π) ^ 2 := by
  have hphase : ∀ x ∈ s, ‖(phase ∘ f) x‖ = 1 := fun x hx ↦ phase_norm (hf x hx)
  apply le_of_tendsto (circleEnergy_series ht hphase).tendsto_sum_nat
  filter_upwards [eventually_gt_atTop 0] with N hN
  let S := (range N).erase 0
  have hS (i : ℕ) (hi : i ∈ S) : 0 < i := Nat.pos_of_ne_zero (mem_erase.mp hi).1
  have h := mul_le_mul_of_nonneg_left (sparse_bessel hf hk S hS) (by positivity : 0 ≤ 1 / t)
  rw [mul_sum] at h
  refine le_trans ?_ h
  rw [← add_sum_erase _ _ (mem_range.mpr hN)]
  simp only [Nat.cast_zero, div_zero, zero_add]
  exact sum_le_sum fun n _ ↦ moment_bound ht _ n

/-- At the small smoothing scale the angular energy is of order `dk log m`,
where `m` will be a constant multiple of `k`. -/
theorem sparse_energy (hf : ∀ x ∈ s, f x ≠ 0)
    (hk : #(∏ x ∈ s, (X - C (f x))).support ≤ k)
    (hd : 0 < #s) (hk1 : 1 ≤ k) (hkd : k ≤ 2 * #s) {m t : ℝ}
    (ht : 0 < t) (hm : 1 ≤ log m) (hm' : 0 < m)
    (htk : t * #s ≤ k) (hkt : (k : ℝ) ≤ m ^ 4 * (t * #s)) :
    circleEnergy s (phase ∘ f) t ≤ 2200 * k * #s * log m := by
  have hd' : 0 < (#s : ℝ) := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkd' : (k : ℝ) ≤ 2 * #s := by exact_mod_cast hkd
  let b := (k : ℝ) / #s
  have hb : 0 < b := div_pos (by linarith) hd'
  have hb' : b ≤ 2 := (div_le_iff₀ hd').mpr hkd'
  have hb1 : t ≤ b := (le_div_iff₀ hd').mpr htk
  have hb2 : b ≤ m ^ 4 * t := (div_le_iff₀ hd').mpr (by rwa [mul_assoc])
  have he : circleEnergy s (phase ∘ f) b ≤ 64 * k * #s := by
    apply (coarse_energy hf hk hb).trans
    have hpi : ((k + 1 : ℝ) * π) ^ 2 ≤ (8 * (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [pi_lt_four]) _
    apply (mul_le_mul_of_nonneg_left hpi (by positivity : 0 ≤ 1 / b)).trans_eq
    dsimp [b]
    have hk0 : 0 < (k : ℝ) := by linarith
    field_simp
    norm_num
  have hphase : ∀ x ∈ s, ‖(phase ∘ f) x‖ = 1 := fun x hx ↦ phase_norm (hf x hx)
  apply (transfer_circleEnergy hphase ht hb1 hb' hm hm' hb2).trans
  have heq : (#s : ℝ) ^ 2 * b = k * (#s : ℝ) := by dsimp [b]; field_simp
  rw [heq]
  have hL : 0 ≤ log m := by linarith
  have he' := mul_le_mul_of_nonneg_left he hL
  have hmul := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ k * (#s : ℝ)) hm
  linarith [show (0 : ℝ) ≤ k * (#s : ℝ) by positivity]

end TruthMines.Results.SparseLehmer
