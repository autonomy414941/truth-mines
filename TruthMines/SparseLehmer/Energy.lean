module

public import TruthMines.SparseLehmer.Kernel
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Positivity of the logarithmic energy matrix

The pointwise logarithm series identifies every finite quadratic form in
the pair energies with a sum of squares. The normalized angular moments will
also allow a Bessel bound for one entry of the matrix.
-/

@[expose] public noncomputable section

namespace TruthMines.SparseLehmer

open Real Finset
open scoped ComplexConjugate

variable {ι J : Type*}

def energy (s : Finset ι) (f g : ι → ℂ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, kernel (f x) (g y)

def moment (s : Finset ι) (f : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ s, f x ^ n

private lemma kernel_series {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ ↦ (u ^ n * conj (v ^ n)).re / n) (kernel u v) := by
  have hw : ‖u * conj v‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  simpa only [kernel, mul_pow, map_pow, Complex.div_natCast_re, Complex.neg_re, Complex.log_re]
    using Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hw)

theorem energy_series {s : Finset ι} {f g : ι → ℂ}
    (hf : ∀ x ∈ s, ‖f x‖ < 1) (hg : ∀ y ∈ s, ‖g y‖ < 1) :
    HasSum (fun n : ℕ ↦ (moment s f n * conj (moment s g n)).re / n) (energy s f g) := by
  have h := hasSum_sum (s := s) fun x hx ↦ hasSum_sum (s := s) fun y hy ↦
    kernel_series (hf x hx) (hg y hy)
  convert! h using 2 with n
  simp only [moment, map_sum, sum_mul, mul_sum, Complex.re_sum, sum_div]
  rw [sum_comm]

lemma energy_symm (s : Finset ι) (f g : ι → ℂ) : energy s f g = energy s g f := by
  rw [energy, energy, sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [kernel, kernel, ← Complex.norm_conj (1 - g x * conj (f y)), map_sub, map_mul, map_one,
    starRingEnd_self_apply, mul_comm]

lemma energy_nonneg {s : Finset ι} {f : ι → ℂ} (hf : ∀ x ∈ s, ‖f x‖ < 1) :
    0 ≤ energy s f f := by
  apply HasSum.nonneg _ (energy_series hf hf)
  intro n
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  positivity

theorem weighted_energy_nonneg (s : Finset ι) (t : Finset J) (f : J → ι → ℂ) (w : J → ℝ)
    (hf : ∀ i ∈ t, ∀ x ∈ s, ‖f i x‖ < 1) :
    0 ≤ ∑ i ∈ t, ∑ j ∈ t, (w i * w j) * energy s (f i) (f j) := by
  have h := hasSum_sum (s := t) fun i hi ↦ hasSum_sum (s := t) fun j hj ↦
    (energy_series (hf i hi) (hf j hj)).mul_left (w i * w j)
  apply HasSum.nonneg _ h
  intro n
  let z := ∑ i ∈ t, (w i : ℂ) * moment s (f i) n
  have he : 0 ≤ (z * conj z).re / (n : ℝ) := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    positivity
  apply he.trans_eq
  simp only [z, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum, Complex.re_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_div_assoc]

/-- Points on the unit circle at common radius `exp (-t)`, so each pair
carries damping `exp (-(2*t))`. The energy is not divided by `s.card`. -/
def circleEnergy (s : Finset ι) (f : ι → ℂ) (t : ℝ) : ℝ :=
  energy s (fun x ↦ (exp (-t) : ℂ) * f x) (fun x ↦ (exp (-t) : ℂ) * f x)

theorem circleEnergy_series {s : Finset ι} {f : ι → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x ∈ s, ‖f x‖ = 1) :
    HasSum (fun n : ℕ ↦ ‖moment s f n‖ ^ 2 * exp (- (2 * t * n)) / n)
      (circleEnergy s f t) := by
  have h (x) (hx : x ∈ s) := norm_radius ht (hf x hx)
  convert! energy_series h h using 2 with n
  have hm : moment s (fun x ↦ (exp (-t) : ℂ) * f x) n =
      (exp (-t) : ℂ) ^ n * moment s f n := by
    simp only [moment, mul_pow, mul_sum]
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hm, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_pow,
    ← exp_nat_mul, ← exp_nat_mul, mul_comm _ (‖moment s f n‖ ^ 2)]
  push_cast
  ring_nf

lemma circleEnergy_nonneg {s : Finset ι} {f : ι → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x ∈ s, ‖f x‖ = 1) : 0 ≤ circleEnergy s f t :=
  energy_nonneg fun x hx ↦ norm_radius ht (hf x hx)

end TruthMines.SparseLehmer
