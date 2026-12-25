module

public import TruthMines.Results.MontgomeryPairs.Global
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity of Montgomery's statistic

The Cauchy weight is a cosine transform of a positive exponential.
Each finite cosine sum of differences is a sum of two squares.
-/

@[expose] public section

open Real Set Finset MeasureTheory

namespace TruthMines.Results.MontgomeryPairs

private theorem transform (y : ℝ) :
    IntegrableOn (fun t => exp (-t) * cos (y/2*t)) (Ioi (0 : ℝ)) ∧
    (∫ t in Ioi (0 : ℝ), exp (-t) * cos (y/2*t)) = 4/(4+y^2) := by
  let a := Complex.mk (-1) (y/2)
  have ha : a.re < 0 := by norm_num [a]
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have eq : (fun t : ℝ => exp (-t) * cos (y/2*t)) =
      (fun t : ℝ => RCLike.re (Complex.exp (a*t))) := by
    funext t
    simp [RCLike.re_to_complex, Complex.exp_re, a]
  rw [eq]
  refine ⟨hi.integrable.re,?_⟩
  rw [integral_re hi, integral_exp_mul_complex_Ioi ha, RCLike.re_to_complex]
  simp [Complex.div_re, Complex.normSq_apply, a]
  field_simp
  ring

private theorem cosine_sum (s : Finset ℕ) (u : ℕ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, cos (u i-u j) := by
  simp only [cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem paired_sum (s : Finset ℕ) (u v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, cos (u i-u j) * cos (v i-v j) := by
  have hp := add_nonneg (cosine_sum s (fun i => u i+v i)) (cosine_sum s (fun i => u i-v i))
  have eq (a b c d : ℝ) :
      cos (a+c-(b+d)) + cos (a-c-(b-d)) = 2 * (cos (a-b) * cos (c-d)) := by
    rw [show a+c-(b+d) = (a-b)+(c-d) by ring, show a-c-(b-d) = (a-b)-(c-d) by ring,
      cos_add, cos_sub (a-b) (c-d)]
    ring
  simp only [← sum_add_distrib,eq,← mul_sum] at hp
  linarith

theorem Spectrum.statistic_nonneg (z : Spectrum) {T : ℝ} (hT : 1 < T) (α : ℝ) :
    0 ≤ z.statistic T α := by
  let s := range (z.n T)
  let f (i j : ℕ) (t : ℝ) := exp (-t) * cos ((z.γ i-z.γ j)/2*t) * cos (α*z.freq T i j)
  have hi (i j : ℕ) : IntegrableOn (f i j) (Ioi 0) :=
    (transform (z.γ i-z.γ j)).1.integrable.mul_const _
  have hn (t : ℝ) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j t := by
    have eq (i j : ℕ) : f i j t = exp (-t) *
        (cos (z.γ i/2*t-z.γ j/2*t) * cos (α*(log T*z.γ i)-α*(log T*z.γ j))) := by
      unfold f
      rw [Spectrum.freq, sub_div, sub_mul, mul_sub, mul_sub, mul_assoc]
    simp only [eq,← mul_sum]
    exact mul_nonneg (exp_pos _).le (paired_sum s (fun i => z.γ i/2*t) (fun i => α*(log T*z.γ i)))
  have hh := integral_nonneg (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t => ∑ i ∈ s, ∑ j ∈ s, f i j t) hn
  rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hi i j))] at hh
  have he (i j : ℕ) : (∫ t in Ioi (0:ℝ), f i j t) = z.weight i j * cos (α*z.freq T i j) := by
    unfold f
    rw [integral_mul_const,(transform _).2]
    rfl
  have he' (i : ℕ) := integral_finsetSum s (fun j _ => (hi i j).integrable)
  simp only [he',he] at hh
  exact div_nonneg hh (mainTerm_pos hT).le

end TruthMines.Results.MontgomeryPairs
