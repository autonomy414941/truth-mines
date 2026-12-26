module

public import TruthMines.Results.EFunctions.Statement
public import TruthMines.Results.EFunctions.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Evaluation at one and a weighted tail estimate -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Finset
open scoped Nat

variable {a b : Series}

lemma rat_norm (q : ℚ) : ‖(q : ℂ)‖ = ‖q‖ := by
  rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]

lemma exp_sum (G : ℝ) : HasSum (fun n : ℕ => G^n / n !) (Real.exp G) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp G

lemma Arithmetic.summable (h : Arithmetic a) : Summable fun n : ℕ => ‖(↑(coeff n a) : ℂ)‖ := by
  obtain ⟨H,h⟩ := h
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((exp_sum H).mul_left H).summable
  intro n
  rw [rat_norm, coeff_jet, norm_div, norm_nat, ← mul_div_assoc, ← pow_succ']
  exact div_le_div_of_nonneg_right (h.norm n) (by positivity)

lemma Arithmetic.hasSum (h : Arithmetic a) : HasSum (fun n : ℕ => (↑(coeff n a) : ℂ)) (value a) :=
  h.summable.of_norm.hasSum

lemma value_add (ha : Arithmetic a) (hb : Arithmetic b) : value (a+b) = value a + value b := by
  simpa only [value, map_add, Rat.cast_add] using (ha.hasSum.add hb.hasSum).tsum_eq

lemma value_mul (ha : Arithmetic a) (hb : Arithmetic b) : value (a*b) = value a * value b := by
  rw [value, value, value, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    ha.summable hb.summable]
  simp only [coeff_mul, Rat.cast_sum, Rat.cast_mul]

lemma value_sum {I : Type} {s : Finset I} {f : I → Series} (h : ∀ i ∈ s, Arithmetic (f i)) :
    value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) := by
  simpa only [value, map_sum, Rat.cast_sum] using
    (hasSum_sum (s := s) (fun i hi => (h i hi).hasSum)).tsum_eq

lemma value_poly (p : Poly) : value p = ((p.eval 1 : ℚ) : ℂ) := by
  rw [value, Polynomial.eval_eq_sum_range, Rat.cast_sum, tsum_eq_sum (s := range (p.natDegree+1))]
  · simp
  intro n hn
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
    (by simp at hn; omega : p.natDegree < n), Rat.cast_zero]

lemma value_smul (p : Poly) (h : Arithmetic a) :
    value (p • a) = (↑(p.eval 1) : ℂ) * value a := by
  change value (↑p * a) = _
  rw [value_mul (arithmetic_poly p) h, value_poly]

/-- A prefix of zero coefficients pays for its full weight after multiplying
by t to the power of that weight. A fixed loss H costs t^H. -/
theorem weighted_tail {s H t : ℕ} {B G : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (ha : Arithmetic a) (hb : ∀ n : ℕ, ‖jet n a‖ ≤ B * G^n) (hz : X^(s-H) ∣ a) :
    (t : ℝ)^s * ‖value a‖ ≤ (t : ℝ)^H * B * Real.exp (t*G) := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hu := ha.hasSum.mul_left (((t : ℝ)^s : ℝ) : ℂ)
  have he := (exp_sum (t*G)).mul_left ((t : ℝ)^H*B)
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (t : ℝ)^s), ← Complex.norm_real, ← norm_mul]
  apply hu.norm_le_of_bounded he
  intro n
  by_cases hn : n < s-H
  · rw [X_pow_dvd_iff.mp hz n hn, Rat.cast_zero, mul_zero, norm_zero]
    positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), rat_norm, coeff_jet,
    norm_div, norm_nat, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hl := pow_le_pow_right₀ ht' (by omega : s ≤ H+n)
  exact (mul_le_mul hl (hb n) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by rw [pow_add,mul_pow]; ring))

end TruthMines.EFunctions
