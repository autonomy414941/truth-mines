module

public import TruthMines.ThermalPressure.Tail

/-!
# A transfer band from two delayed moments
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

private theorem ratio_difference {x r q : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (h : q ≤ 1) (n k : ℕ) :
    x^n - x^(n+k) ≤ (r^n + (1-q^k)) + if r ≤ x ∧ x ≤ q then 1 else 0 := by
  have hq' := pow_le_one₀ hq h (n := k)
  have hr' := pow_nonneg hr n
  have hx' := pow_nonneg hx (n+k)
  by_cases hb : r ≤ x ∧ x ≤ q
  · rw [ite_eq_left hb]
    linarith [pow_le_one₀ hx (hb.2.trans h) (n := n)]
  rw [ite_eq_right hb, add_zero, pow_add]
  rcases le_total x r with hl|hl
  · rw [← pow_add]
    linarith [pow_le_pow_left₀ hx hl n]
  have hu := lt_of_not_ge fun hxq => hb ⟨hl,hxq⟩
  rcases le_total x 1 with h1|h1
  · have hp := mul_le_mul (pow_le_one₀ hx h1 (n := n))
      (sub_le_sub_left (pow_le_pow_left₀ hq hu.le k) 1)
      (sub_nonneg.mpr (pow_le_one₀ hx h1)) zero_le_one
    linarith
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := k) h1) (pow_nonneg hx n)]

private theorem delay_weight (A : H →L[ℂ] H) (z : T.Index × T.Index) {n : ℕ}
    (hn : n < p) :
    T.weight p 0 n A z = (T.value z.2 / T.value z.1)^n * T.weight p 0 0 A z := by
  simp only [ThermalTransfer.weight, mul_zero, zero_add, Nat.sub_zero, pow_zero, mul_one]
  rcases (T.nonneg z.1).eq_or_lt with hz|hz
  · simp only [← hz, zero_pow (by omega : p-n ≠ 0), zero_pow (by omega : p ≠ 0),
      zero_mul, zero_div, mul_zero]
  rw [show T.value z.1^p = T.value z.1^(p-n)*T.value z.1^n by
    rw [← pow_add, Nat.sub_add_cancel hn.le]]
  have hp := T.pos p (by omega)
  rw [div_pow]
  field_simp

/-- Positive spectral weight above r is necessary to sustain a delayed
difference. Ratios greater than one are allowed and contribute with a
favorable sign. -/
theorem delayed_difference {n k : ℕ} (hn : n+k < p) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (h : q ≤ 1) (A : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) :
    (T.pair p 0 n A).re - (T.pair p 0 (n+k) A).re ≤
      (r^n + (1-q^k)) + intervalMass T p r q A := by
  have hp : 0 < p := by omega
  have hb : thermalSq T p A ≤ 1 :=
    (thermalSq_le T hp A).trans (pow_le_one₀ (norm_nonneg A) ha)
  have h0 : 0 ≤ r^n + (1-q^k) :=
    add_nonneg (pow_nonneg hr n) (sub_nonneg.mpr (pow_le_one₀ hq h))
  refine le_trans ?_ (add_le_add_left ((mul_le_mul_of_nonneg_left hb h0).trans_eq (mul_one _)) _)
  refine hasSum_le (fun z => ?_)
    (((T.lehmann (p := p) (w := 0) (n := n) (by omega) A).1).sub
      (T.lehmann (p := p) (w := 0) (n := n+k) (by omega) A).1)
    (((thermalSq_weights T hp A).mul_left (r^n + (1-q^k))).add (interval_sum T r q hp A))
  rw [delay_weight T A z (by omega : n < p), delay_weight T A z hn, ← sub_mul]
  have hw : (0 : ℝ) ≤ T.weight p 0 0 A z := T.weight_nonneg hp _ _ _ z
  rcases (T.nonneg z.1).eq_or_lt with hz|hz
  · have he : T.weight p 0 0 A z = 0 := by
      rw [weight_eq, ← hz, zero_pow hp.ne', zero_div, zero_mul]
    simp [he]
  have hx := div_nonneg (T.nonneg z.2) hz.le
  have hh := mul_le_mul_of_nonneg_right (ratio_difference hx hr hq h n k) hw
  simpa only [add_mul, ite_mul, one_mul, zero_mul, le_div_iff₀ hz, div_le_iff₀ hz] using hh

end TruthMines.ThermalPressure
