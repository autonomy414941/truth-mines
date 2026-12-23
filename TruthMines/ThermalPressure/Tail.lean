module

public import TruthMines.ThermalPressure.Transport
public import TruthMines.ThermalPressure.Plaquette

/-!
# Localizing the fluctuation in a transfer-ratio interval
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

variable (r q : ℝ)

/-- The low-ratio tail. It includes transitions with zero target value. -/
def below (p : ℕ) (r : ℝ) (A : H →L[ℂ] H) : ℝ :=
  portion T p (fun z => T.value z.2 < r * T.value z.1) A

theorem interval_sum (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (fun z : T.Index × T.Index => if r * T.value z.1 ≤ T.value z.2 ∧
      T.value z.2 ≤ q * T.value z.1 then T.weight p 0 0 A z else 0)
      (intervalMass T p r q A) :=
  portion_sum T _ hp A

private theorem weight_one_le (hp : 1 < p) (A : H →L[ℂ] H) (z : T.Index × T.Index)
    (h : q * T.value z.1 ≤ T.value z.2) :
    q * T.weight p 0 0 A z ≤ T.weight p 0 1 A z := by
  have hz := T.pos p (by omega)
  simp only [ThermalTransfer.weight, zero_add, mul_zero, add_zero, pow_zero, pow_one,
    Nat.sub_zero, mul_one]
  apply le_of_mul_le_mul_right _ hz
  field_simp
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg (T.nonneg z.1) (p-1))
  have he : T.value z.1 ^ p = T.value z.1 ^ (p-1) * T.value z.1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hh
    (sq_nonneg ‖⟪T.basis z.2, A (T.basis z.1)⟫_ℂ‖)]

/-- The adjacent-time fluctuation forces mass away from ratio one.
Only transitions below r remain to be estimated. -/
theorem interval_lower (hp : 1 < p) (hq : q ≤ 1) (A : H →L[ℂ] H) (hn : ‖A‖ ≤ 1) :
    thermalSq T p A - (T.pair p 0 1 A).re ≤
      1 - q + intervalMass T p r q A + below T p r A := by
  have hp' : 0 < p := by omega
  have h0 := thermalSq_weights T hp' A
  have h1 := (T.lehmann (p := p) (w := 0) (n := 1) (by omega) A).1
  have h2 := interval_sum T r q hp' A
  have h3 := portion_sum T (fun z => T.value z.2 < r * T.value z.1) hp' A
  have ht : q * thermalSq T p A ≤ (T.pair p 0 1 A).re +
      intervalMass T p r q A + below T p r A := by
    refine hasSum_le (fun z => ?_) (h0.mul_left q) ((h1.add h2).add h3)
    have h : (0:ℝ) ≤ T.weight p 0 0 A z := T.weight_nonneg hp' 0 0 A z
    have h' : (0:ℝ) ≤ T.weight p 0 1 A z := T.weight_nonneg hp' 0 1 A z
    have hq' := mul_le_mul_of_nonneg_right hq h
    rcases lt_or_ge (T.value z.2) (r * T.value z.1) with hl|hl
    · rw [ite_eq_left hl, ite_eq_right (not_and_of_not_left _ hl.not_ge)]
      linarith
    rw [ite_eq_right hl.not_gt]
    by_cases hu : T.value z.2 ≤ q * T.value z.1
    · rw [ite_eq_left (And.intro hl hu)]
      linarith
    rw [ite_eq_right (not_and_of_not_right _ hu), add_zero, add_zero]
    exact weight_one_le T q hp A z (le_of_not_ge hu)
  have hh := (thermalSq_le T hp' A).trans (pow_le_one₀ (norm_nonneg A) hn)
  linarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh)]

end TruthMines.ThermalPressure
