module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# An integral Gronwall inequality

The function in the hypothesis only needs to be integrable and bounded above, not continuous.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.NoSlipInviscidLimit

/-- If `y t ≤ A + K ∫₀ᵗ y` on `[0, T]` and `y` is bounded above, then `y ≤ 2 A exp (2 K T)`. -/
theorem integral_gronwall {y : ℝ → ℝ} {A B K T : ℝ} (hK : 0 < K) (hT : 0 ≤ T)
    (hint : ∀ t ∈ Icc 0 T, IntervalIntegrable y volume 0 t) (hB : ∀ t ∈ Icc 0 T, y t ≤ B)
    (hy0 : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hy : ∀ t ∈ Icc 0 T, y t ≤ A + K * ∫ s in 0..t, y s) :
    ∀ t ∈ Icc 0 T, y t ≤ 2 * A * Real.exp (2 * K * T) := by
  let g : ℝ → ℝ := fun t => Real.exp (-(2 * K * t)) * y t
  let S : ℝ := sSup (g '' Icc 0 T)
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hA : 0 ≤ A := by
    have := hy 0 h0
    rw [intervalIntegral.integral_same, mul_zero, add_zero] at this
    exact (hy0 0 h0).trans this
  have hne : (g '' Icc 0 T).Nonempty := ⟨g 0, mem_image_of_mem g h0⟩
  have hbdd : BddAbove (g '' Icc 0 T) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 : Real.exp (-(2 * K * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 2 * K * t := by have := ht.1; positivity
      linarith
    calc Real.exp (-(2 * K * t)) * y t ≤ 1 * y t := mul_le_mul_of_nonneg_right h1 (hy0 t ht)
      _ ≤ B := by rw [one_mul]; exact hB t ht
  have hS : ∀ t ∈ Icc 0 T, y t ≤ S * Real.exp (2 * K * t) := by
    intro t ht
    have h1 : g t ≤ S := le_csSup hbdd (mem_image_of_mem g ht)
    calc y t = g t * Real.exp (2 * K * t) := by
          simp only [g]
          rw [mul_right_comm, ← Real.exp_add]
          simp
      _ ≤ S * Real.exp (2 * K * t) := by gcongr
  have hS0 : 0 ≤ S := by
    have h1 : g 0 ≤ S := le_csSup hbdd (mem_image_of_mem g h0)
    have h2 : 0 ≤ g 0 := mul_nonneg (Real.exp_pos _).le (hy0 0 h0)
    exact h2.trans h1
  have hexp : ∀ t, ∫ s in 0..t, S * Real.exp (2 * K * s) =
      S * ((Real.exp (2 * K * t) - 1) / (2 * K)) := by
    intro t
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun s => Real.exp s) (by positivity : 2 * K ≠ 0),
      integral_exp, smul_eq_mul, mul_zero, Real.exp_zero, inv_mul_eq_div]
  have hstep : ∀ t ∈ Icc 0 T, g t ≤ A + S / 2 := by
    intro t ht
    have h1 : ∫ s in 0..t, y s ≤ S * ((Real.exp (2 * K * t) - 1) / (2 * K)) := by
      rw [← hexp t]
      refine intervalIntegral.integral_mono_on ht.1 (hint t ht)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
      exact hS s ⟨hs.1, hs.2.trans ht.2⟩
    have h2 : y t ≤ A + S / 2 * (Real.exp (2 * K * t) - 1) := by
      calc y t ≤ A + K * ∫ s in 0..t, y s := hy t ht
        _ ≤ A + K * (S * ((Real.exp (2 * K * t) - 1) / (2 * K))) := by gcongr
        _ = A + S / 2 * (Real.exp (2 * K * t) - 1) := by field_simp
    have h3 : 1 ≤ Real.exp (2 * K * t) := by
      rw [Real.one_le_exp_iff]
      have := ht.1
      positivity
    calc g t ≤ Real.exp (-(2 * K * t)) * (A + S / 2 * (Real.exp (2 * K * t) - 1)) := by
          simp only [g]
          gcongr
      _ ≤ Real.exp (-(2 * K * t)) * ((A + S / 2) * Real.exp (2 * K * t)) := by
          gcongr
          nlinarith
      _ = (A + S / 2) * (Real.exp (-(2 * K * t)) * Real.exp (2 * K * t)) := by ring
      _ = A + S / 2 := by
          rw [← Real.exp_add]
          simp
  have hSle : S ≤ A + S / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hstep t ht
  intro t ht
  calc y t ≤ S * Real.exp (2 * K * t) := hS t ht
    _ ≤ 2 * A * Real.exp (2 * K * T) := by
        have h1 : S ≤ 2 * A := by linarith
        have h2 : 2 * K * t ≤ 2 * K * T := by
          have := ht.2
          gcongr
        gcongr

end TruthMines.NoSlipInviscidLimit
