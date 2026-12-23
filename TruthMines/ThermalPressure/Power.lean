module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.RestrictedMoments

/-!
# Exponential moments and spectral support
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open MeasureTheory Filter Topology

private theorem tangent_bound {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (n : ℕ) :
    ((n:ℝ)+1) * r^n * max (x-r) 0 ≤ x^(n+1) := by
  rcases le_total x r with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact pow_nonneg hx _
  rw [max_eq_left (sub_nonneg.mpr h)]
  induction n with
  | zero => simpa using sub_le_self x hr
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hr
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h (n+1)) (sub_nonneg.mpr h)
    rw [pow_succ r] at h2
    rw [Nat.cast_succ, pow_succ r, pow_succ x (n+1)]
    linarith

/-- Control of the moments by a pure exponential locates the support,
including the endpoint. Use this on the restriction below one. -/
theorem support_of_power {r B : ℝ} (hr : 0 < r) (ν : Measure unitInterval)
    [IsFiniteMeasure ν] (h : ∀ n : ℕ, (∫ t, t.val ^ (n+1) ∂ν) ≤ B * r^(n+1)) :
    ∀ᵐ t ∂ν, t.val ≤ r := by
  let f (t : unitInterval) := max (t.val-r) 0
  have hf : Integrable f ν :=
    ((continuous_subtype_val.sub continuous_const).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 (n : ℕ) : ((n:ℝ)+1) * (∫ t, f t ∂ν) ≤ B * r := by
    apply le_of_mul_le_mul_left _ (pow_pos hr n)
    rw [← mul_assoc, mul_comm (r^n) _, ← integral_const_mul,
      show r^n * (B*r) = B*r^(n+1) by ring]
    refine le_trans ?_ (h n)
    apply integral_mono (hf.const_mul _)
      ((continuous_subtype_val.pow _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    exact fun t => tangent_bound hr.le t.property.1 n
  have hn : ∀ t, 0 ≤ f t := fun _ => le_max_right _ _
  have he : (∫ t, f t ∂ν) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    by_contra! hp
    obtain ⟨n, hlt⟩ := exists_nat_gt (B*r/(∫ t, f t ∂ν))
    have hu := (div_lt_iff₀ hp).mp hlt
    linarith [h0 n]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hf).mp he] with t ht
  apply sub_nonpos.mp
  exact (le_max_left _ _).trans_eq ht

end TruthMines.ThermalPressure
