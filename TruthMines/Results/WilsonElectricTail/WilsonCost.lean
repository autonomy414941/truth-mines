module

public import TruthMines.Results.WilsonElectricTail.Coefficients
public import TruthMines.Results.WilsonElectricTail.Double

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

/-- Exact exponential generating function of the majorant. -/
theorem exp_dim (x : ℝ) :
    HasSum (fun m : ℕ => ((m : ℝ)+1) * (x^m / m.factorial)) ((x+1) * Real.exp x) := by
  have e : HasSum (fun m : ℕ => x^m / m.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h : HasSum (fun m : ℕ => (m : ℝ) * (x^m / m.factorial)) (x * Real.exp x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    convert e.mul_left x using 1
    funext m
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  simpa only [add_mul, one_mul] using h.add e

theorem term_norm {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    ‖wilsonNormalizedCharacterTermContinuous b m‖ ≤
      ((m : ℝ)+1) * ((b/2)^m / m.factorial) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖(((m+1 : ℕ) : ℝ) * wilsonNormalizedCoeff m b) * χ m x‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, wilsonNormalizedCoeff_eq_normalizedRatio m hb,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (normalizedRatio_nonneg m hb))]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (ratio_upper hb m) (Nat.cast_nonneg (m+1)))
    (abs_spinCharacter_le m x) (abs_nonneg _) (by unfold mainTerm; positivity)).trans_eq
  unfold mainTerm
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

def price (b r : ℝ) := (b*r/2 + 1) * Real.exp (b*r/2)

def kernel (b : ℝ) : FunG := ⟨W b, cW b⟩

theorem Cost.wilson {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    Cost r (price b r) (kernel b) := by
  refine ⟨hr, by unfold price; positivity, fun L c hc ht => ?_⟩
  have h := (hasSum_wilsonNormalizedCharacterExpansion_uniform hb.le).map L L.continuous
  have e : |L (wilsonNormalizedKernelContinuous b)| ≤ c * price b r := by
    rw [← Real.norm_eq_abs]
    apply h.norm_le_of_bounded ((exp_dim (b*r/2)).mul_left c)
    intro i
    rw [Real.norm_eq_abs]
    apply (ht i (wilsonNormalizedCharacterTermContinuous b i) ((Band.spin i).scale _)).trans
    apply (mul_le_mul_of_nonneg_left (term_norm hb.le i) (by positivity : 0 ≤ c * r^i)).trans_eq
    rw [show b*r/2 = b/2*r by ring, mul_pow]
    ring
  have h0 := wilsonCharacterCoeff_pos 0 hb
  have ek : kernel b = wilsonCharacterCoeff 0 b • wilsonNormalizedKernelContinuous b := by
    ext x
    change W b x = wilsonCharacterCoeff 0 b * ((wilsonCharacterCoeff 0 b)⁻¹ * W b x)
    rw [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  rw [ek, map_smul, smul_eq_mul, abs_mul, abs_of_pos h0]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coeff_zero_le hb.le)).trans e

end TruthMines.Results.WilsonElectricTail
