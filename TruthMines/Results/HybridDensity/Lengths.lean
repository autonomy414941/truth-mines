module

public import TruthMines.Results.HybridDensity.Exponents

/-! # The four scalar estimates for the two applications of the band criterion -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

private theorem rpow_twice {T : ℝ} (h : 0 < T) (a : ℝ) :
    (T ^ a) ^ 2 = T ^ (2 * a) := by rw [sq, ← Real.rpow_add h, two_mul]

namespace Margins

variable {d : ℕ} {η σ₀ ε σ V T J : ℝ} (h : Margins d η σ₀ ε)
include h

theorem cutoff_lengths (hT : 1 ≤ T) :
    1 ≤ T ^ (η / 16) ∧ T ^ (η / 16) ≤ T ^ lengthExp d η := by
  exact ⟨Real.one_le_rpow hT (by linarith [h.pos]),
    Real.rpow_le_rpow_of_exponent_le hT (by linarith [h.small, h.length_lower])⟩

omit h in
theorem small_band_line (hT : 1 ≤ T) :
    (T ^ (η / 16)) ^ (-η) * T ^ (2 * saving η) ≤ (T ^ (-saving η)) ^ 2 := by
  have ht : 0 < T := by linarith
  rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht, rpow_twice ht]
  exact le_of_eq (congrArg (fun a : ℝ => T ^ a) (by unfold saving; ring))

theorem small_band_residue (hT : 1 ≤ T) (hσ : σ₀ ≤ σ)
    (hJ : T ^ densityExp d σ ε ≤ J) :
    (T ^ lengthExp d η) ^ residueExp σ η * T ^ η ≤ J * (T ^ (-saving η)) ^ 2 := by
  have ht : 0 < T := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hJ (sq_nonneg _))
  rw [← Real.rpow_mul ht.le, rpow_twice ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
  exact Real.rpow_le_rpow_of_exponent_le hT (h.diagonal_margin hσ)

theorem ordinary_band_line (hT : 1 ≤ T) (hσ : σ₀ ≤ σ) (hV : 1 ≤ V) :
    (1 : ℝ) ^ (-η) * T ^ (2 * saving η) ≤ (T ^ momentExp d σ η * V ^ (2 * d)) ^ 2 := by
  have ht : 0 < T := by linarith
  rw [Real.one_rpow, one_mul, ← rpow_twice ht, mul_pow]
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hV)))
  exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hT (h.moment_ge hσ)) _

theorem ordinary_band_residue (hT : 1 ≤ T) (hσ : σ₀ ≤ σ) (hV : 1 ≤ V)
    (hJ : T ^ densityExp d σ ε ≤ J) :
    ((T * V) ^ lengthExp d η) ^ residueExp (auxiliary η) η * T ^ η ≤
      J * (T ^ momentExp d σ η * V ^ (2 * d)) ^ 2 := by
  have ht : 0 < T := by linarith
  have hv : 0 < V := by linarith
  have ht' : T ^ (lengthExp d η * residueExp (auxiliary η) η) * T ^ η ≤
      J * (T ^ momentExp d σ η) ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hJ (sq_nonneg _))
    rw [rpow_twice ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_le hT (h.ordinary_margin hσ)
  have hv' : V ^ (lengthExp d η * residueExp (auxiliary η) η) ≤ (V ^ (2 * d)) ^ 2 := by
    have hh : 1 ≤ V ^ (2 * d) := one_le_pow₀ hV
    have h1 := Real.rpow_le_rpow_of_exponent_le hV h.shift_budget
    rw [Real.rpow_natCast] at h1
    exact h1.trans (by nlinarith)
  rw [← Real.rpow_mul (by positivity), Real.mul_rpow ht.le hv.le, mul_right_comm _ _ (T ^ η),
    mul_pow, ← mul_assoc J]
  exact mul_le_mul ht' hv' (by positivity)
    (mul_nonneg ((by positivity : 0 ≤ T ^ densityExp d σ ε).trans hJ) (sq_nonneg _))

theorem shift_contraction (hT : 1 ≤ T) (hV : 1 ≤ V) :
    ((T * V) ^ lengthExp d η) ^ (1 - 2 * auxiliary η) *
      (T * V) ^ reflectPower d (auxiliary η) ≤ T ^ (-saving η) := by
  have htv : 1 ≤ T * V := one_le_mul_of_one_le_of_one_le hT hV
  have hs := saving_pos h.pos
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  refine (Real.rpow_le_rpow_of_exponent_le htv h.contraction_margin).trans ?_
  exact Real.rpow_le_rpow_of_nonpos (by linarith)
    (le_mul_of_one_le_right (by linarith) hV) (by linarith)

theorem detector_contraction (hT : 1 ≤ T) (σ : ℝ) :
    (T ^ lengthExp d η) ^ (1 - auxiliary η - σ) * T ^ reflectPower d (auxiliary η) *
      T ^ momentExp d σ η * (T ^ (η / 16)) ^ 2 ≤ T ^ (-saving η) := by
  have ht : 0 < T := by linarith
  rw [← Real.rpow_mul ht.le, rpow_twice ht, ← Real.rpow_add ht, ← Real.rpow_add ht,
    ← Real.rpow_add ht, mul_comm (2:ℝ) (η / 16)]
  exact Real.rpow_le_rpow_of_exponent_le hT (h.detector_margin σ)

end Margins

end TruthMines.Results.HybridDensity

