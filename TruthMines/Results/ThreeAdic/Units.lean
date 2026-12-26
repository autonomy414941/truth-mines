module

public import TruthMines.Results.ThreeAdic.Bounds
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Int

/-!
# Comparing 3-adic integers and units

For a unit z, write z² = 1 + 3t. Then the three factors z²−1, z²+2,
2z²+1 see all three classes of t modulo 3. Repeating the first factor
reduces the coefficient sum enough to separate units from √(−2).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ThreeAdic

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic Real TruthMines.Results.ThreeAdic.Dense

lemma neg_two_height {x : A} (h : x^2 = -2) : height x = log 2 / 2 := by
  have he := height_pow x 2
  rw [h, height_neg] at he
  have ht := height_intCast A 2
  norm_num [Int.norm_eq_abs, show max (1:ℝ) 2 = 2 by norm_num] at ht
  rw [ht] at he
  norm_num at he
  linarith

lemma not_half {x : A} (hi : IsIntegral ℤ x) : (1:A) + 2 * x^2 ≠ 0 := by
  intro h
  apply half_nonintegral
  rw [show (1:A)/2 = -(x^2) by linear_combination h/2]
  exact (hi.pow 2).neg

private def unitCert : List ℤ := [2,1,-6,1,2]

private lemma formula {R : Type*} [CommRing R] (y : R) :
    atPoint y unitCert = (y-1)^2 * (y+2) * (2*y+1) := by
  simp [unitCert,atPoint]
  ring

private lemma unit_gain (z : ℤ_[3]) (hz : ‖z‖ = 1) :
    ‖atPoint (z^2) unitCert‖ ≤ ((3:ℝ)^5)⁻¹ := by
  have hd : (3:ℤ_[3]) ∣ z^2-1 := by
    rw [← (PadicInt.isUnit_iff.mpr hz).dvd_mul_left, mul_sub, ← pow_succ', mul_one]
    simpa using fermat z
  obtain ⟨t,ht⟩ := hd
  have hh : (3:ℤ_[3]) ∣ t^3-t := by simpa using fermat t
  obtain ⟨a,ha⟩ := hh
  have he : atPoint (z^2) unitCert = 3^5 * (t*(2*a+t^2+t)) := by
    rw [formula, sub_eq_iff_eq_add.mp ht]
    linear_combination 162*t*ha
  rw [he, norm_mul, norm_pow]
  have hp := PadicInt.norm_p (p := 3)
  norm_num at hp
  rw [hp, one_div, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

lemma unit_lower {x : A} (hx : x ∈ totallyPadic three) (hi : IsIntegral ℤ x)
    (hj : IsIntegral ℤ x⁻¹) (hnt : Nontorsion x) :
    (5*log 3 - log 12)/8 ≤ height x := by
  have hn : atPoint (x^2) unitCert ≠ 0 := by
    rw [formula]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (hnt.2 2 (by decide)))) ?_)
      (by rw [add_comm]; exact not_half hi)
    intro he
    have hc : x^2 = -2 := eq_neg_of_add_eq_zero_left he
    apply half_nonintegral
    rw [show (1:A)/2 = -(x⁻¹ ^ 2) by rw [inv_pow, hc]; ring]
    exact (hj.pow 2).neg
  have hp (σ : A →+* PadicAlgCl 3) : ‖σ (atPoint (x^2) unitCert)‖ ≤ ((3:ℝ)^5)⁻¹ := by
    obtain ⟨z,hz⟩ := integral_image hx hi σ
    have he : ‖σ x⁻¹‖ ≤ 1 := (Emb.isIntegral_iff _).mp hj ⟨some three,σ⟩ (by simp)
    have hu : ‖z‖ = 1 := by
      rw [← norm_includeInt, hz]
      rw [map_inv₀, norm_inv] at he
      exact le_antisymm ((Emb.isIntegral_iff _).mp hi ⟨some three,σ⟩ (by simp))
        ((inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hnt.1))).mp he)
    rw [map_atPoint, map_pow, ← hz, ← map_pow, ← map_atPoint, norm_includeInt]
    exact unit_gain z hu
  have h := height_lower hi (by decide : 0 < mass unitCert) 4 rfl 5 hn hp
  rw [show mass unitCert = 12 by decide] at h
  norm_num at h
  linarith

end TruthMines.Results.ThreeAdic
