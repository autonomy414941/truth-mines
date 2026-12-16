module

public import TruthMines.AdderRenyi.Moment

/-!
# The product law proportional to the fractional powers of the fair sum law
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

def powerTilt (a : ℝ) (hu : a < 1) : Tilt where
  t := (2 : ℝ) ^ (a - 1)
  pos := by positivity
  le := by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (sub_nonpos.mpr hu.le)

variable {a : ℝ}

theorem power_cover (hu : a < 1) :
    (1 - (powerTilt a hu).t) * (a / (1 - a)) ≤ 1 := by
  have ht : a ≤ (powerTilt a hu).t := by
    change a ≤ (2:ℝ) ^ (a - 1)
    rw [rpow_def_of_pos (by norm_num)]
    apply le_trans _ (add_one_le_exp _)
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hu)]
  have he := (powerTilt a hu).le
  nlinarith

/-- Single-letter sum of a-th powers. -/
def factor (a : ℝ) := 2 * ((1:ℝ) / 4) ^ a + ((1:ℝ) / 2) ^ a

theorem factor_pos (a : ℝ) : 0 < factor a := by
  unfold factor
  positivity

private theorem factor_eq (hu : a < 1) :
    factor a = 2 * (1 + (powerTilt a hu).t) * ((1:ℝ) / 4) ^ a := by
  have h : ((1:ℝ) / 2) ^ a = (2:ℝ) ^ a * ((1:ℝ) / 4) ^ a := by
    rw [← mul_rpow (by norm_num) (by norm_num)]
    norm_num
  simp only [factor, h, powerTilt, rpow_sub (show (0:ℝ) < 2 by norm_num), rpow_one]
  ring

private theorem power_weight (hu : a < 1) (s : Fin 3) :
    fairSum s ^ a = factor a * (powerTilt a hu).sumLaw.w s := by
  have ht := (powerTilt a hu).pos
  rw [factor_eq hu]
  simp only [Tilt.sumLaw, fairSum]
  split
  · have hh : 2 * (powerTilt a hu).t = (2:ℝ) ^ a := by
      simp only [powerTilt, rpow_sub (show (0:ℝ) < 2 by norm_num), rpow_one]
      ring
    rw [hh]
    have h : ((1:ℝ) / 2) ^ a = (2:ℝ) ^ a * ((1:ℝ) / 4) ^ a := by
      rw [← mul_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [h]
    field_simp
  · field_simp

variable {I : Type} [Fintype I] [DecidableEq I]

theorem reference_power (hu : a < 1) (s : I → Fin 3) :
    reference s ^ a = factor a ^ Fintype.card I * (iid I (powerTilt a hu).sumLaw).w s := by
  have h : reference s ^ a = ∏ i, fairSum (s i) ^ a := by
    rw [rpow_def_of_pos (reference_pos _), reference, log_prod
      (fun i _ ↦ (fairSum_pos (s i)).ne'), sum_mul, exp_sum]
    exact prod_congr rfl fun _ _ ↦ (rpow_def_of_pos (fairSum_pos _) _).symm
  simp only [h, power_weight hu, prod_mul_distrib, prod_const, card_univ, iid]

/-- Sharp power-sum form of the binary-vector adder conjecture. -/
theorem power_sum_le (p q : Law (I → Bool)) (ha : 0 < a) (hu : a < 1) :
    ∑ s, mass p q s ^ a ≤ factor a ^ Fintype.card I := by
  let v := powerTilt a hu
  have h := mul_le_mul_of_nonneg_left (ratio_moment p q v ha hu (power_cover hu))
    (pow_nonneg (factor_pos a).le (Fintype.card I))
  rw [mul_one, Law.mean, mul_sum] at h
  refine Eq.trans_le (sum_congr rfl (fun s _ ↦ ?_)) h
  rw [← mul_assoc, ← reference_power hu, div_rpow (mass_nonneg _ _ _) (reference_pos _).le]
  exact (mul_div_cancel₀ _ (rpow_pos_of_pos (reference_pos _) a).ne').symm

theorem uniform_power_sum (I : Type) [Fintype I] [DecidableEq I] (hu : a < 1) :
    ∑ s : I → Fin 3, mass (Law.uniform _) (Law.uniform _) s ^ a =
      factor a ^ Fintype.card I := by
  simp only [uniform_mass, reference_power hu, ← mul_sum, Law.total, mul_one]

end TruthMines.AdderRenyi
