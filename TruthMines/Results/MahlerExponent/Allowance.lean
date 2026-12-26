module

public import TruthMines.Results.MahlerExponent.Damping
public import TruthMines.Results.MahlerExponent.Budget

/-!
# A uniform loss bound for separable integer polynomials
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open Real

/-- This amount works for every degree up to D, including degree zero. -/
def allowance (T : ℝ) (D : ℕ) :=
  2 * (1 + exp 2) * (D+1:ℝ) * (1 + 4*log T + log (D+2:ℝ))

variable {T : ℝ} {d D : ℕ} {p : Polynomial ℤ}

theorem allowance_lower (hT : 1 ≤ T) (D : ℕ) : (D+1:ℝ) ≤ allowance T D := by
  have hh : 1 ≤ 1 + 4 * log T + log (D+2:ℝ) := by
    linarith [log_nonneg hT, log_nonneg (by linarith : 1 ≤ (D+2:ℝ))]
  have hh' : 1 ≤ 2*(1+exp 2) := by linarith [exp_pos 2]
  exact (le_mul_of_one_le_left (by positivity) hh').trans
    (le_mul_of_one_le_right (by positivity) hh)

theorem allowance_one (hT : 1 ≤ T) (D : ℕ) : 1 ≤ allowance T D :=
  (show 1 ≤ (D+1:ℝ) by simp).trans (allowance_lower hT D)

theorem response_le (P : RootData d T p) (hz : univ.val.map P.z = (overC p).roots)
    (hi : Function.Injective P.z) (hT : 1 ≤ T) (hd : d ≤ D) :
    mass d (mask P.z 1 * powers P.z) ≤ allowance T D := by
  let R := 1 + 4 * log T + log (D+2:ℝ)
  have hh : 1 ≤ R := by
    unfold R
    linarith [log_nonneg hT, log_nonneg (by linarith : 1 ≤ (D+2:ℝ))]
  have hd' : (d:ℝ) ≤ D+1 := by linarith [show (d:ℝ) ≤ D by exact_mod_cast hd]
  have hp : potential P.z ≤ (D+1:ℝ)*R := by
    refine (potential_bound P hz hi).trans ?_
    have hlog := log_le_log (by positivity : 0 < (d+2:ℝ))
      (show (d+2:ℝ) ≤ D+2 by gcongr)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hlog _) (Nat.cast_nonneg d)).trans
      (mul_le_mul_of_nonneg_right hd' (zero_le_one.trans hh))
  have hs := hd'.trans (le_mul_of_one_le_right (by positivity) hh)
  refine (response_mass P.z).trans ?_
  change _ ≤ 2*(1+exp 2)*(D+1:ℝ)*R
  linarith only [hs,mul_le_mul_of_nonneg_left hp (exp_pos 2).le]

theorem normalized_loss {L : ℝ} (P : RootData d T p) (hT : 1 ≤ T) (hL : 0 ≤ L)
    (hm : mass d (mask P.z 1 * powers P.z) ≤ L) :
    best L d (powers P.z) ≤ 2*T^2*L := by
  let b := mask P.z 1
  have ht := zero_lt_one.trans_le hT
  have hb : 1 ≤ T * ‖constantCoeff b‖ := mask_lower P.z P.budget (by decide)
  have hn : constantCoeff b ≠ 0 := by
    intro h
    simp [h] at hb
    norm_num at hb
  have hh : constantCoeff (C (constantCoeff b)⁻¹ * b) = 1 := by
    simp [inv_mul_cancel₀ hn]
  have hi : ‖(constantCoeff b)⁻¹‖ ≤ T := by
    rw [norm_inv, ← one_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
    exact hb
  have he : energy d b ≤ 1 := (mask_contractive P.z (by decide : 1 ≤ 1)).energy_le d
  refine (best_le hL d (powers P.z) hh).trans ?_
  rw [loss, energy_C_mul, mul_assoc (C _), mass_C_mul]
  have he' := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hi 2) he
    (energy_nonneg _ _) (sq_nonneg _)
  have hm' := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hi 2) hm
    (mass_nonneg _ _) (sq_nonneg _)
  change _ * mass d (b * powers P.z) ≤ _ at hm'
  linarith only [hm', mul_le_mul_of_nonneg_left he' hL]

end TruthMines.Results.MahlerExponent
