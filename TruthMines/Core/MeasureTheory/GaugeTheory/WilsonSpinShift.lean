module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion

/-!
# Spin expansion of the one-face first moment

Pair a continuous test against the restored Wilson kernel. The first
moment shifts spin by one in each direction with a hard wall at zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open SU2WilsonBessel

abbrev Functions := C(SUN 2, ℝ)
abbrev Probe := Functions →L[ℝ] ℝ

def character (j : ℕ) : Functions :=
  ⟨spinCharacter j, (Polynomial.Chebyshev.U ℝ (j : ℤ)).continuous.comp continuous_halfTrace⟩

def shift (c : ℝ) : Functions :=
  ⟨fun g => halfTrace g - c,continuous_halfTrace.sub continuous_const⟩

def coeff (b : ℝ) (j : ℕ) : ℝ := ((j+1 : ℕ) : ℝ) * normalizedRatio j b

theorem character_apply (j : ℕ) (g : SUN 2) : character j g = spinCharacter j g := rfl

@[simp] theorem character_zero : character 0 = 1 := by
  ext g
  simp [character_apply, spinCharacter]

theorem character_one (g : SUN 2) : character 1 g = 2 * halfTrace g := by
  simp [character_apply, spinCharacter]

theorem half_bound (g : SUN 2) : |halfTrace g| ≤ 1 := by
  have h : |character 1 g| ≤ ((1+1 : ℕ) : ℝ) := abs_spinCharacter_le 1 g
  rw [character_one, abs_mul] at h
  norm_num at h
  linarith

theorem shift_zero (c : ℝ) :
    shift c * character 0 = (1/2:ℝ) • character 1 - c • character 0 := by
  ext g
  simp [character_zero,character_one,shift]

theorem shift_succ (c : ℝ) (k : ℕ) :
    shift c * character (k+1) =
      (1/2:ℝ) • (character k + character (k+2)) - c • character (k+1) := by
  ext g
  simp only [shift, character_apply, ContinuousMap.coe_mk, ContinuousMap.mul_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
    spinCharacter,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Polynomial.Chebyshev.U_add_two,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_ofNat]
  ring

def restore (P : Probe) (b c : ℝ) : ℝ := P (shift c * wilsonNormalizedKernelContinuous b)

def term (P : Probe) (b c : ℝ) (j : ℕ) : ℝ :=
  coeff b j * P (shift c * character j)

theorem restored (P : Probe) {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    HasSum (term P b c) (restore P b c) := by
  let L : Probe := P.comp (ContinuousLinearMap.mul ℝ Functions (shift c))
  have h := L.hasSum (hasSum_wilsonNormalizedCharacterExpansion_uniform hb)
  have he (j : ℕ) :
      wilsonNormalizedCharacterTermContinuous b j = coeff b j • character j := by
    ext g
    change ((j+1 : ℕ) : ℝ) * wilsonNormalizedCoeff j b * spinCharacter j g =
      coeff b j * spinCharacter j g
    rw [wilsonNormalizedCoeff_eq_normalizedRatio j hb,coeff]
  unfold term
  simpa only [he, map_smul, smul_eq_mul, L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply',restore] using h

@[simp] theorem coeff_zero (b : ℝ) : coeff b 0 = 1 := by simp [coeff]

theorem coeff_nonneg {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 ≤ coeff b j :=
  mul_nonneg (Nat.cast_nonneg _) (normalizedRatio_nonneg j hb)

theorem term_zero (P : Probe) (b c : ℝ) :
    term P b c 0 = P (character 1) / 2 - c * P (character 0) := by
  rw [term,coeff_zero,one_mul,shift_zero,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem term_succ (P : Probe) (b c : ℝ) (j : ℕ) :
    term P b c (j+1) = coeff b (j+1) *
      ((P (character j) + P (character (j+2))) / 2 - c * P (character (j+1))) := by
  rw [term,shift_succ,map_sub,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
