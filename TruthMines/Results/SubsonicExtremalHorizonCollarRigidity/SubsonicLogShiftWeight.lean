/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.Statement
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform logarithmically shifted exponential Carleman weights

In the actual cylindrical coordinate `t = log x`, use the family
`α exp t + (β/ε) log (1 + ε exp t)`. The derivative and its next three
derivatives satisfy bounds independent of `α ≥ 0` and `ε > 0`. The
deficit relative to the exponential slope is the explicit
nonnegative rational quantity used in the period-Poincaré absorption.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Real

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def subsonicLogPhase (α β ε t : ℝ) : ℝ :=
  α * Real.exp t + β / ε * Real.log (1 + ε * Real.exp t)

def subsonicLogSlope (α β ε t : ℝ) : ℝ :=
  α * Real.exp t + β * Real.exp t / (1 + ε * Real.exp t)

def subsonicLogSlope1 (α β ε t : ℝ) : ℝ :=
  α * Real.exp t + β * Real.exp t / (1 + ε * Real.exp t)^2

def subsonicLogSlope2 (α β ε t : ℝ) : ℝ :=
  α * Real.exp t + β * Real.exp t * (1 - ε * Real.exp t) / (1 + ε * Real.exp t)^3

def subsonicLogSlope3 (α β ε t : ℝ) : ℝ :=
  α * Real.exp t + β * Real.exp t * (1 - 4 * ε * Real.exp t + (ε * Real.exp t)^2) /
    (1 + ε * Real.exp t)^4

lemma subsonicLog_den_pos {ε t : ℝ} (hε : 0 ≤ ε) :
    0 < 1 + ε * Real.exp t := by positivity

lemma subsonicLogPhase_hasDerivAt (α β ε t : ℝ) (hε : 0 < ε) :
    HasDerivAt (subsonicLogPhase α β ε) (subsonicLogSlope α β ε t) t := by
  have he := Real.hasDerivAt_exp t
  have hb := (he.const_mul ε).const_add 1
  have hd := (hb.log (subsonicLog_den_pos hε.le).ne').const_mul (β / ε)
  have h := (he.const_mul α).fun_add hd
  convert h using 1
  · rfl
  · unfold subsonicLogSlope
    field_simp [hε.ne', (subsonicLog_den_pos hε.le).ne']

lemma subsonicLogSlope_hasDerivAt (α β ε t : ℝ) (hε : 0 ≤ ε) :
    HasDerivAt (subsonicLogSlope α β ε) (subsonicLogSlope1 α β ε t) t := by
  have he := Real.hasDerivAt_exp t
  have hb := (he.const_mul ε).const_add 1
  have hd := (he.const_mul β).fun_div hb (subsonicLog_den_pos hε).ne'
  have h := (he.const_mul α).fun_add hd
  convert h using 1
  · rfl
  · unfold subsonicLogSlope1
    field_simp [(subsonicLog_den_pos hε).ne']
    ring

lemma subsonicLogSlope1_hasDerivAt (α β ε t : ℝ) (hε : 0 ≤ ε) :
    HasDerivAt (subsonicLogSlope1 α β ε) (subsonicLogSlope2 α β ε t) t := by
  have he := Real.hasDerivAt_exp t
  have hb := (he.const_mul ε).const_add 1
  have hd := (he.const_mul β).fun_div (hb.pow 2) (pow_ne_zero _ (subsonicLog_den_pos hε).ne')
  have h := (he.const_mul α).fun_add hd
  convert h using 1
  · rfl
  · unfold subsonicLogSlope2
    simp only [Pi.pow_apply]
    field_simp [(subsonicLog_den_pos hε).ne']
    ring

lemma subsonicLogSlope2_hasDerivAt (α β ε t : ℝ) (hε : 0 ≤ ε) :
    HasDerivAt (subsonicLogSlope2 α β ε) (subsonicLogSlope3 α β ε t) t := by
  have he := Real.hasDerivAt_exp t
  have hb := (he.const_mul ε).const_add 1
  have hn := (hasDerivAt_const t (1 : ℝ)).fun_sub (he.const_mul ε)
  have hd := ((he.const_mul β).fun_mul hn).fun_div (hb.pow 3)
    (pow_ne_zero _ (subsonicLog_den_pos hε).ne')
  have h := (he.const_mul α).fun_add hd
  convert h using 1
  · rfl
  · unfold subsonicLogSlope3
    simp only [Pi.pow_apply]
    field_simp [(subsonicLog_den_pos hε).ne']
    ring

theorem subsonicLogSlope_bounds {α β ε t : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 ≤ ε) :
    0 < subsonicLogSlope α β ε t ∧
    0 ≤ subsonicLogSlope1 α β ε t ∧
    subsonicLogSlope1 α β ε t ≤ subsonicLogSlope α β ε t ∧
    |subsonicLogSlope2 α β ε t| ≤ subsonicLogSlope α β ε t ∧
    |subsonicLogSlope3 α β ε t| ≤ subsonicLogSlope α β ε t ∧
    subsonicLogSlope α β ε t - subsonicLogSlope1 α β ε t =
      β * ε * (Real.exp t)^2 / (1 + ε * Real.exp t)^2 ∧
    subsonicLogSlope α β ε t - subsonicLogSlope1 α β ε t ≤ β * Real.exp t := by
  let x := Real.exp t
  let q := ε * x
  have hx : 0 < x := Real.exp_pos _
  have hq : 0 ≤ q := mul_nonneg hε hx.le
  have hd : 0 < 1 + q := by linarith
  have hd1 : 1 ≤ 1 + q := by linarith
  have hb : 0 < β * x := mul_pos hβ hx
  have hax : 0 ≤ α * x := mul_nonneg hα hx.le
  have hpow2 : 0 < (1 + q)^2 := sq_pos_of_pos hd
  have hpow3 : 0 < (1 + q)^3 := pow_pos hd _
  have hpow4 : 0 < (1 + q)^4 := pow_pos hd _
  unfold subsonicLogSlope subsonicLogSlope1 subsonicLogSlope2 subsonicLogSlope3
  rw [mul_assoc (4:ℝ) ε (Real.exp t)]
  change 0 < α * x + β * x / (1 + q) ∧
    0 ≤ α * x + β * x / (1 + q)^2 ∧
    α * x + β * x / (1 + q)^2 ≤ α * x + β * x / (1 + q) ∧
    |α * x + β * x * (1 - q) / (1 + q)^3| ≤ α * x + β * x / (1 + q) ∧
    |α * x + β * x * (1 - 4 * q + q^2) / (1 + q)^4| ≤ α * x + β * x / (1 + q) ∧
    α * x + β * x / (1 + q) - (α * x + β * x / (1 + q)^2) =
      β * ε * x^2 / (1 + q)^2 ∧
    α * x + β * x / (1 + q) - (α * x + β * x / (1 + q)^2) ≤ β * x
  refine ⟨add_pos_of_nonneg_of_pos hax (div_pos hb hd),
    add_nonneg hax (div_nonneg hb.le hpow2.le), ?_, ?_, ?_, ?_, ?_⟩
  · apply add_le_add_right
    rw [div_le_div_iff₀ hpow2 hd]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg q]) hb.le
  · have hnum : |1 - q| ≤ (1 + q)^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg q]
    calc
      _ ≤ |α * x| + |β * x * (1 - q) / (1 + q)^3| := abs_add_le _ _
      _ = α * x + β * x * |1 - q| / (1 + q)^3 := by
        rw [abs_of_nonneg hax, abs_div, abs_mul, abs_of_nonneg hb.le, abs_of_pos hpow3]
      _ ≤ α * x + β * x / (1 + q) := by
        apply add_le_add_right
        rw [div_le_div_iff₀ hpow3 hd]
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnum hb.le) hd.le
        nlinarith only [hh]
  · have hnum : |1 - 4 * q + q^2| ≤ (1 + q)^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (q - 1 / 2)]
    have hnum' : |1 - 4 * q + q^2| ≤ (1 + q)^3 := by
      exact hnum.trans (by
        have hh := mul_le_mul_of_nonneg_left hd1 hpow2.le
        nlinarith only [hh])
    calc
      _ ≤ |α * x| + |β * x * (1 - 4*q + q^2) / (1+q)^4| := abs_add_le _ _
      _ = α * x + β * x * |1 - 4*q + q^2| / (1+q)^4 := by
        rw [abs_of_nonneg hax, abs_div, abs_mul, abs_of_nonneg hb.le, abs_of_pos hpow4]
      _ ≤ α * x + β * x / (1+q) := by
        apply add_le_add_right
        rw [div_le_div_iff₀ hpow4 hd]
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnum' hb.le) hd.le
        nlinarith only [hh]
  · dsimp only [q]
    field_simp [hd.ne']
    ring
  · have hb0 : 0 ≤ β * x / (1 + q)^2 := div_nonneg hb.le hpow2.le
    have hb1 : β*x/(1+q) ≤ β*x := div_le_self hb.le hd1
    linarith

lemma subsonicLogSlope_lower {α β ε t X : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 ≤ ε) (hX : 0 < X)
    (hx : X ≤ Real.exp t) (heX : ε * X ≤ 1) :
    β * X / 2 ≤ subsonicLogSlope α β ε t := by
  have hd := subsonicLog_den_pos (t := t) hε
  have h : X / (1 + ε * X) ≤ Real.exp t / (1 + ε * Real.exp t) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 1 + ε * X) hd]
    nlinarith only [hx]
  have h2 : X / 2 ≤ X / (1 + ε * X) := by
    rw [div_le_div_iff₀ (by norm_num : 0 < (2 : ℝ)) (by positivity : 0 < 1 + ε*X)]
    nlinarith only [mul_le_mul_of_nonneg_left heX hX.le]
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h) hβ.le
  rw [← mul_div_assoc, ← mul_div_assoc] at h3
  unfold subsonicLogSlope
  linarith [mul_nonneg hα (Real.exp_pos t).le]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
