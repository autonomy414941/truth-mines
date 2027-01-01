/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.PositiveHeatFilter
import Mathlib.Tactic

/-! # Two-shift symmetrization of a positive Hilbert space step

The algebraic step uses the actual bounded operators. It assumes the
two-step translation invariance and the reflection laws of the
unsymmetrized step; it does not assert those geometric input laws or
a propagation radius for a particular Wilson sweep.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def twoShiftHeatStep (Q τ:H→L[ℂ]H):H→L[ℂ]H :=
  (1/2:ℝ) • (Q + star τ * Q * τ)

theorem twoShiftHeatStep_nonneg (Q τ:H→L[ℂ]H)(hQ:0≤Q):
    0≤twoShiftHeatStep Q τ := by
  exact smul_nonneg (by norm_num) (add_nonneg hQ (star_left_conjugate_nonneg hQ τ))

theorem twoShiftHeatStep_le_one (Q τ:H→L[ℂ]H)(hQ:Q≤1)
    (hτ:star τ*τ=1):twoShiftHeatStep Q τ≤1 := by
  have H₁:=star_left_conjugate_le_conjugate hQ τ
  rw [mul_one,hτ] at H₁
  calc
    _ ≤ (1/2:ℝ) • ((1:H→L[ℂ]H)+1) :=
      smul_le_smul_of_nonneg_left (add_le_add hQ H₁) (by norm_num)
    _ = 1 := by module

private theorem shifted_step_square (Q τ:H→L[ℂ]H)
    (hτ:star τ*τ=1)(hcomm:Q*τ*τ=τ*τ*Q):
    star τ*Q*τ*τ=τ*Q := by
  calc
    _ = star τ*(Q*τ*τ) := by noncomm_ring
    _ = star τ*(τ*τ*Q) := by rw [hcomm]
    _ = (star τ*τ)*τ*Q := by noncomm_ring
    _ = _ := by rw [hτ,one_mul]

theorem twoShiftHeatStep_commutes_translation (Q τ:H→L[ℂ]H)
    (hτ:star τ*τ=1)(hτ':τ*star τ=1)
    (hcomm:Q*τ*τ=τ*τ*Q):twoShiftHeatStep Q τ*τ=τ*twoShiftHeatStep Q τ := by
  have hA:=shifted_step_square Q τ hτ hcomm
  have hB:τ*(star τ*Q*τ)=Q*τ := by
    rw [←mul_assoc,←mul_assoc,hτ',one_mul]
  unfold twoShiftHeatStep
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,hA,hB,add_comm]

/-- A reflected one-step translation is the inverse translation. Both
intertwining identities are written explicitly to match the actual
dihedral symmetry on the periodic time direction. -/
theorem twoShiftHeatStep_commutes_reflection (Q τ R:H→L[ℂ]H)
    (hτ:star τ*τ=1)(hτ':τ*star τ=1)
    (hcomm:Q*τ*τ=τ*τ*Q)(hR:Q*R=R*Q)
    (hRT:R*τ=star τ*R)(hRT':R*star τ=τ*R):
    twoShiftHeatStep Q τ*R=R*twoShiftHeatStep Q τ := by
  have hA:=shifted_step_square Q τ hτ hcomm
  have hB:star τ*Q*τ=τ*Q*star τ := by
    calc
      _ = (star τ*Q*τ)*(τ*star τ) := by rw [hτ',mul_one]
      _ = (star τ*Q*τ*τ)*star τ := by noncomm_ring
      _ = _ := by rw [hA]
  have hC:R*(star τ*Q*τ)=(star τ*Q*τ)*R := by
    calc
      _ = (R*star τ)*Q*τ := by noncomm_ring
      _ = (τ*R)*Q*τ := by rw [hRT']
      _ = τ*(R*Q)*τ := by noncomm_ring
      _ = τ*(Q*R)*τ := by rw [←hR]
      _ = τ*Q*(R*τ) := by noncomm_ring
      _ = τ*Q*(star τ*R) := by rw [hRT]
      _ = (τ*Q*star τ)*R := by noncomm_ring
      _ = _ := by rw [hB]
  unfold twoShiftHeatStep
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,hR,hC]

theorem twoShiftHeatStep_fixed_vector (Q τ:H→L[ℂ]H)(e:H)
    (hτ:star τ*τ=1)(hQe:Q e=e)(hτe:τ e=e):
    twoShiftHeatStep Q τ e=e := by
  have ht:star τ e=e := by
    have h:=congrArg (fun A:H→L[ℂ]H=>A e) hτ
    simpa only [mul_apply_eq_comp,hτe,one_apply_eq_self] using h
  change ((1/2:ℝ) • (Q+star τ*Q*τ)) e=e
  simp only [smul_apply,add_apply,mul_apply_eq_comp,hτe,hQe,ht]
  module

end TruthMines.Results.YangMills4DMassGap
end
