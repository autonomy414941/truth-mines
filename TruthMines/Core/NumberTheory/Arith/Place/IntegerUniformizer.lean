/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Local.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Relative

/-! # Integral uniformizers at finite completions -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Arith

noncomputable section

set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K]

/-- The normalized finite-place uniformizer as an element of the actual
integer subring. -/
def integerUniformizer (v : FinPlace K) : Local.integers (Place.fin v).Completion := by
  refine ⟨v.uniformizer, ?_⟩
  rw [Local.mem_integers, v.norm_eq, v.ord_uniformizer]
  calc
    _ ≤ v.step^(0 : ℤ) := (zpow_right_strictMono₀ v.one_lt_step).monotone (by norm_num)
    _ = 1 := zpow_zero _

/-- The norm of an integral uniformizer power in the completed field. -/
theorem norm_integerUniformizer_pow (v : FinPlace K) (n : ℕ) :
    ‖((integerUniformizer v : v.place.Completion) ^ n)‖ = v.step ^ (-(n : ℤ)) := by
  have h : ‖(integerUniformizer v : v.place.Completion)‖ = v.step ^ (-1 : ℤ) := by
    change ‖(v.uniformizer : v.place.Completion)‖ = _
    simpa only [v.ord_uniformizer] using v.norm_eq v.uniformizer
  rw [norm_pow, h, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

/-- The open unit ball is the closed ball of one inverse norm step. -/
theorem FinPlace.norm_lt_one_iff_le_inv_step (v : FinPlace K) (x : v.place.Completion) :
    ‖x‖ < 1 ↔ ‖x‖ ≤ v.step ^ (-1 : ℤ) := by
  by_cases hx : x = 0
  · rw [hx,norm_zero]
    exact ⟨fun _ ↦ zpow_nonneg v.step_pos.le _, fun _ ↦ zero_lt_one⟩
  obtain ⟨n,hn⟩ := v.norm_eq_step hx
  rw [hn, ← zpow_zero v.step, zpow_lt_zpow_iff_right₀ v.one_lt_step,
    zpow_le_zpow_iff_right₀ v.one_lt_step]
  omega

/-- Reduction modulo the maximal ideal vanishes precisely on multiples
of the chosen uniformizer. -/
theorem residue_eq_zero_iff_dvd_integerUniformizer (v : FinPlace K)
    (x : Local.integers (Place.fin v).Completion) :
    IsLocalRing.residue _ x = 0 ↔ integerUniformizer v ∣ x := by
  rw [Local.residue_eq_zero_iff_norm, Local.dvd_iff_norm_le]
  have hπ : ‖(integerUniformizer v : v.place.Completion)‖ = v.step ^ (-1 : ℤ) := by
    simpa only [pow_one,Int.natCast_one] using norm_integerUniformizer_pow v 1
  change ‖(x : v.place.Completion)‖ < 1 ↔
    ‖(x : v.place.Completion)‖ ≤ ‖(integerUniformizer v : v.place.Completion)‖
  rw [hπ]
  exact v.norm_lt_one_iff_le_inv_step _

end

end TruthMines.Core.NumberTheory.Arith

end
