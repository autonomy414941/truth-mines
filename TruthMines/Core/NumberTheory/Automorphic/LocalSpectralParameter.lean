/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Place.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The common finite-place spectral parameter for local integrals

Godement–Jacquet's established public `spectralUnit` is the same
spectral parameter used for the actual Rankin–Selberg local integrals.
The declaration keeps its original namespace to preserve existing
callers; the common lower module supplies norm and convergence-radius
identities without depending on either integral theory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open NumberField
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- The arithmetic residue cardinality is positive. -/
theorem finitePlaceResidueCard_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)

namespace GodementJacquet

/-- The nonzero spectral variable of the actual Tate module. -/
def spectralUnit (s : ℂ) : ℂˣ :=
  Units.mk0 ((v.asIdeal.absNorm : ℂ) ^ (-s)) (by
    have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
    rw [Complex.cpow_def_of_ne_zero hq]
    exact Complex.exp_ne_zero _)

@[simp] theorem spectralUnit_val (s : ℂ) :
    ((spectralUnit v s : ℂˣ) : ℂ) = (v.asIdeal.absNorm : ℂ) ^ (-s) := rfl

end GodementJacquet

local notation "q" => (v.asIdeal.absNorm : ℝ)

theorem finitePlaceSpectralUnit_norm (s : ℂ) :
    ‖(GodementJacquet.spectralUnit v s : ℂ)‖ = q ^ (-s.re) := by
  have hq : 0 < q := finitePlaceResidueCard_pos v
  change ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ = _
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]

/-- Every positive convergence radius corresponds to an actual right
half-plane in the complex local exponent. -/
theorem exists_right_halfPlane_parameter_norm_lt (r : ℝ) (hr : 0 < r) :
    ∃ R : ℝ, ∀ s : ℂ, R < s.re → ‖(GodementJacquet.spectralUnit v s : ℂ)‖ < r := by
  have hq : 1 < q := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  let R := -Real.log r / Real.log q
  refine ⟨R, fun s hs => ?_⟩
  rw [finitePlaceSpectralUnit_norm, Real.rpow_def_of_pos (zero_lt_one.trans hq),
    ← Real.exp_log hr, Real.exp_lt_exp]
  have h := (div_lt_iff₀ (Real.log_pos hq)).mp hs
  linarith [mul_comm s.re (Real.log q)]

end TruthMines.Core.NumberTheory.Automorphic
