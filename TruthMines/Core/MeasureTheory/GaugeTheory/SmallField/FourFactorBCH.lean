/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.OrderedExponentials
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.UnitaryLog

/-!
# Explicit BCH for a four-factor unitary word

The logarithmic estimate is in the same operator norm as the four
exponential factors. No rank-dependent spectral conversion is used.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open selfAdjoint Complex

/-- Explicit second-order BCH for the principal logarithm of four
ordered unitary exponentials. The sum of the four generator norms
controls both the convergence neighbourhood and the cubic remainder. -/
theorem four_factor_principal_log_bch {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (x y z w : selfAdjoint A)
    (hs : ‖(x : A)‖ + ‖(y : A)‖ + ‖(z : A)‖ + ‖(w : A)‖ ≤ 1 / 2) :
    let a := Complex.I • (x : A)
    let b := Complex.I • (y : A)
    let c := Complex.I • (z : A)
    let d := Complex.I • (w : A)
    let s := ‖(x : A)‖ + ‖(y : A)‖ + ‖(z : A)‖ + ‖(w : A)‖
    let U := (expUnitary x * expUnitary y * expUnitary z * expUnitary w : unitary A)
    NormedSpace.exp (cfc Complex.log (U : A)) = (U : A) ∧
      ‖cfc Complex.log (U : A) - (a + b + c + d) - commutatorQuadraticFour a b c d‖ ≤ 3 * s ^ 3 := by
  let a := Complex.I • (x : A)
  let b := Complex.I • (y : A)
  let c := Complex.I • (z : A)
  let d := Complex.I • (w : A)
  let s := ‖(x : A)‖ + ‖(y : A)‖ + ‖(z : A)‖ + ‖(w : A)‖
  let U : unitary A := expUnitary x * expUnitary y * expUnitary z * expUnitary w
  let g := (U : A) - 1
  let ell := a + b + c + d
  let q := orderedQuadraticFour a b c d
  let k := commutatorQuadraticFour a b c d
  let ellog := cfc Complex.log (U : A)
  have hbounds : ‖g‖ ≤ s ∧ ‖ell‖ ≤ s ∧ ‖g - ell‖ ≤ s ^ 2 ∧ ‖g - ell - q‖ ≤ s ^ 3 :=
    ordered_four_expUnitary_bounds x y z w
  obtain ⟨hg, hell, hd, hq⟩ := hbounds
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 / 2 := hs
  have help : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hlog : ‖ellog - g + (1 / 2 : ℝ) • g ^ 2‖ ≤ (2 / 3 : ℝ) * s ^ 3 := by
    have hv := norm_cfc_log_sub_quadratic_of_unitary U hs₁ hg
    have hsmul : (1 / 2 : ℂ) • g ^ 2 = (1 / 2 : ℝ) • g ^ 2 := by
      rw [help]
      calc
        ((↑(1 / 2 : ℝ) : ℂ)) • g ^ 2 = ((1 / 2 : ℝ) • (1 : ℂ)) • g ^ 2 := by
          simp [Complex.real_smul]
        _ = _ := by rw [smul_assoc, one_smul]
    change ‖ellog - g + (1 / 2 : ℂ) • g ^ 2‖ ≤ _ at hv
    rwa [hsmul] at hv
  change NormedSpace.exp ellog = (U : A) ∧ ‖ellog - ell - k‖ ≤ 3 * s ^ 3
  refine ⟨exp_cfc_log_of_unitary U (by change ‖g‖ < 2; linarith), ?_⟩
  have hsq : g ^ 2 - ell ^ 2 = (g - ell) * g + ell * (g - ell) := by noncomm_ring
  have hsqnorm : ‖g ^ 2 - ell ^ 2‖ ≤ 2 * s ^ 3 := by
    rw [hsq]
    calc
      _ ≤ ‖(g - ell) * g‖ + ‖ell * (g - ell)‖ := norm_add_le _ _
      _ ≤ ‖g - ell‖ * ‖g‖ + ‖ell‖ * ‖g - ell‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ s ^ 2 * s + s * s ^ 2 := by gcongr
      _ = _ := by ring
  have hshape : q - (1 / 2 : ℝ) • ell ^ 2 = k :=
    orderedQuadraticFour_sub_half_square a b c d
  have hdecomp :
      ellog - ell - k = (ellog - g + (1 / 2 : ℝ) • g ^ 2) + (g - ell - q) -
        (1 / 2 : ℝ) • (g ^ 2 - ell ^ 2) := by
    rw [← hshape, smul_sub]
    module
  rw [hdecomp]
  calc
    _ ≤ ‖ellog - g + (1 / 2 : ℝ) • g ^ 2‖ + ‖g - ell - q‖ +
        ‖(1 / 2 : ℝ) • (g ^ 2 - ell ^ 2)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 / 3 : ℝ) * s ^ 3 + s ^ 3 + (1 / 2 : ℝ) * (2 * s ^ 3) := by
      rw [norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
      gcongr
    _ ≤ _ := by nlinarith [pow_nonneg hs₀ 3]

end TruthMines.Core.MeasureTheory.GaugeTheory
