/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.AxialGroupGauge
public import TruthMines.Core.LinearAlgebra.Unitary
public import Mathlib.Analysis.Matrix.Normed

/-!
# The chord length of the actual frozen Wilson representation

The normalized Frobenius chord has square twice the Wilson trace defect.
Inversion and the triangle inequality are genuine unitary-matrix identities.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius
open MeasureTheory Finset
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.MeasureTheory.GaugeTheory

namespace TruthMines.Results.YangMills4DMassGap.AxialSweep

variable {G : Type} [Group G] {D : ℕ}
variable (ρ : G →* Matrix.unitaryGroup (Fin D) ℂ)

/-- Normalized Frobenius chord length in the given faithful representation. -/
def chordLength (g : G) : ℝ :=
  ‖(ρ g).val - (1 : Matrix (Fin D) (Fin D) ℂ)‖ / Real.sqrt (D : ℝ)

private theorem frobenius_eq_sqrt (M : Matrix (Fin D) (Fin D) ℂ) :
    ‖M‖ = Real.sqrt (hsNormSq M) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp [hsNormSq]

private theorem frobenius_mul_left (g : G) (M : Matrix (Fin D) (Fin D) ℂ) :
    ‖(ρ g).val * M‖ = ‖M‖ := by
  rw [frobenius_eq_sqrt, hsNormSq_mul_left_unitary (ρ g).property, ← frobenius_eq_sqrt]

theorem chordLength_nonneg (g : G) : 0 ≤ chordLength ρ g :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

@[simp] theorem chordLength_one : chordLength ρ 1 = 0 := by
  simp [chordLength]

theorem chordLength_inv (g : G) : chordLength ρ g⁻¹ = chordLength ρ g := by
  have h : (ρ g).val * ((ρ g⁻¹).val - 1) = -((ρ g).val - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    have he : (ρ g).val*(ρ g⁻¹).val = 1 := by
      change ((ρ g)*(ρ g⁻¹)).val = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [he]
    abel
  unfold chordLength
  rw [← frobenius_mul_left ρ g ((ρ g⁻¹).val-1), h, norm_neg]

theorem chordLength_mul_le (g h : G) :
    chordLength ρ (g*h) ≤ chordLength ρ g + chordLength ρ h := by
  have he : (ρ (g*h)).val - 1 =
      ((ρ g).val-1)+(ρ g).val*((ρ h).val-1) := by
    rw [Matrix.mul_sub, Matrix.mul_one,map_mul]
    change (ρ g).val*(ρ h).val-1 = _
    abel
  unfold chordLength
  rw [he, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (norm_add_le _ _).trans_eq (by rw [frobenius_mul_left ρ g])

theorem chordLength_sq (hD : 0 < D) (g : G) :
    chordLength ρ g ^ 2 = 2*(1-(ρ g).val.trace.re/(D:ℝ)) := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  rw [chordLength, div_pow, frobenius_eq_sqrt, Real.sq_sqrt (hsNormSq_nonneg _),
    Real.sq_sqrt hDr.le, unitary_hsNormSq_sub_one_eq_two_mul_defect (ρ g).property]
  field_simp

theorem chordLength_plaquette_le {L : Fin 4 → ℕ} (U : Link4D L → G)
    (p : Plaquette4D L) {r : ℝ} (hU : ∀ e, chordLength ρ (U e) ≤ r) :
    chordLength ρ (plaquetteHolonomyG U p) ≤ 4*r := by
  unfold plaquetteHolonomyG
  have h₁ := chordLength_mul_le ρ (U (p.1.1,p.1.2.1))
    (U (shiftSite p.1.1 p.1.2.1,p.1.2.2))
  have h₂ := chordLength_mul_le ρ
    (U (p.1.1,p.1.2.1)*U (shiftSite p.1.1 p.1.2.1,p.1.2.2))
    ((U (shiftSite p.1.1 p.1.2.2,p.1.2.1))⁻¹)
  have h₃ := chordLength_mul_le ρ
    (U (p.1.1,p.1.2.1)*U (shiftSite p.1.1 p.1.2.1,p.1.2.2)*
      (U (shiftSite p.1.1 p.1.2.2,p.1.2.1))⁻¹)
    ((U (p.1.1,p.1.2.2))⁻¹)
  rw [chordLength_inv] at h₂ h₃
  linarith [hU (p.1.1,p.1.2.1), hU (shiftSite p.1.1 p.1.2.1,p.1.2.2),
    hU (shiftSite p.1.1 p.1.2.2,p.1.2.1), hU (p.1.1,p.1.2.2)]

theorem continuous_chordLength [TopologicalSpace G] (hρ : Continuous ρ) :
    Continuous (chordLength ρ) := by
  unfold chordLength
  exact ((continuous_subtype_val.comp hρ).sub continuous_const).norm.div_const _

end TruthMines.Results.YangMills4DMassGap.AxialSweep
