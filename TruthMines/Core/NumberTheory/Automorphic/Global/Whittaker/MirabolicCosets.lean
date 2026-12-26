/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry
public import TruthMines.Core.MeasureTheory.InverseCoset

/-! # Mirabolic cosets and nonzero row frequencies

The native rational quotient used in global Whittaker expansion and
Rankin–Selberg unfolding. Reuse the actual last-row chart.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.Global
section MirabolicCosets

variable {n : ℕ} {K : Type*} [Field K]

/-- Every nonzero row vector `ξ : Fin (n + 1) → K` is the last row of some
matrix in `GL_{n+1}(K)`. -/
theorem exists_gl_lastMatrixRow_eq {ξ : Fin (n + 1) → K} (hξ : ξ ≠ 0) :
    ∃ γ : GeneralLinearGroup (Fin (n + 1)) K, lastMatrixRow γ = ξ := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hξ
  exact ⟨lastRowSection j ⟨ξ,hj⟩, lastMatrixRow_lastRowSection j ⟨ξ,hj⟩⟩

/-- Right cosets `P_{n+1}(K) \ GL_{n+1}(K)` (represented via `InverseCoset.inverseCoset`)
biject onto nonzero row vectors `K^{n+1} \ {0}` via `γ ↦ lastMatrixRow γ`. -/
def mirabolicCosetEquivNonzeroRow (n : ℕ) (K : Type*) [Field K] :
    (GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup (n + 1) K) ≃
      {x : Fin (n + 1) → K // x ≠ 0} := by
  refine Equiv.ofBijective
    (fun c => ⟨lastMatrixRow c.out⁻¹, fun h0 => ?_⟩) ⟨?_, ?_⟩
  · have hdet : (c.out⁻¹ : GeneralLinearGroup (Fin (n + 1)) K).val.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (c.out⁻¹).isUnit)
    rw [Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) (fun j => congrFun h0 j)] at hdet
    exact hdet rfl
  · intro c₁ c₂ heq
    have hrow : lastMatrixRow c₁.out⁻¹ = lastMatrixRow c₂.out⁻¹ := congrArg Subtype.val heq
    have hmem : c₁.out⁻¹ * (c₂.out⁻¹)⁻¹ ∈ mirabolicSubgroup (n + 1) K :=
      (lastMatrixRow_eq_iff_mul_inv c₁.out⁻¹ c₂.out⁻¹).mp hrow
    have hmem' : c₂.out⁻¹ * (c₁.out⁻¹)⁻¹ ∈ mirabolicSubgroup (n + 1) K := by
      simpa [_root_.mul_inv_rev] using (mirabolicSubgroup (n + 1) K).inv_mem hmem
    have hcos : inverseCoset (mirabolicSubgroup (n + 1) K) c₁.out⁻¹ =
        inverseCoset (mirabolicSubgroup (n + 1) K) c₂.out⁻¹ :=
      (inverseCoset_eq_iff (mirabolicSubgroup (n + 1) K) c₁.out⁻¹ c₂.out⁻¹).mpr
        ⟨⟨c₂.out⁻¹ * (c₁.out⁻¹)⁻¹, hmem'⟩, by simp⟩
    simpa only [inverseCoset_out_inv] using hcos
  · rintro ⟨ξ, hξ⟩
    obtain ⟨γ, hγ⟩ := exists_gl_lastMatrixRow_eq hξ
    refine ⟨inverseCoset (mirabolicSubgroup (n + 1) K) γ, Subtype.ext ?_⟩
    have hq : inverseCoset (mirabolicSubgroup (n + 1) K) γ =
        inverseCoset (mirabolicSubgroup (n + 1) K)
          (inverseCoset (mirabolicSubgroup (n + 1) K) γ).out⁻¹ :=
      (inverseCoset_out_inv (mirabolicSubgroup (n + 1) K) _).symm
    obtain ⟨u, hu⟩ := (inverseCoset_eq_iff (mirabolicSubgroup (n + 1) K) γ _).mp hq
    have hmem : (inverseCoset (mirabolicSubgroup (n + 1) K) γ).out⁻¹ * γ⁻¹ ∈
        mirabolicSubgroup (n + 1) K := by
      rw [hu, mul_inv_cancel_right]; exact u.property
    exact ((lastMatrixRow_eq_iff_mul_inv _ γ).mpr hmem).trans hγ

@[simp] theorem mirabolicCosetEquivNonzeroRow_apply
    (γ : GeneralLinearGroup (Fin (n + 1)) K) :
    (mirabolicCosetEquivNonzeroRow n K (inverseCoset (mirabolicSubgroup (n + 1) K) γ)).val =
      lastMatrixRow γ := by
  have hq : inverseCoset (mirabolicSubgroup (n + 1) K) γ =
      inverseCoset (mirabolicSubgroup (n + 1) K)
        (inverseCoset (mirabolicSubgroup (n + 1) K) γ).out⁻¹ :=
    (inverseCoset_out_inv (mirabolicSubgroup (n + 1) K) _).symm
  obtain ⟨u, hu⟩ := (inverseCoset_eq_iff (mirabolicSubgroup (n + 1) K) γ _).mp hq
  have hmem : (inverseCoset (mirabolicSubgroup (n + 1) K) γ).out⁻¹ * γ⁻¹ ∈
      mirabolicSubgroup (n + 1) K := by
    rw [hu, mul_inv_cancel_right]; exact u.property
  exact (lastMatrixRow_eq_iff_mul_inv _ γ).mpr hmem

end MirabolicCosets
end TruthMines.Core.NumberTheory.Automorphic.Global
end
