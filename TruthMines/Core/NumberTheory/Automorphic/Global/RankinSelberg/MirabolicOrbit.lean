/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.StandardTest
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry

/-! # The actual rational mirabolic orbit of the last row and its theta expansion -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField
open scoped BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.NumberTheory.Automorphic.Whittaker

namespace TruthMines.Core.NumberTheory.Automorphic.Global

/-- The standard bottom covector, in the same coordinates as the local mirabolic charts. -/
def bottomBasisRow (m : ℕ) (K : Type*) [Semiring K] : Fin (m + 1) → K :=
  Pi.single (Fin.last m) 1

@[simp] theorem bottomBasisRow_vecMul {m : ℕ} {K : Type*} [Semiring K]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (j : Fin (m + 1)) :
    (bottomBasisRow m K ᵥ* M) j = M (Fin.last m) j := by
  simp [bottomBasisRow, Matrix.vecMul, dotProduct, Pi.single_apply]

private theorem bottomBasisRow_vecMul_gl {m : ℕ} {K : Type*} [Field K]
    (g : GeneralLinearGroup (Fin (m + 1)) K) :
    bottomBasisRow m K ᵥ* g.val = lastMatrixRow g := by
  funext j
  exact bottomBasisRow_vecMul g.val j

theorem mem_mirabolicSubgroup_iff_vecMul_bottomBasisRow {m : ℕ} {K : Type*} [Field K]
    (g : GeneralLinearGroup (Fin (m + 1)) K) :
    g ∈ mirabolicSubgroup (m + 1) K ↔ bottomBasisRow m K ᵥ* g.val = bottomBasisRow m K := by
  rw [mem_mirabolicSubgroup_iff_lastMatrixRow, bottomBasisRow_vecMul_gl]
  have h : lastMatrixRow (1 : GeneralLinearGroup (Fin (m + 1)) K) = bottomBasisRow m K := by
    simpa only [Units.val_one, Matrix.vecMul_one] using
      (bottomBasisRow_vecMul_gl (1 : GeneralLinearGroup (Fin (m+1)) K)).symm
  rw [h]

/-- Rational left cosets correspond to nonzero rows by the last row of the inverse.
Uses the same actual row and row sections as local Whittaker realization. -/
def mirabolicCosetEquiv (m : ℕ) (K : Type*) [Field K] :
    (GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) ≃
      {x : Fin (m + 1) → K // x ≠ 0} := by
  classical
  let toRow : GeneralLinearGroup (Fin (m + 1)) K → {x : Fin (m+1) → K // x ≠ 0} :=
    fun g => ⟨lastMatrixRow g⁻¹, lastMatrixRow_ne_zero g⁻¹⟩
  have rel (g h : GeneralLinearGroup (Fin (m+1)) K) :
      QuotientGroup.leftRel (mirabolicSubgroup (m+1) K) g h ↔ toRow g = toRow h := by
    rw [QuotientGroup.leftRel_apply, Subtype.ext_iff]
    exact (by simpa only [inv_inv] using (lastMatrixRow_eq_iff_mul_inv g⁻¹ h⁻¹).symm)
  apply Equiv.ofBijective (Quotient.lift toRow (fun g h he => (rel g h).mp he))
  constructor
  · rintro ⟨g⟩ ⟨h⟩ e
    exact Quotient.sound ((rel g h).mpr e)
  · rintro ⟨x, hx⟩
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! hn
      exact hx (funext hn)
    let g := lastRowSection j ⟨x,hj⟩
    refine ⟨⟦g⁻¹⟧, Subtype.ext ?_⟩
    change lastMatrixRow (g⁻¹)⁻¹ = x
    simpa only [inv_inv] using lastMatrixRow_lastRowSection j ⟨x,hj⟩

theorem mirabolicCosetEquiv_out (m : ℕ) (K : Type*) [Field K]
    (c : GeneralLinearGroup (Fin (m+1)) K ⧸ mirabolicSubgroup (m+1) K) :
    (mirabolicCosetEquiv m K c).val =
      bottomBasisRow m K ᵥ* ((Quotient.out c)⁻¹ : GeneralLinearGroup (Fin (m+1)) K).val := by
  have h := congrArg (fun z => (mirabolicCosetEquiv m K z).val) (Quotient.out_eq c).symm
  refine h.trans ?_
  change lastMatrixRow ((Quotient.out c)⁻¹ : GeneralLinearGroup (Fin (m+1)) K) = _
  exact (bottomBasisRow_vecMul_gl _).symm

/-- Exact Poincaré-series unfolding of the rank-`(m + 1)` Mirabolic theta series over
`GL_{m+1}(K) ⧸ P_{m+1}(K)`. -/
theorem mirabolicTheta_eq_tsum_mirabolicCoset {m : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin (m + 1) → Adele K) → ℂ) (g : AdelicGL (m + 1) K) (t : Idele K) :
    mirabolicTheta Φ g t =
      ∑' c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K,
        Φ (rowScaleRight t
          (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
          (diagVec (Fin (m + 1)) K (bottomBasisRow m K))) := by
  unfold mirabolicTheta
  rw [← (mirabolicCosetEquiv m K).tsum_eq]
  refine tsum_congr fun c => ?_
  have hrow := mirabolicCosetEquiv_out m K c
  rw [hrow, ← rowScaleRight_rationalGL_mul]

end TruthMines.Core.NumberTheory.Automorphic.Global
