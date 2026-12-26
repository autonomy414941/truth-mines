/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedCuspidalContinuity
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.RowAction
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanAffineBlocks

/-! # Polynomial growth of the actual weighted action along Archimedean columns -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped Classical Matrix Matrix.Norms.Operator
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "p₁" => normOneProjection (Nat.succ_pos n)

theorem weightedTranslateBound_mul (k : ℕ) (a b : G) :
    weightedTranslateBound k (a*b)≤weightedTranslateBound k a*weightedTranslateBound k b := by
  unfold weightedTranslateBound
  rw [map_mul,_root_.mul_inv_rev,Subgroup.coe_mul,←mul_pow]
  apply pow_le_pow_left₀
    (zero_le_one.trans (one_le_multiplicativeGLHeight _))
  exact (multiplicativeGLHeight_mul _ _).trans_eq (mul_comm _ _)

theorem weightedTranslateBound_normOne (k : ℕ) (a : G)
    (ha : determinantModulus (n+1) K a=1) :
    weightedTranslateBound k a=multiplicativeGLHeight a^k := by
  have h : a∈normOneGL (n+1) K := ha
  change multiplicativeGLHeight (p₁ (⟨a,h⟩:normOneGL (n+1) K).val)⁻¹.val ^k=_
  rw [normOneProjection_normOne]
  change multiplicativeGLHeight a⁻¹ ^k=multiplicativeGLHeight a^k
  rw [multiplicativeGLHeight_inv]

/-- The single-place arithmetic modulus agrees with the actual local
matrix determinant. -/
theorem determinantModulus_placeGLEmbed_of_det_one (v : Place K)
    (a : PlaceGL (n+1) v) (ha : a.val.det=1) :
    determinantModulus (n+1) K (placeGLEmbed (n+1) v a)=1 := by
  change Idele.moduleCharacter (Idele.unitsEquiv.symm
    (GeneralLinearGroup.det (placeGLEmbed (n+1) v a)))=1
  rw [Idele.moduleCharacter_def]
  apply finprod_eq_one_of_forall_eq_one
  intro w
  rw [adelicGLDetIdele_val_place]
  by_cases hw : w=v
  · subst w
    rw [adelicGLEval_placeGLEmbed_same,ha]
    simp
  · rw [adelicGLEval_placeGLEmbed_ne _ hw]
    simp

variable (w : InfinitePlace K)
local notation "Fv" => Place.Completion (Place.inf w)
local notation "R" => Matrix (Fin (n+1)) (Fin (n+1)) Fv
local notation "J" => PlaceGL (n+1) (Place.inf w)

/-- Entry norms are bounded by the genuine maximum row-sum operator norm. -/
theorem norm_arch_matrix_entry_le (A : R) (i j : Fin (n+1)) : ‖A i j‖≤‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (f:=fun j=>‖A i j‖₊)
    (fun _ _=>zero_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i=>∑ j,‖A i j‖₊) (Finset.mem_univ i))


end TruthMines.Core.NumberTheory.Automorphic.Global
end
