/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.QuotientHeight
public import TruthMines.Core.NumberTheory.Automorphic.LocalCongruence
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedProduct
import Mathlib.Topology.Order.Lattice

/-! # A submultiplicative height for rapid weighted cuspidal vectors -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped Classical RestrictedProduct

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

section Local

variable {F : Type*} [NormedField F]

/-- The maximum of one and the norms of the entries of an actual matrix. -/
def matrixEntryMaxNorm (A : Matrix (Fin (n+1)) (Fin (n+1)) F) : ℝ :=
  max 1 (Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin (n+1)×Fin (n+1)=>‖A ij.1 ij.2‖))

theorem one_le_matrixEntryMaxNorm (A : Matrix (Fin (n+1)) (Fin (n+1)) F) :
    1≤matrixEntryMaxNorm A := le_max_left ..

theorem norm_entry_le_matrixEntryMaxNorm (A : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (i j : Fin (n+1)) : ‖A i j‖≤matrixEntryMaxNorm A :=
  (Finset.le_sup' (fun ij : Fin (n+1)×Fin (n+1)=>‖A ij.1 ij.2‖)
    (Finset.mem_univ (i,j))).trans (le_max_right ..)

theorem matrixEntryMaxNorm_le (A : Matrix (Fin (n+1)) (Fin (n+1)) F) {C : ℝ}
    (hC : 1≤C) (h : ∀ i j,‖A i j‖≤C) : matrixEntryMaxNorm A≤C := by
  apply max_le hC
  exact Finset.sup'_le _ _ (fun ij _=>h ij.1 ij.2)

theorem continuous_matrixEntryMaxNorm :
    Continuous (matrixEntryMaxNorm (F:=F) (n:=n)) := by
  apply continuous_const.max
  exact Continuous.finset_sup'_apply Finset.univ_nonempty
    (fun ij _=>((continuous_apply ij.2).comp (continuous_apply ij.1)).norm)

/-- Include the inverse matrix in the same height. -/
def unitEntryMaxNorm (g : GeneralLinearGroup (Fin (n+1)) F) : ℝ :=
  max (matrixEntryMaxNorm g.val) (matrixEntryMaxNorm g⁻¹.val)

theorem one_le_unitEntryMaxNorm (g : GeneralLinearGroup (Fin (n+1)) F) :
    1≤unitEntryMaxNorm g := (one_le_matrixEntryMaxNorm _).trans (le_max_left ..)

@[simp] theorem unitEntryMaxNorm_inv (g : GeneralLinearGroup (Fin (n+1)) F) :
    unitEntryMaxNorm g⁻¹=unitEntryMaxNorm g := by simp [unitEntryMaxNorm,max_comm]

theorem norm_entry_le_unitEntryMaxNorm (g : GeneralLinearGroup (Fin (n+1)) F)
    (i j : Fin (n+1)) : ‖g.val i j‖≤unitEntryMaxNorm g :=
  (norm_entry_le_matrixEntryMaxNorm _ _ _).trans (le_max_left ..)

theorem unitEntryMaxNorm_le (g : GeneralLinearGroup (Fin (n+1)) F) {C : ℝ}
    (hC : 1≤C) (h : ∀ i j,‖g.val i j‖≤C) (hi : ∀ i j,‖g⁻¹.val i j‖≤C) :
    unitEntryMaxNorm g≤C := max_le (matrixEntryMaxNorm_le _ hC h) (matrixEntryMaxNorm_le _ hC hi)

theorem continuous_unitEntryMaxNorm :
    Continuous (unitEntryMaxNorm (F:=F) (n:=n)) := by
  exact (continuous_matrixEntryMaxNorm.comp Units.continuous_val).max
    (continuous_matrixEntryMaxNorm.comp Units.continuous_coe_inv)

/-- The elementary Archimedean matrix product bound with exactly the
rank factor from the sum of entries. -/
private theorem norm_matrixMul_entry_le_rank
    (A B : Matrix (Fin (n+1)) (Fin (n+1)) F) {a b : ℝ} (ha : 0≤a)
    (hA : ∀ i j,‖A i j‖≤a) (hB : ∀ i j,‖B i j‖≤b)
    (i j : Fin (n+1)) : ‖(A*B) i j‖≤(n+1:ℝ)*a*b := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin (n+1),‖A i k*B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (n+1),a*b := Finset.sum_le_sum fun k _=>by
      rw [norm_mul]
      exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha
    _ = _ := by simp [Finset.card_univ,Fintype.card_fin,mul_assoc]

private theorem unitEntryMaxNorm_mul_arch
    (g h : GeneralLinearGroup (Fin (n+1)) F) :
    unitEntryMaxNorm (g*h)≤(n+1:ℝ)*unitEntryMaxNorm g*unitEntryMaxNorm h := by
  have hg := one_le_unitEntryMaxNorm g
  have hh := one_le_unitEntryMaxNorm h
  have hN : (1:ℝ)≤(n+1:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply unitEntryMaxNorm_le
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hg) hh
  · intro i j
    change ‖(g.val*h.val) i j‖≤_
    exact norm_matrixMul_entry_le_rank _ _ (zero_le_one.trans hg)
      (norm_entry_le_unitEntryMaxNorm g) (norm_entry_le_unitEntryMaxNorm h) i j
  · intro i j
    rw [_root_.mul_inv_rev,Units.val_mul]
    have H := norm_matrixMul_entry_le_rank (h⁻¹.val) (g⁻¹.val)
      (zero_le_one.trans (one_le_unitEntryMaxNorm h⁻¹))
      (norm_entry_le_unitEntryMaxNorm h⁻¹) (norm_entry_le_unitEntryMaxNorm g⁻¹) i j
    simpa only [unitEntryMaxNorm_inv,mul_right_comm (n+1:ℝ)] using H

end Local

private theorem unitEntryMaxNorm_mul_fin (v : FinPlace K)
    (g h : FinitePlaceGL (n+1) v) :
    unitEntryMaxNorm (g*h)≤unitEntryMaxNorm g*unitEntryMaxNorm h := by
  have hg := one_le_unitEntryMaxNorm g
  have hh := one_le_unitEntryMaxNorm h
  apply unitEntryMaxNorm_le (g*h) (one_le_mul_of_one_le_of_one_le hg hh)
  · intro i j
    change ‖(g.val*h.val) i j‖≤_
    exact finitePlace_norm_matrixMul_entry_le v (zero_le_one.trans hg) (zero_le_one.trans hh)
      (norm_entry_le_unitEntryMaxNorm g) (norm_entry_le_unitEntryMaxNorm h) i j
  · intro i j
    rw [_root_.mul_inv_rev,Units.val_mul]
    have H := finitePlace_norm_matrixMul_entry_le v
      (zero_le_one.trans (one_le_unitEntryMaxNorm h⁻¹)) (zero_le_one.trans (one_le_unitEntryMaxNorm g⁻¹))
      (norm_entry_le_unitEntryMaxNorm h⁻¹) (norm_entry_le_unitEntryMaxNorm g⁻¹) i j
    simpa only [unitEntryMaxNorm_inv,mul_comm (unitEntryMaxNorm h)] using H

/-- The place scale accounts for addition at Archimedean places only. -/
def matrixHeightPlaceScale (n : ℕ) (v : Place K) : ℝ :=
  match v with
  | .inf _ => n+1
  | .fin _ => 1

theorem one_le_matrixHeightPlaceScale (n : ℕ) (v : Place K) :
    1≤matrixHeightPlaceScale n v := by cases v <;> simp [matrixHeightPlaceScale]

/-- Submultiplicative symmetric local height with the arithmetic degree,
normalized to one on every finite hyperspecial. -/
def localMultiplicativeGLHeight (v : Place K) (g : PlaceGL (n+1) v) : ℝ :=
  (matrixHeightPlaceScale n v * unitEntryMaxNorm g)^v.deg

theorem one_le_localMultiplicativeGLHeight (v : Place K) (g : PlaceGL (n+1) v) :
    1≤localMultiplicativeGLHeight v g :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_matrixHeightPlaceScale n v) (one_le_unitEntryMaxNorm g))

theorem localMultiplicativeGLHeight_mul (v : Place K) (g h : PlaceGL (n+1) v) :
    localMultiplicativeGLHeight v (g*h)≤localMultiplicativeGLHeight v g*
      localMultiplicativeGLHeight v h := by
  have hz : unitEntryMaxNorm (g*h)≤matrixHeightPlaceScale n v*
      unitEntryMaxNorm g*unitEntryMaxNorm h := by
    cases v with
    | inf w => exact unitEntryMaxNorm_mul_arch g h
    | fin w => simpa [matrixHeightPlaceScale] using unitEntryMaxNorm_mul_fin w g h
  unfold localMultiplicativeGLHeight
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by
    exact mul_nonneg (zero_le_one.trans (one_le_matrixHeightPlaceScale n v))
      (zero_le_one.trans (one_le_unitEntryMaxNorm _))) _
  calc
    _ ≤ matrixHeightPlaceScale n v*(matrixHeightPlaceScale n v*unitEntryMaxNorm g*unitEntryMaxNorm h) :=
      mul_le_mul_of_nonneg_left hz (zero_le_one.trans (one_le_matrixHeightPlaceScale n v))
    _ = _ := by ring

@[simp] theorem localMultiplicativeGLHeight_inv (v : Place K) (g : PlaceGL (n+1) v) :
    localMultiplicativeGLHeight v g⁻¹=localMultiplicativeGLHeight v g := by
  simp [localMultiplicativeGLHeight]

theorem localMultiplicativeGLHeight_integral (v : FinPlace K)
    {g : FinitePlaceGL (n+1) v} (hg : g∈finitePlaceIntegralSubgroup (n+1) v) :
    localMultiplicativeGLHeight (.fin v) g=1 := by
  have h : unitEntryMaxNorm g=1 :=
    le_antisymm (unitEntryMaxNorm_le _ le_rfl
      (finitePlaceIntegralEntryNorm v hg)
      (finitePlaceIntegralEntryNorm v ((finitePlaceIntegralSubgroup (n+1) v).inv_mem hg)))
      (one_le_unitEntryMaxNorm g)
  simp [localMultiplicativeGLHeight,matrixHeightPlaceScale,h]

theorem continuous_localMultiplicativeGLHeight (v : Place K) :
    Continuous (localMultiplicativeGLHeight (n:=n) v) :=
  (continuous_const.mul continuous_unitEntryMaxNorm).pow _

/-- A symmetric submultiplicative adelic height, built on the actual
local matrix entries rather than a replacement product group. -/
def multiplicativeGLHeight (g : AdelicGL (n+1) K) : ℝ :=
  ∏ᶠ v : Place K,localMultiplicativeGLHeight v (adelicGLEval (n+1) v g)

theorem finite_multiplicativeGLHeight (g : AdelicGL (n+1) K) :
    Function.HasFiniteMulSupport (fun v : Place K=>localMultiplicativeGLHeight v (adelicGLEval (n+1) v g)) := by
  apply eventually_cofinite.mp
  filter_upwards [(adelicGLToPlaces g).property,Place.eventually_not_isInf (K:=K)] with v hv hi
  cases v with
  | inf w => simp at hi
  | fin w => exact localMultiplicativeGLHeight_integral w hv

theorem one_le_multiplicativeGLHeight (g : AdelicGL (n+1) K) :
    1≤multiplicativeGLHeight g :=
  one_le_finprod (fun v=>one_le_localMultiplicativeGLHeight v _)

theorem multiplicativeGLHeight_mul (g h : AdelicGL (n+1) K) :
    multiplicativeGLHeight (g*h)≤multiplicativeGLHeight g*multiplicativeGLHeight h := by
  unfold multiplicativeGLHeight
  rw [←finprod_mul_distrib (finite_multiplicativeGLHeight g) (finite_multiplicativeGLHeight h)]
  exact finprod_le_finprod₀ (finite_multiplicativeGLHeight (g*h))
    (fun v=>zero_le_one.trans (one_le_localMultiplicativeGLHeight v _))
    ((finite_multiplicativeGLHeight g).mul (finite_multiplicativeGLHeight h))
    (fun v=>by rw [map_mul]; exact localMultiplicativeGLHeight_mul v _ _)

@[simp] theorem multiplicativeGLHeight_inv (g : AdelicGL (n+1) K) :
    multiplicativeGLHeight g⁻¹=multiplicativeGLHeight g := by
  simp only [multiplicativeGLHeight,map_inv,localMultiplicativeGLHeight_inv]

set_option maxHeartbeats 500000 in
theorem continuous_multiplicativeGLHeight :
    Continuous (multiplicativeGLHeight (K:=K) (n:=n)) := by
  have h : Continuous (fun x : RestrictedAdelicGL (n+1) K=>
      ∏ᶠ v : Place K,localMultiplicativeGLHeight v (x v)) := by
    apply RProd.continuous_tensor (placeGLSubgroup_isOpen (n+1)) _
      continuous_localMultiplicativeGLHeight
    apply Place.eventually_iff_fin.mpr
    exact .of_forall fun v x hx=>localMultiplicativeGLHeight_integral v hx
  let e := adelicGLRestrictedProductEquiv (n+1) K
  change Continuous ((fun x : RestrictedAdelicGL (n+1) K=>
    ∏ᶠ v : Place K,localMultiplicativeGLHeight v (x v)) ∘ e)
  exact h.comp e.continuous

end TruthMines.Core.NumberTheory.Automorphic.Global
end
