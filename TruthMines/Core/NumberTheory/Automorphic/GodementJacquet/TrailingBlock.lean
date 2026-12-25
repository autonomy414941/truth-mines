/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RowDecomposition
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge

import Mathlib.LinearAlgebra.Matrix.Reindex
import TruthMines.Core.NumberTheory.Arith.Place.ValuationProducts

/-! The genuine trailing one-dimensional Borel block and its spherical character. -/

@[expose] public noncomputable section

open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

/-- The actual matrix with upper-left block (A), upper-right column (b),
and last row zero except for its last entry (a). -/
def trailingBlock {R : Type*} [Zero R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (a : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A (fun i (_ : Fin 1) => b i) 0 (fun _ _ : Fin 1 => a))

section Block

variable {R : Type*} [Zero R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (a : R)

@[simp] theorem trailingBlock_castSucc (i j : Fin n) :
    trailingBlock A b a i.castSucc j.castSucc = A i j := by
  simp [trailingBlock]
  rfl

@[simp] theorem trailingBlock_upperRight (i : Fin n) :
    trailingBlock A b a i.castSucc (Fin.last n) = b i := by
  simp [trailingBlock]
  rfl

@[simp] theorem trailingBlock_lowerLeft (j : Fin n) :
    trailingBlock A b a (Fin.last n) j.castSucc = 0 := by
  simp [trailingBlock]
  rfl

@[simp] theorem trailingBlock_lowerRight :
    trailingBlock A b a (Fin.last n) (Fin.last n) = a := by
  simp [trailingBlock]
  rfl

end Block

theorem trailingBlock_det {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (a : R) :
    (trailingBlock A b a).det = A.det * a := by
  rw [trailingBlock, Matrix.det_reindex_self]
  calc
    _ = A.det * Matrix.det ((fun _ _ : Fin 1 => a) : Matrix (Fin 1) (Fin 1) R) :=
      Matrix.det_fromBlocks_zero₂₁ A (fun i (_ : Fin 1) => b i) (fun _ _ : Fin 1 => a)
    _ = _ := congrArg (A.det * ·)
      (Matrix.det_fin_one ((fun _ _ => a) : Matrix (Fin 1) (Fin 1) R))

/-- Right multiplication by a block with final diagonal entry one. -/
theorem trailingBlock_mul_lift {R : Type*} [Semiring R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (a : R) :
    trailingBlock A b a * trailingBlock B 0 1 = trailingBlock (A * B) b a := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

section Units
variable {R : Type*} [CommRing R] {n : ℕ}
local notation "G" => GeneralLinearGroup (Fin n) R
local notation "G₊" => GeneralLinearGroup (Fin (n+1)) R
local notation "V" => Fin n → R

/-- Extend the existing trailing matrix block to units over an arbitrary
commutative ring, in particular the actual adele ring. -/
def trailingBlockUnit (A : G) (b : V) (a : Rˣ) : G₊ :=
  GeneralLinearGroup.mk'' (trailingBlock A.val b (a:R)) (by
    rw [trailingBlock_det]
    exact (GeneralLinearGroup.det A).isUnit.mul a.isUnit)

@[simp] theorem trailingBlockUnit_val (A : G) (b : V) (a : Rˣ) :
    (trailingBlockUnit A b a).val = trailingBlock A.val b (a:R) :=
  rfl

@[simp] theorem trailingBlockUnit_det (A : G) (b : V) (a : Rˣ) :
    GeneralLinearGroup.det (trailingBlockUnit A b a) = GeneralLinearGroup.det A * a := by
  apply Units.ext
  change (trailingBlockUnit A b a).val.det = A.val.det*(a:R)
  rw [trailingBlockUnit_val,trailingBlock_det]

theorem trailingBlockUnit_mul (A B : G) (u v : V) (a b : Rˣ) :
    trailingBlockUnit A u a * trailingBlockUnit B v b =
      trailingBlockUnit (A*B) (A.val *ᵥ v + (b:R) • u) (a*b) := by
  apply Units.ext
  simp only [Units.val_mul,trailingBlockUnit_val]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]

end Units

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Bv" => upperBorel (F := Fv)
local notation "Gv" => fun m => FinitePlaceGL m v

/-- The invertible trailing block on Mathlib's actual group of matrix units. -/
def trailingBlockGL (A : Gv n) (b : Fin n → Fv) (a : Fvˣ) : Gv (n + 1) :=
  trailingBlockUnit A b a

@[simp] theorem trailingBlockGL_val (A : Gv n) (b : Fin n → Fv) (a : Fvˣ) :
    (trailingBlockGL v A b a).val = trailingBlock A.val b a := rfl

/-- The native upper Borel contains the trailing block of an upper Borel. -/
def trailingBorel (A : Bv n) (b : Fin n → Fv) (a : Fvˣ) : Bv (n + 1) :=
  ⟨trailingBlockGL v A.val b a, by
    apply mem_upperBorel_of_triangular
    intro i j hij
    change trailingBlock A.val.val b a i j = 0
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast j => exact trailingBlock_lowerLeft _ _ _ j
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast j =>
        rw [trailingBlock_castSucc]
        exact A.property.1 (by simpa using hij)⟩

@[simp] theorem trailingBorel_val (A : Bv n) (b : Fin n → Fv) (a : Fvˣ) :
    (trailingBorel v A b a).val = trailingBlockGL v A.val b a := rfl

@[simp] theorem trailingBorelDiagonal_castSucc (A : Bv n) (b : Fin n → Fv) (a : Fvˣ)
    (i : Fin n) :
    upperBorelDiagonal (n + 1) (trailingBorel v A b a) i.castSucc =
      upperBorelDiagonal n A i := by
  apply Units.ext
  simp only [upperBorelDiagonal_val, trailingBorel_val, trailingBlockGL_val, trailingBlock_castSucc]

@[simp] theorem trailingBorelDiagonal_last (A : Bv n) (b : Fin n → Fv) (a : Fvˣ) :
    upperBorelDiagonal (n + 1) (trailingBorel v A b a) (Fin.last n) = a := by
  apply Units.ext
  simp only [upperBorelDiagonal_val, trailingBorel_val, trailingBlockGL_val, trailingBlock_lowerRight]

/-- Block rank recursion with the actual normalized Borel character and the
additional positive roots against the last coordinate. -/
theorem normalizedCharacter_trailingBorel (α : Fin (n + 1) → ℂˣ)
    (A : Bv n) (b : Fin n → Fv) (a : Fvˣ) :
    normalizedUnramifiedCharacter v α (trailingBorel v A b a) =
      normalizedUnramifiedCharacter v (fun i => α i.castSucc) A *
        (α (Fin.last n) ^ v.ord a *
          residueCardSqrt v ^ ∑ i : Fin n, (v.ord a - v.ord (upperBorelDiagonal n A i))) := by
  simp only [normalizedUnramifiedCharacter, MonoidHom.mul_apply, borelHalfModulus_eq_zpow,
    unramifiedBorelCharacter, MonoidHom.coe_mk, OneHom.coe_mk, positiveRootOrderSum_castSucc,
    Fin.prod_univ_castSucc, trailingBorelDiagonal_castSucc, trailingBorelDiagonal_last, _root_.zpow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- The shared mirabolic Levi is the unit-corner specialization of the
trailing matrices used in the recursion. -/
theorem mirabolicLevi_val_eq_trailingBlock (k : Gv n) :
    ((Whittaker.mirabolicLevi n Fv) k).val.val = trailingBlock k.val 0 1 := by
  change (Whittaker.mirabolicBlock k 0).val = trailingBlock k.val 0 1
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- The shared mirabolic Levi inclusion takes hyperspecial elements
to hyperspecial elements, fixing the last coordinate. -/
def trailingIntegralLift (k : finitePlaceIntegralSubgroup n v) :
    finitePlaceIntegralSubgroup (n + 1) v := by
  let R := (Place.fin v).subring
  have hk : k.val ∈ integralSubgroup n R := k.property
  rw [integralSubgroup_eq_matrix_units] at hk
  refine ⟨((Whittaker.mirabolicLevi n Fv) k.val).val, ?_⟩
  change ((Whittaker.mirabolicLevi n Fv) k.val).val ∈ integralSubgroup (n + 1) R
  rw [integralSubgroup_eq_matrix_units]
  have hI (q : Gv n) (hq : ∀ i j, q.val i j ∈ R) :
      ∀ i j, ((Whittaker.mirabolicLevi n Fv) q).val.val i j ∈ R := by
    rw [mirabolicLevi_val_eq_trailingBlock v q]
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [hq]
  refine ⟨hI k.val hk.1, ?_⟩
  change ∀ i j, (((Whittaker.mirabolicLevi n Fv) k.val).val⁻¹).val i j ∈ R
  have h := hI k.val⁻¹ hk.2
  rw [map_inv] at h
  exact h

private theorem trailingBlockGL_mul_lift (A k : Gv n) (b : Fin n → Fv) (a : Fvˣ) :
    trailingBlockGL v A b a * ((Whittaker.mirabolicLevi n Fv) k).val =
      trailingBlockGL v (A * k) b a := by
  apply Units.ext
  change trailingBlock A.val b a * ((Whittaker.mirabolicLevi n Fv) k).val.val =
    trailingBlock (A.val * k.val) b a
  rw [mirabolicLevi_val_eq_trailingBlock v]
  exact trailingBlock_mul_lift A.val k.val b a

/-- The determinant is the product of the existing Borel diagonal units. -/
theorem upperBorel_det_eq_prod (B : Bv n) :
    Matrix.GeneralLinearGroup.det B.val = ∏ i, upperBorelDiagonal n B i := by
  apply Units.ext
  change B.val.val.det = (Units.coeHom Fv) (∏ i, upperBorelDiagonal n B i)
  rw [map_prod]
  exact Matrix.det_of_isUpperTriangular (M := B.val.val) B.property.1

/-- This is a pointwise block recursion for the true induced vector, with
no summability or factorization assumption. Its lower-rank determinant is
that of the genuine upper-left general-linear block. -/
theorem normalizedSphericalVector_trailingBlock (α : Fin (n + 1) → ℂˣ)
    (A : Gv n) (b : Fin n → Fv) (a : Fvˣ) :
    (normalizedSphericalVector v α).valueAt v α (trailingBlockGL v A b a) =
      (normalizedSphericalVector v (fun i => α i.castSucc)).valueAt v (fun i => α i.castSucc) A *
        ((α (Fin.last n) : ℂ) ^ v.ord a *
          (residueCardSqrt v : ℂ) ^ ((n : ℤ) * v.ord a - v.ord A.det)) := by
  obtain ⟨B, hB, k, hk, hA⟩ := finitePlace_iwasawa n v A
  let B' : Bv n := ⟨B, hB⟩
  let k' : finitePlaceIntegralSubgroup n v := ⟨k, hk⟩
  have hL : trailingBlockGL v A b a = (trailingBorel v B' b a).val *
      (trailingIntegralLift v k').val := by
    change trailingBlockGL v A b a = trailingBlockGL v B b a * ((Whittaker.mirabolicLevi n Fv) k).val
    rw [trailingBlockGL_mul_lift, ← hA]
  have hR : (normalizedSphericalVector v (fun i => α i.castSucc)).valueAt v
      (fun i => α i.castSucc) A =
      (normalizedUnramifiedCharacter v (fun i => α i.castSucc) B' : ℂ) := by
    rw [hA]
    exact normalizedSphericalVector_apply v _ B' k'
  have hVal : v.ord A.det = ∑ i, v.ord (upperBorelDiagonal n B' i) := by
    calc
      _ = v.ord (Matrix.GeneralLinearGroup.det B) := by
        rw [hA, map_mul, v.ord_mul, determinant_order_eq_zero_of_integral v k hk, add_zero]
      _ = _ := by
        change v.ord (Matrix.GeneralLinearGroup.det B'.val) = _
        rw [upperBorel_det_eq_prod v B', v.ord_prod]
  have hsum : (∑ i : Fin n, (v.ord a - v.ord (upperBorelDiagonal n B' i))) =
      (n : ℤ) * v.ord a - v.ord A.det := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hVal]
  rw [hL, normalizedSphericalVector_apply, hR, normalizedCharacter_trailingBorel, hsum]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
