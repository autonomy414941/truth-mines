/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.WeylGroup
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

/-!
# The rank-one calculation in a simple-root subgroup of GL(n)

The nonintegral cell is factored in the actual matrix group. The lower root transvection in
this factorization has integral coefficients, rather than being dropped from the calculation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

noncomputable section

private theorem rankOneWeylTransvection (i j : Fin n) (hij : i ≠ j) (x : Fˣ) :
    (Equiv.swap i j).permMatrix F * Matrix.transvection i j (x : F) =
      Matrix.diagonal (fun k => if k = i then -(x : F)⁻¹ else if k = j then (x : F) else 1) *
        (Matrix.transvection i j (-(x : F)) * Matrix.transvection j i (x : F)⁻¹) := by
  have hx : (x : F) ≠ 0 := x.ne_zero
  let P := (Equiv.swap i j).permMatrix F
  have hz : (-(x : F)) * (x : F)⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ hx]
  have hprod : Matrix.transvection i j (-(x : F)) * Matrix.transvection j i (x : F)⁻¹ =
      (1 : Matrix (Fin n) (Fin n) F) + Matrix.single j i (x : F)⁻¹ +
        Matrix.single i j (-(x : F)) + Matrix.single i i (-1) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.single_mul_single_same, hz]
    abel
  change P * Matrix.transvection i j (x : F) = _
  rw [hprod, Matrix.transvection, Matrix.mul_add, Matrix.mul_one]
  ext k l
  rw [Matrix.add_apply, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  have hP : (P * Matrix.single i j (x : F)) k l = if l = j then P k i * (x : F) else 0 := by
    by_cases h : l = j
    · subst l
      rw [Matrix.mul_single_apply_same, ite_eq_left rfl]
    · rw [Matrix.mul_single_apply_of_ne (hbj := h), ite_eq_right h]
  rw [hP]
  simp only [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;> by_cases hlj : l = j <;>
    subst_vars <;>
    simp_all [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_def,
      eq_comm, mul_inv_cancel₀, inv_mul_cancel₀]

private theorem swap_inv (i j : Fin n) :
    (Equiv.swap i j : Equiv.Perm (Fin n))⁻¹ = Equiv.swap i j :=
  Equiv.symm_swap i j

/-- The additive root parametrization in the actual topological matrix group. -/
theorem transvection_continuous [TopologicalSpace F] [IsTopologicalRing F]
    {a b : Fin n} (hab : a ≠ b) :
    Continuous (fun x : F => GeneralLinearGroup.transvection a b hab x) := by
  have h₁ : Continuous (fun x : F => Matrix.transvection a b x) := by
    apply continuous_matrix
    intro i₀ j₀
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    by_cases he : a = i₀ ∧ b = j₀
    · simp only [he]
      exact continuous_const.add continuous_id
    · simp only [he, ite_false, add_zero]
      exact continuous_const
  exact Units.continuous_iff.mpr ⟨h₁, h₁.comp continuous_neg⟩

theorem transvection_mem_integralSubgroup (O : Subring F) {i j : Fin n}
    (hij : i ≠ j) {x : F} (hx : x ∈ O) :
    GeneralLinearGroup.transvection i j hij x ∈ integralSubgroup n O := by
  refine ⟨GeneralLinearGroup.transvection i j hij (⟨x,hx⟩ : O),?_⟩
  apply Units.ext
  change (Matrix.transvection i j (⟨x,hx⟩ : O)).map O.subtype = Matrix.transvection i j x
  ext a b
  simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, map_add,
    Matrix.one_apply, Matrix.single_apply, apply_ite, map_one, map_zero, Subring.subtype_apply]
  split <;> simp_all

/-- Inverse diagonal conjugation scales an elementary root by the corresponding unit ratio. -/
theorem diagonal_inv_conj_transvection (a : Fin n → Fˣ) {i j : Fin n}
    (h : i ≠ j) (x : F) :
    (Gn.diag a)⁻¹ * GeneralLinearGroup.transvection i j h x * Gn.diag a =
      GeneralLinearGroup.transvection i j h ((a j / a i).val * x) := by
  apply Units.ext
  ext r s
  rw [← map_inv, show Gn.diag a = (Gn.diag a⁻¹)⁻¹ by simp, Gn.diag_conj]
  simp only [Pi.inv_apply, inv_div_inv]
  change (a s / a r).val * Matrix.transvection i j x r s =
    Matrix.transvection i j ((a j / a i).val * x) r s
  by_cases hrs : r = s
  · subst s
    have hn : ¬ (i = r ∧ j = r) := fun e => h (e.1.trans e.2.symm)
    simp [Matrix.transvection, hn]
  · by_cases e : i = r ∧ j = s
    · obtain ⟨rfl,rfl⟩ := e
      simp [Matrix.transvection, hrs]
    · simp [Matrix.transvection, Matrix.one_apply_ne hrs, e]

/-- The upper root parametrization as an element of the existing Borel subgroup. -/
def upperTransvection {i j : Fin n} (hij : i < j) (x : F) : upperBorel (F := F) n :=
  ⟨GeneralLinearGroup.transvection i j hij.ne x,
    mem_upperBorel_of_triangular _ (by
      intro a b hab
      change Matrix.transvection i j x a b = 0
      change b < a at hab
      have h : ¬ (i = a ∧ j = b) := by
        rintro ⟨rfl,rfl⟩
        exact hij.asymm hab
      simp [Matrix.transvection, hab.ne', h])⟩

@[simp] theorem upperBorelDiagonal_upperTransvection {i j : Fin n} (hij : i < j) (x : F) :
    upperBorelDiagonal n (upperTransvection hij x) = 1 := by
  funext k
  apply Units.ext
  rw [upperBorelDiagonal_val]
  change Matrix.transvection i j x k k = 1
  have h : ¬ (i = k ∧ j = k) := fun h => hij.ne (h.1.trans h.2.symm)
  simp [Matrix.transvection, h]

/-- The diagonal on the open cell, for the unsigned standard Weyl representative. -/
def rankOneDiagonal (i j : Fin n) (x : Fˣ) (k : Fin n) : Fˣ :=
  if k = i then -x⁻¹ else if k = j then x else 1

theorem Gn.perm_mul_transvection {i j : Fin n} (hij : i < j) (x : Fˣ) :
    Gn.perm F (Equiv.swap i j) * (upperTransvection hij (x : F)).val =
      ((diagonalInBorel (rankOneDiagonal i j x) * upperTransvection hij (-(x : F))).val) *
        GeneralLinearGroup.transvection j i hij.ne' (x : F)⁻¹ := by
  apply Units.ext
  change (Gn.perm F (Equiv.swap i j)).val * Matrix.transvection i j (x : F) =
    (Matrix.diagonal (fun k => ((rankOneDiagonal i j x k : Fˣ) : F)) *
      Matrix.transvection i j (-(x : F))) * Matrix.transvection j i (x : F)⁻¹
  rw [Gn.val_perm, swap_inv, mul_assoc]
  convert rankOneWeylTransvection i j hij.ne x using 4 with k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [rankOneDiagonal, hki, hkj, hij.ne']

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
