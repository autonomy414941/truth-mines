/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.WeylGroup
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Rank recursion and integral row pivot for the spherical vector

A single matrix row can be moved onto the last basis line by an actual
hyperspecial element. The argument uses the adopted Iwasawa decomposition.
Splitting off that last line also splits the positive-root order sum in
the existing Borel half-modulus.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith

/-- Splitting the last basis line gives the half-modulus contribution of its roots. -/
theorem positiveRootOrderSum_castSucc {n : ℕ} (ℓ : Fin (n + 1) → ℤ) :
    positiveRootOrderSum ℓ =
      positiveRootOrderSum (fun i : Fin n => ℓ i.castSucc) +
        (∑ i : Fin n, (ℓ (Fin.last n) - ℓ i.castSucc)) := by
  classical
  simp only [positiveRootOrderSum, positiveRootPairs, Finset.sum_filter, Fintype.sum_prod_type]
  have hnot (i : Fin (n + 1)) : ¬ Fin.last n < i := not_lt_of_ge (Fin.le_last i)
  simp [Fin.sum_univ_castSucc, Finset.sum_add_distrib, hnot]

end TruthMines.Core.NumberTheory.Automorphic

open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- An integral automorphism moves any nonzero row onto the last coordinate. -/
theorem exists_integral_right_row_pivot {n : ℕ} (r : Fin (n + 1) → Fv)
    (hr : r ≠ 0) :
    ∃ k : finitePlaceIntegralSubgroup (n + 1) v, ∃ a : Fvˣ,
      r ᵥ* (k.val : Matrix (Fin (n + 1)) (Fin (n + 1)) Fv) =
        Pi.single (Fin.last n) (a : Fv) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra! hz
    exact hr (funext hz)
  let l := Fin.last n
  let σ := Equiv.swap l j
  let w := Gn.perm Fv σ
  have hw : w ∈ finitePlaceIntegralSubgroup (n + 1) v :=
    perm_mem_finitePlaceIntegralSubgroup v σ
  let u := r ᵥ* w.val
  have hu : u l = r j := by
    change (r ᵥ* (Gn.perm Fv σ).val) l = _
    rw [Gn.val_perm, Matrix.vecMul_permMatrix]
    simp [σ]
  let A := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Fv).updateRow l u
  have hu' : (∑ i : Fin (n + 1), u i •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Fv) i) = u := by
    funext i
    simp [Matrix.one_apply, smul_eq_mul]
  have hA : A.det = u l := by
    calc
      _ = ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Fv).updateRow l
          (∑ i : Fin (n + 1), u i • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Fv) i)).det := by
        rw [hu']
      _ = _ := by simp [Matrix.det_updateRow_sum, smul_eq_mul]
  let g : FinitePlaceGL (n + 1) v :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hA, hu]; exact hj)
  obtain ⟨b, hb, k, hk, hbk⟩ := finitePlace_iwasawa (n + 1) v g
  let B : upperBorel (F := Fv) (n + 1) := ⟨b, hb⟩
  let a := upperBorelDiagonal (n + 1) B l
  let k' := w * k⁻¹
  have hk' : k' ∈ finitePlaceIntegralSubgroup (n + 1) v :=
    (finitePlaceIntegralSubgroup _ _).mul_mem hw ((finitePlaceIntegralSubgroup _ _).inv_mem hk)
  refine ⟨⟨k', hk'⟩, a, ?_⟩
  have he : g * k⁻¹ = b := by rw [hbk, mul_assoc, mul_inv_cancel, mul_one]
  calc
    _ = (r ᵥ* w.val) ᵥ* k⁻¹.val := by
      change r ᵥ* (w.val * k⁻¹.val) = _
      rw [Matrix.vecMul_vecMul]
    _ = g.val l ᵥ* k⁻¹.val := by
      congr 1
      funext i
      change u i = (A l i)
      simp [A]
    _ = (g * k⁻¹).val l := rfl
    _ = b.val l := by rw [he]
    _ = _ := by
      funext i
      change b.val l i = Function.update (0 : Fin (n + 1) → Fv) l (a : Fv) i
      by_cases hi : i = l
      · subst i
        rw [Function.update_self]
        exact (upperBorelDiagonal_val B l).symm
      · rw [Function.update_of_ne hi]
        exact B.property.1 (lt_of_le_of_ne (Fin.le_last _) hi)

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
