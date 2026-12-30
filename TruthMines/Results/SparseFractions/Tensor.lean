module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Continuants
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Matrix entries for simultaneous continued fractions

Keep one two-dimensional factor per slot. Multiple slots can read the
same digit sequence. The tensor matrix then records all products with
the specified degree in the entries of each prefix.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

variable {J K : Type} [Fintype J] [Field K]

abbrev Bits (J : Type) := J → Fin 2

abbrev Tensor (J K : Type) := Matrix (Bits J) (Bits J) K

def pack (A : J → Mat K) : Tensor J K :=
  Matrix.of fun r c => ∏ j, A j (r j) (c j)

theorem pack_apply (A : J → Mat K) (r c : Bits J) :
    pack A r c = ∏ j, A j (r j) (c j) := rfl

theorem pack_one : pack (fun _ : J => (1 : Mat K)) = 1 := by
  ext r c
  simp only [pack_apply, Matrix.one_apply, prod_boole, mem_univ, forall_const, funext_iff]

theorem pack_mul (A B : J → Mat K) :
    pack (fun j => A j * B j) = pack A * pack B := by
  ext r c
  simp only [pack_apply, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

theorem pack_scale (a : K) (A : J → Mat K) :
    pack (fun j => a • A j) = a ^ Fintype.card J • pack A := by
  ext r c
  simp only [pack_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const,
    card_univ]

/-- Insert one operator, using identities in all other slots. -/
def place (j : J) (A : Mat K) : Tensor J K :=
  pack (fun i => if i = j then A else 1)

theorem place_apply (j : J) (A : Mat K) (r c : Bits J) :
    place j A r c = A (r j) (c j) *
      ∏ i ∈ univ.erase j, (1 : Mat K) (r i) (c i) := by
  rw [place, pack_apply, ← mul_prod_erase _ _ (mem_univ j)]
  simp only [ite_true]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

theorem place_add (j : J) (A B : Mat K) :
    place j (A + B) = place j A + place j B := by
  ext r c
  simp only [place_apply, Matrix.add_apply, add_mul]

theorem place_sub (j : J) (A B : Mat K) :
    place j (A - B) = place j A - place j B := by
  ext r c
  simp only [place_apply, Matrix.sub_apply, sub_mul]

theorem place_smul (j : J) (a : K) (A : Mat K) :
    place j (a • A) = a • place j A := by
  ext r c
  simp only [place_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem place_mul (j : J) (A B : Mat K) :
    place j A * place j B = place j (A * B) := by
  unfold place
  rw [← pack_mul]
  congr 1
  funext i
  split <;> simp

theorem place_comm {i j : J} (h : i ≠ j) (A B : Mat K) :
    place i A * place j B = place j B * place i A := by
  unfold place
  rw [← pack_mul, ← pack_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · simp [hk,h]
  · simp [hk]

/-- Infinitesimal action of the simultaneous matrices. -/
def tangent (A : J → Mat K) : Tensor J K := ∑ j, place j (A j)

theorem tangent_add (A B : J → Mat K) :
    tangent (fun j => A j + B j) = tangent A + tangent B := by
  simp only [tangent, place_add, sum_add_distrib]

theorem tangent_sub (A B : J → Mat K) :
    tangent (fun j => A j - B j) = tangent A - tangent B := by
  simp only [tangent, place_sub, sum_sub_distrib]

theorem tangent_smul (a : K) (A : J → Mat K) :
    tangent (fun j => a • A j) = a • tangent A := by
  simp only [tangent, place_smul, smul_sum]

theorem tangent_bracket (A B : J → Mat K) :
    tangent (fun j => A j * B j - B j * A j) = tangent A * tangent B - tangent B * tangent A := by
  unfold tangent
  rw [Matrix.sum_mul, Matrix.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib, sum_eq_single i]
  · rw [place_mul, place_mul, place_sub]
  · intro j _ hj
    exact sub_eq_zero.mpr (place_comm (Ne.symm hj) _ _)
  · simp

end TruthMines.SparseFractions
