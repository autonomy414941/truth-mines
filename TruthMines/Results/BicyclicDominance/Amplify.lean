module

public import TruthMines.Results.BicyclicDominance.Feedback
public import TruthMines.Results.BicyclicCoinvariants.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Lemmas

/-!
# Replication of matrix coefficients and perturbation of one block row
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {m : ℕ}

open Matrix

abbrev Grid (p s m : ℕ) [Fact p.Prime] := Square (Mat p s) m

/-- Flatten a matrix of square blocks. -/
def flat : Grid p s m →+* Mat p (m*s) :=
  (reindexRingEquiv (Series p) finProdFinEquiv).toRingHom.comp
    (compAlgEquiv (Fin m) (Fin s) (Series p) (Series p)).toRingHom

/-- Repeat one matrix along a block diagonal. -/
def repeatMat (m : ℕ) : Mat p s →+* Mat p (m*s) :=
  flat.comp (Matrix.scalar (Fin m))

theorem flat_entry (Z : Grid p s m) (i j : Fin m) (k l : Fin s) :
    flat Z (finProdFinEquiv (i,k)) (finProdFinEquiv (j,l)) = Z i j k l := by
  change (comp _ _ _ _ _ Z) (finProdFinEquiv.symm (finProdFinEquiv (i,k)))
    (finProdFinEquiv.symm (finProdFinEquiv (j,l))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem repeat_as (m : ℕ) (Z : Mat p s) :
    repeatMat m Z = flat (scalar (Fin m) Z) := rfl

theorem repeat_Y : repeatMat m (Y p s) = Y p (m*s) := by
  ext i j : 2
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [repeat_as, flat_entry, scalar_apply, diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [Y, algebraMap_eq_diagonal, Matrix.diagonal_apply]
  · simp [h, Y, algebraMap_eq_diagonal]

theorem good_first (A : Mat p s) (m : ℕ) :
    ∃ S : Grid p s (m+1), Shift S ∧ IsUnit (repeatMat (m+1) A + flat S) := by
  obtain ⟨S, hs, he⟩ := linear_shift A m
  refine ⟨S, hs, IsUnit.of_mul_eq_one (flat (S^m)) ?_⟩
  rw [repeat_as, ← map_add, ← map_mul, he, map_one]

private theorem lift_pencil {A S : Mat p s} (h : Commute A S)
    (hi : IsUnit (S^p+(A^p-A)-S)) : IsUnit ((A+S)^p-(A+S)) := by
  by_cases hn : Nonempty (Fin s)
  · apply unit_lift
    rw [map_sub, map_pow, map_add, add_pow_char_of_commute p (h.map residue)]
    have he := hi.map residue
    rw [map_sub, map_add, map_pow, map_sub, map_pow] at he
    convert he using 1
    abel
  · let : IsEmpty (Fin s) := not_nonempty_iff.mp hn
    rw [Subsingleton.elim ((A+S)^p-(A+S)) 1]
    exact isUnit_one

theorem good_second (H : Mat p s) (m : ℕ) (hm : p ≤ m+1) :
    ∃ S : Grid p s (m+1), Shift S ∧
      IsUnit ((repeatMat (m+1) H + flat S)^p-(repeatMat (m+1) H + flat S)) := by
  obtain ⟨S, hs, hc, he⟩ := pencil_shift H p m (Fact.out : p.Prime).two_le hm
  refine ⟨S, hs, lift_pencil (hc.map flat) (IsUnit.of_mul_eq_one (flat (S^(m+1-p))) ?_)⟩
  have h := congrArg flat he
  rw [map_mul, map_sub, map_add, map_pow, ← repeat_as, map_sub, map_pow, map_one] at h
  exact h

end TruthMines.Results.BicyclicDominance
