/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SplitMatrixInvariants
public import TruthMines.Core.Algebra.CentralSimple.SeparableSplitting
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Matrix invariants and extension of splitting fields

The adopted matrix and algebra scalar-extension isomorphisms
transport a base element's actual split matrix by entrywise scalar
extension. Any two split models over a common field are conjugate.
-/

@[expose] public noncomputable section
open scoped TensorProduct
open TensorProduct
open TruthMines.Core.Algebra.BrauerGroup

namespace TruthMines.Core.Algebra.CentralSimple

universe u v
variable {K E N : Type u} [Field K] [Field E] [Field N] [Algebra K E]
variable {A : Type v} [Ring A] [Algebra K A] {n : ℕ}

/-- The existing matrix scalar-extension isomorphism has the
expected entry-level formula on elementary tensors. -/
theorem matrixBaseChangeEquiv_apply_tmul (B : Type u) [Ring B] [Algebra K B]
    (z : E) (M : Matrix (Fin n) (Fin n) B) :
    matrixBaseChangeEquiv (K:=K) (L:=E) B n (z ⊗ₜ[K] M) =
      M.map (fun b => z ⊗ₜ[K] b) := by
  classical
  unfold matrixBaseChangeEquiv
  change (matrixEquivTensor (Fin n) K (E ⊗[K] B)).symm
    ((Algebra.TensorProduct.assoc K K E E B (Matrix (Fin n) (Fin n) K)).symm
      (z ⊗ₜ[K] matrixEquivTensor (Fin n) K B M)) = _
  rw [matrixEquivTensor_apply,TensorProduct.tmul_sum,map_sum,map_sum]
  simp_rw [Algebra.TensorProduct.assoc_symm_tmul,matrixEquivTensor_apply_symm]
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.single_apply]
  rw [Finset.sum_eq_single (i,j)]
  · simp
  · intro p _ hne
    have hn : ¬(p.1 = i ∧ p.2 = j) := fun hh => hne (Prod.ext hh.1 hh.2)
    simp [hn]
  · simp

variable [Algebra K N] [Algebra E N] [IsScalarTower K E N]

/-- The actual extension of splitting isomorphisms carries the
base element to its entrywise base-changed splitting matrix. -/
theorem extendSplitting_apply_one_tmul
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    extendSplitting (N:=N) e (1 ⊗ₜ[K] a) =
      (e (1 ⊗ₜ[K] a)).map (algebraMap E N) := by
  unfold extendSplitting
  change (Algebra.TensorProduct.rid E N N).mapMatrix
    (matrixBaseChangeEquiv (K:=E) (L:=N) E n ((1:N) ⊗ₜ[E] e (1 ⊗ₜ[K] a))) = _
  rw [matrixBaseChangeEquiv_apply_tmul]
  ext i j
  simp [Matrix.map_apply,Algebra.TensorProduct.rid_tmul,Algebra.smul_def]

/-- Characteristic polynomials in two split models of one fixed
size over the same field are equal by actual inner conjugacy. -/
theorem splitMatrixHom_charpoly_eq [NeZero n]
    (e f : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    (splitMatrixHom e a).charpoly = (splitMatrixHom f a).charpoly := by
  let φ := e.symm.trans f
  obtain ⟨U,hU⟩ := skolemNoether_algEquiv φ
  have h : splitMatrixHom f a = (U : Matrix (Fin n) (Fin n) E) *
      splitMatrixHom e a * (↑U⁻¹ : Matrix (Fin n) (Fin n) E) := by
    have he := hU (splitMatrixHom e a)
    simpa [φ] using he
  rw [h,Matrix.charpoly_mul_comm,← mul_assoc,Units.inv_mul,one_mul]

/-- Characteristic polynomials correctly extend under further
field scalar extension of the entire splitting model. -/
theorem extendSplitting_charpoly (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    (splitMatrixHom (extendSplitting (N:=N) e) a).charpoly =
      ((splitMatrixHom e a).charpoly).map (algebraMap E N) := by
  rw [splitMatrixHom_apply,extendSplitting_apply_one_tmul,Matrix.charpoly_map,splitMatrixHom_apply]

end TruthMines.Core.Algebra.CentralSimple
