/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular
public import Mathlib.Topology.Algebra.Group.Matrix

/-! The classical diagonal projection of the standard upper Borel,
over the actual coefficient ring rather than just a local field. -/

@[expose] public section
noncomputable section
open Matrix Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic

variable {F : Type*} [CommRing F] {n : ℕ}

/-- The actual upper unitriangular group lies in the upper Borel. -/
theorem mem_upperBorel_of_mem_unipotent (g : Gn n F)
    (hg : g ∈ Gn.N n F) : g ∈ upperBorel (F := F) n := by
  apply mem_upperBorel_of_triangular
  intro i j hij
  have he := (Gn.mem_N g).mp hg hij.le
  change g.val i j = 0
  simpa only [id_eq, Matrix.one_apply_ne hij.ne'] using he


private theorem upperBorel_upper (b : upperBorel (F := F) n) {i j : Fin n}
    (h : j < i) : b.val i j = 0 :=
  b.property.1 h

private theorem upperBorel_mul_entry (b c : upperBorel (F := F) n) (i : Fin n) :
    (b * c).val i i = b.val i i * c.val i i := by
  change ((b.val : Matrix (Fin n) (Fin n) F) * (c.val : Matrix (Fin n) (Fin n) F)) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [upperBorel_upper b hj, zero_mul]
    · rw [upperBorel_upper c hj, mul_zero]
  · simp

/-- Projection of an upper Borel matrix onto its diagonal torus. -/
def upperBorelDiagonal (n : ℕ) : upperBorel (F := F) n →* (Fin n → Fˣ) where
  toFun b i :=
    ⟨b.val i i, (b⁻¹).val i i, by rw [← upperBorel_mul_entry, mul_inv_cancel]; simp,
      by rw [← upperBorel_mul_entry, inv_mul_cancel]; simp⟩
  map_one' := by
    funext i
    apply Units.ext
    exact Matrix.one_apply_eq i
  map_mul' b c := by
    funext i
    apply Units.ext
    exact upperBorel_mul_entry b c i

@[simp] theorem upperBorelDiagonal_val (b : upperBorel (F := F) n) (i : Fin n) :
    (upperBorelDiagonal n b i : F) = b.val i i := rfl

/-- Embed a tuple of diagonal units into the upper Borel. -/
def diagonalInBorel (a : Fin n → Fˣ) : upperBorel (F := F) n :=
  let d := Units.map (Matrix.diagonalRingHom (Fin n) F).toMonoidHom (MulEquiv.piUnits.symm a)
  ⟨d, ⟨by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (ne_of_gt h), by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (ne_of_gt h)⟩⟩

/-- The ambient matrix of a Borel diagonal is the standard group diagonal. -/
theorem diagonalInBorel_val (d : Fin n → Fˣ) :
    (diagonalInBorel d).val = Gn.diag d := by
  apply Units.ext
  rfl

/-- The Borel diagonal inclusion respects multiplication of unit coordinates. -/
theorem diagonalInBorel_mul (a b : Fin n → Fˣ) :
    diagonalInBorel (a * b) = diagonalInBorel a * diagonalInBorel b := by
  apply Subtype.ext
  simp [diagonalInBorel, map_mul]

@[simp] theorem upperBorelDiagonal_diagonalInBorel (a : Fin n → Fˣ) :
    upperBorelDiagonal n (diagonalInBorel a) = a := by
  funext i
  apply Units.ext
  rw [upperBorelDiagonal_val]
  change Matrix.diagonal (fun j => (a j : F)) i i = (a i : F)
  exact Matrix.diagonal_apply_eq _ _


theorem upperBorelDiagonal_det (b : upperBorel (F:=F) n) :
    Gn.det b.val=∏ i,upperBorelDiagonal n b i := by
  apply Units.ext
  change b.val.val.det=_
  have ht : b.val.val.IsUpperTriangular := b.property.1
  rw [Matrix.det_of_isUpperTriangular ht]
  change _ = (Units.coeHom F) (∏ i,upperBorelDiagonal n b i)
  rw [map_prod]
  rfl

theorem isClosed_upperBorel [TopologicalSpace F] [T1Space F] [IsTopologicalRing F] :
    IsClosed (upperBorel (F:=F) n : Set (Gn n F)) := by
  have he : (upperBorel (F:=F) n : Set (Gn n F)) =
      ⋂ ij : {ij : Fin n × Fin n // ij.2 < ij.1},{g | g.val ij.val.1 ij.val.2=0} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro hg ij
      exact hg.1 ij.property
    · intro hg
      apply mem_upperBorel_of_triangular
      intro i j hij
      exact hg ⟨(i,j),hij⟩
  rw [he]
  exact isClosed_iInter fun ij=>isClosed_singleton.preimage (Units.continuous_val.matrix_elem ij.val.1 ij.val.2)

theorem continuous_upperBorelDiagonal [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (upperBorelDiagonal (F:=F) n) := by
  apply continuous_pi
  intro i
  apply Units.continuous_iff.mpr
  exact ⟨(Units.continuous_val.comp continuous_subtype_val).matrix_elem i i,
    (Units.continuous_val.comp continuous_subtype_val.inv).matrix_elem i i⟩

end TruthMines.Core.NumberTheory.Automorphic
end
end
