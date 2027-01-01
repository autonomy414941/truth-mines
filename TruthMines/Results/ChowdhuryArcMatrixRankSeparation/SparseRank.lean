module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Minors9
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Field9
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Certifying rank lower bounds by sparse triangular factors

The selected rows and columns determine a square minor. Its two triangular
factors are represented by lists of nonzero lower entries and hexadecimal
digits of the upper rows. A sparse dot product checks their product.
-/

@[expose] public section

open Matrix Finset TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

def maskedCol {F : Type*} [Field F] [DecidableEq F] (u : Fin 8) (S : Fin 256)
    (hs : admissibleTerm (u,S,(1:F))) : Col 8 4 1 :=
  ⟨({u}, labelSet S.val), by
    have h : (labelSet S.val).card = 3 ∧ u ∉ labelSet S.val := of_decide_eq_true hs
    exact ⟨by simp, congrArg (· + 1) h.1, by simpa using h.2⟩⟩

theorem systematicEntry_eq {F : Type*} [Field F] [DecidableEq F] (a b : Fin 5 → F)
    (R : Fin 256) (u : Fin 8) (S : Fin 256)
    (hR : (labelSet R.val).card = 4) (hs : admissibleTerm (u,S,(1:F))) :
    systematicContribution a b R (u,S,1) =
      chowdhury (systematicArc a b) 1 ⟨_,hR⟩ (maskedCol u S hs) := by
  rw [systematicContribution_eq a b R hR]
  simpa only [mulVec_single_one, col_apply, maskedCol] using
    (columnContribution_eq (systematicArc a b) R hR (u,S,1) hs).symm

structure RankFactor (n : ℕ) where
  rows : Array (Fin 256)
  cols : Array (Fin 8 × Fin 256)
  lower : Array (List (Fin n × K9))
  upper : Array ℕ

namespace RankFactor

variable {n : ℕ}

def rowMask (d : RankFactor n) (i : Fin n) := d.rows[i.val]!
def colCode (d : RankFactor n) (j : Fin n) := d.cols[j.val]!

def sparseRow (l : List (Fin n × K9)) : Fin n → K9 :=
  (l.map fun p => (Pi.single p.1 p.2 : Fin n → K9)).sum

def L (d : RankFactor n) : Matrix (Fin n) (Fin n) K9 := .of fun i => sparseRow d.lower[i.val]!

def U (d : RankFactor n) : Matrix (Fin n) (Fin n) K9 :=
  .of fun i j => decodeK9 ((d.upper[i.val]! >>> (4*j.val)) &&& 15)

def productEntry (d : RankFactor n) (i j : Fin n) : K9 :=
  (d.lower[i.val]!.map fun p => p.2 * d.U p.1 j).sum

private theorem sparseRow_dot (l : List (Fin n × K9)) (x : Fin n → K9) :
    sparseRow l ⬝ᵥ x = (l.map (fun p => p.2 * x p.1)).sum := by
  induction l with
  | nil => simp [sparseRow]
  | cons p l ih =>
    simp only [sparseRow, List.map_cons, List.sum_cons, add_dotProduct, single_dotProduct] at *
    rw [ih]

theorem productEntry_eq (d : RankFactor n) (i j : Fin n) :
    d.productEntry i j = (d.L * d.U) i j :=
  (sparseRow_dot d.lower[i.val]! (fun k => d.U k j)).symm

def validIndices (d : RankFactor n) (i : Fin n) : Prop :=
  (labelSet (d.rowMask i).val).card = 4 ∧
    admissibleTerm ((d.colCode i).1,(d.colCode i).2,(1:K9))

instance (d : RankFactor n) (i : Fin n) : Decidable (d.validIndices i) :=
  inferInstanceAs (Decidable (_ ∧ _))

def validRow (d : RankFactor n) (a b : Fin 5 → K9) (i : Fin n) : Prop :=
  d.L i i ≠ 0 ∧ d.U i i ≠ 0 ∧ ∀ j : Fin n,
    (i < j → d.L i j = 0) ∧ (j < i → d.U i j = 0) ∧
    d.productEntry i j = systematicContribution a b (d.rowMask i) ((d.colCode j).1,(d.colCode j).2,1)

instance (d : RankFactor n) (a b : Fin 5 → K9) (i : Fin n) : Decidable (d.validRow a b i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The verified factorization makes the selected minor invertible. -/
theorem rank_lower (d : RankFactor n) (a b : Fin 5 → K9)
    (hi : ∀ i, d.validIndices i) (h : ∀ i, d.validRow a b i) :
    n ≤ (chowdhury (b:=4) (systematicArc a b) 1).rank := by
  let r (i : Fin n) : Row 8 4 := ⟨_, (hi i).1⟩
  let c (i : Fin n) : Col 8 4 1 := maskedCol (d.colCode i).1 (d.colCode i).2 (hi i).2
  let M := chowdhury (b:=4) (systematicArc a b) 1
  have he : M.submatrix r c = d.L * d.U := by
    apply Matrix.ext
    intro i j
    exact (systematicEntry_eq a b (d.rowMask i) (d.colCode j).1 (d.colCode j).2
      (hi i).1 (hi j).2).symm.trans (((h i).2.2 j).2.2.symm.trans (d.productEntry_eq i j))
  have hl : d.L.IsLowerTriangular := fun i j hij => ((h i).2.2 j).1 hij
  have hu : d.U.IsUpperTriangular := fun i j hij => ((h i).2.2 j).2.1 hij
  have hd : (M.submatrix r c).det ≠ 0 := by
    rw [he, det_mul]
    exact mul_ne_zero (hl.det_ne_zero_iff.mpr fun i => (h i).1)
      (hu.det_ne_zero_iff.mpr fun i => (h i).2.1)
  have hle := M.rank_submatrix_le r c
  simpa only [Matrix.rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)),
    Fintype.card_fin] using hle

end RankFactor
end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
