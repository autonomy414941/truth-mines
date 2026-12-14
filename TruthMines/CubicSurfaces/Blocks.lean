import TruthMines.CubicSurfaces.Variables
import Mathlib.LinearAlgebra.Matrix.Block

/-! # One scalar block and a block of size two for each point -/

open Finset Matrix
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {m : ℕ}

def groupId : Slot m → WithBot (Fin m)
  | none => ⊥
  | some (i,_) => i

private def firstBlock : Unit ≃ {a : Slot m // groupId a = ⊥} where
  toFun _ := ⟨none,rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨_|⟨i,j⟩,h⟩
    · rfl
    · simp [groupId] at h

private def nextBlock (i : Fin m) : Fin 2 ≃ {a : Slot m // groupId a = ↑i} where
  toFun j := ⟨some (i,j),rfl⟩
  invFun a := a.val.elim 0 Prod.snd
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨_|⟨k,j⟩,h⟩
    · simp [groupId] at h
    · simp [groupId] at h
      subst k
      rfl

variable {L : Type} [Field L]

def blockDet (A : Matrix (Slot m) (Slot m) L) (i : Fin m) : L :=
  A (some (i,0)) (some (i,0)) * A (some (i,1)) (some (i,1)) -
    A (some (i,0)) (some (i,1)) * A (some (i,1)) (some (i,0))

private lemma det_first (A : Matrix (Slot m) (Slot m) L) :
    (A.toSquareBlock groupId ⊥).det = A none none := by
  rw [← det_submatrix_equiv_self firstBlock,det_unique]
  rfl

private lemma det_next (A : Matrix (Slot m) (Slot m) L) (i : Fin m) :
    (A.toSquareBlock groupId ↑i).det = blockDet A i := by
  rw [← det_submatrix_equiv_self (nextBlock i),det_fin_two]
  rfl

private abbrev allBlocks (m : ℕ) : Fintype (WithBot (Fin m)) :=
  inferInstanceAs (Fintype (Option (Fin m)))

private lemma prod_bot (f : WithBot (Fin m) → L) :
    let _ := allBlocks m
    (∏ i, f i) = f ⊥ * ∏ i : Fin m, f ↑i :=
  Fintype.prod_option (fun i : Option (Fin m) => f i)

private lemma blocks_prod (A : Matrix (Slot m) (Slot m) L) :
    let _ := allBlocks m
    (∏ k : WithBot (Fin m), (A.toSquareBlock groupId k).det) =
      A none none * ∏ i, blockDet A i := by
  intro
  rw [prod_bot (fun i => (A.toSquareBlock groupId i).det)]
  exact congrArg₂ (· * ·) (det_first A) (prod_congr rfl fun i _ => det_next A i)

theorem det_blocks {A : Matrix (Slot m) (Slot m) L}
    (h₁ : ∀ i j, A (some (i,j)) none = 0)
    (h₂ : ∀ i j k l, k < i → A (some (i,j)) (some (k,l)) = 0) :
    A.det = A none none * ∏ i, blockDet A i := by
  have hh : A.BlockTriangular groupId := by
    rintro (_|⟨i,j⟩) (_|⟨k,l⟩) h
    · exact (lt_irrefl _ h).elim
    · exact (not_lt_of_ge (bot_le : (⊥ : WithBot (Fin m)) ≤ (k : WithBot (Fin m))) h).elim
    · exact h₁ i j
    · exact h₂ i j k l (WithBot.coe_lt_coe.mp h)
  let _ := allBlocks m
  have he : (univ : Finset (Slot m)).image groupId = univ := by
    refine eq_univ_iff_forall.mpr ?_
    intro k
    induction k using WithBot.recBotCoe with
    | bot => exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    | coe i => exact mem_image.mpr ⟨some (i,0),mem_univ _,rfl⟩
  rw [Matrix.BlockTriangular.det (b := groupId (m := m)) hh,he]
  exact blocks_prod A

end CubicSurfaces
