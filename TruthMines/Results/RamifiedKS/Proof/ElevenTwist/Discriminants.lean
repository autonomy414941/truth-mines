module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Coefficients
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ordinary Gram determinants in the two-parameter comparison

In rank six the discriminants of the even Clifford centres use
the negatives of these determinants.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

private def perm : ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ≃ Fin 6 :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private def block (x y : ℤ) : Sq 2 := !![x,y;y,5*x]

private def pack (X Y Z : Sq 2) : Sq 6 :=
  (fromBlocks (fromBlocks X 0 0 Y) 0 0 Z).submatrix perm.symm perm.symm

private theorem block_det (x y : ℤ) : (block x y).det = 5*x^2 - y^2 := by
  simp [block, det_fin_two]
  ring

private theorem pack_det (X Y Z : Sq 2) :
    (pack X Y Z).det = (X.det * Y.det) * Z.det := by
  rw [pack,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁]

private theorem pack_add (X Y Z U V W : Sq 2) :
    pack X Y Z + pack U V W = pack (X+U) (Y+V) (Z+W) := by
  ext i j
  simp only [pack, Matrix.add_apply, submatrix_apply]
  generalize perm.symm i = u
  generalize perm.symm j = v
  rcases u with (u|u)|u <;> rcases v with (v|v)|v <;> simp

private theorem pack_smul (s : ℤ) (X Y Z : Sq 2) :
    s • pack X Y Z = pack (s • X) (s • Y) (s • Z) := by
  ext i j
  simp only [pack, Matrix.smul_apply, submatrix_apply]
  generalize perm.symm i = u
  generalize perm.symm j = v
  rcases u with (u|u)|u <;> rcases v with (v|v)|v <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.zero_apply,Matrix.smul_apply,smul_zero]

private theorem combine (X Y Z U : Sq 2) (h k : ℤ) :
    pack X Y Z + (h-1) • pack 0 Y 0 + k • pack 0 0 U =
      pack X (h • Y) (Z + k • U) := by
  rw [pack_smul,pack_smul,pack_add,pack_add]
  simp only [smul_zero,add_zero,sub_smul,one_smul,add_sub_cancel]

private theorem block_add (x y u v k : ℤ) :
    block x y + k • block u v = block (x+k*u) (y+k*v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]
  ring

private theorem block_scale (x y h : ℤ) :
    h • block x y = block (h*x) (h*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]
  ring

private theorem first_blocks (h k : ℕ) :
    Q h k = pack (block (-48) 192) (block ((h : ℤ)*(-3344)) ((h : ℤ)*13376))
      (block (-a k) (b k)) := by
  have u : A = pack (block (-48) 192) (block (-3344) 13376) (block (-198) 110) := by
    apply Entries.ext
    decide +kernel
  have v : middle = pack 0 (block (-3344) 13376) 0 := by
    apply Entries.ext
    decide +kernel
  have w : B = pack 0 0 (block (-993168) (-1241460)) := by
    apply Entries.ext
    decide +kernel
  rw [Q,u,v,w,combine,block_add,block_scale]
  unfold a b
  ring_nf

private theorem second_blocks (h k : ℕ) :
    R h k = pack (block 0 528) (block ((h : ℤ)*0) ((h : ℤ)*36784))
      (block (-c k) (-d k)) := by
  have u : C = pack (block 0 528) (block 0 36784) (block (-682) (-550)) := by
    apply Entries.ext
    decide +kernel
  have v : middleTwist = pack 0 (block 0 36784) 0 := by
    apply Entries.ext
    decide +kernel
  have w : D = pack 0 0 (block (-5214132) (-9931680)) := by
    apply Entries.ext
    decide +kernel
  rw [R,u,v,w,combine,block_add,block_scale]
  unfold c d
  ring_nf

theorem source_det (h k : ℕ) :
    (Q h k).det = (11*48*3344*44*(h : ℤ))^2 * 95 * factor k := by
  rw [first_blocks,pack_det,block_det,block_det,block_det,neg_sq (a k),first_factor]
  ring

theorem partner_det (h k : ℕ) :
    (R h k).det = (528*36784*44*(h : ℤ))^2 * 1045 * factor k := by
  rw [second_blocks,pack_det,block_det,block_det,block_det,neg_sq (c k),neg_sq (d k), second_factor]
  ring

theorem det_ne (h k : ℕ) (hh : 0 < h) : (Q h k).det ≠ 0 := by
  have ht := factor_pos k
  rw [source_det]
  positivity

end Pencil

end Bend

end

end TruthMines.ElevenTwist
