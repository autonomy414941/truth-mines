-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealANKHaar4
public import TruthMines.Results.GL4BeyondEndoscopy.SplitTorusOrbitalNK4
public import TruthMines.Core.LinearAlgebra.GeneralLinear.LeadingBlock

/-! # Exact two-by-two parabolic coordinates for the real quartic orbit -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G2" => Gn 2 ℝ

abbrev realPairBlockMat4 (A B X : M2) : Matrix (Fin 4) (Fin 4) ℝ :=
  upperBlocks (by decide : 2≤4) A X B

theorem realPairBlockMat4_det (A B X : M2) :
    (realPairBlockMat4 A B X).det=A.det*B.det := by
  unfold realPairBlockMat4 upperBlocks
  change (Matrix.reindex (leadingBlockEquiv (by decide : 2≤4))
    (leadingBlockEquiv (by decide : 2≤4)) (Matrix.fromBlocks A X 0 B)).det=_
  rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁]

theorem realPairBlockMat4_mul (A B X C D Y : M2) :
    realPairBlockMat4 A B X*realPairBlockMat4 C D Y=
      realPairBlockMat4 (A*C) (B*D) (A*Y+X*D) := by
  unfold realPairBlockMat4 upperBlocks
  rw [←map_mul,Matrix.fromBlocks_multiply]
  simp

def realPairBlockGL4 (g h : G2) (X : M2) : RealGL4 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (realPairBlockMat4 g.val h.val X)
    (by rw [realPairBlockMat4_det]; exact mul_ne_zero g.det_ne_zero h.det_ne_zero)

def realBlockDiag4 (g h : G2) : RealGL4 := realPairBlockGL4 g h 0

def realCrossUnipotent4 (X : M2) : RealGL4 := realPairBlockGL4 1 1 X

theorem realBlockDiag4_mul (g h g' h' : G2) :
    realBlockDiag4 g h*realBlockDiag4 g' h'=realBlockDiag4 (g*g') (h*h') := by
  apply Units.ext
  change realPairBlockMat4 g.val h.val 0*realPairBlockMat4 g'.val h'.val 0=_
  rw [realPairBlockMat4_mul,mul_zero,zero_mul,add_zero]
  rfl

theorem realBlockDiag4_one : realBlockDiag4 1 1=1 := by
  apply Units.ext
  change realPairBlockMat4 1 1 0=1
  unfold realPairBlockMat4 upperBlocks
  rw [Matrix.fromBlocks_one,map_one]

theorem realBlockDiag4_inv (g h : G2) :
    (realBlockDiag4 g h)⁻¹=realBlockDiag4 g⁻¹ h⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [realBlockDiag4_mul,mul_inv_cancel,mul_inv_cancel,realBlockDiag4_one]

theorem realCrossUnipotent4_mul (X Y : M2) :
    realCrossUnipotent4 X*realCrossUnipotent4 Y=realCrossUnipotent4 (X+Y) := by
  apply Units.ext
  change realPairBlockMat4 1 1 X*realPairBlockMat4 1 1 Y=_
  rw [realPairBlockMat4_mul,one_mul,one_mul,mul_one,add_comm]
  rfl

theorem realCrossUnipotent4_inv (X : M2) :
    (realCrossUnipotent4 X)⁻¹=realCrossUnipotent4 (-X) := by
  apply inv_eq_of_mul_eq_one_right
  rw [realCrossUnipotent4_mul,add_neg_cancel]
  exact realBlockDiag4_one

theorem realBlockDiag_cross_conj4 (g h : G2) (X : M2) :
    realBlockDiag4 g h*realCrossUnipotent4 X*(realBlockDiag4 g h)⁻¹=
      realCrossUnipotent4 (g.val*X*(h⁻¹).val) := by
  rw [realBlockDiag4_inv]
  apply Units.ext
  change realPairBlockMat4 g.val h.val 0*realPairBlockMat4 1 1 X*
    realPairBlockMat4 (g⁻¹).val (h⁻¹).val 0=_
  rw [realPairBlockMat4_mul,realPairBlockMat4_mul]
  simp
  rfl

/-- The normal form of the full upper block with a native unipotent
cross block, using the actual ambient group multiplication. -/
theorem realBlockDiag_cross4 (g h : G2) (X : M2) :
    realBlockDiag4 g h*realCrossUnipotent4 X=realPairBlockGL4 g h (g.val*X) := by
  apply Units.ext
  change realPairBlockMat4 g.val h.val 0*realPairBlockMat4 1 1 X=_
  rw [realPairBlockMat4_mul]
  simp
  rfl

theorem realBlockDiag_continuous4 : Continuous (fun p : G2×G2=>realBlockDiag4 p.1 p.2) := by
  apply (realGL_chart 4).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun p : G2×G2=>realPairBlockMat4 p.1.val p.2.val 0)
  apply continuous_matrix
  intro i j
  let h : 2≤4 := by decide
  rcases leadingBlockIndex_cases h i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases leadingBlockIndex_cases h j with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp only [realPairBlockMat4,upperBlocks_apply_head_head]
    exact (continuous_apply j).comp ((continuous_apply i).comp ((realGL_chart 2).continuous.comp continuous_fst))
  · simp only [realPairBlockMat4,upperBlocks_apply_head_tail,Matrix.zero_apply]
    exact continuous_const
  · simp only [realPairBlockMat4,upperBlocks_apply_tail_head]
    exact continuous_const
  · simp only [realPairBlockMat4,upperBlocks_apply_tail_tail]
    exact (continuous_apply j).comp ((continuous_apply i).comp ((realGL_chart 2).continuous.comp continuous_snd))

theorem realCrossUnipotent_continuous4 : Continuous realCrossUnipotent4 := by
  apply (realGL_chart 4).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun X : M2=>realPairBlockMat4 1 1 X)
  apply continuous_matrix
  intro i j
  let h : 2≤4 := by decide
  rcases leadingBlockIndex_cases h i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases leadingBlockIndex_cases h j with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp only [realPairBlockMat4,upperBlocks_apply_head_head]
    exact continuous_const
  · simp only [realPairBlockMat4,upperBlocks_apply_head_tail]
    exact (continuous_apply j).comp (continuous_apply i)
  · simp only [realPairBlockMat4,upperBlocks_apply_tail_head]
    exact continuous_const
  · simp only [realPairBlockMat4,upperBlocks_apply_tail_tail]
    exact continuous_const

/-- Matrix transpose respects the actual standard block diagonal. -/
theorem realBlockDiag_transpose_val4 (g h : G2) :
    (realBlockDiag4 g h).valᵀ=realPairBlockMat4 g.valᵀ h.valᵀ 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem realBlockDiag_orthogonal4 (g h : orthInGL 2) :
    realBlockDiag4 g.val h.val∈orthInGL 4 := by
  apply (orthInGL_iff 4 _).mpr
  apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
  rw [realBlockDiag_transpose_val4]
  change realPairBlockMat4 g.val.val h.val.val 0*realPairBlockMat4 g.val.valᵀ h.val.valᵀ 0=1
  rw [realPairBlockMat4_mul,
    (Matrix.mem_orthogonalGroup_iff _ _).mp ((orthInGL_iff _ _).mp g.property),
    (Matrix.mem_orthogonalGroup_iff _ _).mp ((orthInGL_iff _ _).mp h.property),mul_zero,zero_mul,add_zero]
  exact congrArg Units.val realBlockDiag4_one

def realBlockCompact4 (g h : orthInGL 2) : orthInGL 4 :=
  ⟨realBlockDiag4 g.val h.val,realBlockDiag_orthogonal4 g h⟩

theorem continuous_realBlockCompact4 :
    Continuous (fun p : orthInGL 2×orthInGL 2=>realBlockCompact4 p.1 p.2) := by
  apply Continuous.subtype_mk
  exact realBlockDiag_continuous4.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

/-- The cross-entry change under an internal orthogonal block preserves
Lebesgue measure. The determinant is one in absolute value. -/
theorem realBlockDetAbs4 (g : orthInGL 2) : |g.val.val.det|=1 := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).mp ((orthInGL_iff _ _).mp g.property)
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hh
  have hsq : |g.val.val.det|^2=1 := by rw [sq_abs,pow_two]; exact hh
  nlinarith [abs_nonneg g.val.val.det]

end TruthMines.Results.GL4BeyondEndoscopy
