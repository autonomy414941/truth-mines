/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic

/-! # Unitary upper-triangular factorization over the real and complex fields -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix
open scoped Matrix BigOperators
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic

variable {F : Type*} [RCLike F] {n : ℕ}

/-- Gram--Schmidt on the actual reversed rows yields Iwasawa's
upper-triangular times unitary factorization over both archimedean fields. -/
theorem unitary_upper (g : Gn n F) :
    ∃ b k : Gn n F, g=b*k ∧ b.val.IsUpperTriangular ∧ k.val∈Matrix.unitaryGroup (Fin n) F := by
  let E := EuclideanSpace F (Fin n)
  let f : Fin n→E := fun i=>WithLp.toLp 2 (g.val i.rev)
  have dim : Module.finrank F E=Fintype.card (Fin n) := finrank_euclideanSpace
  let B := InnerProductSpace.gramSchmidtOrthonormalBasis dim f
  let Q : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => (B i.rev) j
  have H : Q*Qᴴ=1 := by
    ext i j
    have eq : (Q*Qᴴ) i j=inner F (B j.rev) (B i.rev) := by
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Q,Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [RCLike.inner_apply]
      rfl
    rw [eq,orthonormal_iff_ite.mp B.orthonormal,Matrix.one_apply]
    simp only [Fin.rev_inj,eq_comm]
  have hu : Q∈Matrix.unitaryGroup (Fin n) F := (Matrix.mem_unitaryGroup_iff).mpr H
  let k : Gn n F := ⟨Q,Qᴴ,H,(Matrix.mem_unitaryGroup_iff').mp hu⟩
  refine ⟨g*k⁻¹,k,by group,?_,hu⟩
  intro i j hij
  change (g.val*Qᴴ) i j=0
  have he : (g.val*Qᴴ) i j=inner F (B j.rev) (f i.rev) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Q,Matrix.of_apply,f,Fin.rev_rev]
    apply Finset.sum_congr rfl
    intro l _
    rw [RCLike.inner_apply]
    rfl
  rw [he]
  exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular dim f (Fin.rev_lt_rev.mpr hij)

end TruthMines.Core.NumberTheory.Automorphic
