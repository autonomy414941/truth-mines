-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Retain the embedding basis and dual action identities.
module

public import Mathlib.NumberTheory.NumberField.CMField

/-!
# Embeddings basis and dual actions

Choosing rational coordinates (a basis b of a number field E) gives
dual coordinates on its dual. In these coordinates, the vectors
`x ∘ b`, as x runs over all embeddings, form a basis on the
complexification. This file packages the relevant linear algebra.

* `embBasis`: splitting basis on the dual; inverse via trace dual.
* `dualAction`: the number field action in dual coordinates.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Core.NumberTheory.Transcendence.Exponential

open Module Matrix NumberField

variable {n E : Type*} [Fintype n] [Field E] [NumberField E]

/-! ## Splitting basis -/

lemma sum_embeddings (r : E) :
    ∑ x : E →+* ℂ, x r = Algebra.trace ℚ E r :=
  ((RingHom.equivRatAlgHom E ℂ).sum_comp (fun x : E →ₐ[ℚ] ℂ => x r)).trans
    (trace_eq_sum_embeddings ℂ).symm

lemma sum_embeddings_smul [DecidableEq n] (b : Basis n ℚ E) (z : n → ℂ) :
    ∑ x : E →+* ℂ, ((x ∘ b.traceDual) ⬝ᵥ z) • (x ∘ b) = z := by
  funext i
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm _ (z _), ← map_mul, ← Finset.sum_mul, sum_embeddings]
  simp [apply_ite Rat.cast]

/-- Splitting basis. -/
def embBasis (b : Basis n ℚ E) : Basis (E →+* ℂ) ℂ (n → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (fun x => x ∘ b) (by
    classical
    intro z _
    rw [← sum_embeddings_smul b z]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self x))))
    (by rw [Embeddings.card, finrank_pi, finrank_eq_card_basis b])

@[simp] lemma embBasis_apply (b : Basis n ℚ E) (x) :
    embBasis b x = x ∘ b := by simp [embBasis]

lemma embBasis_repr [DecidableEq n] (b : Basis n ℚ E) (z) (x) :
    (embBasis b).repr z x = (x ∘ b.traceDual) ⬝ᵥ z := by
  have h := (embBasis b).repr_sum_self (fun y => (y ∘ b.traceDual) ⬝ᵥ z)
  simpa [sum_embeddings_smul] using congrFun h x

open scoped Classical in
lemma dotProduct_embeddings_traceDual [DecidableEq n] (b : Basis n ℚ E)
    (x y : E →+* ℂ) :
    (x ∘ b.traceDual) ⬝ᵥ (y ∘ b) = if y = x then 1 else 0 := by
  rw [← embBasis_repr, ← embBasis_apply b y, Basis.repr_self, Finsupp.single_apply]

variable [DecidableEq n]

/-- The contragredient (transposed, not inverse-transposed) action
of the field. -/
def dualAction (b : Basis n ℚ E) : E →+* Matrix n n ℚ where
  toFun r := (Algebra.leftMulMatrix b r)ᵀ
  map_one' := by simp
  map_zero' := by simp
  map_mul' r s := by rw [mul_comm r s, map_mul, transpose_mul]
  map_add' _ _ := by simp

lemma dualAction_apply (b : Basis n ℚ E) (r i j) :
    dualAction b r i j = b.repr (r * b i) j :=
  Algebra.leftMulMatrix_eq_repr_mul b r j i

lemma dualAction_mulVec (b : Basis n ℚ E) (r) (x : E →+* ℂ) :
    (dualAction b r).map Rat.cast *ᵥ (x ∘ b) = x r • (x ∘ b) := by
  funext i
  simpa [mulVec, dotProduct, dualAction_apply, Rat.smul_def] using
    congrArg x (b.sum_repr (r * b i))

lemma dualAction_eq_leftMul_traceDual (b : Basis n ℚ E) (r) :
    dualAction b r = Algebra.leftMulMatrix b.traceDual r := by
  ext i j
  calc
    _ = b.traceDual.traceDual.repr (r * b i) j := by
      rw [dualAction_apply, Basis.traceDual_traceDual]
    _ = _ := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, Basis.traceDual_repr_apply,
        Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.traceForm_apply,
        mul_right_comm]

end TruthMines.Core.NumberTheory.Transcendence.Exponential
