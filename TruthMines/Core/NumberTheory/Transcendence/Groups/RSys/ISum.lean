-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Retain indexed sums and their tensor closure proof.
module

public import TruthMines.Core.NumberTheory.Transcendence.Groups.RSys.Generated
public import TruthMines.Core.NumberTheory.Transcendence.Groups.RSys.Block

/-! # Closure under finite indexed sums of systems
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Groups

open Matrix MatrixApprox
open Function (Injective Surjective Bijective)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {m n : ι → Type}
variable [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
variable [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)]

namespace RSys

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : ∀ i, RSys K I (m i)) (Y : ∀ i, RSys K I (n i))
variable {q : Type} [DecidableEq q] [Fintype q] (Z : RSys K I q)

/-- Indexed finite direct sum. -/
@[simps]
def iSum : RSys K I (Σ i, m i) where
  P := glBlock (fun i => (X i).P)
  T j := glBlock (fun i => (X i).T j)

lemma iSum_split (i : ι) :
    (iSum X).reindex (blockSplit m i) =
      (X i).sum (iSum (fun j : {j // j ≠ i} => X j)) :=
  RSys.ext (glBlock_split _ _) (funext fun _ => glBlock_split _ _)

variable {P : Pred K I} {X}

lemma Pred.iSum_of_sum
    (empty : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] [IsEmpty a]
      (A : RSys K I a), P A)
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (reindex : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ (e : a ≃ b), P A → P (A.reindex e))
    (h : ∀ i, P (X i)) : P (iSum X) := by
  induction hk : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h k ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ => exact empty _
    | inr ne =>
      obtain ⟨i⟩ := ne
      rw [← reindex_reindex_symm (iSum X) (blockSplit m i)]
      apply reindex
      rw [iSum_split]
      refine sum (h i) (ih _ ?_ (fun j => h j) rfl)
      rw [← hk]
      exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)

lemma Subquotient.of_isEmpty [IsEmpty q] (Z : RSys K I q)
    {p : Type} [DecidableEq p] [Fintype p] (W : RSys K I p) :
    Z.Subquotient W :=
  .of_mono (Z.isHom_zero W) (fun _ _ _ => Subsingleton.elim _ _)

lemma Pred.TensorClosed.empty [IsEmpty q] (h : P.TensorClosed) (Z : RSys K I q) : P Z :=
  h.subquotient h.unit (.of_isEmpty _ _)

lemma Pred.TensorClosed.iSum (h : P.TensorClosed) (hX : ∀ i, P (X i)) :
    P (iSum X) :=
  Pred.iSum_of_sum (fun _ _ _ _ => h.empty) h.sum
    (fun _ _ _ _ _ _ _ e ha => h.reindex ha e) hX

end RSys
end TruthMines.Core.NumberTheory.Transcendence.Groups
