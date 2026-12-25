module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi

/-!
# Multilinear Subspace-Box Slice Rank and Slotwise Partial Functionals

Shared higher-order scalar-tensor slice-rank definitions and slotwise partial-evaluation
functionals used across finite-field slice-rank extension-loss bounds (`TruthMines.SharpSlice`)
and Kronecker-product / imperfect-field slice-rank classifications (`TruthMines.Results.SliceProduct`):

* **Multilinear forms and subspace-box slice rank**: `form`, `change`, `Box`, `cost`,
  `Vanishes`, `HasCover`, `sliceRank`, `sliceRank_le`, and `optimal`.
* **Slotwise coordinate splitting and partial linear functionals**: `Rest`, `plug`,
  `plug_self`, `plug_other`, `functional`, and `functional_apply`.
-/

namespace TruthMines.Core.Algebra.SliceRank

open Finset Module
open scoped Classical

@[expose] public section
noncomputable section

section SubspaceCovers

variable {F I S : Type} [Field F] [Fintype I] [Fintype S] [DecidableEq S]

/-- Multilinear scalar form attached to a coordinate array `T : (S → I) → F`. -/
def form (T : (S → I) → F) (x : S → I → F) : F :=
  ∑ j : S → I, T j * ∏ i, x i (j i)

/-- Entrywise scalar extension of a coordinate array `T : (S → I) → F` along `Algebra F K`. -/
def change (K : Type) [Field K] [Algebra F K] (T : (S → I) → F) : (S → I) → K :=
  fun j => algebraMap F K (T j)

/-- A family of input subspaces `U i ≤ (I → F)` indexed by the slots `i : S`. -/
abbrev Box (S I F : Type) [Field F] := S → Submodule F (I → F)

/-- Sum of codimensions of the slot subspaces in `U`. -/
def cost (U : Box S I F) : ℕ := ∑ i, (Fintype.card I - finrank F (U i))

/-- Vanishing of the multilinear form `form T` on the Cartesian product of the subspaces `U i`. -/
def Vanishes (T : (S → I) → F) (U : Box S I F) : Prop :=
  ∀ x : S → I → F, (∀ i, x i ∈ U i) → form T x = 0

/-- Existence of a vanishing subspace box of total codimension at most `r`. -/
def HasCover (T : (S → I) → F) (r : ℕ) : Prop :=
  ∃ U : Box S I F, Vanishes T U ∧ cost U ≤ r

variable [Nonempty S]

theorem cover_exists (T : (S → I) → F) : ∃ r, HasCover T r := by
  refine ⟨_, ⊥, ?_, le_rfl⟩
  intro x hx
  have he : x = 0 := funext fun i => Submodule.mem_bot F |>.mp (hx i)
  simp [form, he]

/-- Ordinary slice rank of a scalar tensor `T : (S → I) → F`, defined as the minimum sum of
codimensions of input subspaces on whose product `form T` vanishes. -/
def sliceRank (T : (S → I) → F) : ℕ := Nat.find (cover_exists T)

theorem sliceRank_le {T : (S → I) → F} {r : ℕ} (h : HasCover T r) :
    sliceRank T ≤ r := Nat.find_min' (cover_exists T) h

theorem optimal (T : (S → I) → F) : HasCover T (sliceRank T) := Nat.find_spec (cover_exists T)

end SubspaceCovers

section SlotwiseFunctionals

variable {F I S : Type} [Field F] [Fintype I] [Fintype S] [DecidableEq S]

/-- Input vectors on all slots other than `i`. -/
abbrev Rest (i : S) (I F : Type) := {j // j ≠ i} → I → F

/-- Insert vector `z : I → F` at slot `i` alongside `y : Rest i I F` on the remaining slots. -/
def plug (i : S) (y : Rest i I F) (z : I → F) : S → I → F :=
  (Equiv.piSplitAt i (fun _ => I → F)).symm (z, y)

omit [Field F] [Fintype I] [Fintype S] in
@[simp] theorem plug_self (i : S) (y : Rest i I F) (z : I → F) : plug i y z i = z := by
  simp [plug, Equiv.piSplitAt_symm_apply]

omit [Field F] [Fintype I] [Fintype S] in
theorem plug_other {i j : S} (h : j ≠ i) (y : Rest i I F) (z : I → F) :
    plug i y z j = y ⟨j, h⟩ := by simp [plug, Equiv.piSplitAt_symm_apply, h]

/-- Linear functional on slot `i` obtained by fixing `y : Rest i I F` on all other slots. -/
def functional (T : (S → I) → F) (i : S) (y : Rest i I F) : (I → F) →ₗ[F] F :=
  ∑ j : S → I, (T j * ∏ k ∈ univ.erase i, plug i y 0 k (j k)) •
    (LinearMap.proj (j i) : (I → F) →ₗ[F] F)

theorem functional_apply (T : (S → I) → F) (i : S) (y : Rest i I F) (z : I → F) :
    functional T i y z = form T (plug i y z) := by
  simp only [functional, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, form]
  apply sum_congr rfl
  intro j _
  rw [← prod_erase_mul _ _ (mem_univ i), plug_self, mul_assoc]
  congr 2
  exact prod_congr rfl fun k hk => by
    rw [plug_other (mem_erase.mp hk).1, plug_other (mem_erase.mp hk).1]

end SlotwiseFunctionals

end
end
end TruthMines.Core.Algebra.SliceRank
