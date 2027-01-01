/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Basic

/-! # Closed symmetry subspaces of bounded Hölder functions

Invariance under any specified family of maps of the source is a closed
linear constraint, since evaluation at a point is continuous. The closed
invariant subspace therefore inherits the Banach structure for complete
codomain.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ≥0}

/-- The subspace of bounded Hölder functions invariant under every map
in a specified family. -/
def invariantSubmodule (S : Set (E → E)) : Submodule ℝ (BoundedHolder E F m α) where
  carrier := {u | ∀ g ∈ S, ∀ x : E, u (g x) = u x}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv g hg x
    rw [BoundedHolder.add_apply, BoundedHolder.add_apply, hu g hg, hv g hg]
  smul_mem' := by
    intro c u hu g hg x
    rw [BoundedHolder.smul_apply, BoundedHolder.smul_apply, hu g hg]

theorem mem_invariantSubmodule_iff (S : Set (E → E)) (u : BoundedHolder E F m α) :
    u ∈ invariantSubmodule S ↔ ∀ g ∈ S, ∀ x : E, u (g x) = u x := Iff.rfl

/-- The invariance constraint is closed, without requiring any continuity
assumptions on the individual maps in the family. -/
theorem invariantSubmodule_isClosed (S : Set (E → E)) :
    IsClosed (invariantSubmodule (F := F) (m := m) (α := α) S :
      Set (BoundedHolder E F m α)) := by
  have hset : (invariantSubmodule (F := F) (m := m) (α := α) S :
      Set (BoundedHolder E F m α)) =
    ⋂ (g : E → E), ⋂ (_ : g ∈ S), ⋂ (x : E), {u | u (g x) = u x} := by
    ext u
    simp only [SetLike.mem_coe, mem_invariantSubmodule_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  apply isClosed_iInter
  intro g
  apply isClosed_iInter
  intro hg
  apply isClosed_iInter
  intro x
  exact isClosed_eq (BoundedHolder.evalCLM (E := E) (F := F) (m := m) (α := α) (g x)).continuous
    (BoundedHolder.evalCLM (E := E) (F := F) (m := m) (α := α) x).continuous

/-- Invariant bounded Hölder functions form a Banach space for Banach
codomain. -/
instance invariantSubmodule_completeSpace [CompleteSpace F] (S : Set (E → E)) :
    CompleteSpace (invariantSubmodule (F := F) (m := m) (α := α) S) :=
  (invariantSubmodule_isClosed S).completeSpace_coe

end TruthMines.Core.Analysis.HolderSpaces
end
