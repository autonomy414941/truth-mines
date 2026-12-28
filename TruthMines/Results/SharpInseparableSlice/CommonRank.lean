/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Statement

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice

open Finset Module Core.Algebra.SliceRank
open scoped Classical

noncomputable section

/-- All forms in the same linear space vanish on the same box of subspaces. -/
def HasCommonCover {K I : Type} [Field K] [Fintype I] {d : ℕ}
    (W : Submodule K ((Fin d → I) → K)) (n : ℕ) : Prop :=
  ∃ U : Box (Fin d) I K, (∀ T ∈ W, Vanishes T U) ∧ cost U ≤ n

theorem commonCover_exists {K I : Type} [Field K] [Fintype I] {d : ℕ} [NeZero d]
    (W : Submodule K ((Fin d → I) → K)) : ∃ n, HasCommonCover W n := by
  refine ⟨_, ⊥, ?_, le_rfl⟩
  intro T _ x hx
  have h : x = 0 := funext fun i => Submodule.mem_bot K |>.mp (hx i)
  simp [form,h,zero_pow (NeZero.ne d)]

/-- Slice rank of a linear space of multilinear forms in the ordinary
simultaneous vanishing-box sense. -/
def commonRank {K I : Type} [Field K] [Fintype I] {d : ℕ} [NeZero d]
    (W : Submodule K ((Fin d → I) → K)) : ℕ :=
  Nat.find (commonCover_exists W)

/-- Actual extension of the space of forms along the coefficient-field map. -/
def changeSpace {K I : Type} [Field K] {d : ℕ} (L : Type) [Field L] [Algebra K L]
    (W : Submodule K ((Fin d → I) → K)) : Submodule L ((Fin d → I) → L) :=
  Submodule.span L ((change L) '' (W : Set ((Fin d → I) → K)))

end
end TruthMines.Results.SharpInseparableSlice
