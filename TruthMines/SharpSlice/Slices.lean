import TruthMines.CyclicCover.Ranks

/-! Slice rank as the minimum cost of a vanishing product of subspaces. -/

namespace TruthMines.SharpSlice
open Finset Module
open scoped Classical
noncomputable section

variable {F I S : Type} [Field F] [Fintype I] [Fintype S] [DecidableEq S]

def form (T : (S → I) → F) (x : S → I → F) : F :=
  ∑ j : S → I, T j * ∏ i, x i (j i)

def change (K : Type) [Field K] [Algebra F K] (T : (S → I) → F) : (S → I) → K :=
  fun j => algebraMap F K (T j)

abbrev Box (S I F : Type) [Field F] := S → Submodule F (I → F)

def cost (U : Box S I F) : ℕ := ∑ i, (Fintype.card I - finrank F (U i))

def Vanishes (T : (S → I) → F) (U : Box S I F) : Prop :=
  ∀ x : S → I → F, (∀ i, x i ∈ U i) → form T x = 0

def HasCover (T : (S → I) → F) (r : ℕ) : Prop :=
  ∃ U : Box S I F, Vanishes T U ∧ cost U ≤ r

variable [Nonempty S]

theorem cover_exists (T : (S → I) → F) : ∃ r, HasCover T r := by
  refine ⟨_,⊥,?_,le_rfl⟩
  intro x hx
  have he : x = 0 := funext fun i => Submodule.mem_bot F |>.mp (hx i)
  simp [form,he]

def sliceRank (T : (S → I) → F) : ℕ := Nat.find (cover_exists T)

theorem sliceRank_le {T : (S → I) → F} {r : ℕ} (h : HasCover T r) :
    sliceRank T ≤ r := Nat.find_min' (cover_exists T) h

theorem optimal (T : (S → I) → F) : HasCover T (sliceRank T) := Nat.find_spec (cover_exists T)

end
end TruthMines.SharpSlice
