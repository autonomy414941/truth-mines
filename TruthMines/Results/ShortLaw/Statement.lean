module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Statements for Superlinear Length of Laws for Symmetric Groups

Declares the superlinear reduced-length lower bound for nonidentity two-variable
laws in symmetric groups (`Claim.symmetric_group_laws`).
-/

@[expose] public section

namespace TruthMines.Results.ShortLaw

/-- Every nonidentity law has superlinear reduced length. The two
generators are indexed by Bool. The hypothesis ranges over all pairs
of permutations, with no restriction on the generated subgroup. -/
def Claim.symmetric_group_laws : Prop :=
  ∀ C : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ w : FreeGroup Bool, w ≠ 1 →
    (∀ σ : Bool → Equiv.Perm (Fin N), FreeGroup.lift σ w = 1) →
    C * N < w.toWord.length

end TruthMines.Results.ShortLaw
