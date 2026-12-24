module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Height
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Arbitrarily many simultaneous primes in the progression

Dirichlet's theorem supplies primes to the finite-set construction.
The arithmetic progression has modulus 8·5·11·19.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

theorem arbitrarily_many (N : ℕ) :
    ∃ S : Finset ℕ, S.card = N ∧ Admissible S := by
  induction N with
  | zero => exact ⟨∅,rfl,by simp [Admissible]⟩
  | succ N ih =>
    obtain ⟨S,hs,he⟩ := ih
    obtain ⟨p,hp,pr,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (S.sup id)
      (by decide : 8360 ≠ 0) (by decide : Nat.Coprime 67 8360)
    have hn : p ∉ S := fun h => hp.not_ge (Finset.le_sup (f := id) h)
    refine ⟨insert p S,by rw [Finset.card_insert_of_notMem hn,hs],?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|e
    · exact ⟨pr,hr⟩
    · exact he q e

end Pencil

end Bend

end

end TruthMines.ElevenTwist
