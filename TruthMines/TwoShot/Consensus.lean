module

public import TruthMines.TwoShot.Obstruction

/-!
# Binary consensus and necessity of the single-object test
-/

@[expose] public section

namespace TruthMines.Core.Distributed.SharedMemory.Protocol

open Function
open scoped Classical
open TruthMines.TwoShot

variable {P : Type} {K : Kit}

structure Solves (M : Protocol P K) : Prop where
  bounded : ∃ n, ∀ u, (M.start u).Bound n
  twice : ∀ u, (M.start u).Twice
  safe : ∀ u, (M.start u).Safe
  valid : ∀ u d, (M.start u).Possible d → ∃ p, u p = d

variable {M : Protocol P K}

theorem Solves.bivalent [Fintype P] [Nontrivial P] (h : M.Solves) :
    ∃ u, (M.start u).Both := by
  obtain ⟨n, hb⟩ := h.bounded
  by_contra ht
  have unique (u : P → Bool) {d e : Bool} (hd : (M.start u).Possible d)
      (he : (M.start u).Possible e) : d = e := by
    by_contra ne
    apply ht
    refine ⟨u, ?_⟩
    intro w
    have eq : w = d ∨ w = e := by cases w <;> cases d <;> cases e <;> simp_all
    rcases eq with rfl | rfl
    · exact hd
    · exact he
  let input (S : Finset P) : P → Bool := fun p => decide (p ∈ S)
  have no (s : Finset P) : (M.start (input s)).Possible false := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨p⟩ := (inferInstance : Nonempty P)
      obtain ⟨d, hp⟩ := Config.solo _ p (hb (input ∅) p)
      have hd : (M.start (input ∅)).Possible d := ⟨_, _, hp⟩
      obtain ⟨j, hj⟩ := h.valid _ _ hd
      simp [input] at hj
      rwa [← hj]
    | @insert p S _ ih =>
      obtain ⟨j, hj⟩ := exists_ne p
      have e : (M.start (input S)).pc j = (M.start (input (insert p S))).pc j := by
        simp [start, input, hj]
      obtain ⟨d, h1, _⟩ := Config.common (x := M.start (input S))
        (y := M.start (input (insert p S))) rfl e (hb _ _)
      rwa [← unique _ h1 ih]
  obtain ⟨p, hp⟩ := h.valid _ _ (no Finset.univ)
  simp [input] at hp

theorem Solves.necessary [Fintype P] [Nontrivial P] (h : M.Solves) :
    ∃ i : K.Id, Pass P (K.obj i) := by
  obtain ⟨u, hu⟩ := h.bivalent
  obtain ⟨n, hb⟩ := h.bounded
  obtain ⟨x, hx, hq, _, hs⟩ := hu.critical (h.safe u) (hb u) (h.twice u)
  exact hs.passes hx hq

end TruthMines.Core.Distributed.SharedMemory.Protocol

namespace TruthMines.TwoShot

export Core.Distributed.SharedMemory (Protocol)

namespace Protocol
export Core.Distributed.SharedMemory.Protocol (mk mem code start Solves)
namespace Solves
export Core.Distributed.SharedMemory.Protocol.Solves (bivalent necessary)
end Solves
end Protocol

end TruthMines.TwoShot
