module

public import TruthMines.Results.TwoShot.Machine
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Critical configurations for arbitrary decision trees

Re-exports tree bound monotonicity, solo executions, and critical split configurations from
`TruthMines.Core.Distributed.SharedMemory`, and proves two-shot quota preservation (`Twice.next`)
and existence of a two-shot critical split (`Both.critical`).
-/

@[expose] public section

namespace TruthMines.Core.Distributed.SharedMemory.Config

open Function
open scoped Classical

variable {P : Type} {K : Kit} {D : Type} {n : ℕ} {x : Config P K D} {b : Config P K Bool}

theorem Twice.next (h : x.Twice) (i : P) : (x.move i).Twice := by
  intro j a
  by_cases eq : j = i
  · subst j
    cases hx : x.pc i with
    | done => simp [frozen hx, hx, Tree.Limit]
    | ask =>
      have u := h i a
      rw [hx] at u
      rw [moved hx]
      simpa only [update_self] using u.tail _
  · rw [other eq]
    exact h _ _

theorem Both.critical [Fintype P] (h : b.Both) (hs : b.Safe) (hb : b.Bound n)
    (hq : b.Twice) : ∃ y : Config P K Bool, y.Bound n ∧ y.Twice ∧ ∃ t, y.Split t := by
  suffices ∀ (k : ℕ) (x : Config P K Bool) (r : P → ℕ), (∑ p, r p) = k →
      x.Both → x.Safe → x.Bound n → x.Twice → (∀ p, (x.pc p).Short (r p)) →
      ∃ y : Config P K Bool, y.Bound n ∧ y.Twice ∧ ∃ t, y.Split t from
    this _ b (fun _ => n) rfl h hs hb hq hb
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x r hr hx hs hb hq ht
    by_cases last : ∀ i, ¬(x.move i).Both
    · exact ⟨x, hb, hq, hx.split hs hb last⟩
    push Not at last
    obtain ⟨i, hi⟩ := last
    obtain ⟨c, f, hf⟩ := hx.awake hs i
    have u := ht i
    rw [hf] at u
    obtain ⟨v, hv, htail⟩ := u
    let r' := update r i v
    have dec : ∑ p, r' p < k := by
      rw [← hr, ← Finset.sum_erase_add _ r (Finset.mem_univ i),
        ← Finset.sum_erase_add _ r' (Finset.mem_univ i)]
      have he : ∑ p ∈ Finset.univ.erase i, r' p = ∑ p ∈ Finset.univ.erase i, r p :=
        Finset.sum_congr rfl fun p hp => update_of_ne (Finset.mem_erase.mp hp).1 _ _
      rw [he]
      simpa [r'] using hv
    apply ih _ dec _ r' rfl hi (hs.next _) (hb.next _) (hq.next _)
    intro j
    by_cases e : j = i
    · subst j; rw [moved hf]; simp only [r', update_self]; exact htail _
    · rw [other e, show r' j = r j from update_of_ne e _ _]
      exact ht j

end TruthMines.Core.Distributed.SharedMemory.Config

namespace TruthMines.Results.TwoShot

namespace Tree
namespace Short
export Core.Distributed.SharedMemory.Tree.Short (mono tail)
end Short
namespace Limit
export Core.Distributed.SharedMemory.Tree.Limit (mono tail)
end Limit
end Tree

namespace Config
export Core.Distributed.SharedMemory.Config (solo Both Split common)
namespace Safe
export Core.Distributed.SharedMemory.Config.Safe (next unique)
end Safe
namespace Twice
export Core.Distributed.SharedMemory.Config.Twice (next)
end Twice
namespace Bound
export Core.Distributed.SharedMemory.Config.Bound (next)
end Bound
namespace Possible
export Core.Distributed.SharedMemory.Config.Possible (of_next)
end Possible
namespace Both
export Core.Distributed.SharedMemory.Config.Both (awake first split critical)
end Both
namespace Split
export Core.Distributed.SharedMemory.Config.Split (opponent active)
end Split
end Config

end TruthMines.Results.TwoShot
