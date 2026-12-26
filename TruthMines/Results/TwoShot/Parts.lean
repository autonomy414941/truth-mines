module

public import TruthMines.Results.TwoShot.Tape

/-!
# Disjoint parts of a protocol on a common tape

Re-exports tagged tree usage and tape interval ownership from
`TruthMines.Core.Distributed.SharedMemory`, together with uniform per-instance `Tree.Cost`
accounting for `TwoShot`.
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type} {K : Kit} {D E : Type} {α : Type}

namespace Tree

export Core.Distributed.SharedMemory.Tree (Uses)
namespace Uses
export Core.Distributed.SharedMemory.Tree.Uses (weaken bind)
end Uses
namespace Short
export Core.Distributed.SharedMemory.Tree.Short (bind)
end Short
namespace Limit
export Core.Distributed.SharedMemory.Tree.Limit (bind)
end Limit

structure Cost (tag : Call P K → Option α) (R : α → Prop)
    (n k : ℕ) (x : Tree P K D) : Prop where
  short : x.Short n
  shots : ∀ i, x.Limit i k
  uses : x.Uses tag R

variable {x : Tree P K D} {tag : Call P K → Option α}
  {R S : α → Prop} {n m k j : ℕ}

theorem Cost.mono (h : Cost tag R n k x) (sub : ∀ a, R a → S a)
    (hn : n ≤ m) (hk : k ≤ j) : Cost tag S m j x :=
  ⟨h.short.mono hn, fun i => (h.shots i).mono hk, h.uses.weaken sub⟩

theorem Cost.ret (d : D) : Cost (P := P) (K := K) tag R n k (.done d) :=
  ⟨trivial, fun _ => trivial, trivial⟩

theorem Cost.ask {c : Call P K} {f : c.Result → Tree P K D}
    (ht : ∀ a, tag c = some a → R a)
    (hc : ∀ i, j + c.cost i ≤ k) (hle : m < n)
    (hf : ∀ r, Cost tag R m j (f r)) : Cost tag R n k (.ask c f) :=
  ⟨⟨m, hle, fun r => (hf r).short⟩, fun i => ⟨j, hc i, fun r => (hf r).shots i⟩,
    ht, fun r => (hf r).uses⟩

theorem Cost.bind {g : D → Tree P K E} (h : Cost tag R n k x)
    (hg : ∀ d, Cost tag S m j (g d)) :
    Cost tag (fun a => R a ∨ S a) (n + m) (k + j) (x.bind g) :=
  ⟨h.short.bind (fun d => (hg d).short), fun i => (h.shots i).bind (fun d => (hg d).shots i),
    (h.uses.weaken (S := fun a => R a ∨ S a) (fun _ => Or.inl)).bind
      (fun d => (hg d).uses.weaken (fun _ => Or.inr))⟩

end Tree

namespace Tape

export Core.Distributed.SharedMemory.Tape (Own Part)
namespace Did
export Core.Distributed.SharedMemory.Tape.Did (uses)
end Did
namespace Part
export Core.Distributed.SharedMemory.Tape.Part (split)
end Part
namespace At
export Core.Distributed.SharedMemory.Tape.At (unique)
end At

end Tape

end TruthMines.Results.TwoShot
