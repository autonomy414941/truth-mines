module

public import TruthMines.Core.Distributed.ExecutionCells.Chains

/-!
# Chain identities relative to a set of generators
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells.Space

variable {X Y : Type} {P Q : X → Prop} {B : Y → Prop}
  {u v w z : Ch X}

theorem On.trans (h : On P (u + v)) (g : On P (v + w)) : On P (u + w) := by
  simpa only [add_assoc,cancel_left] using h.add g

theorem On.symm (h : On P (u + v)) : On P (v + u) := add_comm u v ▸ h

theorem On.homotopy {D : X → Ch X} {E : Y → Ch Y} {F G H : X → Ch Y}
    (hz : On P z) (hd : On Q (bind z D)) (rel : ∀ x, Q x → On B (H x))
    (step : ∀ x, P x → On B ((F x + bind (H x) E) + (G x + bind (D x) H))) :
    On B ((bind z F + bind (bind z H) E) + bind z G) := by
  have ha := hz.subst (F := fun x => (F x + bind (H x) E) + (G x + bind (D x) H)) step
  rw [hz.distrib (fun x => F x + _) (fun x => G x + _), hz.distrib F, hz.distrib G,
    ← bind_bind, ← bind_bind, ← add_assoc] at ha
  exact (hd.subst rel).elim ha.symm

theorem On.diff {D : X → Ch X} (h : On P (z + u)) (hd : On P (bind z D))
    (stable : ∀ x, P x → On P (D x)) : On P (bind u D) :=
  hd.elim (h.subst stable)

end TruthMines.Core.Distributed.ExecutionCells.Space
