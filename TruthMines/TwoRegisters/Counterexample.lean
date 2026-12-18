module

public import TruthMines.TwoRegisters.Budget
public import TruthMines.TwoRegisters.Refine
public import TruthMines.TwoRegisters.Rotation
public import TruthMines.TwoRegisters.Safety

/-!
# Two registers suffice for 2-obstruction-free 2-set agreement among three processes

This contradicts the n − k + x space conjecture in Ellen, Gelashvili
and Zhu, *Revisionist Simulations*, arXiv:1711.02455v5, §6.
The protocol is deterministic and one-shot. It uses process names.
-/

@[expose] public section

namespace TruthMines.TwoRegisters

/-- The case n = 3, k = x = 2, for arbitrary proposal values.
The two registers have unbounded capacity. -/
theorem counterexample :
    Fintype.card Name = 3 ∧ Fintype.card Slot = 2 ∧
    Fintype.card Slot < Fintype.card Name - 2 + 2 ∧
    ∀ D : Type, Nonempty D → TwoPossible D := by
  refine ⟨Name.card,by decide,by decide,?_⟩
  rintro D ⟨d⟩
  let _ : Inhabited D := ⟨d⟩
  have prog := Machine.compile_free (two_free D)
  exact ⟨_,_,(algorithm D).compile,Machine.compile_safe (safe D),prog,prog.bounded⟩

end TruthMines.TwoRegisters
