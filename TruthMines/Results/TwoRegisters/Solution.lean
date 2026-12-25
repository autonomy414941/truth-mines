module

public import TruthMines.Results.TwoRegisters.Statement
import TruthMines.Results.TwoRegisters.Budget
import TruthMines.Results.TwoRegisters.Refine
import TruthMines.Results.TwoRegisters.Rotation
import TruthMines.Results.TwoRegisters.Safety

/-!
# Proof that Two Registers Suffice for 2-Obstruction-Free 2-Set Agreement
-/

namespace TruthMines.Results.TwoRegisters

public theorem counterexample : Claim.counterexample := by
  refine ⟨Name.card, by decide, by decide, ?_⟩
  rintro D ⟨d⟩
  let _ : Inhabited D := ⟨d⟩
  have prog := Machine.compile_free (two_free D)
  exact ⟨_, _, (algorithm D).compile, Machine.compile_safe (safe D), prog, prog.bounded⟩

end TruthMines.Results.TwoRegisters
