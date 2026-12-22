module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Parseval's identity for summing diagonal operator estimates
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open scoped InnerProductSpace

theorem hasSum_sq_basis {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (x : H) :
    HasSum (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [HilbertBasis.repr_apply_apply] using lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
