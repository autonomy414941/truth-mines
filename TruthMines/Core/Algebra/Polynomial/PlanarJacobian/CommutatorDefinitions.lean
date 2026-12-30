/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.LaurentDefinitions

/-! # Iterated Laurent Jacobian commutators -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.PlanarJacobian

variable {K : Type*} [Field K]

/-- Recursive commutator sequence `G_0 := G`, `G_{i+1} := [G_i, P]`. -/
noncomputable def iteratedCommutator (P : LaurentPolyY K) : ℕ → LaurentPolyY K → LaurentPolyY K
  | 0, G => G
  | n + 1, G => LaurentPolyY.laurentBracket (iteratedCommutator P n G) P

end TruthMines.Core.Algebra.PlanarJacobian
