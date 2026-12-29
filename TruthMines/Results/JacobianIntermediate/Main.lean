module

public import TruthMines.Results.JacobianIntermediate.Complete
public import TruthMines.Results.JacobianIntermediate.Descend
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# No proper rational intermediate field over one Keller coordinate
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

variable {K : Type*} [Field K]

/-- If K(P,H) contains Q, it equals K(P,Q). In particular no proper
intermediate extension of K(P,Q) in K(x,y) is rational over K(P). -/
theorem no_rational_intermediate [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    (h : IsPlanarKellerPair P Q) (H : Plane K)
    (hq : inc Q ∈ IntermediateField.adjoin K ({inc P, H} : Set (Plane K))) :
    H ∈ IntermediateField.adjoin K ({inc P, inc Q} : Set (Plane K)) := by
  have hm := change_mem (AlgebraicClosure K) (gen_iff.mpr hq)
  rw [change_inc] at hm
  exact gen_iff.mp (descend (closed_field (change_keller (AlgebraicClosure K) h) hm))

end TruthMines.JacobianIntermediate
