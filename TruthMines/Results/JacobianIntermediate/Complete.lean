module

public import TruthMines.Results.JacobianIntermediate.Lower
public import TruthMines.Results.JacobianIntermediate.Affine
public import TruthMines.Results.JacobianIntermediate.Reduced

/-!
# Conclusion over an algebraically closed constant field
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {x y t u v : Plane K}

/-- Reduce the degree of Q by base shears. The first component is fixed,
as are the two fields in the proposed inclusion. -/
theorem no_larger [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Fin 2) K}
    (h : IsPlanarKellerPair P Q)
    (hx : Larger P Q x) : False := by
  by_cases ht : P.totalDegree ∣ Q.totalDegree
  · rcases le_or_gt (P.totalDegree+Q.totalDegree) 2 with hl|hl
    · obtain ⟨hp,hq⟩ := degrees_positive h
      exact affine_case h (by omega) (by omega) hx
    obtain ⟨B,hb⟩ := lower h ht hl
    exact no_larger (subtract_base h B) (hx.subtract B)
  exact nondividing h ht hx
termination_by Q.totalDegree

theorem closed_field [CharZero K] [IsAlgClosed K] (h : IsPlanarKellerPair P Q)
    (hx : inc Q∈generated P x) : x∈generated P (inc Q) := by
  by_contra he
  exact no_larger h (x:=x) ⟨hx,he⟩

end
end TruthMines.JacobianIntermediate
