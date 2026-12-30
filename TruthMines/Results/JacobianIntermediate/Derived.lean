module

public import TruthMines.Results.JacobianIntermediate.Moment

/-!
# At a polynomial pole the derivative recovers the form to one lower power
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

namespace Lens

variable [CharZero K] (L : Lens P Q)

theorem derived_face (hf : F≠0) (hg : G≠0) (hl : L.wt G < L.wt F) (ht : A (n+1)≠0)
    (hs : form P (derived A) n F G≠0) :
    L.wt (form P (derived A) n F G ^ (n+1)) =
      ↑n * L.wt (form P A (n+1) F G) ∧
    L.initial (form P (derived A) n F G ^ (n+1)) =
      Polynomial.C ((↑(n+1:ℕ):K)^(n+1)) * L.initial (Polynomial.aeval P (A (n+1))) *
        L.initial (form P A (n+1) F G)^n := by
  have hc : (↑(n+1:ℕ):K)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have ha : derived A n≠0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) ht
  obtain ⟨h₁,h₂⟩ := L.high hf hg hl ht
  obtain ⟨h₃,h₄⟩ := L.high hf hg hl ha
  constructor
  · rw [L.wt_pow hs,h₁,h₃];ring
  rw [L.init_pow hs,h₂,h₄,derived,L.base_scale hc ht,map_pow,mul_pow,mul_pow,mul_pow,
    ← pow_mul,← pow_mul,mul_comm (n+1) n,pow_succ (L.initial (Polynomial.aeval P (A (n+1)))) n]
  ring

end Lens

end
end TruthMines.JacobianIntermediate
