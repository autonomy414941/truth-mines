module

public import TruthMines.Results.JacobianIntermediate.OnePole
public import TruthMines.Results.JacobianIntermediate.TwoPoles

/-!
# Exclusion over an algebraically closed field
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

theorem over_closed [CharZero K] [IsAlgClosed K] (h : IsPlanarKellerPair P Q)
    (hf : F≠0) (hg : G≠0) (hn : 0<n) (hd : 2 ≤ m+n)
    (hb : B≠0) (ht : A (m+n)≠0) (h₀ : 0<m → A 0≠0)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) : False := by
  obtain ⟨X,Y,hx,hy,hr,he'⟩ := reduce_form hf hg he
  have vy := denominator_vertical hn ht hr he'
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.zero_add] at ht
    exact one_pole h hx hy vy hb (by omega) ht he'
  have vx := numerator_vertical hm (h₀ hm) hr he'
  exact two_poles h hx hy vx vy hb hm hn ht (h₀ hm) he'

end
end TruthMines.JacobianIntermediate
