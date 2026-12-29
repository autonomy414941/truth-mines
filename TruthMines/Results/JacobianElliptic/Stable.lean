module

public import TruthMines.Results.JacobianElliptic.Order

/-!
# Derivatives along an invariant prime and simple multiplicity of a fiber
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

variable {r : ℤ}

theorem simple_factor (h : IsPlanarKellerPair P Q) (he : Prime E)
    {c : K} (hg : P-MvPolynomial.C c=E*G) : ¬E ∣ G := by
  intro hd
  obtain ⟨u,hu⟩ := h
  have hj : jacobianBracket Q (E*G)= -MvPolynomial.C (u:K) := by
    have h' := jacobianBracket_add_right Q (P-MvPolynomial.C c) (MvPolynomial.C c)
    rw [sub_add_cancel,jacobianBracket_C_right,add_zero] at h'
    rw [← hg,← h',← hu,jacobianBracket,jacobianBracket]
    ring
  have h₁ : E ∣ jacobianBracket Q (E*G) := by
    rw [bracket_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)
  rw [hj,dvd_neg] at h₁
  exact he.not_dvd_one (h₁.trans ((isUnit_iff_ne_zero.mpr u.ne_zero).map MvPolynomial.C).dvd)

theorem invariant (h : IsPlanarKellerPair P Q) (he : Prime E) (hv : Vertical P E) [IsAlgClosed K] :
    E ∣ jacobianBracket P E := by
  obtain ⟨c,G,hg⟩ := hv.component he.irreducible
  have e : jacobianBracket P (E*G)=0 := by
    rw [← hg]
    have h := jacobianBracket_add_right P (P-MvPolynomial.C c) (MvPolynomial.C c)
    rw [sub_add_cancel,jacobianBracket_C_right,jacobianBracket_self,add_zero] at h
    exact h.symm
  rw [bracket_mul] at e
  have hh : E ∣ G*jacobianBracket P E := by
    rw [eq_neg_of_add_eq_zero_right e]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  exact (he.dvd_or_dvd hh).resolve_left (simple_factor h he hg)

theorem invariant_bound (he : Prime E) (hs : E ∣ jacobianBracket P E) :
    Estimate P (liftWeight (along he)) 0 := by
  apply Estimate.lift _ (along_const he)
  intro F hf hn
  have h (n : ℕ) (hd : E^n ∣ F) : E^n ∣ jacobianBracket P F := by
    obtain ⟨G,rfl⟩ := hd
    rw [bracket_mul]
    refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ?_ _)
    have h' := bracket_power P E n
    apply (mul_dvd_mul_iff_left he.ne_zero).mp
    rw [h',mul_assoc,mul_comm E]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) hs) _
  have hh := (FiniteMultiplicity.of_not_isUnit he.not_isUnit hn).le_multiplicity_of_pow_dvd
    (h _ (pow_multiplicity_dvd E F))
  change -(multiplicity E (jacobianBracket P F):ℤ) ≤ -(multiplicity E F:ℤ)+0
  omega

end
end TruthMines.JacobianElliptic
