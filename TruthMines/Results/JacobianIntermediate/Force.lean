module

public import TruthMines.Results.JacobianIntermediate.Control
public import TruthMines.Results.JacobianIntermediate.ChainRule
public import TruthMines.Results.JacobianIntermediate.Unbounded

/-!
# A denominator with two different indices forces a vanishing tangent
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {l i : ℕ} {z c : K} {A B : ℕ → Polynomial K}
variable {x y t u v : Plane K}

theorem Presentation.tangent_ne (h : Presentation P Q F G A B d)
    (hj : IsPlanarKellerPair P Q) (hf : F≠0) (hg : G≠0) : tangent P F G≠0 := by
  intro e
  have ha := bracket_form P F G A 0 d
  have hb := bracket_form P F G B 0 d
  rw [zero_add,h.equation,bracket_mul,e,zero_mul,zero_add] at ha
  rw [zero_add,e,zero_mul,zero_add] at hb
  obtain ⟨c,hc⟩ := hj
  have hn : jacobianBracket P Q≠0 := by
    rw [hc]
    exact (map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective _ _)).mpr c.ne_zero
  apply mul_ne_zero (mul_ne_zero hf hg) (mul_ne_zero h.denominator hn)
  linear_combination ha-Q*hb

private theorem log_cancel (hf : F≠0) (hg : G≠0)
    (h : jacobianBracket P (Z*F^i*G^(d-i))=0) :
    F*G*jacobianBracket P Z+logTerm P F G i (d-i)*Z=0 := by
  have he := bracket_term P F G Z i (d-i)
  rw [h,mul_zero] at he
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero i hf) (pow_ne_zero (d-i) hg))
  linear_combination -he

theorem only_one [CharZero K] (hf : F≠0) (hg : G≠0) (hz : Z≠0)
    (hn : tangent P F G≠0) (hi : i≤d) (hk : k≤d)
    (hu : jacobianBracket P (Z*F^i*G^(d-i))=0)
    (hv : jacobianBracket P (Z*F^k*G^(d-k))=0) : i=k := by
  have he := log_cancel hf hg hu
  have hh := log_cancel hf hg hv
  rw [logTerm,Nat.cast_sub hi] at he
  rw [logTerm,Nat.cast_sub hk] at hh
  by_contra hne
  have hc : (i:MvPolynomial (Fin 2) K)-k≠0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply mul_ne_zero (mul_ne_zero hc hn) hz
  rw [tangent]
  linear_combination he-hh

/-- After vertical clearing every denominator monomial commutes with P.
The common multiplier Z is independent of the index and the chart. -/
theorem Presentation.bounded_terms [CharZero K] [IsAlgClosed K]
    (h : Presentation P Q F G A B d) (hj : IsPlanarKellerPair P Q)
    (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G)
    (hw : ∀ L : Pole P Q, L.wt F≠L.wt G) :
    ∃ Z, Z≠0 ∧ ∀ i ≤ d, B i≠0 → jacobianBracket P (Z*F^i*G^(d-i))=0 := by
  obtain ⟨S,hs,Z,he⟩ := h.vertical hr
  obtain ⟨M⟩ := has_lens hj
  have hz := right_ne_zero_of_mul (show form P B d F G*Z≠0 by rw [← he];exact M.base_ne hs)
  refine ⟨Z,hz,?_⟩
  intro i hi hn
  by_contra hh
  obtain ⟨L,hl⟩ := unbounded hj hh
  have hc := h.control hf hg hw hi hn L
  have e := congrArg L.wt he
  rw [L.base_wt hs,L.wt_mul h.denominator hz] at e
  rw [L.wt_mul (mul_ne_zero hz (pow_ne_zero _ hf)) (pow_ne_zero _ hg),
    L.wt_mul hz (pow_ne_zero _ hf),L.wt_pow hf,L.wt_pow hg] at hl
  rw [score] at hc
  omega

end
end TruthMines.JacobianIntermediate
