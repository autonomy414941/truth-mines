module

public import TruthMines.Results.JacobianIntermediate.Change
public import TruthMines.Results.JacobianIntermediate.Span
public import TruthMines.Results.JacobianIntermediate.Fraction

/-!
# Descent of membership after extension of scalars
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {E : Type*} [Field E] [Algebra K E]
variable {P Q H F G : MvPolynomial (Fin 2) K} {x y : Plane K}
variable {U V : MvPolynomial (Fin 2) E} {u v : Plane E}

/-- Apply a common functional on the two sides of the cleared identity.
Choose it on a nonzero coefficient of the *evaluated* denominator. -/
theorem descend (h : changeField E x ∈ generated (extend E P) (inc (extend E Q))) :
    x∈generated P (inc Q) := by
  by_cases hx : x=0
  · rw [hx]
    exact (generated P (inc Q)).zero_mem
  obtain ⟨F,G,_,hg,_,e⟩ := fraction hx
  rw [gen_iff] at h
  obtain ⟨a,ha,b,hb,he⟩ := IntermediateField.mem_adjoin_iff_div.mp h
  obtain ⟨U,rfl,hu⟩ := projected ha
  obtain ⟨V,rfl,hv⟩ := projected hb
  have hn := (map_ne_zero_iff (changeField E (K:=K)) (changeField E (K:=K)).injective).mpr hx
  rw [he] at hn
  have hv' := (div_ne_zero_iff.mp hn).2
  have hg' := (map_ne_zero_iff (extend E (K:=K)) (extend_inj E)).mpr hg
  rw [e,map_div₀,change_inc,change_inc] at he
  have hp : extend E F*V=extend E G*U := by
    apply inc_inj
    rw [map_mul,map_mul,(div_eq_div_iff (inc_ne hg') hv').mp he,mul_comm]
  obtain ⟨φ,hφ⟩ := project_nonzero K ((map_ne_zero_iff inc inc_inj).mp hv')
  have h' := congrArg (project φ) hp
  rw [project_mul,project_mul] at h'
  have hy : x=inc (project φ U)/inc (project φ V) := by
    rw [e,div_eq_div_iff (inc_ne hg) (inc_ne hφ),← map_mul,← map_mul,h',mul_comm]
  rw [hy]
  exact (generated P (inc Q)).div_mem (hu φ) (hv φ)

end
end TruthMines.JacobianIntermediate
