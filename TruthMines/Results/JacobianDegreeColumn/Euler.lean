module

public import TruthMines.Results.JacobianF11.Commutation


/-!
# The differential equation on a basic face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open Polynomial JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {B T : K[X]} {c z : K} {d e : ℤ}

/-- The equation supplied by a homogeneous element of weight e. -/
structure Euler (d e : ℤ) (B T : K[X]) (c : K) : Prop where
  hd : 0 < d
  he : 0 < e
  hb : B ≠ 0
  ht : T ≠ 0
  hc : c ≠ 0
  eqn : C (d : K) * B * derivative T - C (e : K) * derivative B * T = C c * B

variable [CharZero K]

theorem Euler.degree (h : Euler d e B T c) (hb : 0 < B.natDegree)
    (ht : 1 < T.natDegree) : d * T.natDegree = e * B.natDegree := by
  have h₁ : B.natDegree + (derivative T).natDegree =
      (derivative B).natDegree + T.natDegree := by
    rw [natDegree_derivative, natDegree_derivative]
    omega
  have h₂ : B.natDegree < B.natDegree + (derivative T).natDegree := by
    rw [natDegree_derivative]
    omega
  have hc := congrArg (fun f : K[X] => f.coeff (B.natDegree + (derivative T).natDegree)) h.eqn
  rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_mul_degree_add_degree,
    coeff_C_mul, coeff_eq_zero_of_natDegree_lt h₂, mul_zero, h₁,
    mul_assoc (C (e : K)), coeff_C_mul, coeff_mul_degree_add_degree,
    leadingCoeff_derivative, leadingCoeff_derivative] at hc
  have hn := mul_ne_zero (leadingCoeff_ne_zero.mpr h.hb) (leadingCoeff_ne_zero.mpr h.ht)
  have heq : (d : K) * T.natDegree = (e : K) * B.natDegree := by
    apply mul_right_cancel₀ hn
    linear_combination hc
  exact_mod_cast heq

/-- Every root persists in the auxiliary polynomial. The forbidden
multiplicity is obtained by looking one order further. -/
theorem Euler.root (h : Euler d e B T c) (hz : B.IsRoot z) :
    T.IsRoot z ∧ e * B.rootMultiplicity z ≠ d := by
  let k := B.rootMultiplicity z
  have hk : 0 < k := (rootMultiplicity_pos h.hb).mpr hz
  obtain ⟨D,hD,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B h.hb z
  have hn' : eval z D ≠ 0 := fun w => hn (dvd_iff_isRoot.mpr w)
  let H := X - C z
  have hh : H ≠ 0 := X_sub_C_ne_zero z
  have hh' : eval z H = 0 := by simp [H]
  have ht : derivative H = 1 := by simp [H]
  have heq : B = H ^ k * D := hD
  have eq := h.eqn
  rw [heq, derivative_mul] at eq
  have key : C (d : K) * H * D * derivative T -
      C (e : K) * (C (k : K) * D + H * derivative D) * T = C c * H * D := by
    have hp := derivative_times_power H k
    rw [ht] at hp
    apply mul_left_cancel₀ (pow_ne_zero k hh)
    linear_combination H * eq + C (e : K) * T * D * hp
  have hT : T.IsRoot z := by
    have v := congrArg (eval z) key
    simp only [eval_sub, eval_add, eval_mul, eval_C, hh', mul_zero, zero_mul, add_zero,
      zero_sub, neg_eq_zero] at v
    exact (mul_eq_zero.mp v).resolve_left (mul_ne_zero
      (show (e : K) ≠ 0 by exact_mod_cast h.he.ne')
      (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hn'))
  refine ⟨hT, ?_⟩
  obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr hT
  change T = H * V at hV
  rw [hV, derivative_mul, ht] at key
  have key' : C (d : K) * D * (V + H * derivative V) -
      C (e : K) * (C (k : K) * D + H * derivative D) * V = C c * D := by
    apply mul_left_cancel₀ hh
    linear_combination key
  have v := congrArg (eval z) key'
  simp only [eval_sub, eval_add, eval_mul, eval_C, hh', zero_mul, add_zero] at v
  intro heq'
  have hw : (e : K) * k = (d : K) := by exact_mod_cast heq'
  rw [← hw] at v
  exact mul_ne_zero h.hc hn' (by linear_combination -v)

end
end TruthMines.JacobianDegreeColumn
