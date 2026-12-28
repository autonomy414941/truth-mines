module

public import TruthMines.Results.JacobianConsecutive.Orders

/-!
# An apparent pole away from the basic face must cancel
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open Polynomial JacobianF11

noncomputable section

variable {K : Type*} [Field K]

private theorem split_at {z : K} {F : K[X]} (hf : F ≠ 0) :
    ∃ V D : K[X], V.eval z ≠ 0 ∧ F = (X-C z)^F.rootMultiplicity z*V ∧
      (X-C z)*F.derivative = (X-C z)^F.rootMultiplicity z*D ∧
      D.eval z = (F.rootMultiplicity z:K)*V.eval z := by
  obtain ⟨V,hv,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hf z
  let M := X-C z
  let n := F.rootMultiplicity z
  refine ⟨V, C (n:K)*V + M*V.derivative, fun w => hn (dvd_iff_isRoot.mpr w),hv,?_,?_⟩
  · have ht := derivative_times_power M n
    rw [show derivative M = 1 by simp [M]] at ht
    change F = M^n*V at hv
    change M*derivative F = M^n*_
    rw [hv,derivative_mul]
    linear_combination V * ht
  simp [M,n]

/-- A rational leading face with a genuine pole has a pole one order
higher in its derivative. The equation includes a regular error term. -/
theorem pole_root [CharZero K] {z d h : K} {B F G Z : K[X]}
    (hd : d ≠ 0) (hf : F ≠ 0) (hg : G ≠ 0)
    (hl : F.rootMultiplicity z < G.rootMultiplicity z)
    (eq : C d * B * (G*F.derivative-F*G.derivative) =
      C h * B.derivative * F * G + G^2 * Z) : B.IsRoot z := by
  obtain ⟨V,U,hv,ef,df,eu⟩ := split_at (z:=z) hf
  obtain ⟨W,J,hw,eg,dg,ej⟩ := split_at (z:=z) hg
  let M := X-C z
  let i := F.rootMultiplicity z
  let j := G.rootMultiplicity z
  change F = M^i*V at ef
  change G = M^j*W at eg
  change M*F.derivative = M^i*U at df
  change M*G.derivative = M^j*J at dg
  have hh : M ≠ 0 := X_sub_C_ne_zero z
  have he : M^j = M^i*M^(j-i) := by rw [← pow_add,Nat.add_sub_of_le hl.le]
  have e : C d * B * (W*U - V*J) =
      M*(C h * B.derivative * V*W + M^(j-i)*W^2*Z) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j hh) (pow_ne_zero i hh))
    have e' : C d * B * (G*(M*F.derivative)-F*(M*G.derivative)) =
        M*(C h * B.derivative * F * G + G^2 * Z) := by linear_combination M * eq
    rw [df,dg,ef,eg] at e'
    change C d * B * (M^j*W*(M^i*U)-M^i*V*(M^j*J)) =
      M*(C h * B.derivative * (M^i*V) * (M^j*W)+(M^j*W)^2*Z) at e'
    rw [he] at e' ⊢
    linear_combination e'
  have v := congrArg (eval z) e
  simp only [eval_mul,eval_sub,eval_C,eu,ej,show eval z M=0 by simp [M],zero_mul] at v
  have h₁ : (F.rootMultiplicity z:K) - G.rootMultiplicity z ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hl.ne)
  have h₂ := mul_ne_zero h₁ (mul_ne_zero hv hw)
  by_contra hn
  exact mul_ne_zero (mul_ne_zero hd (show B.eval z ≠ 0 from hn)) h₂ (by linear_combination v)

end
end TruthMines.JacobianDoubleGap
