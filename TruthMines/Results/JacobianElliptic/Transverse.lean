module

public import TruthMines.Results.JacobianElliptic.Order

/-!
# Exact differentiation at a transverse divisor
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

section
variable {R : Type*} [Field R] {u v : R} {r : ℤ} {W : WeightFn R}

theorem strict_sub (hu : u≠0) (hv : AtMost W r v) (hh : r<W.val u) :
    u-v≠0 ∧ W.val (u-v)=W.val u := by
  by_cases e : v=0
  · rw [e,sub_zero]
    exact ⟨hu,rfl⟩
  exact W.sub_eq hu e ((hv e).trans_lt hh)

theorem strict_add (hu : u≠0) (hv : AtMost W r v) (hh : r<W.val u) :
    u+v≠0 ∧ W.val (u+v)=W.val u := by
  simpa only [sub_neg_eq_add] using strict_sub hu hv.neg hh

end

variable [CharZero K]

theorem transverse_order (he : Prime E) (hh : ¬E ∣ jacobianBracket P E)
    (hf : F≠0) (hd : E ∣ F) :
    diff P (inc F)≠0 ∧
      (liftWeight (along he)).val (diff P (inc F)) = (liftWeight (along he)).val (inc F)+1 := by
  let W := liftWeight (along he)
  have h₁ : jacobianBracket P E≠0 := fun h => hh (by rw [h];exact dvd_zero _)
  have h₂ : W.val (inc (jacobianBracket P E))=0 :=
    (lift_inc _ h₁).trans ((along_zero he h₁).mpr hh)
  have hm := FiniteMultiplicity.of_not_isUnit he.not_isUnit hf
  have hp := multiplicity_pos_of_dvd hd hm
  obtain ⟨G,hg,h₃⟩ := hm.exists_eq_pow_mul_and_not_dvd
  let n := multiplicity E F
  have hx : E*jacobianBracket P F =
      ↑n * F*jacobianBracket P E + (E*E^n)*jacobianBracket P G := by
    change F=E^n*G at hg
    rw [hg,bracket_mul]
    linear_combination G*bracket_power P E n
  have h₄ := congrArg inc hx
  simp only [map_add,map_mul,map_pow,map_natCast] at h₄
  have hw : W.val (inc E)= -1 := (lift_inc _ he.ne_zero).trans (along_self he)
  have hF : W.val (inc F)= -(n:ℤ) := lift_inc _ hf
  have hn' : (n:Plane K)≠0 := by exact_mod_cast (show n≠0 from hp.ne')
  have hn₀ : W.val (n:Plane K)=0 := by
    have he' : (n:K)≠0 := by exact_mod_cast (show n≠0 from hp.ne')
    have h := (lift_inc (along he) ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr he')).trans
      (along_const he n he')
    simpa only [map_natCast] using h
  have hb : AtMost W (-1-(n:ℤ)) (inc E*inc E^n*inc (jacobianBracket P G)) := by
    intro h
    have hG := (map_ne_zero_iff inc inc_inj).mp (right_ne_zero_of_mul h)
    rw [W.mul (left_ne_zero_of_mul h) (inc_ne hG),
      W.mul (inc_ne he.ne_zero) (pow_ne_zero _ (inc_ne he.ne_zero)),W.pow (inc_ne he.ne_zero),hw]
    have h₅ : W.val (inc (jacobianBracket P G))≤0 :=
      (lift_inc _ hG).trans_le (along_nonpos he _)
    omega
  have hv : W.val ((n:Plane K)*inc F*inc (jacobianBracket P E))= -(n:ℤ) := by
    rw [W.mul (mul_ne_zero hn' (inc_ne hf)) (inc_ne h₁),
      weighted_scale _ hn' hn₀ (inc_ne hf),hF,h₂,add_zero]
  obtain ⟨h₆,h₇⟩ := strict_add (mul_ne_zero (mul_ne_zero hn' (inc_ne hf)) (inc_ne h₁))
    hb (by rw [hv];omega)
  rw [← h₄] at h₆ h₇
  rw [W.mul (inc_ne he.ne_zero) (right_ne_zero_of_mul h₆),hw,hv] at h₇
  rw [diff_inc]
  exact ⟨right_ne_zero_of_mul h₆,show W.val _=W.val (inc F)+1 by omega⟩

end
end TruthMines.JacobianElliptic
