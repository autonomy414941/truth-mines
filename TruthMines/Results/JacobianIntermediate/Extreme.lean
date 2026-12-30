module

public import TruthMines.Results.JacobianIntermediate.Estimate

/-!
# Only one endpoint contributes to a pole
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

variable (L : Lens P Q)

theorem extreme (hf : F≠0) (hg : G≠0) (hk : k≤d) (ha : A k≠0)
    (h : ∀ i ≤ d, i≠k → ↑i*L.wt F+↑(d-i:ℕ)*L.wt G < ↑k*L.wt F+↑(d-k:ℕ)*L.wt G) :
    L.wt (form P A d F G)=↑k*L.wt F+↑(d-k:ℕ)*L.wt G ∧
    L.initial (form P A d F G)=
      L.initial (Polynomial.aeval P (A k))*L.initial F^k*L.initial G^(d-k) := by
  let a := (k:ℤ)*L.wt F+↑(d-k:ℕ)*L.wt G
  have hl : Bound L.r L.s a (L.f (form P A d F G)) := by
    apply L.form_bound hf hg
    intro i hi
    by_cases e : i=k
    · subst i;exact le_rfl
    exact (h i hi e).le
  have he : face L.r L.s a (L.f (form P A d F G))=
      L.initial (Polynomial.aeval P (A k))*L.initial F^k*L.initial G^(d-k) := by
    rw [form,map_sum,face_sum,Finset.sum_eq_single_of_mem k
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    · have hb := (L.base ha).lim
      have hm := hb.mul ((L.sharp hf).lim.pow k)
      have hx := hm.face_mul ((L.sharp hg).lim.pow (d-k))
      rw [hb.face_mul ((L.sharp hf).lim.pow k),(L.sharp hf).lim.face_pow,
        (L.sharp hg).lim.face_pow,zero_add] at hx
      rw [map_mul,map_mul,map_pow,map_pow,L.initial_eq (L.base ha)]
      exact hx
    intro i hi hi'
    exact (L.term_bound hf hg i d (A i)).face_zero
      (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hi')
  have hs : Sharp L.r L.s a (L.f (form P A d F G)) := by
    refine ⟨hl,?_⟩
    rw [he]
    exact mul_ne_zero (mul_ne_zero (L.init_ne (L.base_ne ha)) (pow_ne_zero k (L.init_ne hf)))
      (pow_ne_zero _ (L.init_ne hg))
  exact ⟨L.wt_eq hs,(L.initial_eq hs).trans he⟩

theorem high (hf : F≠0) (hg : G≠0) (hl : L.wt G < L.wt F) (ha : A d≠0) :
    L.wt (form P A d F G)=↑d*L.wt F ∧
    L.initial (form P A d F G)=L.initial (Polynomial.aeval P (A d))*L.initial F^d := by
  have he (i : ℕ) (hi : i≤d) (hn : i≠d) :
      ↑i*L.wt F+↑(d-i:ℕ)*L.wt G < ↑d*L.wt F+↑(d-d:ℕ)*L.wt G := by
    rw [Nat.cast_sub hi,Nat.sub_self,Nat.cast_zero]
    linarith only [mul_lt_mul_of_pos_left hl (show (0:ℤ)<d-i by omega)]
  simpa only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one] using
    L.extreme hf hg le_rfl ha he

theorem low (hf : F≠0) (hg : G≠0) (hl : L.wt F < L.wt G) (ha : A 0≠0) (d : ℕ) :
    L.wt (form P A d F G)=↑d*L.wt G ∧
    L.initial (form P A d F G)=L.initial (Polynomial.aeval P (A 0))*L.initial G^d := by
  have he (i : ℕ) (hi : i≤d) (hn : i≠0) :
      ↑i*L.wt F+↑(d-i:ℕ)*L.wt G < ↑(0:ℕ)*L.wt F+↑(d-0:ℕ)*L.wt G := by
    rw [Nat.cast_sub hi,Nat.sub_zero,Nat.cast_zero]
    linarith only [mul_lt_mul_of_pos_left hl (show (0:ℤ) < i by omega)]
  simpa only [Nat.sub_zero,Nat.cast_zero,zero_mul,zero_add,pow_zero,mul_one] using
    L.extreme hf hg (Nat.zero_le d) ha he

end Lens

end
end TruthMines.JacobianIntermediate
