module

public import TruthMines.Results.JacobianIntermediate.Fraction

/-!
# A proper extension gives a reduced rational expression of degree at least two
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {x y t u v : Plane K}
variable {a b e g : Polynomial (ground P)}

private theorem low (x : Plane K) (h : a.natDegree≤1) :
    Polynomial.aeval x a =
      (a.coeff 0:Plane K) + (a.coeff 1:Plane K)*x := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le h),Finset.sum_range_succ,
    Finset.sum_range_one,pow_zero,pow_one,Algebra.smul_def,Algebra.smul_def,mul_one]
  rfl

private theorem nontrivial (h : Larger P Q x) (hn : inc Q ∉ ground P)
    (hb : Polynomial.aeval x b≠0)
    (he : Polynomial.aeval x a=inc Q*Polynomial.aeval x b) :
    2≤max a.natDegree b.natDegree := by
  by_contra! hl
  have ha' := low (a:=a) x (by omega)
  have hb' := low (a:=b) x (by omega)
  rw [ha',hb'] at he
  rw [hb'] at hb
  have hh : x*((a.coeff 1:Plane K)-inc Q*(b.coeff 1:Plane K)) =
      inc Q*(b.coeff 0:Plane K)-(a.coeff 0:Plane K) := by linear_combination he
  have hz (i : ℕ) (hi : (a.coeff i:Plane K)=inc Q*(b.coeff i:Plane K)) :
      (b.coeff i:Plane K)=0 := by
    by_contra h₀
    apply hn
    have hx := (ground P).div_mem (a.coeff i).property (b.coeff i).property
    rwa [hi,mul_div_cancel_right₀ _ h₀] at hx
  have hx : (a.coeff 1:Plane K)-inc Q*(b.coeff 1:Plane K)≠0 := by
    intro e
    rw [e,mul_zero] at hh
    rw [hz 1 (sub_eq_zero.mp e),hz 0 (sub_eq_zero.mp hh.symm).symm,zero_mul,add_zero] at hb
    contradiction
  apply h.outside
  rw [(eq_div_iff hx).mpr hh]
  exact (generated P (inc Q)).div_mem
    ((generated P (inc Q)).sub_mem
      ((generated P (inc Q)).mul_mem (gen_var P _) (ground_le _ (b.coeff 0).property))
      (ground_le _ (a.coeff 0).property))
    ((generated P (inc Q)).sub_mem (ground_le _ (a.coeff 1).property)
      ((generated P (inc Q)).mul_mem (gen_var P _) (ground_le _ (b.coeff 1).property)))

structure Expression (P Q : MvPolynomial (Fin 2) K) (x : Plane K)
    (a b : Polynomial (ground P)) (d : ℕ) : Prop where
  coprime : IsCoprime a b
  denominator : Polynomial.aeval x b≠0
  equation : Polynomial.aeval x a=inc Q*Polynomial.aeval x b
  size : d=max a.natDegree b.natDegree
  degree : 2≤d

theorem expression (L : Lens P Q) (h : Larger P Q x) :
    ∃ a b d, Expression P Q x a b d := by
  obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_simple_iff (ground P) _).mp h.inside
  obtain ⟨a,b,_,hb,hc,ha⟩ := reduced_at
    (Polynomial.aeval x : Polynomial (ground P) →ₐ[ground P] Plane K).toRingHom
    (inc_ne L.q_ne) he
  change Polynomial.aeval x b≠0 at hb
  have he' : Polynomial.aeval x a=inc Q*Polynomial.aeval x b := ((eq_div_iff hb).mp ha).symm
  exact ⟨a,b,_,hc.isCoprime,hb,he',rfl,nontrivial h L.not_ground hb he'⟩

theorem Expression.ends (h : Expression P Q x a b d) :
    (a.coeff 0≠0 ∨ b.coeff 0≠0) ∧ (a.coeff d≠0 ∨ b.coeff d≠0) := by
  constructor
  · by_contra! he
    exact Polynomial.not_isUnit_X
      (h.coprime.isRelPrime (Polynomial.X_dvd_iff.mpr he.1)
        (Polynomial.X_dvd_iff.mpr he.2))
  have hd := h.degree
  rcases max_choice a.natDegree b.natDegree with he|he
  · left
    rw [h.size,he,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero]
    intro e
    rw [h.size,he,e,Polynomial.natDegree_zero] at hd
    omega
  right
  rw [h.size,he,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero]
  intro e
  rw [h.size,he,e,Polynomial.natDegree_zero] at hd
  omega

end
end TruthMines.JacobianIntermediate
