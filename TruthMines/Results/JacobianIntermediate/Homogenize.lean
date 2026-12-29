module

public import TruthMines.Results.JacobianIntermediate.Clearing
public import TruthMines.Results.JacobianIntermediate.Expression

/-!
# Cleared values and the homogeneous Bézout identity
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {D E' : Polynomial K} {z c : K} {A B : ℕ → Polynomial K}
variable {x y t u v : Plane K}
variable {a b e g : Polynomial (ground P)}

theorem Clears.value (h : Clears a d D A) (ha : a.natDegree≤d)
    (hg : G≠0) (hx : x=inc F/inc G) :
    inc (form P A d F G)=inc (Polynomial.aeval P D)*inc G^d*Polynomial.aeval x a := by
  rw [form,map_sum,Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le ha),Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : inc G^d=inc G^i * inc G^(d-i) := by rw [← pow_add,Nat.add_sub_of_le hi']
  have ht : x^i * inc G^i=inc F^i := by rw [← mul_pow,hx,div_mul_cancel₀ _ (inc_ne hg)]
  rw [map_mul,map_mul,map_pow,map_pow,h i hi',Algebra.smul_def,IntermediateField.algebraMap_apply,
    he,← ht]
  ring

/-- A form of degree d over the P-line has a polynomial certificate for
the verticality argument, including at points where G vanishes. -/
def Certificate (P Q F G V : MvPolynomial (Fin 2) K) (d : ℕ) : Prop :=
  ∃ (k : ℕ) (S : Polynomial K) (C E : ℕ → Polynomial K), S≠0 ∧
    Polynomial.aeval P S * G^(k+d) = (form P C k F G*Q+form P E k F G)*V

theorem certify (L : Lens P Q) (h : Expression P Q x a b d)
    (hg : G≠0) (hx : x=inc F/inc G) (hd : D≠0)
    (he : Clears b d D B) : Certificate P Q F G (form P B d F G) d := by
  obtain ⟨u,v,huv⟩ := h.coprime
  let k := max u.natDegree v.natDegree
  obtain ⟨S,C,E,hs,hc,he'⟩ := clear_two L u v k
  refine ⟨k,S*D,C,E,mul_ne_zero hs hd,?_⟩
  have hq := congrArg (Polynomial.aeval x) huv
  rw [map_add,map_mul,map_mul,map_one,h.equation] at hq
  apply inc_inj
  rw [map_mul,map_mul,map_mul,map_pow,pow_add,map_mul,map_add,map_mul,
    hc.value (le_max_left _ _) hg hx,he'.value (le_max_right _ _) hg hx,
    he.value (h.size.symm ▸ le_max_right _ _) hg hx]
  linear_combination -(inc (Polynomial.aeval P S)*inc (Polynomial.aeval P D)*
    inc G^k*inc G^d)*hq

end
end TruthMines.JacobianIntermediate
