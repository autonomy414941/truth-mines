module

public import TruthMines.OddTrace.Infinity
public import TruthMines.OddTrace.Identity

/-!
# A principal divisor with specified support on the complete fiber

Represent a difference of effective divisors on the chosen open.
Equality of the cross-products of their ideals gives the divisor
of f/t on the full affine chart. Both f and t have the same pole
order, with nonzero leading term at each point at infinity. Thus
the witness specifies the rational function and its behavior on
both charts.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial

variable {k : Type*} [Field k] {g σ : k}

/-- An explicit equation of effective Cartier divisors with denominator
and numerator of the same pole order at each of the two infinite points. -/
def Principal (z : Cycles g σ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (p : I → Surface g σ) (q : J → Surface g σ),
    z = (∑ i, pt (p i)) - (∑ j, pt (q j)) ∧
    ∃ (f t : Coord g σ) (n : ℕ), f ≠ 0 ∧ t ≠ 0 ∧ FullPole n f ∧ FullPole n t ∧
      (∏ i, ideal (p i)) * principal t = (∏ j, ideal (q j)) * principal f

namespace Principal

variable {z w : Cycles g σ}

theorem zero : Principal (0 : Cycles g σ) := by
  let p : Empty → Surface g σ := Empty.elim
  exact ⟨Empty,Empty,inferInstance,inferInstance,p,p,(sub_self _).symm,1,1,0,
    one_ne_zero,one_ne_zero,FullPole.one _ _,FullPole.one _ _,rfl⟩

theorem neg (hz : Principal z) : Principal (-z) := by
  obtain ⟨I,J,hi,hj,p,q,h,f,t,n,hf,ht,h₁,h₂,e⟩ := hz
  exact ⟨J,I,hj,hi,q,p,by rw [h,neg_sub],t,f,n,ht,hf,h₂,h₁,e.symm⟩

theorem add [IsDomain (Coord g σ)] (hz : Principal z) (hw : Principal w) :
    Principal (z+w) := by
  obtain ⟨I,J,hi,hj,p,q,h,f,t,n,hf,ht,h₁,h₂,e⟩ := hz
  obtain ⟨I',J',hi',hj',p',q',h',f',t',n',hf',ht',h₁',h₂',e'⟩ := hw
  refine ⟨I ⊕ I',J ⊕ J',inferInstance,inferInstance,Sum.elim p p',Sum.elim q q',?_,f*f',t*t',
    n+n',mul_ne_zero hf hf',mul_ne_zero ht ht',h₁.mul h₁',h₂.mul h₂',?_⟩
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,h,h']
    abel
  · simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
    have hmul (a b : Coord g σ) : principal (a*b) = principal a * principal b :=
      (Ideal.span_singleton_mul_span_singleton a b).symm
    rw [hmul,hmul,mul_mul_mul_comm,e,e',mul_mul_mul_comm]

theorem sub [IsDomain (Coord g σ)] (hz : Principal z) (hw : Principal w) :
    Principal (z-w) := by rw [sub_eq_add_neg];exact hz.add hw.neg

def subgroup (g σ : k) [IsDomain (Coord g σ)] : AddSubgroup (Cycles g σ) where
  carrier := {z | Principal z}
  zero_mem' := zero
  neg_mem' := neg
  add_mem' := add

end Principal

end Divisors

end Twist

end

end TruthMines.OddTrace
