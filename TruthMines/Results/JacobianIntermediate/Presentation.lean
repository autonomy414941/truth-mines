module

public import TruthMines.Results.JacobianIntermediate.Homogenize

/-!
# A polynomial presentation of a rational intermediate function
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {l i : ℕ} {z c : K} {A B : ℕ → Polynomial K}
variable {x y t u v : Plane K}

structure Presentation (P Q F G : MvPolynomial (Fin 2) K)
    (A B : ℕ → Polynomial K) (d : ℕ) : Prop where
  degree : 2≤d
  denominator : form P B d F G≠0
  equation : form P A d F G=Q*form P B d F G
  bottom : A 0≠0 ∨ B 0≠0
  top : A d≠0 ∨ B d≠0
  bezout : Certificate P Q F G (form P B d F G) d

theorem presentation (L : Lens P Q) (h : Larger P Q x)
    (hg : G≠0) (hx : x=inc F/inc G) :
    ∃ A B d, Presentation P Q F G A B d := by
  obtain ⟨a,b,d,he⟩ := expression L h
  obtain ⟨D,A,B,hd,ha,hb⟩ := clear_two L a b d
  have ha' : a.natDegree≤d := by rw [he.size];exact le_max_left _ _
  have hb' : b.natDegree≤d := by rw [he.size];exact le_max_right _ _
  have hv := hb.value hb' hg hx
  refine ⟨A,B,d,he.degree,?_,?_,?_,?_,certify L he hg hx hd hb⟩
  · apply (map_ne_zero_iff inc inc_inj).mp
    rw [hv]
    exact mul_ne_zero (mul_ne_zero (inc_ne (L.base_ne hd)) (pow_ne_zero _ (inc_ne hg)))
      he.denominator
  · apply inc_inj
    rw [map_mul,ha.value ha' hg hx,hv,he.equation]
    ring
  · exact he.ends.1.imp (ha.nonzero L hd (Nat.zero_le _)) (hb.nonzero L hd (Nat.zero_le _))
  exact he.ends.2.imp (ha.nonzero L hd le_rfl) (hb.nonzero L hd le_rfl)

end
end TruthMines.JacobianIntermediate
