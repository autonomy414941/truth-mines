module

public import TruthMines.Results.JacobianElliptic.Model

/-!
# Writing a rational function as a quotient of expressions linear in Y
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

/-- The affine coordinate ring, described by its degree-two normal form. -/
def RegularAt (P : MvPolynomial (Fin 2) K) (x y u : Plane K) : Prop :=
  ∃ A B : Polynomial (ground P), u=Polynomial.aeval x A+Polynomial.aeval x B*y

namespace RegularAt

theorem of_base (x y : Plane K) (h : a∈ground P) : RegularAt P x y a := by
  refine ⟨Polynomial.C ⟨a,h⟩,0,?_⟩
  rw [Polynomial.aeval_C,map_zero,zero_mul,add_zero]
  rfl

theorem first (P : MvPolynomial (Fin 2) K) (x y : Plane K) : RegularAt P x y x :=
  ⟨Polynomial.X,0,by rw [Polynomial.aeval_X,map_zero,zero_mul,add_zero]⟩

theorem second (P : MvPolynomial (Fin 2) K) (x y : Plane K) : RegularAt P x y y :=
  ⟨0,1,by rw [map_zero,map_one,one_mul,zero_add]⟩

theorem add (h : RegularAt P x y u) (k : RegularAt P x y v) : RegularAt P x y (u+v) := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨C,D,rfl⟩ := k
  exact ⟨A+C,B+D,by rw [map_add,map_add];ring⟩

theorem mul (h : RegularAt P x y u) (k : RegularAt P x y v)
    (f : Model P a b x y t) : RegularAt P x y (u*v) := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨C,D,rfl⟩ := k
  let p : Polynomial (ground P) :=
    Polynomial.X^3+Polynomial.C ⟨a,f.left⟩*Polynomial.X+Polynomial.C ⟨b,f.right⟩
  have e : Polynomial.aeval x p=y^2 := by
    rw [f.cubic]
    simp only [p,map_add,map_pow,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
    rfl
  refine ⟨A*C+B*D*p,A*D+B*C,?_⟩
  simp only [map_add,map_mul,e]
  ring

end RegularAt

theorem Model.quotient (f : Model P a b x y t) (z : Plane K) :
    ∃ u v, RegularAt P x y u ∧ RegularAt P x y v ∧ v≠0 ∧ z=u/v := by
  have h : z∈IntermediateField.adjoin K ({inc P,x,y} : Set (Plane K)) := by
    rw [show _ = ⊤ from f.spans]
    exact IntermediateField.mem_top
  have base {u : Plane K} (hu : RegularAt P x y u) :
      ∃ p q, RegularAt P x y p ∧ RegularAt P x y q ∧ q≠0 ∧ u=p/q :=
    ⟨u,1,hu,.of_base _ _ (ground P).one_mem,one_ne_zero,(div_one _).symm⟩
  induction h using IntermediateField.adjoin_induction with
  | mem z hz =>
    apply base
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact .of_base _ _ (IntermediateField.mem_adjoin_simple_self K _)
    · exact .first _ _ _
    exact .second _ _ _
  | algebraMap c => exact base (.of_base _ _ ((ground P).algebraMap_mem c))
  | add _ _ _ _ ih jh =>
    obtain ⟨p,q,hp,hq,h₁,rfl⟩ := ih
    obtain ⟨r,s,hr,hs,h₂,rfl⟩ := jh
    exact ⟨_,_,(hp.mul hs f).add (hq.mul hr f),hq.mul hs f,mul_ne_zero h₁ h₂,
      div_add_div p r h₁ h₂⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨p,q,hp,hq,h₁,rfl⟩ := ih
    obtain ⟨r,s,hr,hs,h₂,rfl⟩ := jh
    exact ⟨_,_,hp.mul hr f,hq.mul hs f,mul_ne_zero h₁ h₂,div_mul_div_comm _ _ _ _⟩
  | inv z _ ih =>
    by_cases e : z=0
    · rw [e,inv_zero]
      exact base (.of_base _ _ (ground P).zero_mem)
    obtain ⟨p,q,hp,hq,_,rfl⟩ := ih
    exact ⟨q,p,hq,hp,(div_ne_zero_iff.mp e).1,inv_div _ _⟩

end
end TruthMines.JacobianElliptic
