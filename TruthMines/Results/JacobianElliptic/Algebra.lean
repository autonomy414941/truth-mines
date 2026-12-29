module

public import TruthMines.Results.JacobianElliptic.Functions

/-!
# Differentiation on the affine coordinate ring of the cubic
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

namespace RegularAt

theorem evaluate (y : Plane K) (x : Plane K) (A : Polynomial (ground P)) :
    RegularAt P x y (Polynomial.aeval x A) := ⟨A,0,by rw [map_zero,zero_mul,add_zero]⟩

theorem product (f : Model P a b x y t) (hu : RegularAt P x y u) (hv : RegularAt P x y v)
    (h₁ : ∃ r, RegularAt P x y r ∧ diff P u=t*r)
    (h₂ : ∃ r, RegularAt P x y r ∧ diff P v=t*r) :
    ∃ r, RegularAt P x y r ∧ diff P (u*v)=t*r := by
  obtain ⟨r,hr,er⟩ := h₁
  obtain ⟨s,hs,es⟩ := h₂
  exact ⟨_,(hr.mul hv f).add (hu.mul hs f),by rw [diff_mul,er,es];ring⟩

theorem sum (h₁ : ∃ r, RegularAt P x y r ∧ diff P u=t*r)
    (h₂ : ∃ r, RegularAt P x y r ∧ diff P v=t*r) :
    ∃ r, RegularAt P x y r ∧ diff P (u+v)=t*r := by
  obtain ⟨r,hr,er⟩ := h₁
  obtain ⟨s,hs,es⟩ := h₂
  exact ⟨_,hr.add hs,by rw [diff_add,er,es,mul_add]⟩

theorem poly_diff (f : Model P a b x y t) (A : Polynomial (ground P)) :
    ∃ r, RegularAt P x y r ∧ diff P (Polynomial.aeval x A)=t*r := by
  induction A using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C]
    exact ⟨0,.of_base _ _ (ground P).zero_mem,by rw [mul_zero];exact diff_base c.property⟩
  | add p q hp hq => rw [map_add];exact sum hp hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,Polynomial.aeval_X]
    exact product f (evaluate y x _) (.first _ _ _) ih ⟨y,.second _ _ _,f.dx⟩

theorem invariant_diff [CharZero K] (f : Model P a b x y t) (hu : RegularAt P x y u) :
    ∃ r, RegularAt P x y r ∧ diff P u=t*r := by
  have h₂ : (2:Plane K)∈ground P := by simpa only [map_ofNat] using (ground P).algebraMap_mem 2
  have h₃ : (3:Plane K)∈ground P := by simpa only [map_ofNat] using (ground P).algebraMap_mem 3
  have hs : RegularAt P x y (slope a x) := by
    rw [slope,sq]
    have h := first P x y
    exact ((of_base x y h₃).mul (h.mul h f) f).add (.of_base _ _ f.left)
  have hy : ∃ r, RegularAt P x y r ∧ diff P y=t*r := by
    refine ⟨_,hs.mul (of_base x y ((ground P).inv_mem h₂)) f,?_⟩
    rw [← mul_assoc,← f.dy]
    field_simp
  obtain ⟨A,B,rfl⟩ := hu
  exact sum (poly_diff f A) (product f (evaluate y x B) (second _ _ _) (poly_diff f B) hy)

end RegularAt

end
end TruthMines.JacobianElliptic
