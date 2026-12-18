import TruthMines.Core.Algebra.PolynomialStrength
import TruthMines.BorderStrength.Images

/-!
Two-group diagonal-quadric quartic forms `∑_i x_i^2 ∑_j w_{ij} y_j^2` and their `(2, 2)` strength
upper bound via `TruthMines.Core.Algebra.PolynomialStrength.Quartic`.
-/

open Finset MvPolynomial TruthMines.Core.Algebra.PolynomialStrength.Quartic

namespace TruthMines.BorderStrength

noncomputable section

variable {I J K : Type} [Field K]

abbrev Form (I J K : Type) [Field K] := MvPolynomial (I ⊕ J) K

variable [Fintype I] [Fintype J]

def square (i : I) : Form I J K := X (Sum.inl i) * X (Sum.inl i)

def aux (w : I → J → K) (i : I) : Form I J K :=
  ∑ j, C (w i j) * (X (Sum.inr j) * X (Sum.inr j))

def quartic (w : I → J → K) : Form I J K :=
  ∑ i, square i * aux w i

omit [Fintype I] [Fintype J] in
theorem square_two (i : I) : (square i : Form I J K).IsHomogeneous 2 :=
  (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)

omit [Fintype I] in
theorem aux_two (w : I → J → K) (i : I) : (aux w i).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun _ _ =>
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).C_mul _

theorem homogeneous (w : I → J → K) : (quartic w).IsHomogeneous 4 :=
  IsHomogeneous.sum _ _ _ fun i _ => (square_two i).mul (aux_two _ _)

theorem upper (w : I → J → K) : Splits (quartic w) (Fintype.card I) :=
  quadrics square (aux w) fun i => ⟨square_two i,aux_two _ _⟩

def left (J : Type) : (I → K) →ₗ[K] (I ⊕ J → K) :=
  LinearMap.pi (Sum.elim (fun i => LinearMap.proj i) (fun _ => 0))

def right (I : Type) : (J → K) →ₗ[K] (I ⊕ J → K) :=
  LinearMap.pi (Sum.elim (fun _ => 0) (fun j => LinearMap.proj j))

theorem value (w : I → J → K) (x : I → K) (y : J → K) :
    eval (left J x + right I y) (quartic w) = four w x x y y := by
  simp only [quartic,square,aux,map_sum,map_mul,eval_C,eval_X,Pi.add_apply,left,right,
    LinearMap.pi_apply,Sum.elim_inl,Sum.elim_inr,LinearMap.proj_apply,LinearMap.zero_apply,
    zero_add,add_zero,four,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

end
end TruthMines.BorderStrength
