import TruthMines.CubicStrength.Equations
import TruthMines.BorderStrength.Images

/-!
Strength of a quartic. Group factors by the two possible unordered degree
splits, (1,3) and (2,2). All polynomial identities are coefficient identities.
-/

open Finset MvPolynomial

namespace TruthMines.BorderStrength

noncomputable section

variable {V I J K : Type} [Field K]

def Splits (P : MvPolynomial V K) (r : ℕ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
      (L C : A → MvPolynomial V K) (Q R : B → MvPolynomial V K),
    Fintype.card A + Fintype.card B ≤ r ∧
    (∀ i, (L i).IsHomogeneous 1 ∧ (C i).IsHomogeneous 3) ∧
    (∀ i, (Q i).IsHomogeneous 2 ∧ (R i).IsHomogeneous 2) ∧
    P = (∑ i, L i * C i) + ∑ i, Q i * R i

/-- Used on quartics with an exhibited decomposition. -/
def strength (P : MvPolynomial V K) : ℕ := sInf {r | Splits P r}

/-- Coefficientwise Zariski closure of the locus of strength at most r.
An equation may use any finite set of monomial coefficients. -/
def BorderAtMost (P : MvPolynomial V K) (r : ℕ) : Prop :=
  ∀ f : MvPolynomial (V →₀ ℕ) K, (∀ Q : MvPolynomial V K,
    Splits Q r → eval (fun a => Q.coeff a) f = 0) → eval (fun a => P.coeff a) f = 0

theorem quadrics {B : Type} [Fintype B] (Q R : B → MvPolynomial V K)
    (h : ∀ i, (Q i).IsHomogeneous 2 ∧ (R i).IsHomogeneous 2) :
    Splits (∑ i, Q i * R i) (Fintype.card B) :=
  ⟨Empty,B,inferInstance,inferInstance,Empty.elim,Empty.elim,Q,R,by simp,
    fun i => isEmptyElim i,h,by simp⟩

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
