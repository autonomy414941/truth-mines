module

public import TruthMines.Results.JacobianIntermediate.Bracket
public import TruthMines.Results.JacobianIntermediate.Fraction

/-!
# Extending the bracket derivation to rational functions on the plane
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q T F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

theorem expose (x : Plane K) :
    ∃ T F : MvPolynomial (Fin 2) K, T ≠ 0 ∧ inc T*x = inc F := by
  obtain ⟨F,T,ht,hy⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) x
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp ht
  exact ⟨T,F,hn,(mul_comm _ _).trans ((eq_div_iff (inc_ne hn)).mp hy.symm)⟩

/-- Evaluate the derivation using a polynomial numerator and denominator. -/
def diff (P : MvPolynomial (Fin 2) K) (x : Plane K) : Plane K :=
  let T := (expose x).choose
  let F := (expose x).choose_spec.choose
  (inc (jacobianBracket P F)-inc (jacobianBracket P T)*x)/inc T

theorem diff_eq (P : MvPolynomial (Fin 2) K) (_ht : T ≠ 0) (he : inc T*x=inc F) :
    inc T * diff P x + inc (jacobianBracket P T)*x = inc (jacobianBracket P F) := by
  let G := (expose x).choose
  let Q := (expose x).choose_spec.choose
  have h₀ : G ≠ 0 ∧ inc G*x=inc Q := (expose x).choose_spec.choose_spec
  have hp : G*F=T*Q := by
    apply inc_inj
    rw [map_mul,map_mul,← he,← h₀.2,mul_left_comm]
  have hx := congrArg (fun U => inc (jacobianBracket P U)) hp
  simp only [bracket_mul,map_add,map_mul] at hx
  rw [← he,← h₀.2] at hx
  have hw : diff P x * inc G = inc (jacobianBracket P Q)-inc (jacobianBracket P G)*x :=
    div_mul_cancel₀ _ (inc_ne h₀.1)
  apply mul_left_cancel₀ (inc_ne h₀.1)
  linear_combination inc T * hw - hx

private theorem jacobianBracket_one (P : MvPolynomial (Fin 2) K) :
    jacobianBracket P 1 = 0 := by simpa only [map_one] using jacobianBracket_C_right P 1

theorem diff_inc (P F : MvPolynomial (Fin 2) K) :
    diff P (inc F) = inc (jacobianBracket P F) := by
  simpa only [map_one,jacobianBracket_one,map_zero,zero_mul,one_mul,add_zero]
    using diff_eq P one_ne_zero (show inc (1:MvPolynomial (Fin 2) K)*inc F=inc F by simp)

theorem diff_con (P : MvPolynomial (Fin 2) K) (c : K) : diff P (inc (MvPolynomial.C c)) = 0 := by
  rw [diff_inc,jacobianBracket_C_right,map_zero]

theorem diff_add (P : MvPolynomial (Fin 2) K) (x y : Plane K) : diff P (x+y)=diff P x+diff P y := by
  obtain ⟨T,F,ht,hf⟩ := expose x
  obtain ⟨G,Q,hg,hq⟩ := expose y
  have h := diff_eq P (mul_ne_zero ht hg) (show inc (T*G)*(x+y)=inc (F*G+T*Q) by
    rw [map_mul,map_add,map_mul,map_mul,← hf,← hq];ring)
  simp only [bracket_mul,jacobianBracket_add_right,map_mul,map_add] at h
  rw [← hf,← hq] at h
  apply mul_left_cancel₀ (mul_ne_zero (inc_ne ht) (inc_ne hg))
  linear_combination h - inc G * diff_eq P ht hf - inc T * diff_eq P hg hq

theorem diff_sub (P : MvPolynomial (Fin 2) K) (x y : Plane K) : diff P (x-y)=diff P x-diff P y := by
  have h := diff_add P (x-y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem diff_mul (P : MvPolynomial (Fin 2) K) (x y : Plane K) :
    diff P (x*y)=diff P x*y+x*diff P y := by
  obtain ⟨T,F,ht,hf⟩ := expose x
  obtain ⟨G,Q,hg,hq⟩ := expose y
  have h := diff_eq P (mul_ne_zero ht hg) (show inc (T*G)*(x*y)=inc (F*Q) by
    rw [map_mul,map_mul,← hf,← hq];ring)
  simp only [bracket_mul,map_mul,map_add] at h
  rw [← hf,← hq] at h
  apply mul_left_cancel₀ (mul_ne_zero (inc_ne ht) (inc_ne hg))
  linear_combination h - inc G * y * diff_eq P ht hf - inc T * x * diff_eq P hg hq

theorem diff_three (P : MvPolynomial (Fin 2) K) : diff P 3 = 0 := by
  simpa only [map_ofNat] using diff_con P 3

theorem diff_zero (P : MvPolynomial (Fin 2) K) : diff P 0 = 0 := by
  simpa only [map_zero] using diff_con P 0

theorem diff_one (P : MvPolynomial (Fin 2) K) : diff P 1 = 0 := by
  simpa only [map_one] using diff_con P 1

end
end TruthMines.JacobianElliptic
