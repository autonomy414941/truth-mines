module

public import Scratch15.ConeFourier
public import Mathlib.Data.Sym.Card

/-! Mellin summation on a ray. Divisors retain their multiplicities. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Projection.Ray
open ConeFourier

variable {K : Type*} [Field K]

def num (q c X T M : K) := (1-T)*M + T*massNumerator q c X

theorem gen (q c X T : K) (a : ℕ → K)
    (h : ∀ j, a (j+1) = X*a j + massNumerator q c X) (n : ℕ) :
    (1-T)*(1-T*X)*(∑ j ∈ Finset.range n, T^j * a j) =
      num q c X T (a 0) - T^n * num q c X T (a n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,h,pow_succ]
    unfold num
    ring

/-- The numerator after extracting the two spherical factors. -/
theorem ray_factor (q c X T R : K) :
    num q c X T ((1-q*X)*(1+R)) =
      (1-q*X)*(1+(c-1)*X*T+(1-T)*R) := by
  unfold num massNumerator
  ring

theorem at_zero (q c X T : K) (h : 1-X ≠ 0) :
    num q c X T (massNumerator q c X / (1-X)) =
      (1-X*T)*massNumerator q c X / (1-X) := by
  unfold num
  field_simp
  ring

/-- The potential error at good places after dividing out the first order
terms. It has one factor from each of the root count and the curve trace. -/
theorem good_gap (c X T R : K) :
    (1+(c-1)*X*T+(1-T)*R) - (1+(c-1)*X*T)*(1+(1-T)*R) =
    (1-c)*X*T*(1-T)*R := by ring

def block (z : ℝ) (m : ℕ) :=
  ∏ j ∈ Finset.range m, (z+(j+1:ℝ))/(j+1:ℝ)

theorem block_eq (a m : ℕ) :
    block a m = (Fintype.card (Sym (Fin (a+1)) m) : ℝ) := by
  rw [Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq]
  have h := Nat.ascFactorial_eq_factorial_mul_choose' (a+1) m
  have e : (((a+1).ascFactorial m:ℕ):ℝ) =
      m.factorial * (((a+1+m-1).choose m : ℕ):ℝ) := by exact_mod_cast h
  have hm : (m.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod] at e
  rw [block,Finset.prod_div_distrib]
  have h1 : (∏ j ∈ Finset.range m, ((j:ℝ)+1)) = m.factorial := by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    simp
  rw [h1, div_eq_iff hm, mul_comm _ (m.factorial:ℝ), ←e]
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

theorem colours {ι : Type} [Fintype ι] (m : ι → ℕ) (a : ℕ) :
    ∏ i, block a (m i) = (Fintype.card (∀ i, Sym (Fin (a+1)) (m i)) : ℝ) := by
  simp_rw [block_eq]
  rw [Fintype.card_pi, Nat.cast_prod]

inductive Cut
  | field | mixed | three | tangent | flex
  deriving DecidableEq

def Cut.weight (z : ℝ) : Cut → ℝ
  | .field => block z 1
  | .mixed => block z 1 ^ 2
  | .three => block z 1 ^ 3
  | .tangent => block z 2 * block z 1
  | .flex => block z 3

def Cut.points : Cut → ℕ
  | .field => 0
  | .mixed => 1
  | .three => 3
  | .tangent => 2
  | .flex => 1

def Cut.split : Cut → ℝ
  | .field | .mixed => 0
  | .three => 1
  | .tangent => 1/2
  | .flex => 1/6

theorem cubic_cut (x : Cut) (z : ℝ) :
    x.weight z = (1+z) * (1 + z*x.points + z*(z-1)*x.split) := by
  cases x <;> norm_num [Cut.weight,Cut.points,Cut.split,block,Finset.prod_range_succ] <;> ring

theorem pencil (x : Cut) :
    x.weight 1 = 2 * (1 + (x.points:ℝ)) := by
  rw [cubic_cut]
  ring

/-- Φ is a signed sum of Gaussians at 1,2,4,8. It has mass one
at the origin and integral zero on each positive dimensional plane. -/
def symbol (a : ℝ) := (-1+14*a-56*a^2+64*a^3)/21

theorem dims : symbol 1 = 1 ∧ symbol (1/2) = 0 ∧ symbol (1/4) = 0 ∧
    symbol (1/8) = 0 := by norm_num [symbol]

end Projection.Ray
