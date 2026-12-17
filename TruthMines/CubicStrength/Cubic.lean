import TruthMines.CubicStrength.Products
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Cubic polynomials and the product definition of their strength. -/

open Finset Module MvPolynomial TruthMines.Core.Algebra.TensorStrength

namespace TruthMines.CubicStrength

noncomputable section

variable {ι : Type} {K E : Type} [Field K] [Field E] [Algebra K E]

/-- A sum of r products of a linear and a quadratic form, allowing zero terms. -/
def Splits (P : MvPolynomial ι K) (r : ℕ) : Prop :=
  ∃ L Q : Fin r → MvPolynomial ι K,
    (∀ i, (L i).IsHomogeneous 1 ∧ (Q i).IsHomogeneous 2) ∧ P = ∑ i, L i * Q i

/-- Used on homogeneous cubics. -/
def strength (P : MvPolynomial ι K) : ℕ := sInf {r | Splits P r}

theorem peel {n : ℕ} (a : ι →₀ ℕ) (h : a.degree = n+1) :
    ∃ (i : ι) (b : ι →₀ ℕ), a = b + Finsupp.single i 1 ∧ b.degree = n := by
  have hh : ∃ i, 1 ≤ a i := by
    by_contra! hn
    have hz : a = 0 := by ext i; simp; have := hn i; omega
    simp [hz] at h
  obtain ⟨i,hi⟩ := hh
  have he := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  refine ⟨i,_,he.symm,?_⟩
  have hd := congrArg Finsupp.degree he
  rw [map_add, Finsupp.degree_single, h] at hd
  exact Nat.succ.inj hd

theorem cubic_induction {P : MvPolynomial ι K} (h : P.IsHomogeneous 3)
    {q : MvPolynomial ι K → Prop} (zero : q 0)
    (add : ∀ F G, q F → q G → q (F+G)) (term : ∀ c i j k, q (C c * X i * X j * X k)) :
    q P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact zero
  | add F G _ _ hf hg => exact add F G hf hg
  | monomial d r hr =>
    have hd : d.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hr
    obtain ⟨k,b,rfl,hb⟩ := peel d hd
    obtain ⟨j,a,rfl,ha⟩ := peel b hb
    obtain ⟨i,c,rfl,hc⟩ := peel a ha
    rw [(Finsupp.degree_eq_zero_iff c).mp hc, monomial_add_single, monomial_add_single,
      monomial_add_single, monomial_zero', pow_one, pow_one, pow_one]
    exact term _ _ _ _

theorem cubic_zero {P : MvPolynomial ι K} (h : P.IsHomogeneous 3) : eval 0 P = 0 := by
  refine cubic_induction (q := fun F => eval 0 F = 0) h ?_ ?_ ?_
  · simp
  · intro _ _ h₁ h₂; rw [map_add,h₁,h₂,add_zero]
  · intros; simp

theorem card_three {p : ℕ} [CharP K p] (hp : 3 < p) : (3 : Cardinal) ≤ Cardinal.mk K := by
  have hi : Function.Injective (fun i : Fin 3 => (i.val : K)) := by
    intro i j he
    exact Fin.ext (CharP.natCast_injOn_Iio K p (lt_trans i.isLt hp) (lt_trans j.isLt hp) he)
  simpa using Cardinal.mk_le_of_injective hi

theorem six_ne_zero {p : ℕ} [CharP K p] (hp : 3 < p) : (6 : K) ≠ 0 := by
  have h2 := CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two (show p ≠ 2 by omega)
  have h3 := CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_three (show p ≠ 3 by omega)
  norm_num at h2 h3
  rw [show (6 : K) = 2*3 by norm_num]
  exact mul_ne_zero h2 h3

variable [Fintype ι]

def cubic (T : Table ι K) : MvPolynomial ι K :=
  ∑ i, ∑ j, ∑ k, C (T i j k) * (X i * X j * X k)

theorem homogeneous (T : Table ι K) : (cubic T).IsHomogeneous 3 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ =>
    IsHomogeneous.sum _ _ _ fun k _ => ?_
  exact (((isHomogeneous_X K i).mul (isHomogeneous_X K j)).mul (isHomogeneous_X K k)).C_mul _

theorem eval_cubic (T : Table ι K) (x : ι → K) : eval x (cubic T) = form T x x x := by
  simp only [cubic, map_sum, map_mul, eval_C, eval_X, expand_form]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_comm _ _

theorem map_cubic (T : Table ι K) :
    MvPolynomial.map (algebraMap K E) (cubic T) = cubic (changeField T) := by
  simp [cubic,changeField]

end
end TruthMines.CubicStrength
