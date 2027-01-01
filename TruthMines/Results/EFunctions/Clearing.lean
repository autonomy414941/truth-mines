module

public import TruthMines.Results.EFunctions.Auxiliary
public import TruthMines.Results.EFunctions.OrdinaryPoint

/-! # Denominators of polynomial differential iterates -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Polynomial Finset Matrix
open scoped Nat
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers)

variable {I : Type} {d e N : ℕ} {p : I → Poly} {g : Poly} {A : Matrix I I Poly}

lemma poly_sum {J : Type} (s : Finset J) (p : J → Poly) :
    (↑(∑ j ∈ s, p j) : Series) = ∑ j ∈ s, (p j : Series) :=
  map_sum (algebraMap Poly Series) p s

lemma poly_data (p : I → Poly) [Fintype I] :
    ∃ (d : ℕ) (H : ℝ), 0 < d ∧ 1 ≤ H ∧ Integral p d ∧ Small p H := by
  choose d H hd hH hi hn using fun i => polynomial_data (p i)
  obtain ⟨B,hB⟩ := Finite.exists_le H
  refine ⟨∏ i, d i,max B 1,prod_pos (fun i _ => hd i),le_max_right _ _,fun i n => ?_,
    fun i n => (hn i n).trans ((hB i).trans (le_max_left _ _))⟩
  have hc : Clears (d i) n (p i) := fun j _ => hi i j
  exact hc.scale (dvd_prod_of_mem _ (mem_univ i)) _ le_rfl

lemma Integral.coeff (h : Integral p d) (i : I) (m : ℕ) (hm : m ≤ N) :
    (N ! : ℚ) * d * (p i).coeff m ∈ integers := by
  obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial hm
  have hi := integers.mul_mem (natCast_mem _ a) (h i m)
  rw [jet_apply, Polynomial.coeff_coe] at hi
  rw [ha, Nat.cast_mul]
  convert hi using 1
  ring

lemma Integral.eval (h : Integral p d) (hn : DegreeBound p N) (i : I) :
    (N ! : ℚ) * d * atOne p i ∈ integers := by
  rw [atOne, eval_eq_sum_range, mul_sum]
  exact integers.sum_mem fun m hm => by
    rw [one_pow, mul_one]
    exact h.coeff i m ((Nat.le_of_lt_succ (mem_range.mp hm)).trans (hn i))

lemma Integral.dot [Fintype I] (h : Integral p d) (hn : DegreeBound p N)
    {y : I → ℚ} (hy : ∀ i, y i ∈ integers) :
    (N ! : ℚ) * d * (atOne p ⬝ᵥ y) ∈ integers := by
  rw [dotProduct, mul_sum]
  apply integers.sum_mem
  intro i _
  rw [← mul_assoc]
  exact integers.mul_mem (h.eval hn i) (hy i)

def factors (g : Poly) (A : Matrix I I Poly) : Option (I × I) → Poly
  | none => g
  | some (i,j) => A i j

variable [Fintype I]

lemma Integral.step (h : Integral p d) (hf : Integral (factors g A) e) :
    Integral ((Connection.coordinates g A).op p) (e*d) := by
  intro i n
  rw [coordinates_op, Polynomial.coe_add, Polynomial.coe_mul, ← PowerSeries.derivative_coe, poly_sum, map_add,
    mul_add, map_sum, mul_sum]
  refine integers.add_mem ?_ (integers.sum_mem fun j _ => ?_)
  · have hc : Clears e n g := fun k _ => hf none k
    have hp : Clears d n (PowerSeries.derivative (p i : Series)) := fun k _ => by
      rw [jet_derivative]; exact h i _
    exact hc.mul hp _ le_rfl
  · have hc : Clears e n (A i j) := fun k _ => hf (some (i,j)) k
    have hp : Clears d n (p j) := fun k _ => h j k
    rw [Polynomial.coe_mul]
    exact hc.mul hp _ le_rfl

lemma Integral.iterate (h : Integral p 1) (hf : Integral (factors g A) e) (k : ℕ) :
    Integral ((Connection.coordinates g A).op^[k] p) (e^k) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Function.iterate_succ_apply', pow_succ']; exact ih.step hf

end TruthMines.EFunctions
