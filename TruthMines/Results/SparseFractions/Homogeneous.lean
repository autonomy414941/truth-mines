module

public import TruthMines.Results.SparseFractions.Persistence
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.FieldSimp

/-!
# Homogeneous evaluation on columns of the tensor

Each variable is represented by a separate projective coordinate.
Homogenize in it to the total degree of the polynomial. A monomial
then reads one matrix entry with that many copies of each label.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

open MvPolynomial

variable {I K : Type} [Fintype I] [Field K]

private theorem split_prod (x y : K) {m k : ℕ} (h : k ≤ m) :
    (∏ i : Fin m, if i.val < k then x else y) = x ^ k * y ^ (m-k) := by
  let f (i : ℕ) := if i < k then x else y
  rw [Fin.prod_univ_eq_prod_range f m, ← prod_range_mul_prod_Ico f h]
  have hl : ∏ i ∈ range k, f i = ∏ _i ∈ range k, x :=
    prod_congr rfl fun _ hi => ite_eq_left (mem_range.mp hi)
  have hr : ∏ i ∈ Ico k m, f i = ∏ _i ∈ Ico k m, y :=
    prod_congr rfl fun _ hi => ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)
  rw [hl,hr,prod_const,prod_const,Nat.card_Ico,card_range]

private theorem hom_power (x y : K) (hy : y ≠ 0) {m k : ℕ} (h : k ≤ m) :
    x ^ k * y ^ (m-k) = (x/y)^k * y^m := by
  rw [div_pow, ← Nat.add_sub_of_le h, pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hy)]
  simp

def row (m : ℕ) (s : I →₀ ℕ) : Bits (I × Fin m) :=
  fun p => if p.2.val < s p.1 then 1 else 0

def form (P : MvPolynomial I K) : Module.Dual K (Tensor (I × Fin P.totalDegree) K) :=
  ∑ s ∈ P.support, P.coeff s • Matrix.entryLinearMap K K (row P.totalDegree s) (fun _ => 0)

def assembled (m : ℕ) (G : I → Mat K) : Tensor (I × Fin m) K :=
  pack (fun j => G j.1)

theorem form_apply (P : MvPolynomial I K) (G : I → Mat K) (hg : ∀ i, G i 0 0 ≠ 0) :
    form P (assembled P.totalDegree G) =
      eval (fun i => G i 1 0 / G i 0 0) P * ∏ i, G i 0 0 ^ P.totalDegree := by
  rw [form,LinearMap.sum_apply,eval_eq',sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, Matrix.entryLinearMap_apply, assembled,
    pack_apply,Fintype.prod_prod_type,mul_assoc,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have h := (le_degreeOf_of_mem_support i hs).trans (degreeOf_le_totalDegree P i)
  rw [← hom_power _ _ (hg i) h, ← split_prod _ _ h]
  refine prod_congr rfl fun k _ => ?_
  simp only [row]
  split <;> rfl

theorem form_zero (P : MvPolynomial I K) (G : I → Mat K) (hg : ∀ i, G i 0 0 ≠ 0) :
    form P (assembled P.totalDegree G) = 0 ↔
      eval (fun i => G i 1 0 / G i 0 0) P = 0 := by
  rw [form_apply P G hg, mul_eq_zero]
  exact or_iff_left (prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hg i)))

end TruthMines.SparseFractions
