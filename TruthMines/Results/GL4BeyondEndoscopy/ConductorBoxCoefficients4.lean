-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ConductorBoxMass4
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Field

/-! # Cumulative finite box coefficients and their weighted sum

The lower cumulative transform is the order-reversal of the upper
transform, hence invertible. The weighted sum of its coefficients over
a truncated box is the product of the corresponding geometric tails.
This exact finite algebra supplies both the conditional probabilities
and the Euler numerator evaluations. -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
local notation "T" => (ConductorBox4 d)

/-- Complement every actual finite valuation coordinate. -/
def conductorBoxReverse4 : T ≃ T where
  toFun k i := ⟨d i-(k i).val,by omega⟩
  invFun k i := ⟨d i-(k i).val,by omega⟩
  left_inv k := funext fun i => Fin.ext (by
    change d i-(d i-(k i).val)=(k i).val
    omega)
  right_inv k := funext fun i => Fin.ext (by
    change d i-(d i-(k i).val)=(k i).val
    omega)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem conductorBoxReverse4_involutive (k : T) :
    conductorBoxReverse4 d (conductorBoxReverse4 d k) = k :=
  (conductorBoxReverse4 d).left_inv k

omit [Fintype ι] [DecidableEq ι] in
theorem conductorBoxReverse4_le (k t : T) :
    conductorBoxReverse4 d t ≤ conductorBoxReverse4 d k ↔ k≤t := by
  constructor
  · intro h i
    have he : d i-(t i).val≤d i-(k i).val := h i
    exact show (k i).val≤(t i).val from by omega
  · intro h i
    exact show d i-(t i).val≤d i-(k i).val from Nat.sub_le_sub_left (h i) _

private theorem lowerBoxSum4_reverse (a : T → ℝ) (k : T) :
    (∑ t : T, if t≤conductorBoxReverse4 d k then a t else 0) =
      ∑ t : T, if k≤t then a (conductorBoxReverse4 d t) else 0 := by
  apply Fintype.sum_equiv (conductorBoxReverse4 d)
  intro t
  simp only [conductorBoxReverse4_involutive]
  have he : t≤conductorBoxReverse4 d k ↔ k≤conductorBoxReverse4 d t := by
    simpa only [conductorBoxReverse4_involutive] using
      (conductorBoxReverse4_le d k (conductorBoxReverse4 d t))
  simp only [he]

def lowerBoxSumLinear4 : (T → ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun a k := ∑ t : T, if t≤k then a t else 0
  map_add' a b := by
    funext k
    change (∑ t : T, if t≤k then a t+b t else 0) =
      (∑ t : T, if t≤k then a t else 0) + ∑ t : T, if t≤k then b t else 0
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  map_smul' r a := by
    funext k
    change (∑ t : T, if t≤k then r*a t else 0) =
      r * ∑ t : T, if t≤k then a t else 0
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp

theorem lowerBoxSumLinear4_injective : Function.Injective (lowerBoxSumLinear4 d) := by
  intro a b h
  let e := conductorBoxReverse4 d
  have he : (a ∘ e)=(b ∘ e) := conductorUpperBoxSum4_injective d (by
    funext k
    change (∑ t : T, if k≤t then a (e t) else 0) =
      ∑ t : T, if k≤t then b (e t) else 0
    rw [← lowerBoxSum4_reverse d a k,← lowerBoxSum4_reverse d b k]
    exact congrFun h (e k))
  funext k
  have hh := congrFun he (e k)
  simpa only [Function.comp_apply, e, conductorBoxReverse4_involutive] using hh

/-- Unique finite coefficients of the cumulative lower-box expansion
of a real shell-mass function. -/
def conductorBoxCoefficients4 (G : T → ℝ) : T → ℝ :=
  Classical.choose ((LinearMap.surjective_of_injective (lowerBoxSumLinear4_injective d)) G)

theorem conductorBoxCoefficients4_spec (G : T → ℝ) (k : T) :
    (∑ t : T, if t≤k then conductorBoxCoefficients4 d G t else 0) = G k :=
  congrFun (Classical.choose_spec ((LinearMap.surjective_of_injective
    (lowerBoxSumLinear4_injective d)) G)) k

/-- A cumulative lower-box expansion integrates against independent
geometric shell weights to the corresponding upper tail. -/
theorem conductorBoxCumulativeWeightedSum4 {R : Type*} [CommRing R]
    (r : ι → R) (a : T → R) (k : T) :
    (∑ t : T, if k≤t then
      (∏ i : ι, conductorShellWeight4 (r i) (t i)) * (∑ u : T, if u≤t then a u else 0)
      else 0) =
      ∑ u : T, a u * ∏ i : ι, (r i)^(max (k i).val (u i).val) := by
  have hs (t : T) :
      (if k≤t then
        (∏ i : ι, conductorShellWeight4 (r i) (t i)) * (∑ u : T, if u≤t then a u else 0)
        else 0) =
      ∑ u : T, if k⊔u≤t then a u * ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0 := by
    by_cases ht : k≤t
    · rw [ite_eq_left ht,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u≤t
      · rw [ite_eq_left hu,ite_eq_left (sup_le ht hu),mul_comm]
      · rw [ite_eq_right hu,mul_zero,ite_eq_right (fun h => hu (le_sup_right.trans h))]
    · rw [ite_eq_right ht]
      symm
      apply Finset.sum_eq_zero
      intro u _
      rw [ite_eq_right (fun h => ht (le_sup_left.trans h))]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have he (t : T) : (if k⊔u≤t then a u * ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0) =
      a u * (if k⊔u≤t then ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0) := by
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.mul_sum,conductorUpperBoxMass4]
  rfl

/-- The conditional relative-mass transform is exactly the invertible
finite geometric box matrix. -/
theorem conductorBoxConditionalTransform4 (r : ι → ℝ) (hr : ∀ i, r i ≠ 0)
    (G : T → ℝ) (k : T) :
    ((∑ t : T, if k≤t then (∏ i : ι, conductorShellWeight4 (r i) (t i)) * G t else 0) /
      (∏ i : ι, r i^(k i).val)) =
      ∑ t : T, conductorBoxCoefficients4 d G t * ∏ i : ι,
        conductorBoxTail4 (r i) (k i) (t i) := by
  simp_rw [← conductorBoxCoefficients4_spec d G]
  rw [conductorBoxCumulativeWeightedSum4,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_div_assoc]
  congr 1
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h : max (k i).val (t i).val = (k i).val+((t i).val-(k i).val) := by omega
  rw [h,pow_add,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (hr i))]
  rfl

end TruthMines.Results.GL4BeyondEndoscopy
