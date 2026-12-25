module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Finite pair sums in the radial trace Casimir

The geometric sum removes the apparent root-hyperplane denominator
from the radial derivative of every positive trace power.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

private theorem sum_upper_add_swap (F : Fin N → Fin N → ℂ) :
    (∑ i : Fin N, ∑ j ∈ Ioi i, (F i j + F j i)) =
      ∑ i : Fin N, ∑ j ∈ univ.erase i, F i j := by
  have hI (i : Fin N) : Ioi i = univ.filter (fun j => i < j) := by ext j; simp
  have hE (i : Fin N) : univ.erase i = univ.filter (fun j => j ≠ i) := by ext j; simp
  simp_rw [hI,hE,Finset.sum_filter]
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N,
        ((if i < j then F i j else 0)+(if i < j then F j i else 0)) := by
      apply Finset.sum_congr rfl fun i _ => ?_
      apply Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    _ = (∑ i : Fin N, ∑ j : Fin N, if i < j then F i j else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then F j i else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = (∑ i : Fin N, ∑ j : Fin N, if i < j then F i j else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if j < i then F i j else 0) := by
      congr 1
      exact Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin N,
        ((if i < j then F i j else 0)+(if j < i then F i j else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl fun i _ => ?_
      apply Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h|rfl|h
      · simp [h,not_lt.mpr h.le,ne_of_gt h]
      · simp
      · simp [h,not_lt.mpr h.le,ne_of_lt h]

/-- Summing over unordered pairs is the usual off-diagonal product sum. -/
theorem sum_pair_cross (x y : Fin N → ℂ) :
    (∑ i : Fin N, ∑ j ∈ Ioi i, (x i*y j + x j*y i)) =
      (∑ i, x i)*(∑ j, y j) - ∑ i, x i*y i := by
  rw [sum_upper_add_swap (fun i j => x i*y j)]
  simp_rw [← Finset.mul_sum,Finset.sum_erase_eq_sub (Finset.mem_univ _),mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]

private theorem geom_ratio_one_side (x y : ℂ) (hxy : x ≠ y) (n : ℕ) :
    x * ((x^(n+1)-y^(n+1))/(x-y)) =
      x^(n+1) + ∑ r ∈ Finset.range n, x^(r+1)*y^(n-r) := by
  have h : (x^(n+1)-y^(n+1))/(x-y) =
      ∑ i ∈ Finset.range (n+1), x^i*y^(n+1-1-i) :=
    ((eq_div_iff (sub_ne_zero.mpr hxy)).mpr (geom_sum₂_mul x y (n+1))).symm
  rw [h,Finset.sum_range_succ,mul_add,Finset.mul_sum,add_comm]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  · rw [← pow_succ']
  · apply Finset.sum_congr rfl
    intro r _
    rw [← mul_assoc,← pow_succ']

private theorem pair_power_ratio (x y : ℂ) (hxy : x ≠ y) (n : ℕ) :
    (x+y)*((x^(n+1)-y^(n+1))/(x-y)) = x^(n+1)+y^(n+1) +
      ∑ r ∈ Finset.range n, (x^(r+1)*y^(n-r)+y^(r+1)*x^(n-r)) := by
  have he : (x^(n+1)-y^(n+1))/(x-y) = (y^(n+1)-x^(n+1))/(y-x) := by
    field_simp [sub_ne_zero.mpr hxy,sub_ne_zero.mpr hxy.symm]
    ring
  rw [add_mul,geom_ratio_one_side x y hxy,he,geom_ratio_one_side y x hxy.symm]
  simp only [Finset.sum_add_distrib]
  ring

/-- The pole-removal identity for the drift term of a positive trace
power. All pairs, including every tensor degree, are summed exactly. -/
theorem sum_pair_power_ratio (z : Fin N → ℂ) (hz : Function.Injective z) (n : ℕ) :
    (∑ i : Fin N, ∑ j ∈ Ioi i, (z i+z j)*((z i^(n+1)-z j^(n+1))/(z i-z j))) =
      ((N : ℂ)-(n+1 : ℕ)) * (∑ i, z i^(n+1)) +
        ∑ r ∈ Finset.range n, (∑ i, z i^(r+1))*(∑ j, z j^(n-r)) := by
  calc
    _ = ∑ i : Fin N, ∑ j ∈ Ioi i, (z i^(n+1)+z j^(n+1) +
        ∑ r ∈ Finset.range n, (z i^(r+1)*z j^(n-r)+z j^(r+1)*z i^(n-r))) := by
      apply Finset.sum_congr rfl fun i _ => ?_
      apply Finset.sum_congr rfl
      intro j hj
      exact pair_power_ratio _ _ (fun he => ne_of_lt (Finset.mem_Ioi.mp hj) (hz he)) n
    _ = (∑ i : Fin N, ∑ j ∈ Ioi i, (z i^(n+1)+z j^(n+1))) +
        ∑ r ∈ Finset.range n, ∑ i : Fin N, ∑ j ∈ Ioi i,
          (z i^(r+1)*z j^(n-r)+z j^(r+1)*z i^(n-r)) := by
      let A (i j : Fin N) := z i^(n+1)+z j^(n+1)
      let B (i j : Fin N) (r : ℕ) := z i^(r+1)*z j^(n-r)+z j^(r+1)*z i^(n-r)
      change (∑ i : Fin N, ∑ j ∈ Ioi i, (A i j + ∑ r ∈ Finset.range n,B i j r)) =
        (∑ i, ∑ j ∈ Ioi i, A i j) + ∑ r ∈ Finset.range n, ∑ i, ∑ j ∈ Ioi i,B i j r
      calc
        _ = ∑ i : Fin N, ((∑ j ∈ Ioi i,A i j) + ∑ j ∈ Ioi i, ∑ r ∈ Finset.range n,B i j r) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_add_distrib
        _ = (∑ i : Fin N, ∑ j ∈ Ioi i,A i j) +
            ∑ i : Fin N, ∑ j ∈ Ioi i, ∑ r ∈ Finset.range n,B i j r := Finset.sum_add_distrib
        _ = _ := by
          congr 1
          calc
            _ = ∑ i : Fin N, ∑ r ∈ Finset.range n, ∑ j ∈ Ioi i,B i j r := by
              apply Finset.sum_congr rfl
              intro i _
              exact Finset.sum_comm
            _ = _ := Finset.sum_comm
    _ = ((∑ i, z i^(n+1))*(∑ _j : Fin N, (1:ℂ)) - ∑ i, z i^(n+1)) +
        ∑ r ∈ Finset.range n, ((∑ i, z i^(r+1))*(∑ j, z j^(n-r)) - ∑ i, z i^(n+1)) := by
      congr 1
      · simpa using sum_pair_cross (fun i => z i^(n+1)) (fun _ => (1:ℂ))
      · apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_range.mp hr
        have he : r+1+(n-r)=n+1 := by omega
        simpa only [← pow_add,he] using sum_pair_cross (fun i => z i^(r+1)) (fun j => z j^(n-r))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        Finset.sum_sub_distrib, Finset.card_range,Nat.cast_add,Nat.cast_one]
      ring

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
