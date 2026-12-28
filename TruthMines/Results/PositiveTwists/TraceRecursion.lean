module

public import TruthMines.Results.PositiveTwists.Spectrum

/-! # Power traces from the coefficients of a reciprocal characteristic polynomial -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex Polynomial
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

def seriesPoly (V : Multiset ℂ) : ℂ[X] :=
  (V.map fun z => 1 - C z * X).prod

theorem factor (hb : 7 ≤ b) (c : Box b) : seriesPoly (spectrum hb c) = poly c := by
  let V := spectrum hb c
  have he : V.map (fun z => 1 - C z * X) = V.map (fun z => C (-z) * (X - C (conj z))) := by
    apply Multiset.map_congr rfl
    intro z hz
    have hu : z * conj z = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, spectrum_unit hb c z hz, one_pow, ofReal_one]
    rw [map_neg, mul_sub, neg_mul, neg_mul, ← map_mul, hu, map_one]
    ring
  have hd : (V.map Neg.neg).prod = 1 := by
    rw [Multiset.prod_map_neg, spectrum_card, pow_mul, neg_sq, one_pow, one_pow,
      determinant, one_mul]
  have h1 : (V.map (fun z => C (-z))).prod = (1:ℂ[X]) := by
    have h := map_multiset_prod (C : ℂ →+* ℂ[X]) (V.map Neg.neg)
    rw [hd, map_one, Multiset.map_map] at h
    exact h.symm
  have h2 : (V.map (fun z => X - C (conj z))).prod = poly c := by
    have hh := charpoly hb c
    rw [← closed_conj hb c, Multiset.map_map] at hh
    exact hh
  rw [seriesPoly, he, Multiset.prod_map_mul, h1, h2, one_mul]

variable (V : Multiset ℂ) (a : ℂ)

theorem constant_one : (seriesPoly V).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, seriesPoly, eval_multiset_prod, Multiset.map_map]
  simp

theorem cons_coeff (n : ℕ) :
    (seriesPoly (a ::ₘ V)).coeff (n+1) =
      (seriesPoly V).coeff (n+1) - a * (seriesPoly V).coeff n := by
  have he : seriesPoly (a ::ₘ V) = seriesPoly V - C a * (seriesPoly V * X) := by
    simp only [seriesPoly, Multiset.map_cons, Multiset.prod_cons]
    ring
  rw [he, coeff_sub, coeff_C_mul, coeff_mul_X]

theorem geometric (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), (seriesPoly (a ::ₘ V)).coeff (n-j) * a^(j+1) =
      a * (seriesPoly V).coeff n := by
  induction n with
  | zero => simp [constant_one]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, zero_add, pow_one]
    rw [cons_coeff]
    simp_rw [pow_succ a (_+1), ← mul_assoc, ← Finset.sum_mul, ih]
    ring

def moment (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), (seriesPoly V).coeff (n-j) * powerTrace V (j+1)

theorem moment_cons (n : ℕ) : moment (a ::ₘ V) (n+1) =
    a * (seriesPoly V).coeff (n+1) + (moment V (n+1) - a * moment V n) := by
  simp only [moment, powerTrace, Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib]
  rw [geometric, Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1)]
  simp only [Nat.sub_self, constant_one, one_mul]
  rw [add_sub_right_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [show n+1-j = n-j+1 by have := Finset.mem_range.mp hj; omega, cons_coeff]
  ring

theorem newton (n : ℕ) :
    moment V n + (n+1:ℕ) * (seriesPoly V).coeff (n+1) = 0 := by
  induction V using Multiset.induction_on generalizing n with
  | empty => simp [moment, powerTrace, seriesPoly, coeff_one]
  | cons a V ih =>
    cases n with
    | zero =>
      have h := ih 0
      simp [moment, constant_one, powerTrace, cons_coeff] at h ⊢
      linear_combination h
    | succ n =>
      rw [moment_cons, cons_coeff]
      have h := ih (n+1)
      have k := ih n
      push_cast at *
      linear_combination h - a * k

end Local

end TruthMines.Results.PositiveTwists
