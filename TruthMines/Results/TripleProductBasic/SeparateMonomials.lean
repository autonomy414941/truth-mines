/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BlockTest

/-!
# Independence of distinct powers on the nine-dimensional torus

Repeated monomials are allowed. The relation isolates the sum of
all their coefficients.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

public lemma power_separation {m n : Rows} (h : m ≠ n) :
    ∃ D : Roots, fullRoots D ∧ powers D m ≠ powers D n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let D : Roots := fun a b => if a = i then (if b = j then 2 else 1) else 1
  have he (r : Rows) : powers D r = (2 : ℂ) ^ r i j := by
    rw [powers,prod_eq_single i,prod_eq_single j]
    · simp [D]
    · intro b _ hb
      simp [D,hb]
    · simp
    · intro a _ ha
      simp [D,ha]
    · simp
  refine ⟨D,fun a b => by unfold D; split_ifs <;> norm_num,?_⟩
  rw [he,he]
  intro h'
  have ha : (2 : ℕ) ^ m i j = 2 ^ n i j := by exact_mod_cast h'
  exact hj ((pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective ha)

public lemma powers_product (D E : Roots) (m : Rows) :
    powers (D*E) m = powers D m * powers E m := by
  simp only [powers,Pi.mul_apply,mul_pow,prod_mul_distrib]

public lemma isolate {ι : Type} (s : Finset ι) (m : ι → Rows) (a : ι → ℂ) (r : Rows)
    (h : ∀ D, fullRoots D → (∑ i ∈ s, powers D (m i) * a i) = 0) :
    (∑ i ∈ s, if m i = r then a i else 0) = 0 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases he : ∀ i ∈ s, m i = r
    · rw [sum_congr rfl (fun i hi => ite_eq_left (he i hi))]
      simpa [powers] using h 1 (fun i j => one_ne_zero)
    push Not at he
    obtain ⟨i,hi,hn⟩ := he
    obtain ⟨E,hE,hd⟩ := power_separation (Ne.symm hn)
    let b := fun j => (powers E (m j) - powers E (m i)) * a j
    have hb (D) (hD : fullRoots D) : (∑ j ∈ s.erase i, powers D (m j) * b j) = 0 := by
      have ht : (∑ j ∈ s, powers D (m j) * b j) = 0 := by
        have hp : fullRoots (D*E) := fun l k => mul_ne_zero (hD l k) (hE l k)
        calc
          _ = (∑ j ∈ s, powers (D*E) (m j) * a j) -
              powers E (m i) * ∑ j ∈ s, powers D (m j) * a j := by
            rw [mul_sum,← sum_sub_distrib]
            apply sum_congr rfl
            intro j _
            rw [powers_product]
            unfold b
            ring
          _ = 0 := by rw [h _ hp,h _ hD,mul_zero,sub_zero]
      rw [← add_sum_erase _ _ hi] at ht
      simpa only [b,sub_self,zero_mul,mul_zero,zero_add] using ht
    have hk := ih _ (erase_ssubset hi) b hb
    rw [← add_sum_erase _ _ hi,ite_eq_right hn,zero_add]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    rw [mul_zero,mul_sum]
    refine Eq.trans ?_ hk
    apply sum_congr rfl
    intro j _
    by_cases hj : m j = r
    · simp [b,hj]
    · simp [hj]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
