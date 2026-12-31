module

public import TruthMines.Results.ContinuedFractions.TraceBox

/-!
# One step in the exponent box

Multiplication by the i-th trace gives the absolute difference and
the sum of the exponents. A sum beyond the period is replaced by its
excess and the reflection of that excess.
-/

public section
noncomputable section

namespace TruthMines.ContinuedFractions.TraceScale
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter Finset
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

variable [Sampling] {κ : Type} [Fintype κ] {P : TraceScale} {f : κ → ℕ → ℕ}
    {r : ℕ} {a : Coeff κ} {s : ℕ → ℕ}

private theorem move (ha : P.InBox f r a) (i : κ)
    (u v d : ℤ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hd : |d| ≤ 2)
    (h : ∀ᶠ n in along, s n ≤ P.length n ∧
      (s n : ℤ) = u * P.eval f a n + v * f i n + d * P.length n) :
    ∃ b, P.InBox f (r+1) b ∧ P.expnt f b =ᶠ[along] s := by
  classical
  let b : Coeff κ := fun j => u * a j + Option.elim j d (fun k => if i = k then v else 0)
  have he (n) : P.eval f b n = u * P.eval f a n + v * f i n + d * P.length n := by
    simp only [eval, b, Option.elim_none, Option.elim_some, add_mul, sum_add_distrib,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_add, mul_sum, mul_assoc]
    ring
  have he' : ∀ᶠ n in along, P.eval f b n = s n := h.mono fun n hn => (he n).trans hn.2.symm
  refine ⟨b, ⟨fun j => ?_, ?_⟩, ?_⟩
  · have hh : |u * a j| ≤ 2 * (r : ℤ) + 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (ha.1 j)
    have ht : |Option.elim j d (fun k => if i = k then v else 0)| ≤ 2 := by
      cases j with
      | none => exact hd
      | some k =>
        simp only [Option.elim_some]
        split
        · omega
        · norm_num
    exact (abs_add_le ..).trans ((add_le_add hh ht).trans (by omega))
  · filter_upwards [h, he'] with n hn heq
    rw [heq]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hn.1⟩
  · filter_upwards [he'] with n hn
    simp [expnt, hn]

theorem InBox.diff (ha : P.InBox f r a) (i : κ) (hi : ∀ᶠ n in along, f i n ≤ P.length n) :
    ∃ b, P.InBox f (r+1) b ∧ P.expnt f b =ᶠ[along]
      fun n => (P.expnt f a n - f i n) + (f i n - P.expnt f a n) := by
  rcases (Ultrafilter.eventually_or (f := Sampling.filter)).mp
    (Eventually.of_forall fun n => le_total (f i n) (P.expnt f a n)) with h|h
  · refine move ha i 1 (-1) 0 (by decide) (by decide) (by decide) ?_
    filter_upwards [h, ha.2] with n hn he
    simp only [expnt, one_mul, neg_one_mul, zero_mul, add_zero] at *
    omega
  · refine move ha i (-1) 1 0 (by decide) (by decide) (by decide) ?_
    filter_upwards [h, ha.2, hi] with n hn he hm
    simp only [expnt, one_mul, neg_one_mul, zero_mul, add_zero] at *
    omega

theorem InBox.sum (ha : P.InBox f r a) (i : κ)
    (hs : ∀ᶠ n in along, P.expnt f a n + f i n ≤ P.length n) :
    ∃ b, P.InBox f (r+1) b ∧ P.expnt f b =ᶠ[along] fun n => P.expnt f a n + f i n := by
  refine move ha i 1 1 0 (by decide) (by decide) (by decide) ?_
  filter_upwards [hs, ha.2] with n hn he
  simp only [expnt, one_mul, zero_mul, add_zero] at *
  omega

theorem InBox.carry (ha : P.InBox f r a) (i : κ) (hi : ∀ᶠ n in along, f i n ≤ P.length n)
    (hs : ∀ᶠ n in along, P.length n < P.expnt f a n + f i n) :
    (∃ b, P.InBox f (r+1) b ∧ P.expnt f b =ᶠ[along] fun n =>
      P.expnt f a n + f i n - P.length n) ∧
    (∃ b, P.InBox f (r+1) b ∧ P.expnt f b =ᶠ[along] fun n =>
      2 * P.length n - (P.expnt f a n + f i n)) := by
  constructor
  · refine move ha i 1 1 (-1) (by decide) (by decide) (by decide) ?_
    filter_upwards [hs, ha.2, hi] with n hn he hm
    simp only [expnt, one_mul, neg_one_mul] at *
    omega
  · refine move ha i (-1) (-1) 2 (by decide) (by decide) (by decide) ?_
    filter_upwards [hs, ha.2, hi] with n hn he hm
    simp only [expnt, neg_one_mul] at *
    omega

end TruthMines.ContinuedFractions.TraceScale
