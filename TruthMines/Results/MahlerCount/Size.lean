module

public import TruthMines.Results.MahlerCount.Descriptions

/-!
# Cardinality estimates for the three parts of a description
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


variable {d S t : ℕ}

private theorem ints_card_bound (hd : 10 ≤ d) {k : ℕ} :
    (ints (d^k)).card ≤ d^(k+1) := by
  rw [card_ints, pow_succ]
  have h : 1 ≤ d^k := one_le_pow₀ (by omega)
  nlinarith

theorem words_card (hd : 10 ≤ d) (S : ℕ) :
    (words d S).card ≤ (d^10)^slots d S := by
  rw [words, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    alphabet, card_product]
  apply Nat.pow_le_pow_left
  have hh := ints_card_bound (k := 4) hd
  exact (Nat.mul_le_mul hh hh).trans (le_of_eq (by ring))

theorem patchRange_card (hd : 10 ≤ d) : (patchRange d).card ≤ d^9 := by
  rw [patchRange, card_product, card_range]
  have hh := ints_card_bound (k := 6) hd
  exact (Nat.mul_le_mul (by nlinarith : d+1 ≤ d^2) hh).trans (le_of_eq (by ring))

private theorem thin {ι : Type*} (I : Finset ι) (k : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hI : (I.card:ℝ) ≤ Real.exp u) :
    ((I.powerset.filter fun A => A.card ≤ k).card : ℝ) ≤ Real.exp (k*u + 1) := by
  let r := Real.exp (-u)
  let A := I.powerset.filter fun B => B.card ≤ k
  have hr : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hr0 : 0 < r := Real.exp_pos _
  have h : (A.card : ℝ) * r^k ≤ Real.exp 1 := by
    calc
      _ = ∑ _s ∈ A, r^k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ A, r^s.card := sum_le_sum fun _ hs =>
        pow_le_pow_of_le_one hr0.le hr (mem_filter.mp hs).2
      _ ≤ ∑ s ∈ I.powerset, r^s.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (1+r)^I.card := by
        simpa [prod_const] using (prod_one_add (f := fun _ => r) I).symm
      _ ≤ Real.exp (I.card*r) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) _
      _ ≤ Real.exp 1 := by
        rw [Real.exp_le_exp, show r = Real.exp (-u) by rfl, Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ hI (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ (pow_pos hr0 k)
  apply h.trans
  change _ ≤ Real.exp (k*u + 1) * Real.exp (-u)^k
  rw [← Real.exp_nat_mul, ← Real.exp_add, show (k:ℝ)*u + 1 + k*(-u) = 1 by ring]

private theorem exp_times_log (hd : 0 < d) (j : ℕ) :
    Real.exp (j * Real.log d) = (d:ℝ)^j := by
  rw [Real.exp_nat_mul, Real.exp_log (by positivity)]

theorem patches_card (hd : 10 ≤ d) (S : ℕ) :
    ((patches d S).card : ℝ) ≤ Real.exp (909 * slots d S * Real.log d + 1) := by
  have h0 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hI : ((patchRange d).card:ℝ) ≤ Real.exp ((9:ℕ) * Real.log d) := by
    rw [exp_times_log (by omega)]
    exact_mod_cast patchRange_card hd
  refine (thin (patchRange d) (101 * slots d S) _ (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg h0)) hI).trans ?_
  push_cast
  exact le_of_eq (by ring_nf)

theorem description_bound (hd : 10 ≤ d) (hs : 1 ≤ S) (t : ℕ) :
    ((descriptions d S t).card:ℝ) ≤
      Real.exp (88*(t+1:ℝ)*Real.log S + 162*d/S +
        (919*slots d S + 2:ℝ)*Real.log d + 1) := by
  have hd0 : 0 < d := by omega
  have hi : ((ints d).card:ℝ) ≤ Real.exp ((2:ℕ)*Real.log d) := by
    rw [exp_times_log hd0]
    exact_mod_cast (by simpa using ints_card_bound (k := 1) hd :
      (ints d).card ≤ d^2)
  have hw : ((words d S).card:ℝ) ≤ Real.exp (↑(slots d S)*((10:ℕ)*Real.log d)) := by
    rw [Real.exp_nat_mul, exp_times_log hd0]
    exact_mod_cast words_card hd S
  rw [descriptions, card_product, card_product, card_product]
  push_cast
  have h1 := mul_le_mul (patches_card hd S) (bits_count d t hs) (by positivity) (by positivity)
  have h2 := mul_le_mul hw h1 (by positivity) (by positivity)
  apply (mul_le_mul hi h2 (by positivity) (by positivity)).trans
  simp only [← Real.exp_add]
  push_cast
  exact le_of_eq (by ring_nf)

end TruthMines.Results.MahlerCount
