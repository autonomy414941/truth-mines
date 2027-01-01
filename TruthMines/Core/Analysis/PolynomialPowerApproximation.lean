/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Chebyshev approximation of monomials

The binomial Chebyshev expansion and its uniform truncation bound, as in
Sachdeva--Vishnoi, *Faster Algorithms via Approximation Theory*, §3,
Theorems 3.1 and 3.3. The exact discarded mass is also the error at one.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Finset Polynomial Polynomial.Chebyshev

namespace TruthMines.Core.Analysis.ChebyshevPower

/-- Position after n signs of which k are positive. -/
def walkIndex (n k : ℕ) : ℤ := 2 * (k : ℤ) - n

/-- Binomial-walk indices retained by a Chebyshev degree cutoff. -/
def retained (n d : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun k => (walkIndex n k).natAbs ≤ d)

/-- Binomial-walk indices discarded by the cutoff. -/
def discarded (n d : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun k => d < (walkIndex n k).natAbs)

/-- Actual degree-truncated polynomial approximating X^n. -/
def approximation (n d : ℕ) : ℝ[X] :=
  C (((2 : ℝ) ^ n)⁻¹) *
    ∑ k ∈ retained n d, (n.choose k : ℝ[X]) * T ℝ (walkIndex n k)

/-- Probability mass of the discarded binomial-walk indices. -/
def discardedMass (n d : ℕ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ k ∈ discarded n d, (n.choose k : ℝ)

theorem discardedMass_nonneg (n d : ℕ) : 0 ≤ discardedMass n d := by
  unfold discardedMass
  positivity

private def fullSum (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ[X]) * T ℝ (walkIndex n k)

private theorem walkIndex_eq_sub {n k : ℕ} (hk : k ≤ n) :
    walkIndex n k = (k : ℤ) - (n - k : ℕ) := by
  rw [Int.ofNat_sub hk]
  unfold walkIndex
  omega

private theorem fullSum_eq (n : ℕ) : fullSum n = (2 * X : ℝ[X]) ^ n := by
  induction n with
  | zero => simp [fullSum, walkIndex]
  | succ n ih =>
    have he :
        fullSum (n + 1) =
          ∑ k ∈ range (n + 2),
            ((n + 1).choose k : ℝ[X]) * T ℝ ((k : ℤ) - (n + 1 - k : ℕ)) := by
      unfold fullSum
      refine sum_congr rfl fun k hk => ?_
      rw [walkIndex_eq_sub (by rw [mem_range] at hk; omega)]
    rw [he, Finset.sum_choose_succ_mul (fun i j => T ℝ ((i : ℤ) - (j : ℤ))) n]
    rw [← sum_add_distrib]
    calc
      _ = ∑ k ∈ range (n + 1),
          (n.choose k : ℝ[X]) * (2 * X * T ℝ (walkIndex n k)) := by
        refine sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := by rw [mem_range] at hk; omega
        have hleft : (k : ℤ) - (n + 1 - k : ℕ) = walkIndex n k - 1 := by
          rw [Int.ofNat_sub (by omega : k ≤ n + 1)]
          unfold walkIndex
          omega
        have hright : ((k + 1 : ℕ) : ℤ) - (n - k : ℕ) = walkIndex n k + 1 := by
          rw [Int.ofNat_sub hkn]
          unfold walkIndex
          omega
        rw [hleft, hright, T_add_one]
        ring
      _ = 2 * X * fullSum n := by
        unfold fullSum
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        ring
      _ = (2 * X : ℝ[X]) ^ (n + 1) := by rw [ih, pow_succ']

private theorem normalized_fullSum (n : ℕ) :
    C (((2 : ℝ) ^ n)⁻¹) * fullSum n = (X : ℝ[X]) ^ n := by
  rw [fullSum_eq, mul_pow]
  have hC : (2 : ℝ[X]) ^ n = C ((2 : ℝ) ^ n) := by
    rw [map_pow, map_ofNat]
  rw [hC, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (by positivity : (2 : ℝ)^n ≠ 0),
    C_1, one_mul]

theorem approximation_eq_pow_of_le {n d : ℕ} (h : n ≤ d) :
    approximation n d = (X : ℝ[X]) ^ n := by
  have hr : retained n d = range (n + 1) := by
    unfold retained
    apply filter_eq_self.mpr
    intro k hk
    rw [mem_range] at hk
    have hidx : -(n : ℤ) ≤ walkIndex n k ∧ walkIndex n k ≤ (n : ℤ) := by
      unfold walkIndex
      omega
    have : (walkIndex n k).natAbs ≤ n := by omega
    exact this.trans h
  rw [approximation, hr]
  exact normalized_fullSum n

@[simp] theorem approximation_zero (d : ℕ) : approximation 0 d = 1 := by
  simpa using (approximation_eq_pow_of_le (Nat.zero_le d))

theorem approximation_degree_le (n d : ℕ) :
    (approximation n d).natDegree ≤ d := by
  unfold approximation
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine natDegree_mul_le.trans ?_
  have hcast : ((n.choose k : ℝ[X])).natDegree = 0 := by simp
  rw [hcast, zero_add, natDegree_T]
  exact (mem_filter.mp hk).2

private theorem approximation_sub_pow (n d : ℕ) :
    (X : ℝ[X]) ^ n - approximation n d =
      C (((2 : ℝ) ^ n)⁻¹) *
        ∑ k ∈ discarded n d, (n.choose k : ℝ[X]) * T ℝ (walkIndex n k) := by
  rw [← normalized_fullSum n, approximation, ← mul_sub]
  have hs := sum_filter_add_sum_filter_not (range (n+1))
    (fun k => (walkIndex n k).natAbs ≤ d)
    (fun k => (n.choose k : ℝ[X]) * T ℝ (walkIndex n k))
  have he : fullSum n =
      (∑ k ∈ retained n d, (n.choose k : ℝ[X]) * T ℝ (walkIndex n k)) +
      (∑ k ∈ discarded n d, (n.choose k : ℝ[X]) * T ℝ (walkIndex n k)) := by
    simpa only [fullSum, retained, discarded, not_le] using hs.symm
  rw [he, add_sub_cancel_left]

theorem approximation_error_le_mass (n d : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(approximation n d).eval x - x ^ n| ≤ discardedMass n d := by
  have he := congrArg (fun p : ℝ[X] => p.eval x) (approximation_sub_pow n d)
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_finsetSum,
    eval_natCast] at he
  rw [abs_sub_comm, he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ)^n)⁻¹)]
  unfold discardedMass
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_eval_T_real_le_one _ hx)

theorem approximation_error_at_one (n d : ℕ) :
    |(approximation n d).eval 1 - 1| = discardedMass n d := by
  have he := congrArg (fun p : ℝ[X] => p.eval 1) (approximation_sub_pow n d)
  simp only [eval_sub, eval_pow, eval_X, one_pow, eval_mul, eval_C,
    eval_finsetSum, eval_natCast, T_eval_one, mul_one] at he
  rw [abs_sub_comm, he]
  exact abs_of_nonneg (discardedMass_nonneg n d)

private theorem binomial_mgf (n : ℕ) (a : ℝ) :
    (∑ k ∈ range (n + 1), (n.choose k : ℝ) * Real.exp (a * (walkIndex n k : ℝ))) =
      (2 * Real.cosh a) ^ n := by
  rw [Real.cosh_eq]
  have he : 2 * ((Real.exp a + Real.exp (-a))/2) =
      Real.exp a + Real.exp (-a) := by ring
  rw [he, add_pow]
  refine sum_congr rfl fun k hk => ?_
  have hn : k ≤ n := by rw [mem_range] at hk; omega
  have hidx : a * (walkIndex n k : ℝ) =
      (k : ℝ) * a + ((n - k : ℕ) : ℝ) * (-a) := by
    unfold walkIndex
    push_cast [Nat.cast_sub hn]
    ring
  rw [hidx, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  ring

private theorem binomial_tail_le (n : ℕ) (a b : ℝ) (S : Finset ℕ)
    (hS : S ⊆ range (n + 1))
    (hb : ∀ k ∈ S, b ≤ a * (walkIndex n k : ℝ)) :
    (∑ k ∈ S, (n.choose k : ℝ)) ≤ (2 : ℝ)^n * Real.exp ((n:ℝ)*a^2/2-b) := by
  have hsum : Real.exp b * ∑ k ∈ S, (n.choose k : ℝ) ≤
      (2 * Real.cosh a)^n := by
    rw [mul_sum, ← binomial_mgf]
    calc
      _ ≤ ∑ k ∈ S, (n.choose k : ℝ) * Real.exp (a * (walkIndex n k : ℝ)) := by
        refine sum_le_sum fun k hk => ?_
        rw [mul_comm (Real.exp b)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb k hk)) (Nat.cast_nonneg _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun k _ _ => by positivity)
  have hpow : (2 * Real.cosh a)^n ≤
      (2 : ℝ)^n * Real.exp ((n:ℝ)*a^2/2) := by
    calc
      _ ≤ (2 * Real.exp (a^2/2))^n := by
        gcongr
        exact Real.cosh_le_exp_half_sq a
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have h := hsum.trans hpow
  rw [mul_comm (Real.exp b)] at h
  have hh := (le_div_iff₀ (Real.exp_pos b)).2 h
  rw [mul_div_assoc, ← Real.exp_sub] at hh
  exact hh

/-- The two-sided binomial tail, including the strict integer cutoff. -/
theorem discardedMass_le (n d : ℕ) (hn : 0 < n) :
    discardedMass n d ≤ 2 * Real.exp (-((d:ℝ)+1)^2/(2*n)) := by
  classical
  let a : ℝ := ((d:ℝ)+1)/(n:ℝ)
  let b : ℝ := ((d:ℝ)+1)^2/(n:ℝ)
  let U := (range (n+1)).filter (fun k => ((d:ℤ)+1) ≤ walkIndex n k)
  let V := (range (n+1)).filter (fun k => walkIndex n k ≤ -((d:ℤ)+1))
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hU : ∀ k ∈ U, b ≤ a * (walkIndex n k : ℝ) := by
    intro k hk
    have hki : ((d:ℤ)+1) ≤ walkIndex n k := (mem_filter.mp hk).2
    have hkr : (d:ℝ)+1 ≤ (walkIndex n k : ℝ) := by exact_mod_cast hki
    have he : b = a * ((d:ℝ)+1) := by dsimp [a,b]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hkr ha
  have hV : ∀ k ∈ V, b ≤ -a * (walkIndex n k : ℝ) := by
    intro k hk
    have hki : walkIndex n k ≤ -((d:ℤ)+1) := (mem_filter.mp hk).2
    have hkr : (walkIndex n k : ℝ) ≤ -((d:ℝ)+1) := by exact_mod_cast hki
    have he : b = a * ((d:ℝ)+1) := by dsimp [a,b]; ring
    rw [he, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  have hexp : (n:ℝ)*a^2/2-b = -((d:ℝ)+1)^2/(2*n) := by
    dsimp [a,b]
    field_simp
    ring
  have hexp' : (n:ℝ)*(-a)^2/2-b = -((d:ℝ)+1)^2/(2*n) := by
    rw [neg_sq, hexp]
  have hu := binomial_tail_le n a b U (filter_subset _ _) hU
  have hv := binomial_tail_le n (-a) b V (filter_subset _ _) hV
  rw [hexp] at hu
  rw [hexp'] at hv
  have hsub : discarded n d ⊆ U ∪ V := by
    intro k hk
    have hk' := mem_filter.mp hk
    rw [mem_union]
    have hdis : (d:ℤ)+1 ≤ walkIndex n k ∨ walkIndex n k ≤ -((d:ℤ)+1) := by
      omega
    exact hdis.imp (fun h => mem_filter.mpr ⟨hk'.1,h⟩)
      (fun h => mem_filter.mpr ⟨hk'.1,h⟩)
  have hUV : Disjoint U V := by
    refine disjoint_left.mpr fun k hk hl => ?_
    have := (mem_filter.mp hk).2
    have := (mem_filter.mp hl).2
    omega
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => Nat.cast_nonneg (n.choose k) : ∀ k ∈ U ∪ V, k ∉ discarded n d → 0 ≤ (n.choose k : ℝ))
  rw [sum_union hUV] at hsum
  unfold discardedMass
  calc
    _ ≤ ((2:ℝ)^n)⁻¹ * ((∑ k ∈ U, (n.choose k : ℝ)) + ∑ k ∈ V, (n.choose k : ℝ)) := by gcongr
    _ ≤ ((2:ℝ)^n)⁻¹ *
        ((2:ℝ)^n * Real.exp (-((d:ℝ)+1)^2/(2*n)) +
          (2:ℝ)^n * Real.exp (-((d:ℝ)+1)^2/(2*n))) := by gcongr
    _ = _ := by field_simp; ring

theorem approximation_error_le (n d : ℕ) (hn : 0 < n) {x : ℝ} (hx : |x| ≤ 1) :
    |(approximation n d).eval x - x^n| ≤ 2 * Real.exp (-((d:ℝ)+1)^2/(2*n)) :=
  (approximation_error_le_mass n d hx).trans (discardedMass_le n d hn)

end TruthMines.Core.Analysis.ChebyshevPower
