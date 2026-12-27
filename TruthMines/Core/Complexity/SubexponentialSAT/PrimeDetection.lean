module

public import TruthMines.Core.Complexity.SubexponentialSAT.FiniteResidueCount
public import TruthMines.Core.NumberTheory.ExplicitPrimeBounds.ChebyshevEffective
public import Mathlib.Data.Nat.GCD.BigOperators

/-! Distinct small prime moduli detect a nonzero integer scaled count.
The interval length is linear in the number of variables for each
fixed sparsity/width/table-denominator parameter. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds

/-- The available prime moduli, all greater than the interpolation
node bound. -/
def primeModuli (Q B : ℕ) : Finset ℕ :=
  (Icc 1 B).filter (fun p => Nat.Prime p ∧ Q < p)

private theorem primes_prod_dvd (s : Finset ℕ) (m : ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
      rw [prod_insert hp]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · exact Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes (hs p (mem_insert_self ..))
            (hs q (mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
      · exact hd p (mem_insert_self ..)
      · exact ih (fun q hq => hs q (mem_insert_of_mem hq))
          (fun q hq => hd q (mem_insert_of_mem hq))

private theorem primeModuli_log_prod (Q B : ℕ) (hQB : Q ≤ B) :
    Real.log ((∏ p ∈ primeModuli Q B, p : ℕ) : ℝ) =
      Chebyshev.theta B - Chebyshev.theta Q := by
  rw [Nat.cast_prod, Real.log_prod]
  · simpa [primeModuli] using sum_primes_Ioc_eq_theta_sub
      (a := (Q : ℝ)) (b := (B : ℝ)) (by positivity) (by exact_mod_cast hQB)
  · intro p hp
    exact_mod_cast (mem_filter.mp hp).2.1.ne_zero

/-- Moduli of polynomial (indeed linear) magnitude have a product
strictly exceeding the maximal scaled Boolean count. -/
theorem exists_linear_primeModuli_bound (Q D k : ℕ) (hD : 0 < D) :
    ∃ C : ℕ, 0 < C ∧ Q ≤ C ∧ ∀ n : ℕ,
      D ^ (k * n) * 2 ^ n < ∏ p ∈ primeModuli Q (C * (n + 1)), p := by
  obtain ⟨C, hC⟩ := exists_nat_gt
    (15500 + (Q : ℝ) + 2 * ((k : ℝ) * D + 1 + |Chebyshev.theta Q|) + 1)
  have hCpos : 0 < C := by
    have hc0 : 0 ≤ (k : ℝ) * D := by positivity
    have : (0 : ℝ) < C := by linarith [abs_nonneg (Chebyshev.theta Q)]
    exact_mod_cast this
  have hC15500 : (15500 : ℝ) ≤ C := by
    have : 0 ≤ (k : ℝ) * D := by positivity
    linarith [abs_nonneg (Chebyshev.theta Q)]
  have hQC : Q ≤ C := by
    have : 0 ≤ (k : ℝ) * D := by positivity
    have : (Q : ℝ) ≤ C := by linarith [abs_nonneg (Chebyshev.theta Q)]
    exact_mod_cast this
  refine ⟨C, hCpos, hQC, fun n => ?_⟩
  let B := C * (n + 1)
  have hCB : C ≤ B := Nat.le_mul_of_pos_right C (by omega)
  have hB : (15500 : ℝ) ≤ B := hC15500.trans (by exact_mod_cast hCB)
  have hQ : Q ≤ B := hQC.trans hCB
  have hhalf : (B : ℝ) / 2 ≤ Chebyshev.theta B := by
    have hh := (chebyshev_theta_error_bounds hB).1 (B : ℝ) (by linarith) le_rfl
    have hc := mul_le_mul_of_nonneg_right chebyshevConst_ge (show 0 ≤ (B : ℝ) by positivity)
    linarith
  have hBformula : (B : ℝ) = (C : ℝ) * ((n : ℝ) + 1) := by simp [B]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlogD : Real.log D ≤ (D : ℝ) := by linarith [Real.log_le_sub_one_of_pos hDpos]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmain : ((k : ℝ) * n) * Real.log D + (n : ℝ) * Real.log 2 <
      Chebyshev.theta B - Chebyshev.theta Q := by
    have h1 := mul_le_mul_of_nonneg_left hlogD (show 0 ≤ (k : ℝ) * n by positivity)
    have h2 := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (n : ℝ) by positivity)
    have h3 : (k : ℝ) * D + 1 + |Chebyshev.theta Q| < (C : ℝ) / 2 := by linarith
    have h4 := mul_lt_mul_of_pos_right h3 (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    have h5 := mul_nonneg (abs_nonneg (Chebyshev.theta Q)) (show 0 ≤ (n : ℝ) by positivity)
    have h6 : 0 ≤ (k : ℝ) * D := by positivity
    have hhalf' : (C : ℝ) * ((n : ℝ) + 1) / 2 ≤ Chebyshev.theta B := by
      rw [← hBformula]
      exact hhalf
    nlinarith [le_abs_self (Chebyshev.theta Q)]
  have hp : 0 < ∏ p ∈ primeModuli Q B, p := Finset.prod_pos fun p hp =>
    (mem_filter.mp hp).2.1.pos
  have hx : (0 : ℝ) < ((D ^ (k * n) * 2 ^ n : ℕ) : ℝ) := by positivity
  have hy : (0 : ℝ) < ((∏ p ∈ primeModuli Q B, p : ℕ) : ℝ) := by exact_mod_cast hp
  have hlog : Real.log ((D ^ (k * n) * 2 ^ n : ℕ) : ℝ) <
      Real.log ((∏ p ∈ primeModuli Q B, p : ℕ) : ℝ) := by
    rw [primeModuli_log_prod Q B hQ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    exact hmain
  exact_mod_cast (Real.log_lt_log_iff hx hy).mp hlog

/-- Zero testing by all small primes is exact. No CRT reconstruction of
the exponentially large integer is required. -/
theorem scaledCount_zero_iff (Q D k : ℕ) (hD : 0 < D) :
    ∃ C : ℕ, 0 < C ∧ Q ≤ C ∧ ∀ (n M c : ℕ), M ≤ k*n → c ≤ 2^n →
      ((∀ p ∈ primeModuli Q (C*(n+1)), p ∣ D^M*c) ↔ c = 0) := by
  obtain ⟨C, hC, hQC, hprod⟩ := exists_linear_primeModuli_bound Q D k hD
  refine ⟨C, hC, hQC, fun n M c hM hc => ?_⟩
  constructor
  · intro h
    by_contra hn
    have hp := primes_prod_dvd (primeModuli Q (C*(n+1))) (D^M*c)
      (fun p hp => (mem_filter.mp hp).2.1) h
    have hpos : 0 < D^M*c := by positivity
    have hle := Nat.le_of_dvd hpos hp
    have hpow : D^M ≤ D^(k*n) := Nat.pow_le_pow_right (by omega) hM
    exact (not_lt_of_ge (hle.trans (Nat.mul_le_mul hpow hc))) (hprod n)
  · rintro rfl p hp
    simp

section

variable {α : Type} [Fintype α] [LinearOrder α]

/-- The direct prime-field interpolation decides the original count.
The linear prime-search constant depends only on the fixed parameters,
not on the input formula, incidence placement, or interpolation length. -/
theorem exists_modular_zero_test (Q R k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ Q ≤ C ∧
      ∀ (V E I : Type) [Fintype V] [Fintype E] [Fintype I],
      ∀ (B : ℕ) (F : ClauseIncidenceSystem V E I)
      (L : IncidenceLayout F.variableOf F.clauseOf Q B α) (J : ℕ),
      Fintype.card I ≤ k * Fintype.card V →
      0 < J → Fintype.card I * (2 * R) < Q * J →
      ((∀ p : ℕ, ∀ hp : p ∈ primeModuli Q (C * (Fintype.card V + 1)),
        letI : Fact p.Prime := ⟨(mem_filter.mp hp).2.1⟩
        finiteResidueCount F L p R J = 0) ↔ countAssignments F = 0) := by
  classical
  let D := localScale (α := α) (Q := Q) R
  obtain ⟨C, hC, hQC, hz⟩ := scaledCount_zero_iff Q D k (localScale_pos R)
  refine ⟨C, hC, hQC, ?_⟩
  intro V E I _ _ _ B F L J hM hJ hdeg
  have hc : countAssignments F ≤ 2 ^ Fintype.card V := by
    unfold countAssignments
    exact (card_filter_le _ _).trans_eq (by simp)
  rw [← hz (Fintype.card V) (Fintype.card I) (countAssignments F) hM hc]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  let _ : Fact p.Prime := ⟨(mem_filter.mp hp).2.1⟩
  have hQp : Q ≤ p := (mem_filter.mp hp).2.2.le
  rw [finiteResidueCount_eq F L hQp R J hJ hdeg, ← Nat.cast_pow, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]

end

end TruthMines.Core.Complexity.SubexponentialSAT

