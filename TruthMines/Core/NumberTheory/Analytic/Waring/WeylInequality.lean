module

public import TruthMines.Core.NumberTheory.Analytic.Waring.WeylDifferencing
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.ReciprocalSums
public import TruthMines.Core.NumberTheory.Sieve.DivisorSubpower

/-!
# Weyl's inequality for arbitrary real polynomial phases

This module combines repeated differencing of actual polynomial phase
sums, the divisor subpower bound and the reciprocal-sum estimate on the
unit additive circle. The leading coefficient enters through its rational
approximation; no restrictions are placed on lower coefficients.

Reference: H. Davenport, *Analytic Methods for Diophantine Equations and
Diophantine Inequalities*, Chapter 3, Lemma 3.1.
-/

@[expose] public section

open Finset Polynomial Complex
open scoped FourierTransform

namespace TruthMines.Core.NumberTheory.Analytic

private theorem norm_linear_polynomialPhaseSum_le {p : ℝ[X]} (hp : p.natDegree ≤ 1)
    {L N : ℕ} (hL : L ≤ N) :
    ‖polynomialPhaseSum p L‖ ≤ recipBound N (p.coeff 1) := by
  have he (x : ℝ) : p.eval x = p.coeff 1 * x + p.coeff 0 := by
    have h := congrArg (fun f : ℝ[X] ↦ f.eval x) (eq_X_add_C_of_natDegree_le_one hp)
    simpa only [eval_add, eval_mul, eval_C, eval_X] using h
  have hsum : polynomialPhaseSum p L =
      (𝐞 (p.coeff 0) : ℂ) * ∑ n ∈ range L, (𝐞 (p.coeff 1 * ((n : ℝ) + 1)) : ℂ) := by
    unfold polynomialPhaseSum
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [he, add_comm, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hshift : (∑ n ∈ range L, (𝐞 (p.coeff 1 * ((n : ℝ) + 1)) : ℂ)) =
      ∑ n ∈ Ioc 0 L, (𝐞 (p.coeff 1 * n) : ℂ) := by
    have hcast (n : ℕ) : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    simp_rw [hcast]
    rw [range_eq_Ico, sum_Ico_add' (fun n : ℕ ↦ (𝐞 (p.coeff 1 * n) : ℂ)) 0 L 1]
    apply sum_congr
    · ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    · intro n _
      rfl
  rw [hsum, norm_mul, Circle.norm_coe, one_mul, hshift]
  exact (norm_sum_fourierChar_le (p.coeff 1) 0 L).trans
    (recipBound_mono (by positivity) (by exact_mod_cast (show L - 0 ≤ N by omega)) _)

/-- The integer multiplier occurring in the last linear phase. -/
def weylShiftProduct {r N : ℕ} (c : ℕ) (h : Fin r → Fin N) : ℕ :=
  c * ∏ i, ((h i).val + 1)

private theorem weylShiftProduct_mem_Ioc {r N c : ℕ} (hc : 0 < c) (h : Fin r → Fin N) :
    weylShiftProduct c h ∈ Ioc 0 (c * N ^ r) := by
  rw [mem_Ioc]
  unfold weylShiftProduct
  refine ⟨mul_pos hc (Finset.prod_pos (fun _ _ ↦ by omega)), ?_⟩
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _i : Fin r, N := Finset.prod_le_prod (fun i _ ↦ Nat.succ_le_of_lt (h i).isLt)
    _ = _ := by simp

/-- Positive-shift tuples whose coordinates all divide a fixed positive integer
inject into a product of its native divisor finset. -/
theorem card_positiveShiftTuples_le {r N m : ℕ} (S : Finset (Fin r → Fin N)) (hm : 0 < m)
    (hdiv : ∀ h ∈ S, ∀ i, (h i).val + 1 ∣ m) :
    S.card ≤ m.divisors.card ^ r := by
  classical
  calc
    _ ≤ (Fintype.piFinset (fun _ : Fin r ↦ m.divisors)).card := by
      refine card_le_card_of_injOn (fun h i ↦ (h i).val + 1) ?_ ?_
      · intro h hh
        simp only [mem_coe] at hh ⊢
        apply Fintype.mem_piFinset.mpr
        intro i
        exact Nat.mem_divisors.mpr ⟨hdiv h hh i, hm.ne'⟩
      · intro h₁ _ h₂ _ he
        funext i
        apply Fin.ext
        have hh : (h₁ i).val + 1 = (h₂ i).val + 1 := congrFun he i
        exact Nat.add_right_cancel hh
    _ = _ := Fintype.card_piFinset_const _ _

private theorem card_weylShiftProduct_fibre_le {r N c m : ℕ} (hm : 0 < m) :
    ((univ : Finset (Fin r → Fin N)).filter (fun h ↦ weylShiftProduct c h = m)).card ≤
      m.divisors.card ^ r := by
  apply card_positiveShiftTuples_le _ hm
  intro h hh i
  rw [← (mem_filter.mp hh).2, weylShiftProduct]
  exact dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun i ↦ (h i).val + 1) (mem_univ i)) c

/-- Grouping the positive-shift tuples by their product incurs only a
subpower loss, uniformly over every nonnegative weight on that product. -/
theorem weyl_weighted_product_sum_le {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) →
      (∑ h : Fin r → Fin N, f (weylShiftProduct c h)) ≤
        C * (N : ℝ) ^ ε * ∑ m ∈ Ioc 0 (c * N ^ r), f m := by
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc1 : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  let η := ε / (r : ℝ) ^ 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D, hD, hτ⟩ := Sieve.card_divisors_le_rpow hη
  let C := (D * (c : ℝ) ^ η) ^ r
  have hC : 1 ≤ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD
    (Real.one_le_rpow hc1 hη.le))
  refine ⟨C, hC, ?_⟩
  intro N hN f hf
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  let M := Ioc 0 (c * N ^ r)
  have hmaps (h : Fin r → Fin N) (_ : h ∈ univ) : weylShiftProduct c h ∈ M :=
    weylShiftProduct_mem_Ioc hc h
  have hfibre (m : ℕ) (hm : m ∈ M) :
      (((univ : Finset (Fin r → Fin N)).filter (fun h ↦ weylShiftProduct c h = m)).card : ℝ) ≤
        C * (N : ℝ) ^ ε := by
    obtain ⟨hm0, hmhi⟩ := mem_Ioc.mp hm
    have hmm : (m : ℝ) ≤ (c : ℝ) * (N : ℝ) ^ r := by exact_mod_cast hmhi
    have hmPow : (m : ℝ) ^ η ≤ (c : ℝ) ^ η * (N : ℝ) ^ ((r : ℝ) * η) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hmm hη.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (N : ℝ) r,
        ← Real.rpow_mul hN0.le]
    calc
      _ ≤ (m.divisors.card : ℝ) ^ r := by
        exact_mod_cast (card_weylShiftProduct_fibre_le (r := r) (N := N) (c := c) hm0)
      _ ≤ (D * (m : ℝ) ^ η) ^ r := pow_le_pow_left₀ (by positivity) (hτ m hm0) _
      _ ≤ (D * ((c : ℝ) ^ η * (N : ℝ) ^ ((r : ℝ) * η))) ^ r := by
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmPow (by linarith)) _
      _ = _ := by
        rw [← mul_assoc, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((r : ℝ) * η)) r,
          ← Real.rpow_mul hN0.le]
        have he : ((r : ℝ) * η) * r = ε := by unfold η; field_simp
        rw [he]
  calc
    _ = ∑ m ∈ M, ∑ _h ∈ (univ : Finset (Fin r → Fin N)) with weylShiftProduct c _h = m, f m :=
      (sum_fiberwise_of_maps_to' hmaps f).symm
    _ = ∑ m ∈ M, (((univ : Finset (Fin r → Fin N)).filter
        (fun h ↦ weylShiftProduct c h = m)).card : ℝ) * f m := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ M, (C * (N : ℝ) ^ ε) * f m :=
      sum_le_sum (fun m hm ↦ mul_le_mul_of_nonneg_right (hfibre m hm) (hf m))
    _ = _ := by rw [mul_sum]

private theorem norm_weylShiftPhase_le {r N L : ℕ} (hL : L ≤ N)
    (p : ℝ[X]) (hp : p.natDegree ≤ r + 1) (h : Fin r → Fin N) :
    ‖weylShiftPhase p L h‖ ≤
      recipBound N (p.coeff (r + 1) * weylShiftProduct (r + 1).factorial h) := by
  obtain ⟨hdeg, hcoeff⟩ := weylIteratedDiff_degree_coeff
    (fun i ↦ ((h i).val : ℝ) + 1) p 1 (by omega : p.natDegree ≤ 1 + r)
  have he : (weylIteratedDiff (fun i ↦ ((h i).val : ℝ) + 1) p).coeff 1 =
      p.coeff (r + 1) * weylShiftProduct (r + 1).factorial h := by
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, Nat.add_comm 1 r] at hcoeff
    rw [hcoeff, weylShiftProduct, Nat.cast_mul, Nat.cast_prod]
    push_cast
    ring
  unfold weylShiftPhase
  rw [← he]
  exact norm_linear_polynomialPhaseSum_le hdeg ((Nat.sub_le _ _).trans hL)

private theorem weyl_reciprocal_sum_bound {r c N q : ℕ} (hr : 0 < r) (hc : 0 < c)
    (hN : 0 < N) (hq : 0 < q) {a : ℤ} (ha : IsCoprime a (q : ℤ))
    {α : ℝ} (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ m ∈ Ioc 0 (c * N ^ r), recipBound N (α * m)) ≤
      (4 * (c : ℝ) + 2) * (1 + Real.log q) *
        ((N : ℝ) ^ (r + 1) / q + (N : ℝ) ^ r + q) := by
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  let L := 1 + Real.log q
  have hL : 1 ≤ L := by unfold L; linarith [Real.log_natCast_nonneg q]
  have hNr : (N : ℝ) ≤ (N : ℝ) ^ r := by
    simpa using pow_le_pow_right₀ hN1 (show 1 ≤ r by omega)
  have hrec := sum_recipBound_le hq ha hα (Nat.cast_nonneg (α := ℝ) N) 0 (c * N ^ r)
  simp only [add_zero, Nat.cast_mul, Nat.cast_pow] at hrec
  have hc0 : 0 ≤ (c : ℝ) := by positivity
  have h1 : 4 * (c : ℝ) * ((N : ℝ) ^ (r + 1) / q) ≤
      4 * (c : ℝ) * L * ((N : ℝ) ^ (r + 1) / q) := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL) (by positivity)
  have h2 : 2 * (N : ℝ) ≤ 2 * L * (N : ℝ) ^ r := by
    calc
      _ ≤ 2 * (N : ℝ) ^ r := mul_le_mul_of_nonneg_left hNr (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hL) (by positivity)
  calc
    _ ≤ _ := hrec
    _ = 4 * (c : ℝ) * ((N : ℝ) ^ (r + 1) / q) +
        4 * (c : ℝ) * L * (N : ℝ) ^ r + 2 * (N : ℝ) + 2 * L * q := by
      unfold L
      rw [pow_succ]
      field_simp
      ring
    _ ≤ 4 * (c : ℝ) * L * ((N : ℝ) ^ (r + 1) / q) +
        4 * (c : ℝ) * L * (N : ℝ) ^ r + 2 * L * (N : ℝ) ^ r + 2 * L * q :=
      add_le_add (add_le_add (add_le_add h1 le_rfl) h2) le_rfl
    _ ≤ _ := by
      change _ ≤ (4 * (c : ℝ) + 2) * L * _
      have hpos₁ : 0 ≤ 2 * L * ((N : ℝ) ^ (r + 1) / q) := by positivity
      have hpos₂ : 0 ≤ 4 * (c : ℝ) * L * q := by positivity
      linarith only [hpos₁, hpos₂]

private theorem log_q_le_subpower {r N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (hqN : q ≤ N ^ (r + 1)) {η : ℝ} (hη : 0 < η) :
    1 + Real.log q ≤ (1 + ((r : ℝ) + 1) / η) * (N : ℝ) ^ η := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hlogq := Real.log_le_log hq0 (by exact_mod_cast hqN : (q : ℝ) ≤ (N : ℝ) ^ (r + 1))
  rw [Real.log_pow] at hlogq
  push_cast at hlogq
  have hlogN : Real.log N ≤ (N : ℝ) ^ η / η := by
    rw [le_div_iff₀ hη, Real.rpow_def_of_pos hN0]
    linarith [Real.add_one_le_exp (Real.log (N : ℝ) * η)]
  have hpow1 := Real.one_le_rpow hN1 hη.le
  calc
    _ ≤ 1 + ((r : ℝ) + 1) * Real.log N := by linarith
    _ ≤ 1 + ((r : ℝ) + 1) * ((N : ℝ) ^ η / η) := by gcongr
    _ ≤ (N : ℝ) ^ η + ((r : ℝ) + 1) * ((N : ℝ) ^ η / η) := by linarith
    _ = _ := by ring

private theorem weyl_normalized_power_bound (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℝ[X]) (N q : ℕ) (a : ℤ),
      p.natDegree ≤ r + 1 → 0 < N → 0 < q → q ≤ N ^ (r + 1) →
      IsCoprime a (q : ℤ) → |p.coeff (r + 1) - a / q| ≤ 1 / (q : ℝ) ^ 2 →
      (‖polynomialPhaseSum p N‖ / (N : ℝ)) ^ (2 ^ r : ℕ) ≤
        C * (N : ℝ) ^ ε * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ (r + 1)) := by
  obtain ⟨A, hA, hdiff⟩ := weyl_signed_differencing r hr
  let c := (r + 1).factorial
  have hc : 0 < c := Nat.factorial_pos _
  obtain ⟨D, hD, hgroup⟩ := weyl_weighted_product_sum_le (r := r) (c := c) hr hc (ε := ε / 2) (by positivity)
  let K : ℝ := (4 * (c : ℝ) + 2) * (1 + ((r : ℝ) + 1) / (ε / 2))
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨A * (1 + D * K), one_le_mul_of_one_le_of_one_le hA (by linarith [mul_nonneg (by linarith : 0 ≤ D) hK]), ?_⟩
  intro p N q a hp hN hq hqN ha hα
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  let α := p.coeff (r + 1)
  let Q : ℝ := 1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ (r + 1)
  have hQ0 : 0 ≤ Q := by unfold Q; positivity
  have hsum : (∑ h : Fin r → Fin N, (weylShiftPhase p N h).re) ≤
      D * K * (N : ℝ) ^ ε * ((N : ℝ) ^ (r + 1) / q + (N : ℝ) ^ r + q) := by
    have hlog := log_q_le_subpower hN hq hqN (show 0 < ε / 2 by positivity)
    have hrec := weyl_reciprocal_sum_bound (r := r) (c := c) (N := N) (q := q)
      hr hc hN hq (a := a) ha (α := α) hα
    have hg := hgroup N hN (fun m : ℕ ↦ recipBound (N : ℝ) (α * (m : ℝ)))
      (fun m ↦ recipBound_nonneg (Nat.cast_nonneg (α := ℝ) N) (α * (m : ℝ)))
    calc
      _ ≤ ∑ h : Fin r → Fin N, recipBound N (α * weylShiftProduct c h) :=
        sum_le_sum (fun h _ ↦ (re_le_norm _).trans (norm_weylShiftPhase_le le_rfl p hp h))
      _ ≤ D * (N : ℝ) ^ (ε / 2) * ∑ m ∈ Ioc 0 (c * N ^ r), recipBound N (α * m) :=
        hg
      _ ≤ D * (N : ℝ) ^ (ε / 2) * ((4 * (c : ℝ) + 2) * (1 + Real.log q) *
          ((N : ℝ) ^ (r + 1) / q + (N : ℝ) ^ r + q)) :=
        mul_le_mul_of_nonneg_left hrec (by positivity)
      _ ≤ D * (N : ℝ) ^ (ε / 2) * ((4 * (c : ℝ) + 2) *
            ((1 + ((r : ℝ) + 1) / (ε / 2)) * (N : ℝ) ^ (ε / 2)) *
          ((N : ℝ) ^ (r + 1) / q + (N : ℝ) ^ r + q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)) (by positivity)
      _ = _ := by
        unfold K
        rw [show (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) by
          rw [← Real.rpow_add hN0]; congr 1; ring]
        ring
  have hnorm : (∑ h : Fin r → Fin N, (weylShiftPhase p N h).re) / (N : ℝ) ^ (r + 1) ≤
      D * K * (N : ℝ) ^ ε * Q := by
    refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
    unfold Q
    rw [pow_succ]
    field_simp
  have hdiag : 1 / (N : ℝ) ≤ (N : ℝ) ^ ε * Q := by
    have hQ : 1 / (N : ℝ) ≤ Q := by unfold Q; linarith [show 0 ≤ 1 / (q : ℝ) by positivity,
      show 0 ≤ (q : ℝ) / (N : ℝ) ^ (r + 1) by positivity]
    exact hQ.trans (le_mul_of_one_le_left hQ0 (Real.one_le_rpow hN1 hε.le))
  calc
    _ ≤ _ := hdiff N N hN le_rfl p
    _ ≤ A * ((N : ℝ) ^ ε * Q + D * K * (N : ℝ) ^ ε * Q) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiag hnorm) (by linarith)
    _ = _ := by unfold Q; ring

/-- **Weyl's inequality (Davenport, Lemma 3.1).**
For any degree bound k at least two and any positive ε, the full polynomial
exponential sum satisfies the classical rational-approximation bound, with
a constant independent of all coefficients and of N, a, q. -/
theorem weyl_inequality (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ[X]) (N q : ℕ) (a : ℤ),
      p.natDegree ≤ k → 0 < N → 0 < q → IsCoprime a (q : ℤ) →
      |p.coeff k - a / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖polynomialPhaseSum p N‖ ≤ C * (N : ℝ) ^ (1 + ε) *
        (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ k) ^
          (1 / ((2 ^ (k - 1) : ℕ) : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hr : 0 < r := by omega
  obtain ⟨D, hD, hpower⟩ := weyl_normalized_power_bound r hr ε hε
  let E : ℝ := (2 ^ r : ℕ)
  have hE1 : 1 ≤ E := by unfold E; exact_mod_cast (Nat.one_le_pow r 2 (by norm_num))
  have hE0 : 0 < E := by linarith
  let C := D ^ (1 / E)
  have hC : 1 ≤ C := Real.one_le_rpow hD (by positivity)
  refine ⟨C, by linarith, ?_⟩
  intro p N q a hp hN hq ha hα
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let Q : ℝ := 1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ (r + 1)
  have hQ0 : 0 ≤ Q := by unfold Q; positivity
  change _ ≤ C * (N : ℝ) ^ (1 + ε) * Q ^ (1 / E)
  by_cases hqN : q ≤ N ^ (r + 1)
  · have hpow := hpower p N q a hp hN hq hqN ha hα
    have hs0 : 0 ≤ ‖polynomialPhaseSum p N‖ / (N : ℝ) := by positivity
    have hroot := Real.rpow_le_rpow (by positivity :
      0 ≤ (‖polynomialPhaseSum p N‖ / (N : ℝ)) ^ (2 ^ r : ℕ)) hpow (by positivity : 0 ≤ 1 / E)
    have hroot' : ‖polynomialPhaseSum p N‖ / (N : ℝ) ≤ C * (N : ℝ) ^ (ε / E) * Q ^ (1 / E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0] at hroot
      change (‖polynomialPhaseSum p N‖ / (N : ℝ)) ^ (E * (1 / E)) ≤
        (D * (N : ℝ) ^ ε * Q) ^ (1 / E) at hroot
      rw [mul_one_div, div_self hE0.ne', Real.rpow_one, Real.mul_rpow (by positivity) hQ0,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0.le, mul_one_div] at hroot
      exact hroot
    have hε' : ε / E ≤ ε := by rw [div_le_iff₀ hE0]; nlinarith
    have hle := Real.rpow_le_rpow_of_exponent_le hN1 hε'
    calc
      _ ≤ (C * (N : ℝ) ^ (ε / E) * Q ^ (1 / E)) * N := (div_le_iff₀ hN0).mp hroot'
      _ ≤ (C * (N : ℝ) ^ ε * Q ^ (1 / E)) * N := by gcongr
      _ = _ := by
        rw [Real.rpow_add hN0, Real.rpow_one]
        ring
  · have hQ1 : 1 ≤ Q := by
      have hterm : 1 ≤ (q : ℝ) / (N : ℝ) ^ (r + 1) :=
        (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using
          (show (N : ℝ) ^ (r + 1) ≤ q by exact_mod_cast (lt_of_not_ge hqN).le))
      unfold Q
      linarith [show 0 ≤ 1 / (q : ℝ) by positivity, show 0 ≤ 1 / (N : ℝ) by positivity]
    have hNpow : (N : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact (norm_polynomialPhaseSum_le p N).trans (hNpow.trans
      ((le_mul_of_one_le_left (by positivity) hC).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hQ1 (by positivity)))))


end TruthMines.Core.NumberTheory.Analytic
