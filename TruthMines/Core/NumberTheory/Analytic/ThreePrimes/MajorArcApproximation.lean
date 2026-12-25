module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.Vinogradov
public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.RamanujanSum
public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.SingularIntegral

/-!
# The exponential sum over primes near a rational point

Let `S(α) = ∑_{n ≤ N} Λ(n) e(α n)` and `T(β) = ∑_{n ≤ N} e(β n)`. Suppose that the primes up to `N`
are distributed over the reduced classes modulo `q`, and modulo `1`, with error at most `E`. Then
for `a` coprime to `q`
`S(a / q + β) = μ(q) / φ(q) T(β) + O(q E (1 + |β| N))`
(`norm_primeExpSum_sub_le`). The error term `E` is a hypothesis here, so the estimate can be used
with any form of the prime number theorem in arithmetic progressions.

## References

* H. Davenport, *Multiplicative Number Theory*, §26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, Lemma 3.1.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped FourierTransform ArithmeticFunction.Moebius

namespace TruthMines.Core.NumberTheory.Analytic

/-- Ramanujan's sum as a sum over the reduced residues modulo `q`. -/
theorem sum_coprime_fourierChar_eq_ramanujanSum {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ b ∈ range q with b.Coprime q, (𝐞 (b * n / q) : ℂ) = ramanujanSum q n := by
  have h1 : ∀ b : ℕ, (𝐞 (b * n / q) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (b / q)) ^ n := fun b ↦ by
    rw [Real.fourierChar_apply, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [ramanujanSum]
  refine sum_bij (fun b _ ↦ Complex.exp (2 * Real.pi * Complex.I * (b / q))) ?_ ?_ ?_
    fun b _ ↦ h1 b
  · intro b hb
    rw [mem_filter] at hb
    exact (mem_primitiveRoots hq).2 (Complex.isPrimitiveRoot_exp_of_coprime b q hq.ne' hb.2)
  · intro b hb c hc hbc
    rw [mem_filter, mem_range] at hb hc
    have hη := Complex.isPrimitiveRoot_exp q hq.ne'
    refine hη.pow_inj hb.1 hc.1 ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    convert hbc using 2 <;> ring
  · intro z hz
    obtain ⟨b, hbq, hb, rfl⟩ :=
      (Complex.isPrimitiveRoot_iff z q hq.ne').1 ((mem_primitiveRoots hq).1 hz)
    exact ⟨b, mem_filter.2 ⟨mem_range.2 hbq, hb⟩, rfl⟩

/-- The standard Fourier character is Lipschitz on the real line. -/
theorem norm_fourierChar_sub_le (u v : ℝ) :
    ‖(𝐞 u : ℂ) - 𝐞 v‖ ≤ 2 * Real.pi * |u - v| := by
  have he : (𝐞 u : ℂ) - 𝐞 v = 𝐞 v * ((𝐞 (u - v) : ℂ) - 1) := by
    rw [mul_sub, mul_one, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 3
    ring
  have h : (𝐞 (u - v) : ℂ) = Complex.exp (Complex.I * (2 * Real.pi * (u - v) : ℝ)) := by
    rw [Real.fourierChar_apply, mul_comm]
  rw [he, norm_mul, Circle.norm_coe, one_mul, h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- Partial summation against a monotone phase: a bound on the partial sums
of c controls the twisted sum by the total variation of the phase. -/
theorem norm_sum_mul_fourierChar_monotone_le {c : ℕ → ℂ} {N : ℕ} {K : ℝ}
    (hc : ∀ M ≤ N, ‖∑ n ∈ Ioc 0 M, c n‖ ≤ K) (β : ℝ)
    (f : ℕ → ℝ) (hf : Monotone f) :
    ‖∑ n ∈ Ioc 0 N, c n * (𝐞 (β * f n) : ℂ)‖ ≤
      K * (1 + 2 * Real.pi * |β| * (f N - f 0)) := by
  have h1 : ∀ M : ℕ, ∑ n ∈ Ioc 0 M, c n * (𝐞 (β * f n) : ℂ) =
      (∑ n ∈ Ioc 0 M, c n) * (𝐞 (β * f M) : ℂ) -
        ∑ m ∈ range M, (∑ n ∈ Ioc 0 m, c n) *
          ((𝐞 (β * f (m + 1)) : ℂ) - 𝐞 (β * f m)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le M), sum_insert (by simp),
        sum_insert (by simp), sum_range_succ, ih]
      ring
  have h2 (m : ℕ) : ‖(𝐞 (β * f (m + 1)) : ℂ) - 𝐞 (β * f m)‖ ≤
      2 * Real.pi * |β| * (f (m + 1) - f m) := by
    refine (norm_fourierChar_sub_le _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _)))]
    ring
  have hK : 0 ≤ K := (norm_nonneg _).trans (hc 0 (Nat.zero_le N))
  rw [h1]
  calc
    _ ≤ K + ∑ m ∈ range N, K * (2 * Real.pi * |β| * (f (m + 1) - f m)) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_sum_le_of_le _ fun m hm ↦ ?_))
      · rw [norm_mul, Circle.norm_coe, mul_one]
        exact hc N le_rfl
      · rw [norm_mul]
        exact mul_le_mul (hc m (mem_range.1 hm).le) (h2 m) (norm_nonneg _) hK
    _ = _ := by
      simp_rw [← mul_assoc]
      rw [← mul_sum, sum_range_sub]
      ring

/-- Partial summation against the linear character, preserving the existing
interface as the linear instance of monotone-phase partial summation. -/
theorem norm_sum_mul_fourierChar_le {c : ℕ → ℂ} {N : ℕ} {K : ℝ}
    (hc : ∀ M ≤ N, ‖∑ n ∈ Ioc 0 M, c n‖ ≤ K) (β : ℝ) :
    ‖∑ n ∈ Ioc 0 N, c n * (𝐞 (β * n) : ℂ)‖ ≤ K * (1 + 2 * Real.pi * |β| * N) := by
  simpa using norm_sum_mul_fourierChar_monotone_le hc β (fun n ↦ (n : ℝ))
    (fun a b h ↦ show (a : ℝ) ≤ b from by exact_mod_cast h)

private theorem residueClass_natCast (q b n : ℕ) :
    vonMangoldt.residueClass (b : ZMod q) n = if n ≡ b [MOD q] then Λ n else 0 := by
  simp only [vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
    ZMod.natCast_eq_natCast_iff]

/-- The terms of `S` coprime to `q`, sorted by residue class. -/
private theorem sum_residueClass_mul {q : ℕ} (hq : 0 < q) (n : ℕ) (g : ℕ → ℂ)
    (hg : ∀ b, n ≡ b [MOD q] → g n = g b) :
    ∑ b ∈ range q with b.Coprime q, (vonMangoldt.residueClass (b : ZMod q) n : ℂ) * g b =
      if n.Coprime q then (Λ n : ℂ) * g n else 0 := by
  have hmod : n ≡ n % q [MOD q] := (Nat.mod_modEq n q).symm
  have hcop : (n % q).Coprime q ↔ n.Coprime q := by
    rw [Nat.Coprime, Nat.Coprime, (hmod.gcd_eq).symm]
  split_ifs with h
  · rw [sum_eq_single_of_mem (n % q)
      (mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hq), hcop.2 h⟩)]
    · rw [residueClass_natCast, ite_eq_left hmod, hg _ hmod]
    · intro b hb hne
      rw [mem_filter, mem_range] at hb
      rw [residueClass_natCast, ite_eq_right, Complex.ofReal_zero, zero_mul]
      intro hnb
      exact hne (((Nat.mod_eq_of_lt hb.1).symm.trans hnb.symm))
  · refine sum_eq_zero fun b hb ↦ ?_
    rw [mem_filter] at hb
    rw [residueClass_natCast, ite_eq_right, Complex.ofReal_zero, zero_mul]
    intro hnb
    refine h ?_
    rw [Nat.Coprime, hnb.gcd_eq]
    exact hb.2

/-- **The exponential sum over primes near `a / q`.** If the error term for primes up to `M ≤ N` in
the reduced classes modulo `q`, and for all primes up to `N`, is at most `E`, then
`S(a / q + β)` is `μ(q) / φ(q) ∑_{n ≤ N} e(β n)` up to `E (φ(q) (1 + 2 π |β| N) + φ(q) + 1)`. -/
theorem norm_primeExpSum_sub_le {N q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {E : ℝ}
    (hE : ∀ b : ℕ, b.Coprime q → ∀ M ≤ N,
      |∑ n ∈ Ioc 0 M, vonMangoldt.residueClass (b : ZMod q) n - M / q.totient| ≤ E)
    (hE1 : |∑ n ∈ Ioc 0 N, Λ n - N| ≤ E) (β : ℝ) :
    ‖primeExpSum N (a / q + β) - μ q / q.totient * linearExpSum N β‖ ≤
      E * (q.totient * (1 + 2 * Real.pi * |β| * N) + (q.totient + 1)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  set R := (range q).filter fun b ↦ b.Coprime q with hR
  have hRcard : (#R : ℝ) = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    norm_cast
    refine congrArg card (filter_congr fun b _ ↦ ?_)
    exact Nat.coprime_comm
  have hmod : ∀ n b : ℕ, n ≡ b [MOD q] → (𝐞 (a * n / q) : ℂ) = 𝐞 (a * b / q) := by
    intro n b hnb
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 hnb.symm)
    have h1 : (a * n / q : ℝ) = a * b / q + ((a * k : ℤ) : ℝ) := by
      have h2 : (n : ℝ) - b = q * k := by exact_mod_cast hk
      rw [show (n : ℝ) = b + q * k by linarith]
      push_cast
      field_simp
    rw [h1, fourierChar_add_intCast]
  -- the terms sharing a factor with `q`
  have hnc : ∑ n ∈ Ioc 0 N, (if n.Coprime q then 0 else Λ n) ≤ E * (q.totient + 1) := by
    have h1 : ∀ n, (if n.Coprime q then 0 else Λ n) =
        Λ n - ∑ b ∈ R, vonMangoldt.residueClass (b : ZMod q) n := by
      intro n
      have h2 := sum_residueClass_mul hq n (fun _ ↦ 1) fun _ _ ↦ rfl
      simp only [mul_one] at h2
      have h3 : ∑ b ∈ R, vonMangoldt.residueClass (b : ZMod q) n =
          if n.Coprime q then Λ n else 0 := by
        have h4 : ((∑ b ∈ R, vonMangoldt.residueClass (b : ZMod q) n : ℝ) : ℂ) =
            ((if n.Coprime q then Λ n else 0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum, h2]
          split_ifs <;> simp
        exact_mod_cast h4
      rw [h3]
      split_ifs <;> ring
    simp only [h1]
    rw [sum_sub_distrib, sum_comm]
    have h2 : (N : ℝ) - q.totient * E ≤
        ∑ b ∈ R, ∑ n ∈ Ioc 0 N, vonMangoldt.residueClass (b : ZMod q) n := by
      calc (N : ℝ) - q.totient * E = ∑ _b ∈ R, ((N : ℝ) / q.totient - E) := by
            rw [sum_const, nsmul_eq_mul, hRcard]
            field_simp
        _ ≤ _ := sum_le_sum fun b hb ↦ by
            linarith [(abs_le.1 (hE b (mem_filter.1 hb).2 N le_rfl)).1]
    linarith [(abs_le.1 hE1).2]
  -- the main identity
  have hsplit : primeExpSum N (a / q + β) - μ q / q.totient * linearExpSum N β =
      ∑ b ∈ R, (𝐞 (a * b / q) : ℂ) *
        (∑ n ∈ Ioc 0 N, ((vonMangoldt.residueClass (b : ZMod q) n - 1 / q.totient : ℝ) : ℂ) *
          (𝐞 (β * n) : ℂ)) +
      ∑ n ∈ Ioc 0 N, ((if n.Coprime q then 0 else Λ n : ℝ) : ℂ) *
        ((𝐞 (a * n / q) : ℂ) * (𝐞 (β * n) : ℂ)) := by
    have h1 : (μ q : ℂ) = ∑ b ∈ R, (𝐞 (a * b / q) : ℂ) := by
      rw [← ramanujanSum_of_coprime ha, ← sum_coprime_fourierChar_eq_ramanujanSum hq]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_comm (a : ℝ)]
    have h2 : primeExpSum N (a / q + β) =
        ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * ((𝐞 (a * n / q) : ℂ) * (𝐞 (β * n) : ℂ)) := by
      refine sum_congr rfl fun n _ ↦ ?_
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      congr 3
      ring
    have h3 : ∀ n, (Λ n : ℂ) * ((𝐞 (a * n / q) : ℂ) * (𝐞 (β * n) : ℂ)) =
        (∑ b ∈ R, (vonMangoldt.residueClass (b : ZMod q) n : ℂ) * (𝐞 (a * b / q) : ℂ)) *
          (𝐞 (β * n) : ℂ) + ((if n.Coprime q then 0 else Λ n : ℝ) : ℂ) *
            ((𝐞 (a * n / q) : ℂ) * (𝐞 (β * n) : ℂ)) := by
      intro n
      rw [sum_residueClass_mul hq n (fun b ↦ (𝐞 (a * b / q) : ℂ)) (hmod n)]
      split_ifs
      · push_cast
        ring
      · ring
    rw [h2, sum_congr rfl fun n _ ↦ h3 n, sum_add_distrib, add_sub_right_comm, h1]
    congr 1
    simp only [linearExpSum, sum_mul, mul_sum, sum_div]
    rw [sum_comm, sum_comm (s := Ioc 0 N) (t := R), ← sum_sub_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ _b ∈ R, E * (1 + 2 * Real.pi * |β| * N) := by
          refine norm_sum_le_of_le _ fun b hb ↦ ?_
          rw [norm_mul, Circle.norm_coe, one_mul]
          refine norm_sum_mul_fourierChar_le (fun M hM ↦ ?_) β
          have h1 := hE b (mem_filter.1 hb).2 M hM
          rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sum_sub_distrib]
          refine le_of_eq_of_le ?_ h1
          simp [div_eq_mul_inv]
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, hRcard]
          ring
  · refine le_trans (norm_sum_le_of_le _ fun n _ ↦ ?_) hnc
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg]
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg

end TruthMines.Core.NumberTheory.Analytic
