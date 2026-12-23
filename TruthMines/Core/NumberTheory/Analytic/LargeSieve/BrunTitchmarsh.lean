module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Arithmetic
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms

/-!
# Selberg-strength bounds from the large sieve and the Brun–Titchmarsh theorem

The denominator in Montgomery's arithmetic large sieve is Selberg's: for a `BoundingSieve` whose
density at each sifting prime is `ω(p) / p`, it is at least `selbergSum`. Hence a set of integers in
*any* interval of length `N` that avoids `ω(p)` classes modulo the sifting primes `p ≤ Q` satisfies
`|S| * selbergSum s Q ≤ N - 1 + Q²` (`card_mul_selbergSum_le`), with no remainder sum.

For linear forms this gives an upper-bound sieve that is uniform in the position of the interval
(`card_mul_selbergSum_linearForms_le`), and for one form the **Brun–Titchmarsh theorem**
(`brun_titchmarsh`): for every `z ≥ 1`, at most
`q / φ(q) * (N - 1 + z²) / log (z + 1) + z` integers `n ∈ (M, M + N]` make `q n + a` prime.

## References

* H. L. Montgomery, R. C. Vaughan, *The large sieve*, Mathematika 20 (1973).
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, Theorems 6.6 and 7.14.
-/

@[expose] public section

open Finset

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

open TruthMines.Core.NumberTheory.Sieve

/-- **Montgomery's large sieve with Selberg's denominator.** If `s.nu p = ω(p) / p` for the sifting
primes of `s`, then a set in an interval of length `N` that avoids the `ω(p)` classes `Ω p` for the
sifting primes `p ≤ Q` has at most `(N - 1 + Q²) / selbergSum s Q` elements. -/
theorem card_mul_selbergSum_le (s : BoundingSieve) {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ)
    {S : Finset ℤ} (hS : S ⊆ Ioc M (M + N)) (Ω : (p : ℕ) → Finset (ZMod p))
    (hnu : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (#(Ω p) : ℝ) / p)
    (hΩ : ∀ p, p.Prime → p ∣ s.prodPrimes → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p) :
    (#S : ℝ) * selbergSum s Q ≤ N - 1 + (Q : ℝ) ^ 2 := by
  classical
  set Ω' : (p : ℕ) → Finset (ZMod p) := fun p => if p ∣ s.prodPrimes then Ω p else ∅ with hΩ'
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (arithmetic_large_sieve hQ M N hS Ω' fun p hp hpQ n hn => ?_)
  · have hterm (l : ℕ) (hl : l ∣ s.prodPrimes) : s.selbergTerms l =
        ∏ p ∈ l.primeFactors, (#(Ω' p) : ℝ) / (p - #(Ω' p)) := by
      have hsq : Squarefree l := s.prodPrimes_squarefree.squarefree_of_dvd hl
      have hnul : s.nu l = ∏ p ∈ l.primeFactors, s.nu p := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact s.nu_mult.map_prod_of_subset_primeFactors l _ subset_rfl
      rw [BoundingSieve.selbergTerms_apply, hnul, ← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hdvd := (Nat.dvd_of_mem_primeFactors hp).trans hl
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hlt := s.nu_lt_one_of_prime p hprime hdvd
      rw [hnu p hprime hdvd] at hlt ⊢
      rw [div_lt_one hp0] at hlt
      have h1 : (p : ℝ) - #(Ω p) ≠ 0 := (sub_pos.2 hlt).ne'
      simp only [hΩ', hdvd, ite_true]
      field_simp
    rw [selbergSum, sum_congr rfl fun l hl =>
      hterm l (Nat.dvd_of_mem_divisors (mem_filter.1 hl).1)]
    refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l hl _ => ?_
    · rw [mem_filter, Nat.mem_divisors] at hl
      rw [mem_filter, mem_Icc]
      exact ⟨⟨Nat.pos_of_dvd_of_pos hl.1.1 (Nat.pos_of_ne_zero hl.1.2), hl.2⟩,
        s.prodPrimes_squarefree.squarefree_of_dvd hl.1.1⟩
    · refine prod_nonneg fun p hp => div_nonneg (by positivity) ?_
      have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      have h := card_le_univ (Ω' p)
      rw [ZMod.card] at h
      rw [sub_nonneg]
      exact_mod_cast h
  · by_cases hdvd : p ∣ s.prodPrimes
    · simpa only [hΩ', hdvd, ite_true] using hΩ p hp hdvd hpQ n hn
    · simp [hΩ', hdvd]

/-- **The large sieve for linear forms.** Integers `n` in an interval of length `N` for which
`∏ (a i n + b i)` has no prime factor `p ∣ P` with `p ≤ Q` number at most `(N - 1 + Q²) / G`, where
`G` is the Selberg sum of the forms. The bound does not depend on the position of the interval. -/
theorem card_mul_selbergSum_linearForms_le (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) {P : ℕ}
    (hP : Squarefree P) (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) {Q : ℕ} (hQ : 1 ≤ Q)
    (M : ℤ) (N : ℕ) {S : Finset ℤ} (hS : S ⊆ Ioc M (M + N))
    (hsift : ∀ n ∈ S, ∀ p, p.Prime → p ∣ P → p ≤ Q → ¬ (p : ℤ) ∣ ∏ i, (a i * n + b i)) :
    (#S : ℝ) * selbergSum (linearFormsBoundingSieve g a b y P hP hpos hlt) Q ≤
      N - 1 + (Q : ℝ) ^ 2 := by
  classical
  let Ω : (p : ℕ) → Finset (ZMod p) := fun p =>
    if h : p = 0 then ∅ else
      haveI : NeZero p := ⟨h⟩
      univ.filter fun x : ZMod p => ∏ i, ((a i : ZMod p) * x + (b i : ZMod p)) = 0
  refine card_mul_selbergSum_le _ hQ M N hS Ω (fun p hp _ => ?_) fun p hp hdvd hpQ n hn => ?_
  · have : NeZero p := ⟨hp.ne_zero⟩
    rw [linearFormsBoundingSieve_nu_apply g a b y P hP hpos hlt hp.ne_zero,
      linearFormSolutionCount_eq_card_zmod]
    simp only [Ω, hp.ne_zero, dite_false]
  · rw [linearFormsBoundingSieve_prodPrimes] at hdvd
    have h := hsift n hn p hp hdvd hpQ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    simp only [Ω, hp.ne_zero, dite_false, mem_filter, mem_univ, true_and]
    simpa using h

/-- Integers `n` in an interval of length `N` for which `q n + a` has no prime factor `p ≤ z` with
`p ∤ q` number at most `q / φ(q) * (N - 1 + z²) / log (z + 1)`. -/
theorem card_sifted_progression_le {q : ℕ} (hq : 1 ≤ q) (a : ℤ) {z : ℕ} (hz : 1 ≤ z) (M : ℤ)
    (N : ℕ) {S : Finset ℤ} (hS : S ⊆ Ioc M (M + N))
    (hsift : ∀ n ∈ S, ∀ p, p.Prime → p ≤ z → ¬ p ∣ q → ¬ (p : ℤ) ∣ q * n + a) :
    (#S : ℝ) ≤ (q : ℝ) / q.totient * ((N - 1 + (z : ℝ) ^ 2) / Real.log ((z : ℝ) + 1)) := by
  classical
  set T := (Icc 1 z).filter fun p : ℕ => p.Prime ∧ ¬ p ∣ q with hT
  set P := ∏ p ∈ T, p with hPdef
  have hmem {p : ℕ} (hp : p.Prime) : p ∣ P ↔ p ≤ z ∧ ¬ p ∣ q := by
    constructor
    · intro hpP
      obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).1 hpP
      rw [hT, mem_filter, mem_Icc] at hr
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr.2.1).1 hpr
      exact ⟨hr.1.2, hr.2.2⟩
    · exact fun h => dvd_prod_of_mem id
        (mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_le, h.1⟩, hp, h.2⟩)
  have hP : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp r hr hne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes
      (mem_filter.1 hp).2.1 (mem_filter.1 hr).2.1).2 hne))
    fun p hp => (mem_filter.1 hp).2.1.squarefree
  have hcop : P.Coprime q := Nat.Coprime.prod_left fun p hp =>
    ((mem_filter.1 hp).2.1.coprime_iff_not_dvd).2 (mem_filter.1 hp).2.2
  have hone (p : ℕ) (hp : p.Prime) (hpP : p ∣ P) :
      linearFormSolutionCount 1 (fun _ => (q : ℤ)) (fun _ => a) p = 1 :=
    linearFormSolutionCount_one_eq_one_of_coprime hp.one_le (hcop.coprime_dvd_left hpP) a
  have hpos (p : ℕ) (hp : p.Prime) (hpP : p ∣ P) :
      0 < linearFormSolutionCount 1 (fun _ => (q : ℤ)) (fun _ => a) p := by
    rw [hone p hp hpP]; exact one_pos
  have hlt (p : ℕ) (hp : p.Prime) (hpP : p ∣ P) :
      linearFormSolutionCount 1 (fun _ => (q : ℤ)) (fun _ => a) p < p := by
    rw [hone p hp hpP]; exact hp.one_lt
  have hsieve := card_mul_selbergSum_linearForms_le 1 (fun _ => (q : ℤ)) (fun _ => a) 0 hP hpos hlt
    hz M N hS fun n hn p hp hpP hpz => by
      simpa using hsift n hn p hp hpz ((hmem hp).1 hpP).2
  have hlog := log_add_one_le_div_totient_mul_selbergSum hq a 0 hP hcop hpos hlt (z := z)
    fun p hp hpz hpq => (hmem hp).2 ⟨hpz, hpq⟩
  have hlogpos : 0 < Real.log ((z : ℝ) + 1) :=
    Real.log_pos (by have : (1 : ℝ) ≤ z := by exact_mod_cast hz
                     linarith)
  rw [mul_div_assoc', le_div_iff₀ hlogpos]
  calc (#S : ℝ) * Real.log ((z : ℝ) + 1)
      ≤ #S * ((q : ℝ) / q.totient * selbergSum
          (linearFormsBoundingSieve 1 (fun _ => (q : ℤ)) (fun _ => a) 0 P hP hpos hlt) z) := by
        gcongr
    _ = (q : ℝ) / q.totient * (#S * selbergSum
          (linearFormsBoundingSieve 1 (fun _ => (q : ℤ)) (fun _ => a) 0 P hP hpos hlt) z) := by ring
    _ ≤ _ := by gcongr

open Classical in
/-- **The Brun–Titchmarsh theorem**, at an arbitrary cutoff `z ≥ 1` and for an interval in any
position: the number of `n ∈ (M, M + N]` with `q n + a` prime is at most
`q / φ(q) * (N - 1 + z²) / log (z + 1) + z`. -/
theorem brun_titchmarsh {q : ℕ} (hq : 1 ≤ q) (a : ℤ) {z : ℕ} (hz : 1 ≤ z) (M : ℤ) (N : ℕ) :
    (#{n ∈ Ioc M (M + N) | ∃ l : ℕ, l.Prime ∧ q * n + a = l} : ℝ) ≤
      (q : ℝ) / q.totient * ((N - 1 + (z : ℝ) ^ 2) / Real.log ((z : ℝ) + 1)) + z := by
  set A := {n ∈ Ioc M (M + N) | ∃ l : ℕ, l.Prime ∧ q * n + a = l} with hA
  rw [← card_filter_add_card_filter_not (s := A) fun n : ℤ => (z : ℤ) < q * n + a]
  push_cast
  gcongr
  · refine card_sifted_progression_le hq a hz M N
      ((filter_subset _ _).trans (filter_subset _ _)) fun n hn p hp hpz _ hdvd => ?_
    obtain ⟨hnA, hnz⟩ := mem_filter.1 hn
    obtain ⟨l, hl, hnl⟩ := (mem_filter.1 hnA).2
    rw [hnl] at hdvd hnz
    have := (Nat.prime_dvd_prime_iff_eq hp hl).1 (by exact_mod_cast hdvd)
    omega
  · have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
    have h : #{n ∈ A | ¬ (z : ℤ) < q * n + a} ≤ #(Icc (1 : ℤ) z) := by
      refine card_le_card_of_injOn (fun n => q * n + a) (fun n hn => ?_) fun n _ m _ hnm => ?_
      · obtain ⟨hnA, hnz⟩ := mem_filter.1 hn
        obtain ⟨l, hl, hnl⟩ := (mem_filter.1 hnA).2
        have := hl.one_le
        simp only [coe_Icc, Set.mem_Icc]
        omega
      · exact mul_left_cancel₀ hq0 (add_right_cancel hnm)
    simpa using h

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
