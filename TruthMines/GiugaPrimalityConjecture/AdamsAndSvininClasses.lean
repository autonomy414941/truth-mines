import TruthMines.GiugaPrimalityConjecture.MethodBarriers
import Mathlib.NumberTheory.Bernoulli

/-!
# Adams's Bernoulli Theorem (1878), Svinin's `χ(n)` Criterion, and Empty Classes `P_μ`

Andrei K. Svinin (`arXiv:2607.18607v2`, October 5, 2026, *On a certain arithmetic function
defined via Bernoulli numbers*) introduced for odd `n ≥ 3` the rational function

`χ(n) = denom(B_{n-1} / (n - 1)) / (n * denom(B_{n-1} + 1 / n))`,

proved that `χ(n)` is an integer if and only if `n` is prime or an odd Giuga number (a
counterexample to Giuga's conjecture), partitioned the odd primes into classes
`P_μ = {p prime : 3 ≤ p ∧ χ(p) = μ}`, and explicitly conjectured in Sections 3 and 4 that
**`P_{10}` is empty** while leaving open which even `μ` admit prime representatives.

This module proves in pure-kernel Lean 4:
1. **Adams's Theorem (1878) (`adams_bernoulli_theorem`)**: for every prime `q` and every `k ≥ 1`
   with `¬ (q - 1 ∣ 2 * k)`, `¬ q ∣ (bernoulli (2 * k)).den`,
   `¬ q ∣ (bernoulli (2 * k) / (2 * k : ℚ)).den`, and for every `e : ℕ`,
   `q ^ e ∣ 2 * k → q ^ e ∣ (bernoulli (2 * k)).num.natAbs`.
2. **Svinin's Unified Giuga–Bernoulli Integrality Criterion
   (`svininChi_int_iff_prime_or_giugaCounterexample`)**: for every odd `n ≥ 3`,
   `(svininChi n).den = 1 ↔ n.Prime ∨ IsGiugaCounterexample n`, with
   `svininChi p = ((p - 1) / Nat.gcd (p - 1) (bernoulli (p - 1)).num.natAbs : ℕ)` for odd primes
   `p ≥ 3`.
3. **Adams–von Staudt–Clausen Closure Obstruction (`svininPrimeClass_obstruction`)** and
   **Unconditional Resolution of Svinin's Conjecture (`svininPrimeClass_ten_empty`,
   `svininPrimeClass_infinite_empty_family`, `svininPrimeClass_empty_even_le_fifty`)**:
   proves `SvininPrimeClass 10 = ∅`, proves `SvininPrimeClass μ = ∅` for the infinite family of
   all `μ` divisible by a prime `q` with `4 ∣ (q - 1)` when `¬ (4 ∣ μ)`, and proves emptiness
   across all nine missing even classes `μ ∈ {10, 14, 26, 28, 30, 34, 38, 44, 50}` up to `50`.
-/

set_option autoImplicit false

namespace TruthMines.GiugaPrimalityConjecture

/-! ## Elementary `q`-Integrality and Exact `ℚ` Denominator Helpers -/

/-- If `x : ℚ` satisfies `x * (M : ℚ) = (z : ℚ)` for `M : ℕ` and `z : ℤ`, then `x.den ∣ M`. -/
theorem rat_den_dvd_of_mul_natCast_eq_intCast {x : ℚ} {M : ℕ} {z : ℤ}
    (h : x * (M : ℚ) = (z : ℚ)) : x.den ∣ M := by
  have hd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hmul : ((x.num * (M : ℤ) : ℤ) : ℚ) = ((z * (x.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc (x.num : ℚ) * (M : ℚ) = (x.num : ℚ) / (x.den : ℚ) * (x.den : ℚ) * (M : ℚ) := by
          rw [div_mul_cancel₀ _ hd_ne]
      _ = (x * (M : ℚ)) * (x.den : ℚ) := by rw [Rat.num_div_den]; ring
      _ = (z : ℚ) * (x.den : ℚ) := by rw [h]
  have hint : x.num * (M : ℤ) = z * (x.den : ℤ) := Int.cast_injective hmul
  have hnat : x.num.natAbs * M = z.natAbs * x.den := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using this
  have hdvd : x.den ∣ x.num.natAbs * M := ⟨z.natAbs, by rw [hnat, mul_comm]⟩
  exact x.reduced.symm.dvd_of_dvd_mul_left hdvd

/-- Exact denominator of `(a : ℚ) / (b : ℚ)` when `b ≠ 0` and `Nat.Coprime a.natAbs b`. -/
theorem rat_den_div_of_coprime {a : ℤ} {b : ℕ} (hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b) :
    ((a : ℚ) / (b : ℚ)).den = b := by
  set r : ℚ := (a : ℚ) / (b : ℚ)
  have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hr_mul : r * (b : ℚ) = (a : ℚ) := div_mul_cancel₀ (a : ℚ) hb_q
  have hdvd1 : r.den ∣ b := rat_den_dvd_of_mul_natCast_eq_intCast hr_mul
  have hd_q : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hmul : ((r.num * (b : ℤ) : ℤ) : ℚ) = ((a * (r.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc (r.num : ℚ) * (b : ℚ) = ((r.num : ℚ) / (r.den : ℚ) * (b : ℚ)) * (r.den : ℚ) := by
          field_simp [hd_q]
      _ = (r * (b : ℚ)) * (r.den : ℚ) := by rw [Rat.num_div_den]
      _ = (a : ℚ) * (r.den : ℚ) := by rw [hr_mul]
  have hint : r.num * (b : ℤ) = a * (r.den : ℤ) := Int.cast_injective hmul
  have hnat : a.natAbs * r.den = r.num.natAbs * b := by
    have := congrArg Int.natAbs hint.symm
    simpa [Int.natAbs_mul] using this
  have hdvd2 : b ∣ r.den := hcop.symm.dvd_of_dvd_mul_left ⟨r.num.natAbs, by rw [hnat, mul_comm]⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- General denominator formula for `(a : ℚ) / (b : ℚ)` (`b ≠ 0`). -/
theorem rat_den_intCast_div_natCast (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).den = b / Nat.gcd a.natAbs b := by
  let g := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs (Nat.pos_of_ne_zero hb)
  have hg_dvd_a : (g : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a.natAbs b)
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right a.natAbs b
  rcases hg_dvd_a with ⟨a', ha'⟩
  let b' := b / g
  have hb' : g * b' = b := Nat.mul_div_cancel' hg_dvd_b
  have hb'_ne : b' ≠ 0 := by intro h0; rw [h0, mul_zero] at hb'; exact hb hb'.symm
  have ha'_abs : a.natAbs = g * a'.natAbs := by
    rw [ha', Int.natAbs_mul, Int.natAbs_natCast]
  have hcop : Nat.Coprime a'.natAbs b' := by
    rw [Nat.Coprime]
    apply Nat.mul_left_cancel hg_pos
    rw [← Nat.gcd_mul_left, ← ha'_abs, hb', mul_one]
  have hq_eq : (a : ℚ) / (b : ℚ) = (a' : ℚ) / (b' : ℚ) := by
    have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ha', ← hb']
    push_cast
    exact mul_div_mul_left (a' : ℚ) (b' : ℚ) hg_ne
  rw [hq_eq]
  exact rat_den_div_of_coprime hb'_ne hcop

/-- `q`-integrality (`¬ q ∣ x.den`) is preserved under addition, subtraction, and multiplication. -/
theorem not_dvd_add_den {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : ¬ q ∣ x.den) (hy : ¬ q ∣ y.den) : ¬ q ∣ (x + y).den :=
  fun h => (hq.dvd_mul.mp (dvd_trans h (Rat.add_den_dvd x y))).elim hx hy

theorem not_dvd_neg_den {q : ℕ} {x : ℚ} (hx : ¬ q ∣ x.den) : ¬ q ∣ (-x).den := by
  simpa using hx

theorem not_dvd_sub_den {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : ¬ q ∣ x.den) (hy : ¬ q ∣ y.den) : ¬ q ∣ (x - y).den := by
  rw [sub_eq_add_neg]
  exact not_dvd_add_den hq hx (not_dvd_neg_den hy)

theorem not_dvd_mul_den {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : ¬ q ∣ x.den) (hy : ¬ q ∣ y.den) : ¬ q ∣ (x * y).den :=
  fun h => (hq.dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd x y))).elim hx hy

theorem not_dvd_finset_sum_den {α : Type*} {q : ℕ} (hq : q.Prime) (s : Finset α) (f : α → ℚ)
    (h : ∀ a ∈ s, ¬ q ∣ (f a).den) : ¬ q ∣ (∑ a ∈ s, f a).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | @insert a t hnot ih =>
    rw [Finset.sum_insert hnot]
    exact not_dvd_add_den hq (h a (Finset.mem_insert_self a t))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- If `M ≠ 0` and `M.factorization q ≤ N`, then `¬ q ∣ ((q : ℚ) ^ N / (M : ℚ)).den`. -/
theorem not_dvd_pow_div_den {q M N : ℕ} (hq : q.Prime) (hM : M ≠ 0)
    (hv : M.factorization q ≤ N) : ¬ q ∣ ((q : ℚ) ^ N / (M : ℚ)).den := by
  let e := M.factorization q
  let M' := M / q ^ e
  have hdecomp : q ^ e * M' = M := Nat.ordProj_mul_ordCompl_eq_self M q
  have hcop : Nat.Coprime q M' := Nat.coprime_ordCompl hq hM
  have hM'_ne : M' ≠ 0 := by intro h0; rw [h0, mul_zero] at hdecomp; exact hM hdecomp.symm
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hrw : (q : ℚ) ^ N / (M : ℚ) = ((q ^ (N - e) : ℕ) : ℚ) / (M' : ℚ) := by
    rw [← hdecomp]
    push_cast
    rw [div_mul_eq_div_div]
    congr 1
    rw [div_eq_iff (pow_ne_zero e hq_ne), ← pow_add, Nat.sub_add_cancel hv]
  have hmul : ((q : ℚ) ^ N / (M : ℚ)) * (M' : ℚ) = (((q ^ (N - e) : ℕ) : ℤ) : ℚ) := by
    rw [hrw, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hM'_ne)]
    norm_cast
  have hdvd : ((q : ℚ) ^ N / (M : ℚ)).den ∣ M' :=
    rat_den_dvd_of_mul_natCast_eq_intCast hmul
  intro hqd
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) (dvd_trans hqd hdvd))

/-! ## Consequences of von Staudt–Clausen -/

/-- If `q` is prime, `1 ≤ k`, and `¬ (q - 1 ∣ 2 * k)`, then `¬ q ∣ (bernoulli (2 * k)).den`. -/
theorem not_dvd_den_bernoulli_of_not_dvd {q k : ℕ} (hq : q.Prime)
    (hnot : ¬ ((q - 1) ∣ 2 * k)) : ¬ q ∣ (bernoulli (2 * k)).den := by
  obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen k
  let S := (Finset.range (2 * k + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * k)
  have hB : bernoulli (2 * k) = (T : ℚ) - ∑ r ∈ S, (1 : ℚ) / (r : ℚ) := by
    linarith
  rw [hB]
  refine not_dvd_sub_den hq (by simp [hq.not_dvd_one]) (not_dvd_finset_sum_den hq S _ ?_)
  intro r hr
  simp only [S, Finset.mem_filter] at hr
  have hr_prime : r.Prime := hr.2.1
  have hr_ne_q : r ≠ q := fun h => hnot (h ▸ hr.2.2)
  have hden : ((1 : ℚ) / (r : ℚ)).den = r := by
    simpa using rat_den_div_of_coprime (a := 1) hr_prime.ne_zero (Nat.coprime_one_left r)
  rw [hden]
  exact fun hd => hr_ne_q ((Nat.prime_dvd_prime_iff_eq hq hr_prime).mp hd).symm

/-- If `p` is prime, `1 ≤ k`, and `(p - 1) ∣ 2 * k`, then
`¬ p ∣ (bernoulli (2 * k) + 1 / (p : ℚ)).den`. -/
theorem not_dvd_den_bernoulli_add_inv_prime {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hdiv : (p - 1) ∣ 2 * k) : ¬ p ∣ (bernoulli (2 * k) + 1 / (p : ℚ)).den := by
  obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen k
  let S := (Finset.range (2 * k + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * k)
  have hp_mem : p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hdiv
    exact ⟨by omega, hp, hdiv⟩
  have hsplit : ∑ r ∈ S, (1 : ℚ) / (r : ℚ) =
      1 / (p : ℚ) + ∑ r ∈ S.erase p, (1 : ℚ) / (r : ℚ) :=
    (Finset.add_sum_erase S (fun r => (1 : ℚ) / (r : ℚ)) hp_mem).symm
  have hB : bernoulli (2 * k) + 1 / (p : ℚ) =
      (T : ℚ) - ∑ r ∈ S.erase p, (1 : ℚ) / (r : ℚ) := by
    linarith
  rw [hB]
  refine not_dvd_sub_den hp (by simp [hp.not_dvd_one]) (not_dvd_finset_sum_den hp _ _ ?_)
  intro r hr
  have hr_ne_p : r ≠ p := (Finset.mem_erase.mp hr).1
  have hr_S : r ∈ S := (Finset.mem_erase.mp hr).2
  simp only [S, Finset.mem_filter] at hr_S
  have hr_prime : r.Prime := hr_S.2.1
  have hden : ((1 : ℚ) / (r : ℚ)).den = r := by
    simpa using rat_den_div_of_coprime (a := 1) hr_prime.ne_zero (Nat.coprime_one_left r)
  rw [hden]
  exact fun hd => hr_ne_p ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hd).symm

/-- For every odd prime `q` and every `i : ℕ`, `¬ q ∣ ((q : ℚ) * bernoulli i).den`. -/
theorem not_dvd_mul_prime_bernoulli_den {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (i : ℕ) :
    ¬ q ∣ ((q : ℚ) * bernoulli i).den := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp [bernoulli_zero, hq.not_dvd_one]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi_pos) with hi1 | hi2
    · rw [← hi1, bernoulli_one]
      refine not_dvd_mul_den hq (by simp [hq.not_dvd_one]) ?_
      have hden2 : ((-1 / 2 : ℚ)).den = 2 := by
        have hcop12 : ((-1 : ℤ)).natAbs.Coprime 2 := by simp
        simpa using rat_den_div_of_coprime (a := -1) (b := 2) (by omega) hcop12
      rw [hden2]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · rcases Nat.even_or_odd i with ⟨m, rfl⟩ | hodd
      · have hm_pos : 0 < m := by omega
        have h2m : m + m = 2 * m := (two_mul m).symm
        rw [h2m]
        by_cases hdvd : (q - 1) ∣ 2 * m
        · have : Fact q.Prime := ⟨hq⟩
          have hnsq : ¬ q ^ 2 ∣ (bernoulli (2 * m)).den :=
            Bernoulli.not_sq_dvd_den_bernoulli hm_pos hdvd
          have hqd : q ∣ (bernoulli (2 * m)).den :=
            Bernoulli.dvd_den_bernoulli hm_pos hdvd
          let B := bernoulli (2 * m)
          rcases hqd with ⟨D', hD'⟩
          have hBden_ne : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
          have hmul_B : ((q : ℚ) * B) * (D' : ℚ) = (B.num : ℚ) := by
            calc ((q : ℚ) * B) * (D' : ℚ) = B * ((q * D' : ℕ) : ℚ) := by push_cast; ring
              _ = B * (B.den : ℚ) := by rw [← hD']
              _ = (B.num : ℚ) := by
                have hnd : (B.num : ℚ) / (B.den : ℚ) * (B.den : ℚ) = (B.num : ℚ) :=
                  div_mul_cancel₀ (B.num : ℚ) hBden_ne
                rwa [Rat.num_div_den B] at hnd
          have hden_dvd : ((q : ℚ) * B).den ∣ D' :=
            rat_den_dvd_of_mul_natCast_eq_intCast hmul_B
          intro hbad
          apply hnsq
          rw [hD', sq]
          exact Nat.mul_dvd_mul_left q (dvd_trans hbad hden_dvd)
        · exact not_dvd_mul_den hq (by simp [hq.not_dvd_one])
            (not_dvd_den_bernoulli_of_not_dvd hq hdvd)
      · rw [bernoulli_eq_zero_of_odd hodd hi2, mul_zero]
        simp [hq.not_dvd_one]

/-! ## Proof of Adams's Theorem (1878) -/

/-- Binomial congruence lifting: if `q ^ e ∣ m` (`1 ≤ m`) and `a % q ^ (e + 1) = b % q ^ (e + 1)`,
then `(a : ZMod (q ^ (2 * e + 1))) ^ m = (b : ZMod (q ^ (2 * e + 1))) ^ m`. -/
theorem zmod_pow_eq_of_mod_eq {q e m a : ℕ} (hm : 1 ≤ m) (hdvd : q ^ e ∣ m) :
    (((a % q ^ (e + 1) : ℕ) : ZMod (q ^ (2 * e + 1)))) ^ m =
      (a : ZMod (q ^ (2 * e + 1))) ^ m := by
  let r := a % q ^ (e + 1)
  let t := a / q ^ (e + 1)
  have ha : q ^ (e + 1) * t + r = a := by
    rw [add_comm]
    exact Nat.mod_add_div a (q ^ (e + 1))
  conv_rhs => rw [← ha]
  push_cast
  rw [add_pow]
  have hsplit : Finset.range (m + 1) = insert 0 ((Finset.range (m + 1)).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have h0 : ((q : ZMod (q ^ (2 * e + 1))) ^ (e + 1) * (t : ZMod (q ^ (2 * e + 1)))) ^ 0 *
      (r : ZMod (q ^ (2 * e + 1))) ^ (m - 0) * ((m.choose 0 : ℕ) : ZMod (q ^ (2 * e + 1))) =
      (r : ZMod (q ^ (2 * e + 1))) ^ m := by simp
  rw [h0]
  suffices hrest : ∑ s ∈ (Finset.range (m + 1)).erase 0,
      ((q : ZMod (q ^ (2 * e + 1))) ^ (e + 1) * (t : ZMod (q ^ (2 * e + 1)))) ^ s *
        (r : ZMod (q ^ (2 * e + 1))) ^ (m - s) * ((m.choose s : ℕ) : ZMod (q ^ (2 * e + 1))) = 0 by
    rw [hrest, add_zero]
  apply Finset.sum_eq_zero
  intro s hs
  have hs_ne0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hs_ne0)) with hs1 | hs2
  · rw [← hs1]
    simp only [pow_one, Nat.choose_one_right]
    have hmul_zero : ((q ^ (e + 1) * m : ℕ) : ZMod (q ^ (2 * e + 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      rcases hdvd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      calc q ^ (e + 1) * (q ^ e * u) = (q ^ (e + 1) * q ^ e) * u := (mul_assoc _ _ _).symm
        _ = q ^ ((e + 1) + e) * u := by rw [← pow_add]
        _ = q ^ (2 * e + 1) * u := by ring_nf
    calc (q : ZMod (q ^ (2 * e + 1))) ^ (e + 1) * (t : ZMod (q ^ (2 * e + 1))) *
            (r : ZMod (q ^ (2 * e + 1))) ^ (m - 1) * (m : ZMod (q ^ (2 * e + 1)))
        = (((q ^ (e + 1) * m : ℕ) : ZMod (q ^ (2 * e + 1)))) *
            ((t : ZMod (q ^ (2 * e + 1))) * (r : ZMod (q ^ (2 * e + 1))) ^ (m - 1)) := by
          push_cast; ring
      _ = 0 := by rw [hmul_zero, zero_mul]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs2
    have hq_zero : ((q ^ ((e + 1) * 2) : ℕ) : ZMod (q ^ (2 * e + 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      refine ⟨q, ?_⟩
      calc q ^ ((e + 1) * 2) = q ^ ((2 * e + 1) + 1) := by ring_nf
        _ = q ^ (2 * e + 1) * q := by rw [pow_succ]
    have hpow_zero : ((q : ZMod (q ^ (2 * e + 1))) ^ (e + 1)) ^ (2 + d) = 0 := by
      rw [pow_add ((q : ZMod (q ^ (2 * e + 1))) ^ (e + 1)) 2 d]
      have : ((q : ZMod (q ^ (2 * e + 1))) ^ (e + 1)) ^ 2 =
          ((q ^ ((e + 1) * 2) : ℕ) : ZMod (q ^ (2 * e + 1))) := by
        push_cast; rw [pow_mul]
      rw [this, hq_zero, zero_mul]
    rw [mul_pow, hpow_zero, zero_mul, zero_mul, zero_mul]

/-- Power-sum divisibility mod `q ^ (2 * e + 1)`: if `q` is prime, `1 ≤ m`, `¬ (q - 1 ∣ m)`,
and `q ^ e ∣ m`, then `q ^ (2 * e + 1) ∣ ∑ x ∈ Finset.range (q ^ (e + 1)), x ^ m`. -/
theorem dvd_sum_range_pow_prime_pow {q e m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hnot : ¬ ((q - 1) ∣ m)) (hdvd : q ^ e ∣ m) :
    q ^ (2 * e + 1) ∣ ∑ x ∈ Finset.range (q ^ (e + 1)), x ^ m := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g₀ = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hg₀_pow_ne : g₀ ^ m ≠ 1 := by
    intro h1
    rw [← orderOf_dvd_iff_pow_eq_one, hord] at h1
    exact hnot h1
  let g := (g₀ : ZMod q).val
  have hg_lt : g < q := ZMod.val_lt _
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hval : ((g : ZMod q)) = (g₀ : ZMod q) := ZMod.natCast_zmod_val _
    rw [hg0, Nat.cast_zero] at hval
    exact Units.ne_zero g₀ hval.symm
  have hg_cop_q : Nat.Coprime g q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg_pos hg_lt)).symm
  have hg_cop_pow1 : Nat.Coprime g (q ^ (e + 1)) := hg_cop_q.pow_right (e + 1)
  have hgm_ge1 : 1 ≤ g ^ m := Nat.one_le_pow m g hg_pos
  have hq_not_dvd_gm : ¬ (q ∣ (g ^ m - 1)) := by
    intro hdiv
    apply hg₀_pow_ne
    ext
    have hcast0 : (((g ^ m - 1 : ℕ) : ZMod q)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    have hcast1 : (((g ^ m - 1 : ℕ) : ZMod q)) = (g₀ : ZMod q) ^ m - 1 := by
      rw [Nat.cast_sub hgm_ge1, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hcast1] at hcast0
    exact sub_eq_zero.mp hcast0
  have hgm_cop : Nat.Coprime (g ^ m - 1) (q ^ (2 * e + 1)) :=
    ((hq.coprime_iff_not_dvd.mpr hq_not_dvd_gm).symm).pow_right (2 * e + 1)
  let N := q ^ (e + 1)
  have hN_pos : 0 < N := pow_pos hq.pos (e + 1)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  let S : ZMod (q ^ (2 * e + 1)) :=
    ∑ x ∈ Finset.range N, (x : ZMod (q ^ (2 * e + 1))) ^ m
  change S = 0
  have hbij : ∑ x ∈ Finset.range N, (((g * x) % N : ℕ) : ZMod (q ^ (2 * e + 1))) ^ m = S := by
    refine Finset.sum_bij (fun x _ => (g * x) % N)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hN_pos))
      (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      (fun y hy => ?_)
      (fun _ _ => rfl)
    · have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
      let uN : (ZMod N)ˣ := ZMod.unitOfCoprime g hg_cop_pow1
      have hmod : ((g * x₁ : ℕ) : ZMod N) = ((g * x₂ : ℕ) : ZMod N) := by
        rw [← ZMod.natCast_mod (g * x₁) N, ← ZMod.natCast_mod (g * x₂) N, heq]
      have hu : (uN : ZMod N) * (x₁ : ZMod N) = (uN : ZMod N) * (x₂ : ZMod N) := by
        simpa [uN] using hmod
      have hx_zmod : (x₁ : ZMod N) = (x₂ : ZMod N) := Units.mul_right_inj uN |>.mp hu
      have hv1 : ((x₁ : ZMod N)).val = x₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hx₁)
      have hv2 : ((x₂ : ZMod N)).val = x₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hx₂)
      rw [← hv1, ← hv2, hx_zmod]
    · have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
      let uN : (ZMod N)ˣ := ZMod.unitOfCoprime g hg_cop_pow1
      let x := (((↑uN⁻¹ : ZMod N) * (y : ZMod N))).val
      refine ⟨x, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hgx : ((g * x : ℕ) : ZMod N) = (y : ZMod N) := by
        push_cast
        change (uN : ZMod N) * (((↑uN⁻¹ : ZMod N) * (y : ZMod N)).val : ZMod N) = (y : ZMod N)
        rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul]
      have hv : (((g * x : ℕ) : ZMod N)).val = ((y : ZMod N)).val := congrArg ZMod.val hgx
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at hv
  have hmul_S : (g : ZMod (q ^ (2 * e + 1))) ^ m * S = S := by
    calc (g : ZMod (q ^ (2 * e + 1))) ^ m * S
        = ∑ x ∈ Finset.range N, (g : ZMod (q ^ (2 * e + 1))) ^ m *
            (x : ZMod (q ^ (2 * e + 1))) ^ m := Finset.mul_sum _ _ _
      _ = ∑ x ∈ Finset.range N, ((g * x : ℕ) : ZMod (q ^ (2 * e + 1))) ^ m := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          push_cast; rw [mul_pow]
      _ = ∑ x ∈ Finset.range N, (((g * x) % N : ℕ) : ZMod (q ^ (2 * e + 1))) ^ m := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          exact (zmod_pow_eq_of_mod_eq hm hdvd).symm
      _ = S := hbij
  have hdiff : (((g ^ m - 1 : ℕ) : ZMod (q ^ (2 * e + 1)))) * S = 0 := by
    rw [Nat.cast_sub hgm_ge1, Nat.cast_pow, Nat.cast_one]
    linear_combination hmul_S
  let uM : (ZMod (q ^ (2 * e + 1)))ˣ := ZMod.unitOfCoprime (g ^ m - 1) hgm_cop
  have huM : (uM : ZMod (q ^ (2 * e + 1))) * S = 0 := hdiff
  simpa using congrArg (fun z => (↑uM⁻¹ : ZMod (q ^ (2 * e + 1))) * z) huM

/-- For `d ≥ 2` and `q ≥ 3`, `d + 1 ≤ q ^ (d - 1)`. -/
private theorem succ_le_pow_sub_one_of_three_le {q d : ℕ} (hq3 : 3 ≤ q) (hd : 2 ≤ d) :
    d + 1 ≤ q ^ (d - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction r with
  | zero => simp; omega
  | succ m ih =>
    have hm_le := ih (by omega)
    have hpow_pos : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q (by omega)
    calc (2 + (m + 1)) + 1 = (2 + m + 1) + 1 := by omega
      _ ≤ q ^ (2 + m - 1) + 1 := Nat.add_le_add_right hm_le 1
      _ = q ^ (m + 1) + 1 := by rw [show 2 + m - 1 = m + 1 by omega]
      _ ≤ q ^ (m + 1) * 3 := by omega
      _ ≤ q ^ (m + 1) * q := Nat.mul_le_mul_left _ hq3
      _ = q ^ (2 + (m + 1) - 1) := by
        have hsub : 2 + (m + 1) - 1 = (m + 1) + 1 := by omega
        rw [hsub]
        exact (pow_succ q (m + 1)).symm

/-- **Adams's Theorem (1878)**: for every prime `q`, `k ≥ 1`, and `e : ℕ`, if `¬ (q - 1 ∣ 2 * k)`
and `q ^ e ∣ 2 * k`, then `¬ q ∣ (bernoulli (2 * k) / (q : ℚ) ^ e).den`,
`¬ q ∣ (bernoulli (2 * k)).den`, `¬ q ∣ (bernoulli (2 * k) / (2 * k : ℚ)).den`, and
`q ^ e ∣ (bernoulli (2 * k)).num.natAbs`. -/
theorem adams_bernoulli_theorem {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (hnot : ¬ ((q - 1) ∣ 2 * k)) :
    ¬ q ∣ (bernoulli (2 * k)).den ∧
    ¬ q ∣ (bernoulli (2 * k) / (2 * k : ℚ)).den ∧
    ∀ e : ℕ, q ^ e ∣ 2 * k →
      ¬ q ∣ (bernoulli (2 * k) / (q : ℚ) ^ e).den ∧
      q ^ e ∣ (bernoulli (2 * k)).num.natAbs := by
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    by_contra hlt3
    have : q = 2 := by omega
    subst this
    exact hnot (one_dvd _)
  have hnot_den : ¬ q ∣ (bernoulli (2 * k)).den :=
    not_dvd_den_bernoulli_of_not_dvd hq hnot
  have hmain : ∀ e : ℕ, q ^ e ∣ 2 * k → ¬ q ∣ (bernoulli (2 * k) / (q : ℚ) ^ e).den := by
    intro e hdvd
    rcases Nat.eq_zero_or_pos e with rfl | he_pos
    · simpa using hnot_den
    · have hk_ge2 : 2 ≤ k := by
        have h3_le : 3 ≤ 2 * k := le_trans (by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ q ^ 1 := Nat.pow_le_pow_left hq3 1
            _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he_pos)
          (Nat.le_of_dvd (by omega) hdvd)
        omega
      obtain ⟨T_nat, hT_nat⟩ := dvd_sum_range_pow_prime_pow hq (by omega) hnot hdvd
      let N := q ^ (e + 1)
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      have hfaul := sum_range_pow N (2 * k)
      have hcast_sum : (∑ x ∈ Finset.range N, (x : ℚ) ^ (2 * k)) =
          ((q : ℚ) ^ (2 * e + 1)) * (T_nat : ℚ) := by
        have : (∑ x ∈ Finset.range N, (x : ℚ) ^ (2 * k)) =
            (((∑ x ∈ Finset.range N, x ^ (2 * k) : ℕ) : ℚ)) := by push_cast; rfl
        rw [this, hT_nat]
        push_cast; rfl
      rw [hcast_sum, Finset.sum_range_succ] at hfaul
      have h2k1_eq : ((2 * k : ℕ) : ℚ) + 1 = ((2 * k + 1 : ℕ) : ℚ) := by push_cast; rfl
      simp_rw [h2k1_eq] at hfaul
      have hlast : bernoulli (2 * k) * (((2 * k + 1).choose (2 * k) : ℕ) : ℚ) *
          (N : ℚ) ^ (2 * k + 1 - 2 * k) / ((2 * k + 1 : ℕ) : ℚ) =
          bernoulli (2 * k) * (q : ℚ) ^ (e + 1) := by
        have hch : (2 * k + 1).choose (2 * k) = 2 * k + 1 := Nat.choose_succ_self_right (2 * k)
        have h2k1_ne : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hch, show 2 * k + 1 - 2 * k = 1 by omega, pow_one]
        dsimp [N]
        push_cast
        field_simp [h2k1_ne]
      rw [hlast] at hfaul
      have hpow_split : (q : ℚ) ^ (2 * e + 1) = (q : ℚ) ^ e * (q : ℚ) ^ (e + 1) := by
        rw [← pow_add]; ring_nf
      have hBeq : bernoulli (2 * k) / (q : ℚ) ^ e =
          (T_nat : ℚ) - ∑ i ∈ Finset.range (2 * k),
            bernoulli i * (((2 * k + 1).choose i : ℕ) : ℚ) *
              (N : ℚ) ^ (2 * k + 1 - i) / (((2 * k + 1 : ℕ) : ℚ) * (q : ℚ) ^ (2 * e + 1)) := by
        have hqe1_ne : (q : ℚ) ^ (2 * e + 1) ≠ 0 := pow_ne_zero _ hq_ne
        have hqe_ne : (q : ℚ) ^ e ≠ 0 := pow_ne_zero _ hq_ne
        have hdiv := congrArg (fun z => z / (q : ℚ) ^ (2 * e + 1)) hfaul
        rw [mul_div_cancel_left₀ (T_nat : ℚ) hqe1_ne, add_div, Finset.sum_div] at hdiv
        have hterm2 : bernoulli (2 * k) * (q : ℚ) ^ (e + 1) / (q : ℚ) ^ (2 * e + 1) =
            bernoulli (2 * k) / (q : ℚ) ^ e := by
          rw [hpow_split]
          exact mul_div_mul_right (bernoulli (2 * k)) ((q : ℚ) ^ e) (pow_ne_zero _ hq_ne)
        rw [hterm2] at hdiv
        have hdiv' : (T_nat : ℚ) = (∑ i ∈ Finset.range (2 * k),
            bernoulli i * (((2 * k + 1).choose i : ℕ) : ℚ) *
              (N : ℚ) ^ (2 * k + 1 - i) / ((2 * k + 1 : ℕ) : ℚ) / (q : ℚ) ^ (2 * e + 1)) +
            bernoulli (2 * k) / (q : ℚ) ^ e := hdiv
        simp only [div_div] at hdiv'
        linarith
      rw [hBeq]
      refine not_dvd_sub_den hq (by simp [hq.not_dvd_one])
        (not_dvd_finset_sum_den hq (Finset.range (2 * k)) _ ?_)
      intro i hi
      have hi_lt : i < 2 * k := Finset.mem_range.mp hi
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi_lt) with hi_top | hi_le
      · subst hi_top
        have hodd_top : Odd (2 * k - 1) := by
          refine ⟨k - 1, ?_⟩
          omega
        rw [bernoulli_eq_zero_of_odd hodd_top (by omega), zero_mul, zero_mul, zero_div]
        simp [hq.not_dvd_one]
      · let d := 2 * k - i
        have hd_ge2 : 2 ≤ d := by omega
        have hch_id : (((2 * k + 1).choose i : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ) =
            (((2 * k).choose i : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
          have h1 : (2 * k).choose i * (2 * k + 1) = (2 * k + 1).choose i * (d + 1) := by
            have := Nat.choose_mul_succ_eq (2 * k) i
            rwa [show 2 * k + 1 - i = d + 1 by omega] at this
          have h2k1_ne : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          rw [div_eq_div_iff h2k1_ne hd1_ne]
          exact_mod_cast h1.symm
        have hexp_eq : (e + 1) * (2 * k + 1 - i) = (2 * e + 2) + (e + 1) * (d - 1) := by
          have hsub1 : 2 * k + 1 - i = (d - 1) + 2 := by omega
          rw [hsub1, mul_add]
          ring
        have hterm_rw : bernoulli i * (((2 * k + 1).choose i : ℕ) : ℚ) *
            (N : ℚ) ^ (2 * k + 1 - i) / (((2 * k + 1 : ℕ) : ℚ) * (q : ℚ) ^ (2 * e + 1)) =
            (((2 * k).choose i : ℕ) : ℚ) * ((q : ℚ) * bernoulli i) *
              ((q : ℚ) ^ ((e + 1) * (d - 1)) / ((d + 1 : ℕ) : ℚ)) := by
          have hN_pow : (N : ℚ) ^ (2 * k + 1 - i) =
              (q : ℚ) * (q : ℚ) ^ (2 * e + 1) * (q : ℚ) ^ ((e + 1) * (d - 1)) := by
            dsimp [N]
            push_cast
            rw [← pow_mul, hexp_eq, pow_add]
            have : (q : ℚ) ^ (2 * e + 2) = (q : ℚ) * (q : ℚ) ^ (2 * e + 1) := by
              rw [show 2 * e + 2 = (2 * e + 1) + 1 by omega, pow_succ, mul_comm]
            rw [this]
          have hqe1_ne : (q : ℚ) ^ (2 * e + 1) ≠ 0 := pow_ne_zero _ hq_ne
          rw [hN_pow]
          calc bernoulli i * (((2 * k + 1).choose i : ℕ) : ℚ) *
                  ((q : ℚ) * (q : ℚ) ^ (2 * e + 1) * (q : ℚ) ^ ((e + 1) * (d - 1))) /
                  (((2 * k + 1 : ℕ) : ℚ) * (q : ℚ) ^ (2 * e + 1))
              = ((((2 * k + 1).choose i : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ)) *
                  (((q : ℚ) * bernoulli i * (q : ℚ) ^ ((e + 1) * (d - 1))) *
                    ((q : ℚ) ^ (2 * e + 1) / (q : ℚ) ^ (2 * e + 1))) := by ring
            _ = ((((2 * k).choose i : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)) *
                  (((q : ℚ) * bernoulli i * (q : ℚ) ^ ((e + 1) * (d - 1))) * 1) := by
                rw [hch_id, div_self hqe1_ne]
            _ = (((2 * k).choose i : ℕ) : ℚ) * ((q : ℚ) * bernoulli i) *
                  ((q : ℚ) ^ ((e + 1) * (d - 1)) / ((d + 1 : ℕ) : ℚ)) := by ring
        rw [hterm_rw]
        apply not_dvd_mul_den hq
        · apply not_dvd_mul_den hq
          · simp [hq.not_dvd_one]
          · exact not_dvd_mul_prime_bernoulli_den hq hq3 i
        · apply not_dvd_pow_div_den hq (by omega)
          have hfac : (d + 1).factorization q ≤ d - 1 :=
            Nat.factorization_le_of_le_pow (succ_le_pow_sub_one_of_three_le hq3 hd_ge2)
          calc (d + 1).factorization q ≤ d - 1 := hfac
            _ = 1 * (d - 1) := (one_mul _).symm
            _ ≤ (e + 1) * (d - 1) := Nat.mul_le_mul_right _ (by omega)
  have hall : ∀ e : ℕ, q ^ e ∣ 2 * k →
      ¬ q ∣ (bernoulli (2 * k) / (q : ℚ) ^ e).den ∧
      q ^ e ∣ (bernoulli (2 * k)).num.natAbs := by
    intro e hdvd
    have hnd := hmain e hdvd
    refine ⟨hnd, ?_⟩
    let B := bernoulli (2 * k)
    have hdiv_rw : B / (q : ℚ) ^ e = (B.num : ℚ) / ((q ^ e * B.den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den B]
      push_cast
      rw [div_div, mul_comm (B.den : ℚ)]
    have hden_eq : (B / (q : ℚ) ^ e).den =
        (q ^ e * B.den) / Nat.gcd B.num.natAbs (q ^ e * B.den) := by
      rw [hdiv_rw]
      exact rat_den_intCast_div_natCast B.num (mul_ne_zero (pow_ne_zero e hq.ne_zero) B.den_nz)
    have hgcd_eq : Nat.gcd B.num.natAbs (q ^ e * B.den) = Nat.gcd B.num.natAbs (q ^ e) :=
      B.reduced.symm.gcd_mul_right_cancel_right (q ^ e)
    rw [hgcd_eq] at hden_eq
    let g := Nat.gcd B.num.natAbs (q ^ e)
    have hg_dvd : g ∣ q ^ e := Nat.gcd_dvd_right _ _
    have hden_mul : (B / (q : ℚ) ^ e).den = (q ^ e / g) * B.den := by
      rw [hden_eq, Nat.div_mul_right_comm hg_dvd]
    by_contra hnot_dvd_num
    have hg_ne : g ≠ q ^ e := fun h => hnot_dvd_num (h ▸ Nat.gcd_dvd_left _ _)
    have hquot_gt1 : 1 < q ^ e / g := by
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd (pow_pos hq.pos e)
      have hlt : g < q ^ e := lt_of_le_of_ne (Nat.le_of_dvd (pow_pos hq.pos e) hg_dvd) hg_ne
      have hmul_eq : g * (q ^ e / g) = q ^ e := Nat.mul_div_cancel' hg_dvd
      by_contra hle1
      have : q ^ e / g ≤ 1 := by omega
      have : g * (q ^ e / g) ≤ g * 1 := Nat.mul_le_mul_left g this
      omega
    obtain ⟨r, hr_prime, hr_dvd_quot⟩ := Nat.exists_prime_and_dvd (by omega : q ^ e / g ≠ 1)
    have hr_dvd_qe : r ∣ q ^ e := dvd_trans hr_dvd_quot (Nat.div_dvd_of_dvd hg_dvd)
    have hr_eq_q : r = q := (Nat.prime_dvd_prime_iff_eq hr_prime hq).mp (hr_prime.dvd_of_dvd_pow hr_dvd_qe)
    subst hr_eq_q
    exact hnd (hden_mul ▸ dvd_mul_of_dvd_left hr_dvd_quot B.den)
  have hdiv_2k : ¬ q ∣ (bernoulli (2 * k) / (2 * k : ℚ)).den := by
    let e := (2 * k).factorization q
    let u := (2 * k) / q ^ e
    have hdecomp : q ^ e * u = 2 * k := Nat.ordProj_mul_ordCompl_eq_self (2 * k) q
    have hcop_qu : Nat.Coprime q u := Nat.coprime_ordCompl hq (by omega)
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hdecomp; omega
    have hrw : bernoulli (2 * k) / (2 * k : ℚ) =
        (bernoulli (2 * k) / (q : ℚ) ^ e) * ((1 : ℚ) / (u : ℚ)) := by
      have h2k_cast : (2 * (k : ℚ)) = ((q ^ e * u : ℕ) : ℚ) := by
        rw [hdecomp]; push_cast; rfl
      rw [h2k_cast]
      push_cast
      rw [div_mul_eq_div_div, div_eq_mul_one_div]
    rw [hrw]
    refine not_dvd_mul_den hq (hall e (⟨u, hdecomp.symm⟩)).1 ?_
    have hden_u : ((1 : ℚ) / (u : ℚ)).den = u := by
      simpa using rat_den_div_of_coprime (a := 1) hu_ne (Nat.coprime_one_left u)
    rw [hden_u]
    exact hq.coprime_iff_not_dvd.mp hcop_qu
  exact ⟨hnot_den, hdiv_2k, hall⟩

/-! ## Svinin's Bernoulli–Giuga Function `χ(n)` (`arXiv:2607.18607v2`) -/

/-- **Svinin's Bernoulli–Giuga function** (`arXiv:2607.18607v2`, October 2026):
`χ(n) = denom(B_{n-1} / (n - 1)) / (n * denom(B_{n-1} + 1 / n))`. -/
noncomputable def svininChi (n : ℕ) : ℚ :=
  ((bernoulli (n - 1) / ((n - 1 : ℕ) : ℚ)).den : ℚ) /
    ((n : ℚ) * ((bernoulli (n - 1) + 1 / (n : ℚ)).den : ℚ))

/-- Svinin's prime class `P_μ = {p prime : 3 ≤ p ∧ χ(p) = μ}` (`arXiv:2607.18607v2`, §3). -/
def SvininPrimeClass (μ : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ 3 ≤ p ∧ svininChi p = (μ : ℚ)}

/-- Reduced rational representation of `svininChi n` for any `n ≥ 2`. -/
theorem svininChi_eq_reduced_ratio {n : ℕ} (hn : 2 ≤ n) :
    let B := bernoulli (n - 1)
    let g₁ := Nat.gcd B.num.natAbs (n - 1)
    let g₂ := Nat.gcd (B.num * (n : ℤ) + (B.den : ℤ)).natAbs (B.den * n)
    svininChi n = ((((n - 1) / g₁) * g₂ : ℕ) : ℚ) / ((n * n : ℕ) : ℚ) := by
  intro B g₁ g₂
  have hn_ne : n ≠ 0 := by omega
  have hnm1_ne : n - 1 ≠ 0 := by omega
  have hden1 : (B / ((n - 1 : ℕ) : ℚ)).den = ((n - 1) / g₁) * B.den := by
    have hrw : B / ((n - 1 : ℕ) : ℚ) = (B.num : ℚ) / (((n - 1) * B.den : ℕ) : ℚ) := by
      have h1 : (B.num : ℚ) / (B.den : ℚ) / ((n - 1 : ℕ) : ℚ) =
          (B.num : ℚ) / (((n - 1) * B.den : ℕ) : ℚ) := by
        push_cast
        rw [div_div, mul_comm (B.den : ℚ)]
      rwa [Rat.num_div_den B] at h1
    rw [hrw, rat_den_intCast_div_natCast B.num (mul_ne_zero hnm1_ne B.den_nz)]
    have hgcd : Nat.gcd B.num.natAbs ((n - 1) * B.den) = g₁ :=
      B.reduced.symm.gcd_mul_right_cancel_right (n - 1)
    rw [hgcd]
    exact (Nat.div_mul_right_comm (Nat.gcd_dvd_right B.num.natAbs (n - 1)) B.den).symm
  have hden2 : (B + 1 / (n : ℚ)).den = (B.den * n) / g₂ := by
    have hrw : B + 1 / (n : ℚ) =
        ((B.num * (n : ℤ) + (B.den : ℤ) : ℤ) : ℚ) / ((B.den * n : ℕ) : ℚ) := by
      have hD_ne : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
      have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
      have h1 : (B.num : ℚ) / (B.den : ℚ) + 1 / (n : ℚ) =
          ((B.num * (n : ℤ) + (B.den : ℤ) : ℤ) : ℚ) / ((B.den * n : ℕ) : ℚ) := by
        push_cast
        field_simp [hD_ne, hn_q]
      rwa [Rat.num_div_den B] at h1
    rw [hrw]
    exact rat_den_intCast_div_natCast _ (mul_ne_zero B.den_nz hn_ne)
  unfold svininChi
  change ((B / ((n - 1 : ℕ) : ℚ)).den : ℚ) /
      ((n : ℚ) * ((B + 1 / (n : ℚ)).den : ℚ)) = _
  rw [hden1, hden2]
  have hg₂_dvd : g₂ ∣ B.den * n := Nat.gcd_dvd_right _ _
  have hg₂_pos : 0 < g₂ :=
    Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (mul_ne_zero B.den_nz hn_ne))
  have hmul_g₂ : ((B.den * n / g₂ : ℕ) : ℚ) = ((B.den * n : ℕ) : ℚ) / (g₂ : ℚ) := by
    have hnat : (B.den * n / g₂) * g₂ = B.den * n := Nat.div_mul_cancel hg₂_dvd
    have hg₂_ne : (g₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff hg₂_ne]
    exact_mod_cast hnat
  rw [hmul_g₂]
  have hD_ne : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
  have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have hg₂_ne : (g₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hD_ne, hn_q, hg₂_ne]

/-- For every `k ≥ 1`, `(bernoulli (2 * k)).den` is squarefree and its prime factors are
precisely the primes `q` with `(q - 1) ∣ 2 * k`. -/
theorem bernoulli_even_den_prime_iff_and_squarefree {k : ℕ} (hk : 1 ≤ k) :
    Squarefree (bernoulli (2 * k)).den ∧
    ∀ q : ℕ, q.Prime → (q ∣ (bernoulli (2 * k)).den ↔ (q - 1) ∣ 2 * k) := by
  have hiff : ∀ q : ℕ, q.Prime → (q ∣ (bernoulli (2 * k)).den ↔ (q - 1) ∣ 2 * k) := by
    intro q hq
    constructor
    · intro hdvd
      by_contra hnot
      exact not_dvd_den_bernoulli_of_not_dvd hq hnot hdvd
    · intro hdvd
      have : Fact q.Prime := ⟨hq⟩
      exact Bernoulli.dvd_den_bernoulli (by omega) hdvd
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_, hiff⟩
  intro q hq hqq
  have hqd : q ∣ (bernoulli (2 * k)).den := dvd_trans (dvd_mul_left q q) hqq
  have hdvd : (q - 1) ∣ 2 * k := (hiff q hq).mp hqd
  have : Fact q.Prime := ⟨hq⟩
  apply Bernoulli.not_sq_dvd_den_bernoulli (p := q) (by omega) hdvd
  rwa [sq]

/-- **Svinin's Prime Formula (`arXiv:2607.18607v2`, Lemma 1.1 & Eq. 1.2)**:
for every odd prime `p ≥ 3`,
`svininChi p = (((p - 1) / Nat.gcd (bernoulli (p - 1)).num.natAbs (p - 1) : ℕ) : ℚ)`. -/
theorem svininChi_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    svininChi p =
      (((p - 1) / Nat.gcd (bernoulli (p - 1)).num.natAbs (p - 1) : ℕ) : ℚ) := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let k := (p - 1) / 2
  have hk_eq : p - 1 = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  let B := bernoulli (p - 1)
  have hsqD : Squarefree B.den := by
    dsimp [B]; rw [hk_eq]
    exact (bernoulli_even_den_prime_iff_and_squarefree hk1).1
  have hpD : p ∣ B.den := by
    dsimp [B]; rw [hk_eq]
    exact ((bernoulli_even_den_prime_iff_and_squarefree hk1).2 p hp).mpr (by rw [← hk_eq])
  rcases hpD with ⟨m, hm⟩
  have hnot_pm : ¬ (p ∣ m) := by
    intro hpm
    rcases hpm with ⟨m', rfl⟩
    exact Nat.squarefree_iff_prime_squarefree.mp hsqD p hp ⟨m', by rw [hm]; ring⟩
  let g₂ := Nat.gcd (B.num * (p : ℤ) + (B.den : ℤ)).natAbs (B.den * p)
  have hden2 : (B + 1 / (p : ℚ)).den = (B.den * p) / g₂ := by
    have hrw : B + 1 / (p : ℚ) =
        ((B.num * (p : ℤ) + (B.den : ℤ) : ℤ) : ℚ) / ((B.den * p : ℕ) : ℚ) := by
      have hD_ne : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
      have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have h1 : (B.num : ℚ) / (B.den : ℚ) + 1 / (p : ℚ) =
          ((B.num * (p : ℤ) + (B.den : ℤ) : ℤ) : ℚ) / ((B.den * p : ℕ) : ℚ) := by
        push_cast; field_simp [hD_ne, hp_q]
      rwa [Rat.num_div_den B] at h1
    rw [hrw]
    exact rat_den_intCast_div_natCast _ (mul_ne_zero B.den_nz hp.ne_zero)
  have hnot_p_den2 : ¬ p ∣ (B + 1 / (p : ℚ)).den := by
    dsimp [B]; rw [hk_eq]
    exact not_dvd_den_bernoulli_add_inv_prime hp hk1 (by rw [← hk_eq])
  have hg₂_eq : g₂ = p * p := by
    have hp_dvd_lhs : (p : ℤ) ∣ (B.num * (p : ℤ) + (B.den : ℤ)) := by
      rw [hm]; push_cast; exact ⟨B.num + m, by ring⟩
    rcases hp_dvd_lhs with ⟨z, hz⟩
    have hD_mul_p : B.den * p = p * (p * m) := by rw [hm]; ring
    have hz_abs : (B.num * (p : ℤ) + (B.den : ℤ)).natAbs = p * z.natAbs := by
      rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
    have hg₂_split : g₂ = p * Nat.gcd z.natAbs (p * m) := by
      dsimp [g₂]
      rw [hz_abs, hD_mul_p, Nat.gcd_mul_left]
    have hcop_zm : Nat.Coprime z.natAbs m := by
      apply Nat.coprime_of_dvd
      intro r hr hr_z hr_m
      have hr_D : r ∣ B.den := by rw [hm]; exact dvd_mul_of_dvd_right hr_m p
      have hr_sum : (r : ℤ) ∣ (B.num * (p : ℤ) + (B.den : ℤ)) := by
        rw [hz]
        exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hr_z) (p : ℤ)
      have hr_Ap : (r : ℤ) ∣ B.num * (p : ℤ) := by
        have := dvd_sub hr_sum (Int.natCast_dvd_natCast.mpr hr_D)
        simpa using this
      have hr_ne_p : r ≠ p := fun h => hnot_pm (h ▸ hr_m)
      have hr_cop_p : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr hr_ne_p
      have hr_A : r ∣ B.num.natAbs :=
        hr_cop_p.dvd_of_dvd_mul_right (by
          rw [← Int.natAbs_natCast p, ← Int.natAbs_mul]
          exact Int.natCast_dvd.mp hr_Ap)
      exact hr.not_dvd_one (B.reduced.gcd_eq_one ▸ Nat.dvd_gcd hr_A hr_D)
    have hgcd_pm : Nat.gcd z.natAbs (p * m) = Nat.gcd z.natAbs p := by
      rw [mul_comm p m]
      exact hcop_zm.symm.gcd_mul_left_cancel_right p
    have hg₂_p : g₂ = p * Nat.gcd z.natAbs p := by rw [hg₂_split, hgcd_pm]
    have hp_dvd_z : p ∣ z.natAbs := by
      by_contra hnot_pz
      have hcop_zp : Nat.Coprime z.natAbs p := (hp.coprime_iff_not_dvd.mpr hnot_pz).symm
      rw [hcop_zp.gcd_eq_one, mul_one] at hg₂_p
      have hden_val : (B + 1 / (p : ℚ)).den = p * m := by
        rw [hden2, hD_mul_p, hg₂_p, Nat.mul_div_right _ hp.pos]
      exact hnot_p_den2 (hden_val ▸ dvd_mul_right p m)
    rw [hg₂_p, Nat.gcd_eq_right hp_dvd_z]
  have hred : svininChi p =
      ((((p - 1) / Nat.gcd B.num.natAbs (p - 1)) * g₂ : ℕ) : ℚ) / ((p * p : ℕ) : ℚ) :=
    svininChi_eq_reduced_ratio (n := p) (by omega)
  rw [hred, hg₂_eq]
  push_cast
  exact mul_div_cancel_right₀ _ (by positivity)

/-- **Svinin's Unified Giuga–Bernoulli Integrality Theorem (`arXiv:2607.18607v2`, Theorem 1.6)**:
for every odd integer `n ≥ 3`, `(svininChi n).den = 1` (i.e. `χ(n) ∈ ℤ`) if and only if
`n` is prime or a counterexample to Giuga's conjecture (`n.Prime ∨ IsGiugaCounterexample n`). -/
theorem svininChi_int_iff_prime_or_giugaCounterexample {n : ℕ} (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    (svininChi n).den = 1 ↔ n.Prime ∨ IsGiugaCounterexample n := by
  let k := (n - 1) / 2
  have hk_eq : n - 1 = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  let B := bernoulli (n - 1)
  have hD_info : Squarefree B.den ∧ ∀ q : ℕ, q.Prime → (q ∣ B.den ↔ (q - 1) ∣ (n - 1)) := by
    dsimp [B]; rw [hk_eq]
    simpa [← hk_eq] using bernoulli_even_den_prime_iff_and_squarefree hk1
  let g₁ := Nat.gcd B.num.natAbs (n - 1)
  let c := (n - 1) / g₁
  let g₂ := Nat.gcd (B.num * (n : ℤ) + (B.den : ℤ)).natAbs (B.den * n)
  have hred : svininChi n = ((c * g₂ : ℕ) : ℚ) / ((n * n : ℕ) : ℚ) :=
    svininChi_eq_reduced_ratio (by omega)
  have hc_dvd : c ∣ (n - 1) := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hcop_nm1_n : Nat.Coprime (n - 1) n := by
    rw [show n = (n - 1) + 1 by omega]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right _)
  have hcop_cn : Nat.Coprime c n := hcop_nm1_n.coprime_dvd_left hc_dvd
  have hcop_cn2 : Nat.Coprime c (n * n) := hcop_cn.mul_right hcop_cn
  have hden_iff : (svininChi n).den = 1 ↔ n * n ∣ g₂ := by
    have hcast_cg : ((c * g₂ : ℕ) : ℚ) = (((c * g₂ : ℕ) : ℤ) : ℚ) := rfl
    have hnn_ne : n * n ≠ 0 := mul_ne_zero (by omega) (by omega)
    rw [hred, hcast_cg, rat_den_intCast_div_natCast ((c * g₂ : ℕ) : ℤ) hnn_ne, Int.natAbs_natCast]
    have hnn_pos : 0 < n * n := by positivity
    constructor
    · intro h1
      have hg_dvd : Nat.gcd (c * g₂) (n * n) ∣ n * n := Nat.gcd_dvd_right _ _
      have hmul := Nat.div_mul_cancel hg_dvd
      rw [h1, one_mul] at hmul
      have hdvd_cg : n * n ∣ c * g₂ := hmul ▸ Nat.gcd_dvd_left _ _
      exact hcop_cn2.symm.dvd_of_dvd_mul_left hdvd_cg
    · intro hdvd
      have hdvd_cg : n * n ∣ c * g₂ := dvd_mul_of_dvd_right hdvd c
      rw [Nat.gcd_eq_right hdvd_cg, Nat.div_self hnn_pos]
  rw [hden_iff]
  constructor
  · intro hnn_g₂
    have hnn_Dn : n * n ∣ B.den * n := dvd_trans hnn_g₂ (Nat.gcd_dvd_right _ _)
    have hn_D : n ∣ B.den := by
      rcases hnn_Dn with ⟨u, hu⟩
      refine ⟨u, Nat.mul_right_cancel (by omega : 0 < n) ?_⟩
      linarith
    have hsq_n : Squarefree n := hD_info.1.squarefree_of_dvd hn_D
    have hcarm_cond : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) := by
      intro p hp
      exact (hD_info.2 p (Nat.prime_of_mem_primeFactors hp)).mp
        (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hn_D)
    rcases hn_D with ⟨m, hm⟩
    have hcop_nm : Nat.Coprime n m := by
      apply Nat.coprime_of_dvd
      intro r hr hr_n hr_m
      exact Nat.squarefree_iff_prime_squarefree.mp hD_info.1 r hr
        (by
          rcases hr_n with ⟨n', rfl⟩
          rcases hr_m with ⟨m', rfl⟩
          exact ⟨n' * m', by rw [hm]; ring⟩)
    have hnn_sum : ((n * n : ℕ) : ℤ) ∣ (B.num * (n : ℤ) + (B.den : ℤ)) :=
      Int.natCast_dvd.mpr (dvd_trans hnn_g₂ (Nat.gcd_dvd_left _ _))
    have hn_Am : (n : ℤ) ∣ (B.num + (m : ℤ)) := by
      rcases hnn_sum with ⟨z, hz⟩
      have hfactor : (n : ℤ) * (B.num + (m : ℤ)) = (n : ℤ) * ((n : ℤ) * z) := by
        calc (n : ℤ) * (B.num + (m : ℤ)) = B.num * (n : ℤ) + ((n * m : ℕ) : ℤ) := by
              push_cast; ring
          _ = B.num * (n : ℤ) + (B.den : ℤ) := by rw [← hm]
          _ = (n : ℤ) * ((n : ℤ) * z) := by
              rw [hz]; push_cast; ring
      exact ⟨z, mul_left_cancel₀ (by positivity : (n : ℤ) ≠ 0) hfactor⟩
    by_cases hp_n : n.Prime
    · exact Or.inl hp_n
    · right
      refine ⟨hp_n, (isGiugaCounterexample_iff (by omega) hp_n).mpr ⟨⟨hp_n, by omega, ?_⟩,
        ⟨hp_n, by omega, hsq_n, hcarm_cond⟩⟩⟩
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      let n' := n / p
      have hpn' : p * n' = n := Nat.mul_div_cancel' hpn
      have hp_Am : (p : ℤ) ∣ (B.num + (m : ℤ)) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpn) hn_Am
      -- Also p ∣ (B.num + n' * m) from von Staudt-Clausen on B + 1/p:
      have hnot_p_denp : ¬ p ∣ (B + 1 / (p : ℚ)).den := by
        dsimp [B]; rw [hk_eq]
        exact not_dvd_den_bernoulli_add_inv_prime hp_prime hk1
          (by rw [← hk_eq]; exact hcarm_cond p hp)
      have hBp_rw : B + 1 / (p : ℚ) =
          ((B.num + ((n' * m : ℕ) : ℤ) : ℤ) : ℚ) / ((p * (n' * m) : ℕ) : ℚ) := by
        have hD_eq : B.den = p * (n' * m) := by rw [hm, ← hpn', mul_assoc]
        have hD_ne : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
        have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        have hnm_ne : (n' : ℚ) * (m : ℚ) ≠ 0 := by
          have : n' * m ≠ 0 := by intro h0; rw [hD_eq, h0, mul_zero] at hD_ne; norm_num at hD_ne
          exact_mod_cast this
        have h1 : (B.num : ℚ) / (B.den : ℚ) + 1 / (p : ℚ) =
            ((B.num + ((n' * m : ℕ) : ℤ) : ℤ) : ℚ) / ((p * (n' * m) : ℕ) : ℚ) := by
          rw [hD_eq]; push_cast
          have hn'_q : (n' : ℚ) ≠ 0 := (mul_ne_zero_iff.mp hnm_ne).1
          have hm_q : (m : ℚ) ≠ 0 := (mul_ne_zero_iff.mp hnm_ne).2
          field_simp [hp_q, hn'_q, hm_q]
        rwa [Rat.num_div_den B] at h1
      have hnm_ne : p * (n' * m) ≠ 0 := by
        have hD_eq : B.den = p * (n' * m) := by rw [hm, ← hpn', mul_assoc]
        rw [← hD_eq]; exact B.den_nz
      have hdenp_eq := rat_den_intCast_div_natCast (B.num + ((n' * m : ℕ) : ℤ)) hnm_ne
      rw [← hBp_rw] at hdenp_eq
      have hp_Anm : (p : ℤ) ∣ (B.num + ((n' * m : ℕ) : ℤ)) := by
        by_contra hnot_div
        have hnot_abs : ¬ p ∣ (B.num + ((n' * m : ℕ) : ℤ)).natAbs :=
          fun hd => hnot_div (Int.natCast_dvd.mpr hd)
        have hnot_p_gcd : ¬ p ∣ Nat.gcd (B.num + ((n' * m : ℕ) : ℤ)).natAbs (p * (n' * m)) :=
          fun hd => hnot_abs (dvd_trans hd (Nat.gcd_dvd_left _ _))
        have hp_quot : p ∣ (p * (n' * m)) /
            Nat.gcd (B.num + ((n' * m : ℕ) : ℤ)).natAbs (p * (n' * m)) := by
          let gg := Nat.gcd (B.num + ((n' * m : ℕ) : ℤ)).natAbs (p * (n' * m))
          have hgg_dvd : gg ∣ p * (n' * m) := Nat.gcd_dvd_right _ _
          have hcop_p_gg : Nat.Coprime p gg := hp_prime.coprime_iff_not_dvd.mpr hnot_p_gcd
          have hgg_nm : gg ∣ n' * m := hcop_p_gg.symm.dvd_of_dvd_mul_left hgg_dvd
          rw [Nat.mul_div_assoc p hgg_nm]
          exact dvd_mul_right p _
        exact hnot_p_denp (hdenp_eq ▸ hp_quot)
      have hp_diff : (p : ℤ) ∣ (((n' : ℤ) - 1) * (m : ℤ)) := by
        have hsub := dvd_sub hp_Anm hp_Am
        have hrw_sub : (B.num + ((n' * m : ℕ) : ℤ)) - (B.num + (m : ℤ)) =
            ((n' : ℤ) - 1) * (m : ℤ) := by push_cast; ring
        rwa [hrw_sub] at hsub
      have hcop_pm : Nat.Coprime p m := hcop_nm.coprime_dvd_left hpn
      have hn'_pos : 1 ≤ n' := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp_prime.pos
      have hp_n'1_abs : p ∣ (n' - 1) := by
        have hdvd_abs : p ∣ (((n' : ℤ) - 1) * (m : ℤ)).natAbs := Int.natCast_dvd.mp hp_diff
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_abs
        have hd1 : p ∣ ((n' : ℤ) - 1).natAbs := hcop_pm.dvd_of_dvd_mul_right hdvd_abs
        have hsub_abs : ((n' : ℤ) - 1).natAbs = n' - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub hn'_pos, Int.natAbs_natCast]
        rwa [hsub_abs] at hd1
      exact hp_n'1_abs
  · rintro (hp_n | hgiuga)
    · have hchi := svininChi_prime hp_n hn3
      have hden1 : (svininChi n).den = 1 := by
        rw [hchi]; simp
      exact hden_iff.mp hden1
    · obtain ⟨hweak, hcarm⟩ := (isGiugaCounterexample_iff (by omega) hgiuga.1).mp hgiuga.2
      have hsq_n : Squarefree n := hcarm.2.2.1
      have hn_D : n ∣ B.den := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq_n]
        refine prod_primes_dvd_of_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p hp => ?_)
        exact (hD_info.2 p (Nat.prime_of_mem_primeFactors hp)).mpr (hcarm.2.2.2 p hp)
      rcases hn_D with ⟨m, hm⟩
      have hn_Dn : n * n ∣ B.den * n := by
        rw [hm]; exact ⟨m, by ring⟩
      have hn_Am : (n : ℤ) ∣ (B.num + (m : ℤ)) := by
        suffices hnat : n ∣ (B.num + (m : ℤ)).natAbs from Int.natCast_dvd.mpr hnat
        rw [← Nat.prod_primeFactors_of_squarefree hsq_n]
        refine prod_primes_dvd_of_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p hp => ?_)
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hpn := Nat.dvd_of_mem_primeFactors hp
        let n' := n / p
        have hpn' : p * n' = n := Nat.mul_div_cancel' hpn
        have hnot_p_denp : ¬ p ∣ (B + 1 / (p : ℚ)).den := by
          dsimp [B]; rw [hk_eq]
          exact not_dvd_den_bernoulli_add_inv_prime hp_prime hk1
            (by rw [← hk_eq]; exact hcarm.2.2.2 p hp)
        have hBp_rw : B + 1 / (p : ℚ) =
            ((B.num + ((n' * m : ℕ) : ℤ) : ℤ) : ℚ) / ((p * (n' * m) : ℕ) : ℚ) := by
          have hD_eq : B.den = p * (n' * m) := by rw [hm, ← hpn', mul_assoc]
          have hD_ne : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
          have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
          have hnm_ne : (n' : ℚ) * (m : ℚ) ≠ 0 := by
            have : n' * m ≠ 0 := by intro h0; rw [hD_eq, h0, mul_zero] at hD_ne; norm_num at hD_ne
            exact_mod_cast this
          have h1 : (B.num : ℚ) / (B.den : ℚ) + 1 / (p : ℚ) =
              ((B.num + ((n' * m : ℕ) : ℤ) : ℤ) : ℚ) / ((p * (n' * m) : ℕ) : ℚ) := by
            rw [hD_eq]; push_cast
            have hn'_q : (n' : ℚ) ≠ 0 := (mul_ne_zero_iff.mp hnm_ne).1
            have hm_q : (m : ℚ) ≠ 0 := (mul_ne_zero_iff.mp hnm_ne).2
            field_simp [hp_q, hn'_q, hm_q]
          rwa [Rat.num_div_den B] at h1
        have hnm_ne : p * (n' * m) ≠ 0 := by
          have hD_eq : B.den = p * (n' * m) := by rw [hm, ← hpn', mul_assoc]
          rw [← hD_eq]; exact B.den_nz
        have hdenp_eq := rat_den_intCast_div_natCast (B.num + ((n' * m : ℕ) : ℤ)) hnm_ne
        rw [← hBp_rw] at hdenp_eq
        have hp_Anm : (p : ℤ) ∣ (B.num + ((n' * m : ℕ) : ℤ)) := by
          by_contra hnot_div
          have hnot_abs : ¬ p ∣ (B.num + ((n' * m : ℕ) : ℤ)).natAbs :=
            fun hd => hnot_div (Int.natCast_dvd.mpr hd)
          have hnot_p_gcd : ¬ p ∣ Nat.gcd (B.num + ((n' * m : ℕ) : ℤ)).natAbs (p * (n' * m)) :=
            fun hd => hnot_abs (dvd_trans hd (Nat.gcd_dvd_left _ _))
          have hp_quot : p ∣ (p * (n' * m)) /
              Nat.gcd (B.num + ((n' * m : ℕ) : ℤ)).natAbs (p * (n' * m)) := by
            let gg := Nat.gcd (B.num + ((n' * m : ℕ) : ℤ)).natAbs (p * (n' * m))
            have hgg_dvd : gg ∣ p * (n' * m) := Nat.gcd_dvd_right _ _
            have hcop_p_gg : Nat.Coprime p gg := hp_prime.coprime_iff_not_dvd.mpr hnot_p_gcd
            have hgg_nm : gg ∣ n' * m := hcop_p_gg.symm.dvd_of_dvd_mul_left hgg_dvd
            rw [Nat.mul_div_assoc p hgg_nm]
            exact dvd_mul_right p _
          exact hnot_p_denp (hdenp_eq ▸ hp_quot)
        have hn'_pos : 1 ≤ n' := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp_prime.pos
        have hp_n'1 : (p : ℤ) ∣ ((n' : ℤ) - 1) := by
          have := Int.natCast_dvd_natCast.mpr (hweak.2.2 p hp)
          rwa [Nat.cast_sub hn'_pos, Nat.cast_one] at this
        have hp_diff : (p : ℤ) ∣ (((n' : ℤ) - 1) * (m : ℤ)) := dvd_mul_of_dvd_left hp_n'1 _
        have hp_Am_z : (p : ℤ) ∣ (B.num + (m : ℤ)) := by
          have := dvd_sub hp_Anm hp_diff
          have hrw_sub : (B.num + ((n' * m : ℕ) : ℤ)) - ((n' : ℤ) - 1) * (m : ℤ) =
              B.num + (m : ℤ) := by push_cast; ring
          rwa [hrw_sub] at this
        exact Int.natCast_dvd.mp hp_Am_z
      have hnn_sum : n * n ∣ (B.num * (n : ℤ) + (B.den : ℤ)).natAbs := by
        apply Int.natCast_dvd.mp
        rcases hn_Am with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        calc B.num * (n : ℤ) + (B.den : ℤ) = (n : ℤ) * (B.num + (m : ℤ)) := by
              rw [hm]; push_cast; ring
          _ = ((n * n : ℕ) : ℤ) * z := by rw [hz]; push_cast; ring
      exact Nat.dvd_gcd hnn_sum hn_Dn

/-! ## Adams–von Staudt–Clausen Obstruction & Resolution of Svinin's Conjecture -/

/-- **Adams–von Staudt–Clausen Closure Theorem for Svinin's Prime Classes `P_μ`**:
if `p ∈ SvininPrimeClass μ`, then:
1. `2 ∣ μ` and `μ ∣ (p - 1)`,
2. for every prime `q ∣ μ`: `(q - 1) ∣ (p - 1)` and `∀ a : ℕ, q ^ a ∣ (p - 1) ↔ q ^ a ∣ μ`,
3. for every prime `r ∣ (p - 1)`: if `(r - 1) ∣ (p - 1)` then `r ∣ μ`. -/
theorem svininPrimeClass_obstruction {μ p : ℕ} (hp_cls : p ∈ SvininPrimeClass μ) :
    2 ∣ μ ∧ μ ∣ (p - 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ μ →
      ((q - 1) ∣ (p - 1)) ∧ (∀ a : ℕ, q ^ a ∣ (p - 1) ↔ q ^ a ∣ μ)) ∧
    (∀ r : ℕ, r.Prime → r ∣ (p - 1) → (r - 1) ∣ (p - 1) → r ∣ μ) := by
  rcases hp_cls with ⟨hp, hp3, hchi⟩
  rw [svininChi_prime hp hp3] at hchi
  have hmu_eq : (p - 1) / Nat.gcd (bernoulli (p - 1)).num.natAbs (p - 1) = μ :=
    Nat.cast_injective hchi
  let B := bernoulli (p - 1)
  let g := Nat.gcd B.num.natAbs (p - 1)
  have hg_dvd_pm1 : g ∣ (p - 1) := Nat.gcd_dvd_right _ _
  have hg_dvd_A : g ∣ B.num.natAbs := Nat.gcd_dvd_left _ _
  have hgmu : g * μ = p - 1 := by
    rw [← hmu_eq]
    exact Nat.mul_div_cancel' hg_dvd_pm1
  have hmu_dvd_pm1 : μ ∣ (p - 1) := ⟨g, by rw [← hgmu, mul_comm]⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let k := (p - 1) / 2
  have hk_eq : p - 1 = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hnot_vsc : ∀ r : ℕ, r.Prime → (r - 1) ∣ (p - 1) → ¬ (r ∣ g) := by
    intro r hr hrdvd hrg
    have : Fact r.Prime := ⟨hr⟩
    have hnotA : ¬ ((r : ℤ) ∣ B.num) := by
      dsimp [B]; rw [hk_eq]
      exact Bernoulli.not_dvd_num_bernoulli (p := r) (by omega) (by rwa [← hk_eq])
    exact hnotA (Int.natCast_dvd.mpr (dvd_trans hrg hg_dvd_A))
  have h2_mu : 2 ∣ μ := by
    have h2_pm1 : 2 ∣ (p - 1) := ⟨k, hk_eq⟩
    rw [← hgmu] at h2_pm1
    have hnot2g : ¬ (2 ∣ g) := hnot_vsc 2 Nat.prime_two (one_dvd _)
    exact (Nat.prime_two.dvd_mul.mp h2_pm1).resolve_left hnot2g
  have hrev : ∀ r : ℕ, r.Prime → r ∣ (p - 1) → (r - 1) ∣ (p - 1) → r ∣ μ := by
    intro r hr hr_pm1 hrm1
    rw [← hgmu] at hr_pm1
    exact (hr.dvd_mul.mp hr_pm1).resolve_left (hnot_vsc r hr hrm1)
  refine ⟨h2_mu, hmu_dvd_pm1, ?_, hrev⟩
  intro q hq hq_mu
  have hqm1_pm1 : (q - 1) ∣ (p - 1) := by
    by_contra hnot_qm1
    let e := (p - 1).factorization q
    have hqe_pm1 : q ^ e ∣ (p - 1) := Nat.ordProj_dvd (p - 1) q
    have hnot_qe1 : ¬ (q ^ (e + 1) ∣ (p - 1)) := by
      have hcop := Nat.coprime_ordCompl hq (by omega : p - 1 ≠ 0)
      intro hdvd
      have hdecomp : q ^ e * ((p - 1) / q ^ e) = p - 1 :=
        Nat.ordProj_mul_ordCompl_eq_self (p - 1) q
      rw [← hdecomp, pow_succ] at hdvd
      rcases hdvd with ⟨u, hu⟩
      have hq_ord : q ∣ ((p - 1) / q ^ e) := by
        refine ⟨u, Nat.mul_left_cancel (pow_pos hq.pos e) ?_⟩
        linarith
      exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hq_ord)
    have hadams : q ^ e ∣ B.num.natAbs := by
      dsimp [B]; rw [hk_eq]
      exact ((adams_bernoulli_theorem hq hk1 (by rwa [← hk_eq])).2.2 e (by rwa [← hk_eq])).2
    have hqe_g : q ^ e ∣ g := Nat.dvd_gcd hadams hqe_pm1
    have hqe1_pm1 : q ^ (e + 1) ∣ (p - 1) := by
      rw [← hgmu, pow_succ]
      exact Nat.mul_dvd_mul hqe_g hq_mu
    exact hnot_qe1 hqe1_pm1
  have hnot_qg : ¬ (q ∣ g) := hnot_vsc q hq hqm1_pm1
  have hcop_qg : Nat.Coprime q g := hq.coprime_iff_not_dvd.mpr hnot_qg
  refine ⟨hqm1_pm1, fun a => ?_⟩
  constructor
  · intro hqa_pm1
    rw [← hgmu] at hqa_pm1
    exact (hcop_qg.pow_left a).dvd_of_dvd_mul_left hqa_pm1
  · intro hqa_mu
    exact dvd_trans hqa_mu hmu_dvd_pm1

/-- **Master Empty-Class Criterion**: `SvininPrimeClass μ = ∅` whenever either `¬ (2 ∣ μ)` or
there exist primes `q ∣ μ` and `r` and `a ≥ 1` such that `r ^ a ∣ (q - 1)`, `¬ (r ^ a ∣ μ)`, and
`(r - 1) ∣ μ ∨ (r - 1) ∣ (q - 1)`. -/
theorem svininPrimeClass_empty_of_obstruction {μ : ℕ}
    (h : ¬ (2 ∣ μ) ∨ ∃ q : ℕ, q.Prime ∧ q ∣ μ ∧
      ∃ r : ℕ, r.Prime ∧ ∃ a : ℕ, 1 ≤ a ∧ r ^ a ∣ (q - 1) ∧ ¬ (r ^ a ∣ μ) ∧
        ((r - 1) ∣ μ ∨ (r - 1) ∣ (q - 1))) :
    SvininPrimeClass μ = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp_cls
  obtain ⟨h2_mu, hmu_pm1, hadams, hrev⟩ := svininPrimeClass_obstruction hp_cls
  rcases h with hodd | ⟨q, hq, hq_mu, r, hr, a, ha1, hra_qm1, hnot_ra_mu, hrm1⟩
  · exact hodd h2_mu
  · have hqm1_pm1 : (q - 1) ∣ (p - 1) := (hadams q hq hq_mu).1
    have hra_pm1 : r ^ a ∣ (p - 1) := dvd_trans hra_qm1 hqm1_pm1
    have hr_pm1 : r ∣ (p - 1) := dvd_trans (dvd_pow_self r (by omega : a ≠ 0)) hra_pm1
    have hrm1_pm1 : (r - 1) ∣ (p - 1) := by
      rcases hrm1 with h1 | h2
      · exact dvd_trans h1 hmu_pm1
      · exact dvd_trans h2 hqm1_pm1
    have hr_mu : r ∣ μ := hrev r hr hr_pm1 hrm1_pm1
    have hra_mu : r ^ a ∣ μ := ((hadams r hr hr_mu).2 a).mp hra_pm1
    exact hnot_ra_mu hra_mu

/-- **Unconditional Resolution of Svinin's October 2026 Conjecture (`arXiv:2607.18607v2`, §§3–4)**:
the prime class `P_{10}` is empty (`SvininPrimeClass 10 = ∅`). -/
theorem svininPrimeClass_ten_empty : SvininPrimeClass 10 = ∅ :=
  svininPrimeClass_empty_of_obstruction
    (Or.inr ⟨5, by norm_num, by norm_num, 2, Nat.prime_two, 2, by omega,
      by norm_num, by norm_num, Or.inl (one_dvd _)⟩)

/-- **Infinite Empty-Class Theorem for `P_{2q}` (`arXiv:2607.18607v2`, §4)**:
for every prime `q ≥ 5` with `q % 12 ≠ 11` (i.e. `q ≡ 1 (mod 4)` or `q ≡ 1 (mod 3)`),
`SvininPrimeClass (2 * q) = ∅`. -/
theorem svininPrimeClass_two_mul_prime_empty {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hmod12 : q % 12 ≠ 11) : SvininPrimeClass (2 * q) = ∅ := by
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hq_mod3_ne0 : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hq).mp
      (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hdich : 4 ∣ (q - 1) ∨ 3 ∣ (q - 1) := by
    have hrem : q % 12 = 1 ∨ q % 12 = 5 ∨ q % 12 = 7 := by omega
    rcases hrem with h1 | h5 | h7
    · exact Or.inl (Nat.dvd_of_mod_eq_zero (by omega))
    · exact Or.inl (Nat.dvd_of_mod_eq_zero (by omega))
    · exact Or.inr (Nat.dvd_of_mod_eq_zero (by omega))
  rcases hdich with h4 | h3
  · apply svininPrimeClass_empty_of_obstruction
    refine Or.inr ⟨q, hq, dvd_mul_left q 2, 2, Nat.prime_two, 2, by omega, h4, ?_,
      Or.inl (one_dvd _)⟩
    intro h4_2q
    rcases h4_2q with ⟨u, hu⟩
    have : 2 ∣ q := ⟨u, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp this
    omega
  · apply svininPrimeClass_empty_of_obstruction
    refine Or.inr ⟨q, hq, dvd_mul_left q 2, 3, by norm_num, 1, by omega, by simpa using h3, ?_,
      Or.inl (dvd_mul_right 2 q)⟩
    simp only [pow_one]
    intro h3_2q
    rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3_2q with h32 | h3q
    · have := Nat.le_of_dvd (by omega) h32
      omega
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hq).mp h3q
      omega

/-- **Complete Empty-Class Classification up to `μ ≤ 50`**: every odd `μ` has
`SvininPrimeClass μ = ∅`, and all nine missing even values
`μ ∈ {10, 14, 26, 28, 30, 34, 38, 44, 50}` in Svinin's empirical range satisfy
`SvininPrimeClass μ = ∅`. -/
theorem svininPrimeClass_empty_even_le_fifty :
    (∀ μ : ℕ, μ % 2 = 1 → SvininPrimeClass μ = ∅) ∧
    SvininPrimeClass 10 = ∅ ∧
    SvininPrimeClass 14 = ∅ ∧
    SvininPrimeClass 26 = ∅ ∧
    SvininPrimeClass 28 = ∅ ∧
    SvininPrimeClass 30 = ∅ ∧
    SvininPrimeClass 34 = ∅ ∧
    SvininPrimeClass 38 = ∅ ∧
    SvininPrimeClass 44 = ∅ ∧
    SvininPrimeClass 50 = ∅ := by
  refine ⟨fun μ hodd => svininPrimeClass_empty_of_obstruction (Or.inl (by omega)),
    svininPrimeClass_ten_empty,
    svininPrimeClass_empty_of_obstruction
      (Or.inr ⟨7, by norm_num, by norm_num, 3, by norm_num, 1, by omega,
        by norm_num, by norm_num, Or.inl (by norm_num)⟩),
    svininPrimeClass_empty_of_obstruction
      (Or.inr ⟨13, by norm_num, by norm_num, 2, Nat.prime_two, 2, by omega,
        by norm_num, by norm_num, Or.inl (one_dvd _)⟩),
    svininPrimeClass_empty_of_obstruction
      (Or.inr ⟨7, by norm_num, by norm_num, 3, by norm_num, 1, by omega,
        by norm_num, by norm_num, Or.inl (by norm_num)⟩),
    svininPrimeClass_empty_of_obstruction
      (Or.inr ⟨5, by norm_num, by norm_num, 2, Nat.prime_two, 2, by omega,
        by norm_num, by norm_num, Or.inl (one_dvd _)⟩),
    svininPrimeClass_empty_of_obstruction
      (Or.inr ⟨17, by norm_num, by norm_num, 2, Nat.prime_two, 2, by omega,
        by norm_num, by norm_num, Or.inl (one_dvd _)⟩),
    svininPrimeClass_empty_of_obstruction
      (Or.inr ⟨19, by norm_num, by norm_num, 3, by norm_num, 1, by omega,
        by norm_num, by norm_num, Or.inl (by norm_num)⟩),
    svininPrimeClass_empty_of_obstruction
      (Or.inr ⟨11, by norm_num, by norm_num, 5, by norm_num, 1, by omega,
        by norm_num, by norm_num, Or.inl (by norm_num)⟩),
    svininPrimeClass_empty_of_obstruction
      (Or.inr ⟨5, by norm_num, by norm_num, 2, Nat.prime_two, 2, by omega,
        by norm_num, by norm_num, Or.inl (one_dvd _)⟩)⟩

end TruthMines.GiugaPrimalityConjecture
