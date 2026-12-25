module

public import TruthMines.Results.PrimitiveWeirdPrimePowers.DefsAndBinaryBasis
public import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Structural Reduction and Partial Settlement of Hasler's Weird Primitivity Conjecture

On OEIS `A002975` (M. F. Hasler, Aug 20, 2014 and Jan 25, 2020) and in Open Question 6.4 of
Amato, Hasler, Melfi, and Parton, *"Primitive abundant and weird numbers with many prime factors"*
(*Journal of Number Theory* 201 (2019), 436–459, `arXiv:1802.07178`), the authors ask:

> **Open Question 6.4 (Hasler's Conjecture)**: *Is a weird number `w` primitive if and only if
> `w / P⁺(w)` (divided by its largest prime factor) is not weird?*

This module establishes three unconditional theorems advancing Open Question 6.4:

1. **Deficiency Equivalence & Repeated-Odd-Prime Jump Obstruction
   (`hasler_counterexample_jump_obstruction`)**:
   For any weird number `w`, `w / P⁺(w)` is not weird if and only if `w / P⁺(w)` is strictly
   deficient. Moreover, if `w` is a non-primitive weird counterexample (`IsWeird w`,
   `¬ IsPrimitiveWeird w`, and `¬ IsWeird (w / P⁺(w))`), then for `q = P⁺(w)` there exists an
   **odd** prime `r` (`3 ≤ r < q`) such that `r^2 ∣ w`, `IsWeird (w / r)`, and
   `q * σ(q^(v_q(w) - 1)) < r * σ(r^(v_r(w) - 1))`.
2. **Arbitrary-`ω` Settlement Without Repeated Odd Primes Below `P⁺(w)`
   (`hasler_primitivity_iff_of_no_odd_prime_sq_lt_max`)**:
   For every weird number `w` (with arbitrarily many prime factors) that has no odd prime `r < P⁺(w)`
   with `r^2 ∣ w` — in particular, every weird number of the form `2^k * p₁ * ⋯ * p_m * q^c` for
   arbitrary `k ≥ 1`, `m ≥ 0`, `c ≥ 1` — `w` is primitive weird if and only if `w / P⁺(w)` is not
   weird.
3. **Closed-Form Polynomial Semiperfectness of `2^k * p^2 * q` and Complete Three-Prime
   `b ≤ 2` Settlement (`hasler_primitivity_iff_two_pow_prime_le_sq_prime_pow`)**:
   Whenever `2^k * p` is deficient and `2^k * p * q` is abundant (`k ≥ 1`, `3 ≤ p < q` primes),
   `2^k * p^2 * q` is **always semiperfect** via an explicit two-branch polynomial identity over
   `{1, p, q, p^2}` with coefficients bounded by `2^(k+1) - 1`. Combined with the jump inequality
   excluding `c ≥ 2` at `b = 2`, Hasler's conjecture holds unconditionally for all weird numbers
   `w = 2^k * p^b * q^c` with `k ≥ 1`, `1 ≤ b ≤ 2`, `c ≥ 1`, and odd primes `3 ≤ p < q`.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.Results.PrimitiveWeirdPrimePowers

/-! ## Deficiency Equivalence and Repeated-Odd-Prime Jump Obstruction -/

private theorem prime_factorization_eq_zero_of_ne {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    p.factorization q = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
    hne ((hp.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one).symm

theorem two_le_of_isWeird {w : ℕ} (hw : IsWeird w) : 2 ≤ w := by
  rcases hw with ⟨⟨hw1, hgt⟩, _⟩
  by_cases hw_eq1 : w = 1
  · subst hw_eq1
    simp at hgt
  · omega

theorem div_maxPrimeFactor_mem_properDivisors {w : ℕ} (hw : 2 ≤ w) :
    w / maxPrimeFactor w ∈ w.properDivisors := by
  have hqp : Nat.Prime (maxPrimeFactor w) := maxPrimeFactor_prime hw
  have hqd : maxPrimeFactor w ∣ w := maxPrimeFactor_dvd hw
  refine Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hqd, ?_⟩
  exact Nat.div_lt_self (by omega) hqp.one_lt

/-- For any weird number `w`, `w / P⁺(w)` is not weird if and only if `w / P⁺(w)` is strictly
deficient. -/
theorem not_isWeird_div_maxPrimeFactor_iff_isDeficient {w : ℕ} (hw : IsWeird w) :
    ¬ IsWeird (w / maxPrimeFactor w) ↔ IsDeficient (w / maxPrimeFactor w) := by
  have hw2 : 2 ≤ w := two_le_of_isWeird hw
  have hdvd : w / maxPrimeFactor w ∣ w := Nat.div_dvd_of_dvd (maxPrimeFactor_dvd hw2)
  constructor
  · intro hnot
    exact (isWeird_or_isDeficient_of_dvd_isWeird hw hdvd).resolve_left hnot
  · intro hdef hwd
    have h1 := hdef.2
    have h2 := hwd.1.2
    omega

/-- Forward direction of Hasler's characterization: if `w` is primitive weird, then
`w / P⁺(w)` is not weird. -/
theorem IsPrimitiveWeird.not_isWeird_div_maxPrimeFactor {w : ℕ} (hpw : IsPrimitiveWeird w) :
    ¬ IsWeird (w / maxPrimeFactor w) :=
  hpw.2 _ (div_maxPrimeFactor_mem_properDivisors (two_le_of_isWeird hpw.1))

/-- Every odd prime factor `q` of an even weird number `w` with `2^a ∣ w` (`a ≥ 1`) satisfies
`2^(a+1) - 1 < q`. -/
theorem two_pow_succ_pred_lt_odd_prime_of_isWeird
    {w a q : ℕ} (hw : IsWeird w) (ha : 1 ≤ a) (h2d : 2 ^ a ∣ w)
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqd : q ∣ w) :
    2 ^ (a + 1) - 1 < q := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime (2 ^ a) q := coprime_two_pow_of_odd a hq_odd
  have hdvd : 2 ^ a * q ∣ w := hcop.mul_dvd_of_dvd_of_dvd h2d hqd
  by_contra hle
  push Not at hle
  rcases isWeird_or_isDeficient_of_dvd_isWeird hw hdvd with hw_sub | hdef_sub
  · have hw_sub' : IsWeird (2 ^ a * q ^ 1) := by simpa using hw_sub
    exact not_isWeird_two_pow_mul_odd_prime_pow (a := a) (b := 1) hq hq_odd hw_sub'
  · set S : ℕ := 2 ^ (a + 1) - 1
    have hS_add : S + 1 = 2 * 2 ^ a := by
      have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow (a + 1) 2 (by decide)
      have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
    have hlt := hdef_sub.2
    rw [divisorSum_two_pow_mul_odd a hq_odd, divisorSum_prime hq] at hlt
    change S * (q + 1) < 2 * (2 ^ a * q) at hlt
    have h2q : 2 * (2 ^ a * q) = (S + 1) * q := by rw [hS_add]; ring
    rw [h2q] at hlt
    have _ha : 1 ≤ a := ha
    have hexp1 : S * (q + 1) = S * q + S := by ring
    have hexp2 : (S + 1) * q = S * q + q := by ring
    omega

/-- **Repeated-Odd-Prime Jump Obstruction for Open Question 6.4 (Hasler's Conjecture)**:
If `w` is a non-primitive weird number such that `w / P⁺(w)` is not weird, then for
`q = maxPrimeFactor w` there exists an **odd** prime `r` (`3 ≤ r < q`) dividing `w` such that
`r^2 ∣ w`, `IsWeird (w / r)`, and `q * σ(q^(v_q(w) - 1)) < r * σ(r^(v_r(w) - 1))`. -/
theorem hasler_counterexample_jump_obstruction {w : ℕ}
    (hw : IsWeird w) (hnot_prim : ¬ IsPrimitiveWeird w)
    (hnot_div : ¬ IsWeird (w / maxPrimeFactor w)) :
    let q := maxPrimeFactor w
    ∃ r : ℕ, Nat.Prime r ∧ 3 ≤ r ∧ r < q ∧ r ^ 2 ∣ w ∧ IsWeird (w / r) ∧
      q * divisorSum (q ^ (w.factorization q - 1)) <
        r * divisorSum (r ^ (w.factorization r - 1)) := by
  classical
  dsimp only
  set q := maxPrimeFactor w
  have hw2 : 2 ≤ w := two_le_of_isWeird hw
  have hw0_ne : w ≠ 0 := by omega
  have hqp : Nat.Prime q := maxPrimeFactor_prime hw2
  have hqd : q ∣ w := maxPrimeFactor_dvd hw2
  have hdef_wq : IsDeficient (w / q) :=
    (not_isWeird_div_maxPrimeFactor_iff_isDeficient hw).mp hnot_div
  -- Choose a maximal weird proper divisor `w₀` of `w`.
  let Wset : Finset ℕ := w.properDivisors.filter IsWeird
  have hWne : Wset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnot_prim
    refine ⟨hw, fun d hd hwd => ?_⟩
    have : d ∈ Wset := Finset.mem_filter.mpr ⟨hd, hwd⟩
    rw [hemp] at this
    exact Finset.notMem_empty d this
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := Wset.exists_max_image id hWne
  rcases Finset.mem_filter.mp hw₀_mem with ⟨hw₀_prop, hw₀_weird⟩
  rcases Nat.mem_properDivisors.mp hw₀_prop with ⟨⟨m, hwm⟩, hw₀_lt⟩
  have hw₀_pos : 1 ≤ w₀ := hw₀_weird.1.1
  have hm2 : 2 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0; simp at hwm; omega
    · by_cases hm1 : m = 1
      · subst hm1; simp at hwm; omega
      · omega
  let r : ℕ := m.minFac
  have hrp : Nat.Prime r := Nat.minFac_prime (by omega)
  have hrd_m : r ∣ m := Nat.minFac_dvd m
  rcases hrd_m with ⟨m', hm_eq⟩
  -- `w₀ * r` divides `w`, is weird, and strictly exceeds `w₀`; maximality forces `w₀ * r = w`.
  have hdvd_wr : w₀ * r ∣ w := ⟨m', by rw [hwm, hm_eq]; ring⟩
  have hweird_wr : IsWeird (w₀ * r) :=
    ⟨hw₀_weird.1.mul_right hrp.pos, not_isSemiperfect_of_isWeird_of_dvd hw hdvd_wr⟩
  have hwr_eq_w : w₀ * r = w := by
    by_contra hne
    have hle : w₀ * r ≤ w := Nat.le_of_dvd (by omega) hdvd_wr
    have hlt : w₀ * r < w := lt_of_le_of_ne hle hne
    have hmem : w₀ * r ∈ Wset :=
      Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hdvd_wr, hlt⟩, hweird_wr⟩
    have hle_max : w₀ * r ≤ w₀ := hw₀_max (w₀ * r) hmem
    have hgt : w₀ < w₀ * r := lt_mul_of_one_lt_right hw₀_pos hrp.one_lt
    omega
  have hrd_w : r ∣ w := ⟨w₀, by rw [← hwr_eq_w]; ring⟩
  have hw_div_r : w / r = w₀ := by
    rw [← hwr_eq_w]
    exact Nat.mul_div_cancel w₀ hrp.pos
  have hweird_w_div_r : IsWeird (w / r) := by rwa [hw_div_r]
  have hr_le_q : r ≤ q := le_maxPrimeFactor_of_prime_dvd (by omega) hrp hrd_w
  have hr_ne_q : r ≠ q := fun heq => hnot_div (heq ▸ hweird_w_div_r)
  have hr_lt_q : r < q := lt_of_le_of_ne hr_le_q hr_ne_q
  -- Factor `w = r^a * (q^c * M)` using `ordProj` / `ordCompl`.
  set a : ℕ := w.factorization r
  set c : ℕ := w.factorization q
  have ha1 : 1 ≤ a :=
    Nat.Prime.factorization_pos_of_dvd hrp hw0_ne hrd_w
  have hc1 : 1 ≤ c := Nat.Prime.factorization_pos_of_dvd hqp hw0_ne hqd
  let W₁ : ℕ := ordCompl[r] w
  have hw_split1 : r ^ a * W₁ = w := Nat.ordProj_mul_ordCompl_eq_self w r
  have hcop_r_W₁ : Nat.Coprime r W₁ := Nat.coprime_ordCompl hrp hw0_ne
  have hW₁_ne : W₁ ≠ 0 := (Nat.ordCompl_pos r hw0_ne).ne'
  have hcop_rq : Nat.Coprime r q :=
    hrp.coprime_iff_not_dvd.mpr fun h => by
      rcases hqp.eq_one_or_self_of_dvd r h with h1 | h2
      · exact hrp.ne_one h1
      · omega
  have hc_W₁ : W₁.factorization q = c := by
    have h1 : w.factorization q = (r ^ a).factorization q + W₁.factorization q := by
      rw [← hw_split1, Nat.factorization_mul (pow_ne_zero a hrp.ne_zero) hW₁_ne]
      rfl
    have h2 : (r ^ a).factorization q = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply,
        prime_factorization_eq_zero_of_ne hrp hqp hr_ne_q, smul_eq_mul, mul_zero]
    rw [h2, zero_add] at h1
    exact h1.symm
  let M : ℕ := ordCompl[q] W₁
  have hW₁_split : q ^ c * M = W₁ := by
    dsimp only [M]
    rw [← hc_W₁]
    exact Nat.ordProj_mul_ordCompl_eq_self W₁ q
  have hcop_q_M : Nat.Coprime q M := Nat.coprime_ordCompl hqp hW₁_ne
  have hM_ne : M ≠ 0 := fun h0 => by rw [h0, mul_zero] at hW₁_split; exact hW₁_ne hW₁_split.symm
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM_ne
  have hcop_r_M : Nat.Coprime r M := by
    rw [← hW₁_split] at hcop_r_W₁
    exact hcop_r_W₁.coprime_mul_left_right
  have hw_fact : w = r ^ a * (q ^ c * M) := by rw [hW₁_split, hw_split1]
  -- Compute `divisorSum (w / r)` and `divisorSum (w / q)`.
  have hw_div_r_eq : w / r = r ^ (a - 1) * (q ^ c * M) := by
    have h1 : w = (r ^ (a - 1) * (q ^ c * M)) * r := by
      calc w = r ^ a * (q ^ c * M) := hw_fact
        _ = (r ^ (a - 1) * r) * (q ^ c * M) := by
            rw [← pow_succ, show a - 1 + 1 = a by omega]
        _ = (r ^ (a - 1) * (q ^ c * M)) * r := by ring
    rw [h1, Nat.mul_div_cancel _ hrp.pos]
  have hw_div_q_eq : w / q = r ^ a * (q ^ (c - 1) * M) := by
    have h1 : w = (r ^ a * (q ^ (c - 1) * M)) * q := by
      calc w = r ^ a * (q ^ c * M) := hw_fact
        _ = r ^ a * ((q ^ (c - 1) * q) * M) := by
            rw [← pow_succ, show c - 1 + 1 = c by omega]
        _ = (r ^ a * (q ^ (c - 1) * M)) * q := by ring
    rw [h1, Nat.mul_div_cancel _ hqp.pos]
  have hsig_wr :
      divisorSum (w / r) = divisorSum (r ^ (a - 1)) * divisorSum (q ^ c) * divisorSum M := by
    rw [hw_div_r_eq,
      divisorSum_mul_of_coprime ((Nat.Coprime.mul_right (hcop_rq.pow_right c) hcop_r_M).pow_left (a - 1)),
      divisorSum_mul_of_coprime (hcop_q_M.pow_left c), ← mul_assoc]
  have hsig_wq :
      divisorSum (w / q) = divisorSum (r ^ a) * divisorSum (q ^ (c - 1)) * divisorSum M := by
    rw [hw_div_q_eq,
      divisorSum_mul_of_coprime ((Nat.Coprime.mul_right (hcop_rq.pow_right (c - 1)) hcop_r_M).pow_left a),
      divisorSum_mul_of_coprime (hcop_q_M.pow_left (c - 1)), ← mul_assoc]
  -- Chain `q * σ(w / q) < 2 * w < r * σ(w / r)`.
  have hchain : q * divisorSum (w / q) < r * divisorSum (w / r) := by
    have h1 : q * divisorSum (w / q) < q * (2 * (w / q)) :=
      Nat.mul_lt_mul_of_pos_left hdef_wq.2 hqp.pos
    have h2 : q * (2 * (w / q)) = 2 * w := by
      have hmul : q * (w / q) = w := Nat.mul_div_cancel' hqd
      calc q * (2 * (w / q)) = 2 * (q * (w / q)) := by ring
        _ = 2 * w := by rw [hmul]
    have h3 : r * (2 * (w / r)) < r * divisorSum (w / r) :=
      Nat.mul_lt_mul_of_pos_left hweird_w_div_r.1.2 hrp.pos
    have h4 : r * (2 * (w / r)) = 2 * w := by
      have hmul : r * (w / r) = w := Nat.mul_div_cancel' hrd_w
      calc r * (2 * (w / r)) = 2 * (r * (w / r)) := by ring
        _ = 2 * w := by rw [hmul]
    omega
  rw [hsig_wq, hsig_wr] at hchain
  have hsigM_pos : 0 < divisorSum M := divisorSum_pos hM_pos
  have hcancelM :
      q * divisorSum (r ^ a) * divisorSum (q ^ (c - 1)) <
        r * divisorSum (r ^ (a - 1)) * divisorSum (q ^ c) := by
    refine (Nat.mul_lt_mul_right hsigM_pos).mp ?_
    calc q * divisorSum (r ^ a) * divisorSum (q ^ (c - 1)) * divisorSum M
        = q * (divisorSum (r ^ a) * divisorSum (q ^ (c - 1)) * divisorSum M) := by ring
      _ < r * (divisorSum (r ^ (a - 1)) * divisorSum (q ^ c) * divisorSum M) := hchain
      _ = r * divisorSum (r ^ (a - 1)) * divisorSum (q ^ c) * divisorSum M := by ring
  have hra_succ : divisorSum (r ^ a) = r * divisorSum (r ^ (a - 1)) + 1 := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    exact divisorSum_prime_pow_succ hrp
  have hqc_succ : divisorSum (q ^ c) = q * divisorSum (q ^ (c - 1)) + 1 := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega]
    exact divisorSum_prime_pow_succ hqp
  rw [hra_succ, hqc_succ] at hcancelM
  have hjump : q * divisorSum (q ^ (c - 1)) < r * divisorSum (r ^ (a - 1)) := by
    have hexpL :
        q * (r * divisorSum (r ^ (a - 1)) + 1) * divisorSum (q ^ (c - 1)) =
          q * r * divisorSum (r ^ (a - 1)) * divisorSum (q ^ (c - 1)) +
            q * divisorSum (q ^ (c - 1)) := by ring
    have hexpR :
        r * divisorSum (r ^ (a - 1)) * (q * divisorSum (q ^ (c - 1)) + 1) =
          q * r * divisorSum (r ^ (a - 1)) * divisorSum (q ^ (c - 1)) +
            r * divisorSum (r ^ (a - 1)) := by ring
    omega
  -- Deduce `a ≥ 2` (`r^2 ∣ w`) and `r ≥ 3`.
  have hsig_qc1_pos : 1 ≤ divisorSum (q ^ (c - 1)) :=
    divisorSum_pos (Nat.one_le_pow (c - 1) q hqp.pos)
  have ha2 : 2 ≤ a := by
    by_contra hlt2
    have ha_eq1 : a = 1 := by omega
    have hq_le : q ≤ q * divisorSum (q ^ (c - 1)) := by
      simpa using Nat.mul_le_mul_left q hsig_qc1_pos
    have hr_eq : r * divisorSum (r ^ (a - 1)) = r := by
      rw [ha_eq1]; simp
    omega
  have hr2_dvd : r ^ 2 ∣ w := by
    rw [hw_fact]
    exact dvd_mul_of_dvd_left (pow_dvd_pow r ha2) _
  have hr3 : 3 ≤ r := by
    by_cases hr2 : r = 2
    · exfalso
      have hq3 : 3 ≤ q := by omega
      have h2a_dvd : 2 ^ a ∣ w := by
        rw [hw_fact, hr2]
        exact dvd_mul_right (2 ^ a) _
      have hq_gt_S := two_pow_succ_pred_lt_odd_prime_of_isWeird hw ha1 h2a_dvd hqp hq3 hqd
      have hjump2 : q * divisorSum (q ^ (c - 1)) < 2 * (2 ^ (a - 1 + 1) - 1) := by
        simpa [hr2, divisorSum_two_pow (a - 1)] using hjump
      have hq_le : q ≤ q * divisorSum (q ^ (c - 1)) := by
        simpa using Nat.mul_le_mul_left q hsig_qc1_pos
      have h2pow : 2 * (2 ^ (a - 1 + 1) - 1) < 2 ^ (a + 1) - 1 := by
        have h1 : a - 1 + 1 = a := by omega
        rw [h1]
        have hpos : 2 ≤ 2 ^ a := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
        have hmul2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
        omega
      omega
    · have := hrp.two_le
      omega
  exact ⟨r, hrp, hr3, hr_lt_q, hr2_dvd, hweird_w_div_r, hjump⟩

/-- **Arbitrary-`ω` Settlement of Hasler's Conjecture Without Repeated Odd Primes Below `P⁺(w)`**:
For any weird number `w` that has no odd prime `r < maxPrimeFactor w` with `r^2 ∣ w`, `w` is
primitive weird if and only if `w / maxPrimeFactor w` is not weird. -/
theorem hasler_primitivity_iff_of_no_odd_prime_sq_lt_max {w : ℕ} (hw : IsWeird w)
    (hno_sq : ∀ r : ℕ, Nat.Prime r → 3 ≤ r → r < maxPrimeFactor w → ¬ r ^ 2 ∣ w) :
    IsPrimitiveWeird w ↔ ¬ IsWeird (w / maxPrimeFactor w) := by
  constructor
  · exact IsPrimitiveWeird.not_isWeird_div_maxPrimeFactor
  · intro hnot_div
    by_contra hnot_prim
    obtain ⟨r, hrp, hr3, hrlt, hr2, _, _⟩ :=
      hasler_counterexample_jump_obstruction hw hnot_prim hnot_div
    exact hno_sq r hrp hr3 hrlt hr2

/-! ## Closed-Form Polynomial Semiperfectness of `2^k * p^2 * q` -/

private theorem two_branch_poly_decomp {S p q D₀ : ℕ}
    (hp3 : 3 ≤ p) (hSp : S < p) (hpq : p < q) (hD₀_pos : 1 ≤ D₀)
    (hD₀_add : (S + 1) * p * q + D₀ = S * (p + 1) * (q + 1)) :
    (S + 1) * p ^ 2 * q + (p * D₀ + S * q + S) = S * (1 + p + p ^ 2) * (q + 1) ∧
    ∃ c₁ c_p c_q c_p2 : ℕ,
      c₁ ≤ S ∧ c_p ≤ S ∧ c_q ≤ S ∧ c_p2 ≤ S ∧
      c₁ + c_p * p + c_q * q + c_p2 * p ^ 2 = p * D₀ + S * q + S := by
  have hid_w : (S + 1) * p ^ 2 * q + (p * D₀ + S * q + S) = S * (1 + p + p ^ 2) * (q + 1) := by
    have hmul : p * ((S + 1) * p * q + D₀) = p * (S * (p + 1) * (q + 1)) := by rw [hD₀_add]
    linarith [
      show p * ((S + 1) * p * q + D₀) = (S + 1) * p ^ 2 * q + p * D₀ by ring,
      show p * (S * (p + 1) * (q + 1)) + S * q + S = S * (1 + p + p ^ 2) * (q + 1) by ring
    ]
  refine ⟨hid_w, ?_⟩
  obtain ⟨d, hd_pos, rfl⟩ : ∃ d : ℕ, 1 ≤ d ∧ p = S + d := ⟨p - S, by omega, by omega⟩
  have hD₀_rel : D₀ + d * q = S * (S + d) + S := by
    have hid_poly :
        (S + 1) * (S + d) * q + (S * (S + d) + S) =
          S * (S + d + 1) * (q + 1) + d * q := by ring
    linarith [hD₀_add, hid_poly]
  have hd_le_S : d ≤ S := by
    have h1 : d * (S + d + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
    have h2 : d * S + d * d + d < S * S + S * d + S := by
      have : d * (S + d + 1) = d * S + d * d + d := by ring
      have : S * (S + d) + S = S * S + S * d + S := by ring
      omega
    nlinarith
  have hD₀_lt : D₀ < S * (S + d) := by
    have h1 : S < d * q := by
      calc S < 1 * (S + d + 1) := by omega
        _ ≤ d * q := Nat.mul_le_mul hd_pos (by omega)
    omega
  generalize ha_def : D₀ / (S + d) = a
  generalize hb_def : D₀ % (S + d) = b₀
  have hdiv_p : (S + d) * a + b₀ = D₀ := by
    rw [← ha_def, ← hb_def]; exact Nat.div_add_mod D₀ (S + d)
  have hb₀_lt : b₀ < S + d := by
    rw [← hb_def]; exact Nat.mod_lt D₀ (by omega)
  have ha_lt_S : a < S := by
    have h1 : (S + d) * a < (S + d) * S := by
      calc (S + d) * a ≤ (S + d) * a + b₀ := Nat.le_add_right _ _
        _ = D₀ := hdiv_p
        _ < S * (S + d) := hD₀_lt
        _ = (S + d) * S := mul_comm _ _
    exact (Nat.mul_lt_mul_left (by omega : 0 < S + d)).mp h1
  by_cases hb₀_le : b₀ ≤ S
  · refine ⟨S, b₀, S, a, le_rfl, hb₀_le, le_rfl, by omega, ?_⟩
    have : (S + d) * ((S + d) * a + b₀) = (S + d) * D₀ := by rw [hdiv_p]
    linarith [
      show S + b₀ * (S + d) + S * q + a * (S + d) ^ 2 =
        (S + d) * ((S + d) * a + b₀) + S * q + S by ring
    ]
  · obtain ⟨r, hr_pos, hr_eq⟩ : ∃ r : ℕ, 1 ≤ r ∧ b₀ + r = S + d :=
      ⟨S + d - b₀, by omega, by omega⟩
    have hr_le : r ≤ d - 1 := by omega
    have hD₀_r : D₀ + r = (S + d) * (a + 1) := by
      calc D₀ + r = ((S + d) * a + b₀) + r := by rw [← hdiv_p]
        _ = (S + d) * a + (b₀ + r) := by ring
        _ = (S + d) * a + (S + d) := by rw [hr_eq]
        _ = (S + d) * (a + 1) := by ring
    have ha_r_le_S : a + r ≤ S := by
      have h1 : d * (S + d + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
      have h2 : (S + d) * (a + 1) + d * (S + d + 1) ≤ S * (S + d) + S + r := by omega
      have hSr_lt : S + r < S + d := by omega
      have h3 : (S + d) * (a + 1 + d) < (S + d) * (S + 1) := by
        have hd_lt_d1 : d * (S + d) < d * (S + d + 1) := by
          have : d * (S + d + 1) = d * (S + d) + d := by ring
          omega
        calc (S + d) * (a + 1 + d) = (S + d) * (a + 1) + d * (S + d) := by ring
          _ < (S + d) * (a + 1) + d * (S + d + 1) := Nat.add_lt_add_left hd_lt_d1 _
          _ ≤ S * (S + d) + (S + r) := by linarith [h2]
          _ < S * (S + d) + (S + d) := Nat.add_lt_add_left hSr_lt _
          _ = (S + d) * (S + 1) := by ring
      have h4 : a + 1 + d < S + 1 := (Nat.mul_lt_mul_left (by omega : 0 < S + d)).mp h3
      omega
    refine ⟨S - d + r, S - (a + r), S - d, a + 1,
      by omega, by omega, by omega, by omega, ?_⟩
    zify [hd_le_S, ha_r_le_S] at hD₀_rel hD₀_r ⊢
    have hmul_r : ((S : ℤ) + d - 1) * (D₀ + r) =
        ((S : ℤ) + d - 1) * (((S : ℤ) + d) * (a + 1)) := by
      rw [hD₀_r]
    have hpoly :
        ((S : ℤ) - d + r) + (S - (a + r)) * (S + d) + (S - d) * q + (a + 1) * (S + d) ^ 2 =
          ((S : ℤ) + d) * D₀ + S * q + S
            + (((S : ℤ) + d - 1) * (((S : ℤ) + d) * (a + 1)) - ((S : ℤ) + d - 1) * (D₀ + r))
            + ((S * (S + d) + S) - (D₀ + d * q)) := by ring
    linarith [hpoly, hmul_r, hD₀_rel]

/-- **Universal Semiperfectness of `2^k * p^2 * q` above an Abundant `2^k * p * q`**:
For every `k ≥ 1` and odd primes `3 ≤ p < q`, whenever `2^k * p` is deficient
(`2^(k+1) - 1 < p`) and `2^k * p * q` is abundant, `2^k * p^2 * q` is semiperfect. -/
theorem isSemiperfect_two_pow_prime_sq_prime_of_abundant
    {k p q : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hpq : p < q)
    (hp_gt : 2 ^ (k + 1) - 1 < p)
    (hab0 : IsAbundant (2 ^ k * p * q)) :
    IsSemiperfect (2 ^ k * p ^ 2 * q) := by
  have _hk : 1 ≤ k := hk
  generalize hS_def : 2 ^ (k + 1) - 1 = S at hp_gt
  have hS_add : S + 1 = 2 * 2 ^ k := by
    rw [← hS_def]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => by
      rcases hq.eq_one_or_self_of_dvd p h with rfl | rfl <;> omega
  have hsig0 : divisorSum (2 ^ k * p * q) = S * (p + 1) * (q + 1) := by
    rw [mul_assoc, divisorSum_two_pow_mul_odd k (hp_odd.mul hq_odd), hS_def,
      divisorSum_mul_of_coprime hcop, divisorSum_prime hp, divisorSum_prime hq, ← mul_assoc]
  have h2w0 : 2 * (2 ^ k * p * q) = (S + 1) * p * q := by rw [hS_add]; ring
  have hgt0 : (S + 1) * p * q < S * (p + 1) * (q + 1) := by
    have := hab0.2
    rwa [hsig0, h2w0] at this
  obtain ⟨D₀, hD₀_pos, hD₀_add⟩ :
      ∃ D₀ : ℕ, 1 ≤ D₀ ∧ (S + 1) * p * q + D₀ = S * (p + 1) * (q + 1) :=
    ⟨S * (p + 1) * (q + 1) - (S + 1) * p * q, by omega, by omega⟩
  obtain ⟨hid_w, c₁, c_p, c_q, c_p2, hc1, hcp, hcq, hcp2, hcomb⟩ :=
    two_branch_poly_decomp hp3 hp_gt hpq hD₀_pos hD₀_add
  let B : ℕ := p ^ 2 * q
  have hB_odd : Odd B := hp_odd.pow.mul hq_odd
  have hsig_w : divisorSum (2 ^ k * B) = S * (1 + p + p ^ 2) * (q + 1) := by
    rw [divisorSum_two_pow_mul_odd k hB_odd, hS_def,
      divisorSum_mul_of_coprime (hcop.pow_left 2), divisorSum_prime_sq hp,
      divisorSum_prime hq, ← mul_assoc]
  have h2w : 2 * (2 ^ k * B) = (S + 1) * p ^ 2 * q := by
    dsimp [B]; rw [hS_add]; ring
  have hΔ_eq : divisorSum (2 ^ k * B) - 2 * (2 ^ k * B) = p * D₀ + S * q + S := by
    rw [hsig_w, h2w]; omega
  have hab_w : 2 * (2 ^ k * B) ≤ divisorSum (2 ^ k * B) := by
    rw [hsig_w, h2w]; omega
  have hp2_gt1 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have h1_mem : 1 ∈ B.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨one_dvd B, by
      dsimp [B]; exact lt_mul_of_one_lt_left hq.pos hp2_gt1 |> lt_of_le_of_lt hq.pos⟩
  have hp_mem : p ∈ B.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨p * q, by dsimp [B]; ring⟩, by
      dsimp [B]
      calc p = p * 1 := (mul_one p).symm
        _ < p * (p * q) := Nat.mul_lt_mul_of_pos_left
            (lt_of_le_of_lt hq.pos (lt_mul_of_one_lt_left hq.pos hp.one_lt)) hp.pos
        _ = p ^ 2 * q := by ring⟩
  have hq_mem : q ∈ B.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨p ^ 2, by dsimp [B]; ring⟩, by
      dsimp [B]; exact lt_mul_of_one_lt_left hq.pos hp2_gt1⟩
  have hp2_mem : p ^ 2 ∈ B.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨q, rfl⟩, by
      dsimp [B]; exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (pow_ne_zero 2 hp.ne_zero)) hq.one_lt⟩
  have hsubD : ({1, p, q, p ^ 2} : Finset ℕ) ⊆ B.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hp2_ne_q : p ^ 2 ≠ q := by
    intro heq
    have hdvd : p ∣ q := ⟨p, by rw [← heq]; ring⟩
    rcases hq.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega
  have hp2_ne_p : p ^ 2 ≠ p := by
    have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    have hsq : p ^ 2 = p * p := sq p
    omega
  have hp2_ne_1 : p ^ 2 ≠ 1 := by omega
  let c : ℕ → ℕ := fun x =>
    if x = 1 then c₁ else if x = p then c_p else if x = q then c_q else c_p2
  have hsp := isSemiperfect_two_pow_mul_of_linear_comb hB_odd hab_w {1, p, q, p ^ 2} hsubD c
    (fun x hx => by
      rw [hS_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hxp | hxq | hxp2
      · rw [hx1]
        simp only [c, ↓reduceIte]
        exact hc1
      · rw [hxp]
        have hp1 : p ≠ 1 := by omega
        simp only [c, ↓reduceIte, hp1]
        exact hcp
      · rw [hxq]
        have hq1 : q ≠ 1 := by omega
        have hqp : q ≠ p := by omega
        simp only [c, ↓reduceIte, hq1, hqp]
        exact hcq
      · rw [hxp2]
        simp only [c, ↓reduceIte, hp2_ne_1, hp2_ne_p, hp2_ne_q]
        exact hcp2)
    (by
      have h1p : (1 : ℕ) ≠ p := by omega
      have h1q : (1 : ℕ) ≠ q := by omega
      have hpq_ne : p ≠ q := by omega
      rw [Finset.sum_insert (by simp [h1p, h1q, hp2_ne_1.symm]),
        Finset.sum_insert (by simp [hpq_ne, hp2_ne_p.symm]),
        Finset.sum_insert (by simp [hp2_ne_q.symm]),
        Finset.sum_singleton]
      have hp1 : p ≠ 1 := by omega
      have hq1 : q ≠ 1 := by omega
      have hqp : q ≠ p := by omega
      simp only [c, ↓reduceIte, hp1, hq1, hqp, hp2_ne_1, hp2_ne_p, hp2_ne_q, mul_one]
      rw [hΔ_eq]
      linarith [hcomb])
  simpa [B, mul_assoc] using hsp

/-! ## Complete Three-Prime (`1 ≤ b ≤ 2`) Settlement of Hasler's Conjecture -/

/-- **Complete Settlement of Hasler's Conjecture for `w = 2^k * p^b * q^c` (`1 ≤ b ≤ 2`)**:
For every `k ≥ 1`, `1 ≤ b ≤ 2`, `c ≥ 1`, and odd primes `3 ≤ p < q`, if `w = 2^k * p^b * q^c` is
weird, then `q = maxPrimeFactor w` and `w` is primitive weird if and only if `w / q` is not weird. -/
theorem hasler_primitivity_iff_two_pow_prime_le_sq_prime_pow
    {k p q b c : ℕ} (hk : 1 ≤ k) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hc1 : 1 ≤ c)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p) (hpq : p < q)
    (hw : IsWeird (2 ^ k * p ^ b * q ^ c)) :
    maxPrimeFactor (2 ^ k * p ^ b * q ^ c) = q ∧
      (IsPrimitiveWeird (2 ^ k * p ^ b * q ^ c) ↔ ¬ IsWeird (2 ^ k * p ^ b * q ^ c / q)) := by
  set w := 2 ^ k * p ^ b * q ^ c
  have hmax : maxPrimeFactor w = q := by
    refine maxPrimeFactor_eq_of_largest hw.1.1 hq ?_ ?_
    · refine ⟨2 ^ k * p ^ b * q ^ (c - 1), ?_⟩
      dsimp [w]
      calc 2 ^ k * p ^ b * q ^ c
          = 2 ^ k * p ^ b * (q * q ^ (c - 1)) := by
              rw [← pow_succ', show c - 1 + 1 = c by omega]
        _ = q * (2 ^ k * p ^ b * q ^ (c - 1)) := by ring
    · intro r hr hrd
      rcases hr.dvd_mul.mp hrd with hr1 | hr2
      · rcases hr.dvd_mul.mp hr1 with hr_two | hr_p
        · have := (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr_two)).resolve_left hr.ne_one
          omega
        · have := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr_p)).resolve_left hr.ne_one
          omega
      · have := (hq.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2)).resolve_left hr.ne_one
        omega
  refine ⟨hmax, ?_⟩
  rw [← hmax]
  constructor
  · exact IsPrimitiveWeird.not_isWeird_div_maxPrimeFactor
  · intro hnot_div
    by_contra hnot_prim
    obtain ⟨r, hrp, hr3, hr_lt, hr2_dvd, hweird_wr, hjump⟩ :=
      hasler_counterexample_jump_obstruction hw hnot_prim hnot_div
    rw [hmax] at hr_lt hjump
    -- Since `3 ≤ r < q` and `r ∣ 2^k * p^b * q^c`, we must have `r = p`.
    have hrd_w : r ∣ w := dvd_trans (⟨r, sq r⟩) hr2_dvd
    have hr_eq_p : r = p := by
      rcases hrp.dvd_mul.mp hrd_w with hr1 | hr2
      · rcases hrp.dvd_mul.mp hr1 with hr_two | hr_p
        · have := (Nat.prime_two.eq_one_or_self_of_dvd r (hrp.dvd_of_dvd_pow hr_two)).resolve_left hrp.ne_one
          omega
        · exact (hp.eq_one_or_self_of_dvd r (hrp.dvd_of_dvd_pow hr_p)).resolve_left hrp.ne_one
      · have := (hq.eq_one_or_self_of_dvd r (hrp.dvd_of_dvd_pow hr2)).resolve_left hrp.ne_one
        omega
    subst hr_eq_p
    -- Compute `w.factorization r = b` and `w.factorization q = c`, forcing `b = 2`.
    have hw_ne : w ≠ 0 := by have := hw.1.1; omega
    have hp_odd : Odd r := hrp.odd_of_ne_two (by omega)
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hfact_r : w.factorization r = b := by
      dsimp [w]
      rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero k (by decide)) (pow_ne_zero b hrp.ne_zero))
            (pow_ne_zero c hq.ne_zero),
          Nat.factorization_mul (pow_ne_zero k (by decide)) (pow_ne_zero b hrp.ne_zero)]
      simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rw [prime_factorization_eq_zero_of_ne Nat.prime_two hrp (by omega),
          Nat.Prime.factorization_self hrp,
          prime_factorization_eq_zero_of_ne hq hrp (by omega)]
      omega
    have hfact_q : w.factorization q = c := by
      dsimp [w]
      rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero k (by decide)) (pow_ne_zero b hrp.ne_zero))
            (pow_ne_zero c hq.ne_zero),
          Nat.factorization_mul (pow_ne_zero k (by decide)) (pow_ne_zero b hrp.ne_zero)]
      simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rw [prime_factorization_eq_zero_of_ne Nat.prime_two hq (by omega),
          prime_factorization_eq_zero_of_ne hrp hq (by omega),
          Nat.Prime.factorization_self hq]
      omega
    rw [hfact_r, hfact_q] at hjump
    -- Since `r^2 ∣ w`, `2 ≤ w.factorization r = b`, so `b = 2`.
    have hb_ge2 : 2 ≤ b := by
      rw [← hfact_r]
      have h1 := (hrp.pow_dvd_iff_le_factorization hw_ne).mp hr2_dvd
      exact h1
    have hb_eq2 : b = 2 := by omega
    subst hb_eq2
    simp only [show 2 - 1 = 1 from rfl, pow_one, divisorSum_prime hrp] at hjump
    -- Now `q * divisorSum (q^(c - 1)) < r * (r + 1)` with `r < q` forces `c = 1`!
    have hc_eq1 : c = 1 := by
      by_contra hc_ne1
      have hc_ge2 : 2 ≤ c := by omega
      have hge : 1 + q ≤ divisorSum (q ^ (c - 1)) := by
        rw [divisorSum_prime_pow hq]
        have h0 : (0 : ℕ) ∈ Finset.range (c - 1 + 1) := Finset.mem_range.mpr (by omega)
        have h1 : (1 : ℕ) ∈ Finset.range (c - 1 + 1) := Finset.mem_range.mpr (by omega)
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (c - 1 + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun j => q ^ j) hsub
        rw [Finset.sum_pair (by decide)] at hle
        simpa using hle
      have hq_mul : q * (1 + q) ≤ q * divisorSum (q ^ (c - 1)) := Nat.mul_le_mul_left q hge
      have hr_mul : r * (r + 1) < q * (1 + q) :=
        Nat.mul_lt_mul_of_lt_of_le hr_lt (by omega) (by omega)
      omega
    subst hc_eq1
    -- Finally `c = 1, b = 2`: `w = 2^k * r^2 * q` and `w / r = 2^k * r * q` is weird (hence abundant)!
    have hwr_eq : w / r = 2 ^ k * r * q := by
      have : w = (2 ^ k * r * q) * r := by dsimp [w]; ring
      rw [this, Nat.mul_div_cancel _ hrp.pos]
    rw [hwr_eq] at hweird_wr
    have hr_gt_S : 2 ^ (k + 1) - 1 < r :=
      two_pow_succ_pred_lt_odd_prime_of_isWeird hw hk
        ⟨r ^ 2 * q ^ 1, by dsimp [w]; ring⟩ hrp hr3 ⟨2 ^ k * r * q ^ 1, by dsimp [w]; ring⟩
    have hsp := isSemiperfect_two_pow_prime_sq_prime_of_abundant hk hrp hq hr3 hr_lt hr_gt_S hweird_wr.1
    have hw_eq : w = 2 ^ k * r ^ 2 * q := by dsimp [w]; ring
    rw [← hw_eq] at hsp
    exact hw.2 hsp

end TruthMines.Results.PrimitiveWeirdPrimePowers
