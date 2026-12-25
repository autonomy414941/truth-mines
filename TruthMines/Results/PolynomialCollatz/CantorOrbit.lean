module

public import TruthMines.Results.PolynomialCollatz.MacroOrbit

/-!
# Base-`p` Cantor Barrier for All Odd Primes and Exact Ternary Cantor Orbit

For every odd prime $p \ge 3$ and $k \ge 0$, we define the $2^k$ base-$p$ Cantor integers
`cantorVal p k t` $\in \{0, p - 1\}^k \subseteq \{0, \dots, p^k - 1\}$ ($0 \le t < 2^k$) and
the intermediate barrier integers `cantorMid p k t` ($0 \le t + 1 < 2^k$).

Using the two-scale Lucas identity `weightVal_two_scale` and Fermat's Little Theorem
$2^{p-1} \equiv 1 \pmod{p}$, we prove:
1. **Universal Cantor Barrier (`p ≥ 3` odd):**
   `weightVal c r (cantorVal p k t) ≠ 0` for all $c \neq -1$ and $r < p^k$, while
   `weightVal (-1) r (cantorMid p k t) ≠ 0` for all $r < p^k$. Consequently, every full cycle of
   $p$ macro-steps drops across at most one Cantor level, forcing at least $p \cdot 2^k - 1$
   macro-steps before `(0, -1)` is reached.
2. **Exact Ternary Cantor Orbit (`p = 3`):**
   Explicit drop witnesses `dropRStar k t` and `dropRStarStar k t` show that each 3-step cycle
   steps cleanly from `(cantorVal 3 k (t + 1), 1)` via `(cantorMid 3 k t, 0)` to
   `(cantorVal 3 k t, 1)`, yielding the exact termination count $q = 3 \cdot 2^k - 1$.
-/

@[expose] public section

namespace TruthMines.Results.PolynomialCollatz

theorem three_le_of_prime_ne_two {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) : 3 ≤ p := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  omega

theorem two_ne_zero_zmod {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

theorem two_pow_ne_zero_zmod {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (n : ℕ) :
    (2 : ZMod p) ^ n ≠ 0 :=
  pow_ne_zero n (two_ne_zero_zmod hp)

theorem natCast_ne_neg_one_of_lt {p : ℕ} [Fact (Nat.Prime p)] {rem : ℕ} (hrem : rem < p - 1) :
    (rem : ZMod p) ≠ -1 := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  intro hneg
  have hz : ((rem + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination hneg
  have hdvd : p ∣ rem + 1 := (ZMod.natCast_eq_zero_iff (rem + 1) p).mp hz
  have hle : p ≤ rem + 1 := Nat.le_of_dvd (by omega) hdvd
  omega

theorem sum_choose_p_sub_one_eq_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) :
    (∑ i ∈ Finset.range (p - 1), (((p - 1).choose i : ℕ) : ZMod p)) = 0 := by
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp)
  have htot : (∑ i ∈ Finset.range (p - 1 + 1), (((p - 1).choose i : ℕ) : ZMod p)) =
      (2 : ZMod p) ^ (p - 1) := by
    have hnat : (∑ i ∈ Finset.range (p - 1 + 1), (((p - 1).choose i : ℕ) : ZMod p)) =
        ((∑ i ∈ Finset.range (p - 1 + 1), (p - 1).choose i : ℕ) : ZMod p) := by
      push_cast
      rfl
    rw [hnat, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, hfermat] at htot
  linear_combination htot

theorem sum_choose_p_sub_two_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) {r₁ : ℕ}
    (hr₁ : r₁ < p) :
    (∑ i ∈ Finset.range (p - 2), ((r₁.choose i : ℕ) : ZMod p)) ≠ 0 := by
  have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp
  by_cases hlt : r₁ < p - 2
  · rw [sum_choose_range_eq_two_pow_zmod hlt]
    exact two_pow_ne_zero_zmod hp r₁
  · by_cases heq : r₁ = p - 2
    · subst heq
      have htot : (∑ i ∈ Finset.range (p - 2 + 1), (((p - 2).choose i : ℕ) : ZMod p)) =
          (2 : ZMod p) ^ (p - 2) := by
        have hnat : (∑ i ∈ Finset.range (p - 2 + 1), (((p - 2).choose i : ℕ) : ZMod p)) =
            ((∑ i ∈ Finset.range (p - 2 + 1), (p - 2).choose i : ℕ) : ZMod p) := by
          push_cast
          rfl
        rw [hnat, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at htot
      intro hz
      rw [hz, zero_add] at htot
      have hfermat : (2 : ZMod p) ^ (p - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp)
      have hsplit : p - 1 = (p - 2) + 1 := by omega
      rw [hsplit, pow_succ, ← htot, one_mul] at hfermat
      have h10 : (1 : ZMod p) = 0 := by linear_combination hfermat
      exact one_ne_zero h10
    · have hr_top : r₁ = p - 1 := by omega
      subst hr_top
      have htot := sum_choose_p_sub_one_eq_zero hp
      have hsplit : p - 1 = (p - 2) + 1 := by omega
      have htot2 : (∑ i ∈ Finset.range (p - 2), (((p - 1).choose i : ℕ) : ZMod p)) +
          (((p - 1).choose (p - 2) : ℕ) : ZMod p) = 0 := by
        rw [← Finset.sum_range_succ, ← hsplit]
        exact htot
      have hch : (p - 1).choose (p - 2) = p - 1 := by
        have h1 : p - 1 - (p - 2) = 1 := by omega
        rw [← Nat.choose_symm (by omega : p - 2 ≤ p - 1), h1, Nat.choose_one_right]
      rw [hch] at htot2
      have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
        have hp1 : 1 ≤ p := by omega
        rw [Nat.cast_sub hp1, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hcast] at htot2
      have hval : (∑ i ∈ Finset.range (p - 2), (((p - 1).choose i : ℕ) : ZMod p)) = 1 := by
        linear_combination htot2
      rw [hval]
      exact one_ne_zero

/-- The `t`-th base-`p` Cantor integer in `{0, p - 1}^k ⊆ {0, ..., p^k - 1}` (`0 ≤ t < 2^k`). -/
def cantorVal (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t =>
    (if 2 ^ k ≤ t then p - 1 else 0) * p ^ k + cantorVal p k (t % 2 ^ k)

/-- Intermediate barrier integer strictly between `cantorVal p k t` and `cantorVal p k (t + 1)`
for `t + 1 < 2^k`. -/
def cantorMid (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t =>
    if t + 1 < 2 ^ k then cantorMid p k t
    else if t + 1 = 2 ^ k then (p - 2) * p ^ k
    else (p - 1) * p ^ k + cantorMid p k (t - 2 ^ k)

@[simp]
theorem cantorVal_zero (p k : ℕ) : cantorVal p k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot : ¬ 2 ^ k ≤ 0 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    simp [cantorVal, hnot, ih]

theorem cantorVal_two_pow_sub_one {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    cantorVal p k (2 ^ k - 1) = p ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have hge : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
      rw [pow_succ]
      omega
    have hmod : (2 ^ (k + 1) - 1) % 2 ^ k = 2 ^ k - 1 := by
      rw [pow_succ]
      have hsub : 2 ^ k * 2 - 1 = (2 ^ k - 1) + 2 ^ k := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [cantorVal, hge, ↓reduceIte, hmod, ih]
    rw [pow_succ]
    have hmul : (p - 1) * p ^ k + p ^ k = p ^ k * p := by
      calc
        (p - 1) * p ^ k + p ^ k = (p - 1 + 1) * p ^ k := by ring
        _ = p * p ^ k := by rw [Nat.sub_add_cancel hp]
        _ = p ^ k * p := mul_comm _ _
    omega

theorem cantorVal_lt {p : ℕ} (hp : 1 ≤ p) (k t : ℕ) :
    cantorVal p k t < p ^ k := by
  induction k generalizing t with
  | zero => simp [cantorVal]
  | succ k ih =>
    unfold cantorVal
    have hlt := ih (t % 2 ^ k)
    split_ifs
    · rw [pow_succ]
      have hmul : (p - 1) * p ^ k + p ^ k = p ^ k * p := by
        calc
          (p - 1) * p ^ k + p ^ k = (p - 1 + 1) * p ^ k := by ring
          _ = p * p ^ k := by rw [Nat.sub_add_cancel hp]
          _ = p ^ k * p := mul_comm _ _
      omega
    · rw [zero_mul, zero_add, pow_succ]
      have : p ^ k ≤ p ^ k * p := Nat.le_mul_of_pos_right _ hp
      omega

theorem cantorVal_pos_of_pos {p : ℕ} (hp : 2 ≤ p) {k t : ℕ} (ht_pos : 1 ≤ t) (ht_lt : t < 2 ^ k) :
    1 ≤ cantorVal p k t := by
  induction k generalizing t with
  | zero => simp at ht_lt; omega
  | succ k ih =>
    unfold cantorVal
    by_cases hge : 2 ^ k ≤ t
    · simp only [hge, ↓reduceIte]
      have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have hp1 : 1 ≤ p - 1 := by omega
      have : 1 ≤ (p - 1) * p ^ k := Nat.mul_pos hp1 hpk
      omega
    · simp only [hge, ↓reduceIte, zero_mul, zero_add]
      have hlt : t < 2 ^ k := by omega
      rw [Nat.mod_eq_of_lt hlt]
      exact ih ht_pos hlt

theorem cantorVal_lt_cantorMid_lt_succ {p : ℕ} (hp : 3 ≤ p) {k t : ℕ} (ht : t + 1 < 2 ^ k) :
    cantorVal p k t < cantorMid p k t ∧ cantorMid p k t < cantorVal p k (t + 1) := by
  induction k generalizing t with
  | zero => simp at ht
  | succ k ih =>
    unfold cantorMid
    by_cases h1 : t + 1 < 2 ^ k
    · have ht0 : ¬ 2 ^ k ≤ t := by omega
      have ht1 : ¬ 2 ^ k ≤ t + 1 := by omega
      have hm0 : t % 2 ^ k = t := Nat.mod_eq_of_lt (by omega)
      have hm1 : (t + 1) % 2 ^ k = t + 1 := Nat.mod_eq_of_lt h1
      simp only [h1, ↓reduceIte, cantorVal, ht0, ht1, zero_mul, zero_add, hm0, hm1]
      exact ih h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t + 1 = 2 ^ k
      · simp only [h2, ↓reduceIte]
        have ht_eq : t = 2 ^ k - 1 := by omega
        have ht0 : ¬ 2 ^ k ≤ t := by omega
        have hm0 : t % 2 ^ k = 2 ^ k - 1 := by rw [ht_eq, Nat.mod_eq_of_lt (by omega)]
        have hval_t : cantorVal p (k + 1) t = p ^ k - 1 := by
          simp [cantorVal, ht0, hm0, cantorVal_two_pow_sub_one (by omega : 1 ≤ p)]
        have hval_t1 : cantorVal p (k + 1) (2 ^ k) = (p - 1) * p ^ k := by
          simp [cantorVal]
        rw [hval_t, hval_t1]
        have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
        have hle1 : 1 * p ^ k ≤ (p - 2) * p ^ k := Nat.mul_le_mul_right _ (by omega)
        have hlt2 : (p - 2) * p ^ k < (p - 1) * p ^ k :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpk
        omega
      · simp only [h2, ↓reduceIte]
        have hge0 : 2 ^ k ≤ t := by omega
        have hge1 : 2 ^ k ≤ t + 1 := by omega
        have hlt_sub : (t - 2 ^ k) + 1 < 2 ^ k := by
          rw [pow_succ] at ht
          omega
        have hm0 : t % 2 ^ k = t - 2 ^ k := by
          rw [Nat.mod_eq_sub_mod hge0, Nat.mod_eq_of_lt (by omega)]
        have hm1 : (t + 1) % 2 ^ k = (t - 2 ^ k) + 1 := by
          have hsub1 : t + 1 - 2 ^ k = (t - 2 ^ k) + 1 := by omega
          rw [Nat.mod_eq_sub_mod hge1, hsub1, Nat.mod_eq_of_lt hlt_sub]
        simp only [cantorVal, hge0, hge1, ↓reduceIte, hm0, hm1]
        have ⟨ha, hb⟩ := ih hlt_sub
        omega

theorem cantorMid_lt {p : ℕ} (hp : 3 ≤ p) {k t : ℕ} (ht : t + 1 < 2 ^ k) :
    cantorMid p k t < p ^ k :=
  (cantorVal_lt_cantorMid_lt_succ hp ht).2.trans (cantorVal_lt (by omega) k (t + 1))

theorem cantorMid_three_eq {k t : ℕ} (ht : t + 1 < 2 ^ k) :
    cantorMid 3 k t = cantorVal 3 k t + 1 := by
  induction k generalizing t with
  | zero => simp at ht
  | succ k ih =>
    unfold cantorMid
    by_cases h1 : t + 1 < 2 ^ k
    · have ht0 : ¬ 2 ^ k ≤ t := by omega
      have hm0 : t % 2 ^ k = t := Nat.mod_eq_of_lt (by omega)
      simp [h1, cantorVal, ht0, hm0, ih h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t + 1 = 2 ^ k
      · simp only [h2, ↓reduceIte]
        have ht_eq : t = 2 ^ k - 1 := by omega
        have ht0 : ¬ 2 ^ k ≤ t := by omega
        have hm0 : t % 2 ^ k = 2 ^ k - 1 := by rw [ht_eq, Nat.mod_eq_of_lt (by omega)]
        have hpk : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
        simp only [cantorVal, ht0, ↓reduceIte, zero_mul, zero_add, hm0,
          cantorVal_two_pow_sub_one (by omega : 1 ≤ 3)]
        omega
      · simp only [h2, ↓reduceIte]
        have hge0 : 2 ^ k ≤ t := by omega
        have hlt_sub : (t - 2 ^ k) + 1 < 2 ^ k := by
          rw [pow_succ] at ht
          omega
        have hm0 : t % 2 ^ k = t - 2 ^ k := by
          rw [Nat.mod_eq_sub_mod hge0, Nat.mod_eq_of_lt (by omega)]
        simp only [cantorVal, hge0, ↓reduceIte, hm0, ih hlt_sub]
        omega

theorem weightVal_cantorVal_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) {c : ZMod p}
    (hc : c ≠ -1) (k t : ℕ) {r : ℕ} (hr : r < p ^ k) :
    weightVal c r (cantorVal p k t) ≠ 0 := by
  have hp1 : 1 ≤ p := Nat.Prime.pos Fact.out
  induction k generalizing t r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    rw [cantorVal, weightVal_zero_ell]
    intro h0
    apply hc
    linear_combination h0
  | succ k ih =>
    have hQ_pos : 0 < p ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (Nat.Prime.ne_zero Fact.out))
    set r₁ := r / p ^ k
    set r₀ := r % p ^ k
    have hr_decomp : r = r₁ * p ^ k + r₀ := by
      dsimp [r₁, r₀]
      rw [mul_comm, Nat.div_add_mod]
    have hr₀_lt : r₀ < p ^ k := Nat.mod_lt r hQ_pos
    have hr₁_lt : r₁ < p := by
      dsimp [r₁]
      rw [pow_succ] at hr
      exact Nat.div_lt_of_lt_mul hr
    set ℓ₀ := cantorVal p k (t % 2 ^ k)
    have hℓ₀_lt : ℓ₀ < p ^ k := cantorVal_lt hp1 k (t % 2 ^ k)
    unfold cantorVal
    change weightVal c r ((if 2 ^ k ≤ t then p - 1 else 0) * p ^ k + ℓ₀) ≠ 0
    rw [hr_decomp]
    by_cases htop : 2 ^ k ≤ t
    · simp only [htop, ↓reduceIte]
      rw [weightVal_two_scale k c r₁ (p - 1) hr₀_lt hℓ₀_lt]
      by_cases hr_top : r₁ < p - 1
      · rw [Nat.choose_eq_zero_of_lt hr_top, Nat.cast_zero, zero_mul, add_zero,
          sum_choose_range_eq_two_pow_zmod hr_top, ← pow_add]
        exact two_pow_ne_zero_zmod hp (r₀ + r₁)
      · have hr_eq : r₁ = p - 1 := by omega
        rw [hr_eq, sum_choose_p_sub_one_eq_zero hp, mul_zero, zero_add, Nat.choose_self,
          Nat.cast_one, one_mul]
        exact ih (t % 2 ^ k) hr₀_lt
    · simp only [htop, ↓reduceIte, zero_mul, zero_add]
      have h0 : ℓ₀ = 0 * p ^ k + ℓ₀ := by simp
      rw [h0, weightVal_two_scale k c r₁ 0 hr₀_lt hℓ₀_lt]
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul]
      exact ih (t % 2 ^ k) hr₀_lt

theorem weightVal_cantorMid_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) {k t : ℕ}
    (ht : t + 1 < 2 ^ k) {r : ℕ} (hr : r < p ^ k) :
    weightVal (-1 : ZMod p) r (cantorMid p k t) ≠ 0 := by
  have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp
  induction k generalizing t r with
  | zero => simp at ht
  | succ k ih =>
    have hQ_pos : 0 < p ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (Nat.Prime.ne_zero Fact.out))
    set r₁ := r / p ^ k
    set r₀ := r % p ^ k
    have hr_decomp : r = r₁ * p ^ k + r₀ := by
      dsimp [r₁, r₀]
      rw [mul_comm, Nat.div_add_mod]
    have hr₀_lt : r₀ < p ^ k := Nat.mod_lt r hQ_pos
    have hr₁_lt : r₁ < p := by
      dsimp [r₁]
      rw [pow_succ] at hr
      exact Nat.div_lt_of_lt_mul hr
    unfold cantorMid
    rw [hr_decomp]
    by_cases h1 : t + 1 < 2 ^ k
    · simp only [h1, ↓reduceIte]
      have hℓ₀_lt : cantorMid p k t < p ^ k := cantorMid_lt hp3 h1
      have h0 : cantorMid p k t = 0 * p ^ k + cantorMid p k t := by simp
      rw [h0, weightVal_two_scale k (-1 : ZMod p) r₁ 0 hr₀_lt hℓ₀_lt]
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul]
      exact ih h1 hr₀_lt
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t + 1 = 2 ^ k
      · simp only [h2, ↓reduceIte]
        have h0 : (p - 2) * p ^ k = (p - 2) * p ^ k + 0 := by simp
        rw [h0, weightVal_two_scale k (-1 : ZMod p) r₁ (p - 2) hr₀_lt hQ_pos,
          weightVal_zero_ell]
        have hneg1 : (-1 : ZMod p) + 1 = 0 := by ring
        rw [hneg1, mul_zero, add_zero]
        exact mul_ne_zero (two_pow_ne_zero_zmod hp r₀) (sum_choose_p_sub_two_ne_zero hp hr₁_lt)
      · simp only [h2, ↓reduceIte]
        have hsub : (t - 2 ^ k) + 1 < 2 ^ k := by
          rw [pow_succ] at ht
          omega
        have hℓ₀_lt : cantorMid p k (t - 2 ^ k) < p ^ k := cantorMid_lt hp3 hsub
        rw [weightVal_two_scale k (-1 : ZMod p) r₁ (p - 1) hr₀_lt hℓ₀_lt]
        by_cases hr_top : r₁ < p - 1
        · rw [Nat.choose_eq_zero_of_lt hr_top, Nat.cast_zero, zero_mul, add_zero,
            sum_choose_range_eq_two_pow_zmod hr_top, ← pow_add]
          exact two_pow_ne_zero_zmod hp (r₀ + r₁)
        · have hr_eq : r₁ = p - 1 := by omega
          rw [hr_eq, sum_choose_p_sub_one_eq_zero hp, mul_zero, zero_add, Nat.choose_self,
            Nat.cast_one, one_mul]
          exact ih hsub hr₀_lt

theorem le_macroPhi_of_forall_weightVal_ne_zero {p : ℕ} [DecidableEq (ZMod p)] {Q ℓ m : ℕ}
    {c : ZMod p} (hℓm : ℓ ≤ m) (hnz : ∀ r, r < Q → weightVal c r ℓ ≠ 0) :
    ℓ ≤ macroPhi Q c m := by
  unfold macroPhi
  suffices hrun : ∀ r, r ≤ Q - 1 → ℓ ≤ dropRun c r m by
    exact hrun (Q - 1) le_rfl
  intro r
  induction r with
  | zero => intro _; exact hℓm
  | succ r ih =>
    intro hr1
    have hr_lt : r + 1 < Q := by omega
    have hprev : ℓ ≤ dropRun c r m := ih (by omega)
    exact (weightVal_dropStep_ne_zero c (r + 1) (dropRun c r m) hprev (hnz (r + 1) hr_lt)).2

theorem cantorVal_le_macroPhi {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) {c : ZMod p}
    (hc : c ≠ -1) (k t : ℕ) {m : ℕ} (hm : cantorVal p k t ≤ m) :
    cantorVal p k t ≤ macroPhi (p ^ k) c m :=
  le_macroPhi_of_forall_weightVal_ne_zero hm fun _ hr => weightVal_cantorVal_ne_zero hp hc k t hr

theorem cantorMid_le_macroPhi {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) {k t : ℕ}
    (ht : t + 1 < 2 ^ k) {m : ℕ} (hm : cantorMid p k t ≤ m) :
    cantorMid p k t ≤ macroPhi (p ^ k) (-1 : ZMod p) m :=
  le_macroPhi_of_forall_weightVal_ne_zero hm fun _ hr => weightVal_cantorMid_ne_zero hp ht hr

theorem macroOrbit_cantorVal_barrier_cycle {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (k : ℕ) :
    ∀ j, j ≤ 2 ^ k - 1 →
      cantorVal p k (2 ^ k - 1 - j) ≤ (macroOrbit (p ^ k) (j * p) (p ^ k - 1, (0 : ZMod p))).1 ∧
        (∀ rem < p, j < 2 ^ k - 1 →
          cantorVal p k (2 ^ k - 1 - j) ≤
            (macroOrbit (p ^ k) (rem + j * p) (p ^ k - 1, (0 : ZMod p))).1) := by
  have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp
  have hstay : ∀ {t : ℕ} {m₀ : ℕ}, cantorVal p k t ≤ m₀ →
      ∀ rem ≤ p - 1,
        cantorVal p k t ≤ (macroOrbit (p ^ k) rem (m₀, (0 : ZMod p))).1 := by
    intro t m₀ hm₀ rem
    induction rem with
    | zero => intro _; simpa [macroOrbit] using hm₀
    | succ rem ih =>
      intro hrem
      have hprev : cantorVal p k t ≤ (macroOrbit (p ^ k) rem (m₀, (0 : ZMod p))).1 := ih (by omega)
      have hc_eq : (macroOrbit (p ^ k) rem (m₀, (0 : ZMod p))).2 = (rem : ZMod p) := by
        simp [macroOrbit_snd]
      have hc_ne : (macroOrbit (p ^ k) rem (m₀, (0 : ZMod p))).2 ≠ -1 := by
        rw [hc_eq]
        exact natCast_ne_neg_one_of_lt (by omega)
      simp only [macroOrbit]
      exact cantorVal_le_macroPhi hp hc_ne k t hprev
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · rw [Nat.zero_mul, Nat.sub_zero, cantorVal_two_pow_sub_one (by omega : 1 ≤ p)]
      exact le_rfl
    · intro rem hrem _
      rw [Nat.zero_mul, add_zero, Nat.sub_zero]
      exact hstay (by rw [cantorVal_two_pow_sub_one (by omega : 1 ≤ p)]) rem (by omega)
  | succ j ih =>
    intro hj1
    have hj_lt : j < 2 ^ k - 1 := by omega
    have ⟨_, hrem_j⟩ := ih (by omega)
    have h_at_pm1 : cantorVal p k (2 ^ k - 1 - j) ≤
        (macroOrbit (p ^ k) ((p - 1) + j * p) (p ^ k - 1, (0 : ZMod p))).1 :=
      hrem_j (p - 1) (by omega) hj_lt
    have ht_lt : (2 ^ k - 1 - (j + 1)) + 1 < 2 ^ k := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    have ht_succ : (2 ^ k - 1 - (j + 1)) + 1 = 2 ^ k - 1 - j := by omega
    have hmid_le : cantorMid p k (2 ^ k - 1 - (j + 1)) ≤
        (macroOrbit (p ^ k) ((p - 1) + j * p) (p ^ k - 1, (0 : ZMod p))).1 := by
      have hlt2 := (cantorVal_lt_cantorMid_lt_succ hp3 ht_lt).2
      rw [ht_succ] at hlt2
      exact (le_of_lt hlt2).trans h_at_pm1
    have hc_pm1 : (macroOrbit (p ^ k) ((p - 1) + j * p) (p ^ k - 1, (0 : ZMod p))).2 = -1 := by
      rw [macroOrbit_snd, zero_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
        add_zero, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hstep_p : cantorVal p k (2 ^ k - 1 - (j + 1)) ≤
        (macroOrbit (p ^ k) ((j + 1) * p) (p ^ k - 1, (0 : ZMod p))).1 := by
      have hmul : (j + 1) * p = ((p - 1) + j * p) + 1 := by
        have : (j + 1) * p = p + j * p := by ring
        omega
      rw [hmul]
      simp only [macroOrbit, hc_pm1]
      have h1 := (cantorVal_lt_cantorMid_lt_succ hp3 ht_lt).1
      exact (le_of_lt h1).trans (cantorMid_le_macroPhi hp ht_lt hmid_le)
    refine ⟨hstep_p, ?_⟩
    intro rem hrem _
    rw [macroOrbit_add]
    have hc0 : (macroOrbit (p ^ k) ((j + 1) * p) (p ^ k - 1, (0 : ZMod p))).2 = 0 := by
      rw [macroOrbit_snd, zero_add, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have hpair : macroOrbit (p ^ k) ((j + 1) * p) (p ^ k - 1, (0 : ZMod p)) =
        ((macroOrbit (p ^ k) ((j + 1) * p) (p ^ k - 1, (0 : ZMod p))).1, (0 : ZMod p)) :=
      Prod.ext rfl hc0
    rw [hpair]
    exact hstay hstep_p rem (by omega)

/-- Universal Cantor Barrier Theorem: for every odd prime `p ≥ 3` and every `k : ℕ`,
`macroOrbit (p^k) u (p^k - 1, 0) ≠ (0, -1)` for all `u < p * 2^k - 1`. -/
theorem macroOrbit_ne_zero_neg_one_of_lt {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) (k : ℕ)
    {u : ℕ} (hu : u < p * 2 ^ k - 1) :
    macroOrbit (p ^ k) u (p ^ k - 1, (0 : ZMod p)) ≠ (0, -1) := by
  have hp3 : 3 ≤ p := three_le_of_prime_ne_two hp
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hdiv_mod := Nat.div_add_mod u p
  have hmod_lt : u % p < p := Nat.mod_lt u (by omega)
  have hdiv_lt : u / p < 2 ^ k := by
    apply Nat.div_lt_of_lt_mul
    have : u < p * 2 ^ k := by omega
    linarith
  generalize hj_def : u / p = j at hdiv_mod hdiv_lt
  generalize hrem_def : u % p = rem at hdiv_mod hmod_lt
  have hu_eq : u = rem + j * p := by linarith
  have hrem_lt : rem < p := hmod_lt
  by_cases hj : j < 2 ^ k - 1
  · have hbar := (macroOrbit_cantorVal_barrier_cycle hp k j (by omega)).2 rem hrem_lt hj
    have ht_pos : 1 ≤ 2 ^ k - 1 - j := by omega
    have ht_lt : 2 ^ k - 1 - j < 2 ^ k := by omega
    have hpos : 1 ≤ cantorVal p k (2 ^ k - 1 - j) :=
      cantorVal_pos_of_pos (by omega) ht_pos ht_lt
    rw [← hu_eq] at hbar
    intro heq
    have : (macroOrbit (p ^ k) u (p ^ k - 1, (0 : ZMod p))).1 = 0 := congrArg Prod.fst heq
    omega
  · have hj_eq : j = 2 ^ k - 1 := by omega
    have hdecomp : p * 2 ^ k = (2 ^ k - 1) * p + p := by
      calc
        p * 2 ^ k = 2 ^ k * p := mul_comm _ _
        _ = (2 ^ k - 1 + 1) * p := by rw [Nat.sub_add_cancel h2k]
        _ = (2 ^ k - 1) * p + p := by ring
    have hrem_lt_pm1 : rem < p - 1 := by
      rw [hj_eq] at hu_eq
      omega
    intro heq
    have hsnd : (macroOrbit (p ^ k) u (p ^ k - 1, (0 : ZMod p))).2 = -1 := congrArg Prod.snd heq
    rw [macroOrbit_snd, zero_add, hu_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, add_zero] at hsnd
    exact natCast_ne_neg_one_of_lt hrem_lt_pm1 hsnd

/-! ### Exact Ternary Cantor Orbit at `p = 3` -/

section PrimeThree

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Witness `r* ∈ {1, ..., 3^k - 1}` at `p = 3, c = 2` annihilating every height in
`(cantorMid 3 k t, cantorVal 3 k (t + 1)]`. -/
def dropRStar : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t =>
    if t + 1 < 2 ^ k then dropRStar k t
    else if t + 1 = 2 ^ k then 2 * 3 ^ k
    else 2 * 3 ^ k + dropRStar k (t - 2 ^ k)

/-- Witness `r** ∈ {1, ..., 3^k - 1}` at `p = 3, c = 0` annihilating `cantorMid 3 k t`. -/
def dropRStarStar : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t =>
    if t + 1 < 2 ^ k then dropRStarStar k t
    else if t + 1 = 2 ^ k then (if k = 0 then 2 else 3 ^ k + 1)
    else 2 * 3 ^ k + dropRStarStar k (t - 2 ^ k)

theorem dropRStar_bounds {k t : ℕ} (ht : t + 1 < 2 ^ k) :
    1 ≤ dropRStar k t ∧ dropRStar k t < 3 ^ k := by
  induction k generalizing t with
  | zero => simp at ht
  | succ k ih =>
    have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    unfold dropRStar
    by_cases h1 : t + 1 < 2 ^ k
    · simp only [h1, ↓reduceIte]
      have ⟨ha, hb⟩ := ih h1
      rw [pow_succ]
      omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t + 1 = 2 ^ k
      · simp only [h2, ↓reduceIte]
        rw [pow_succ]
        omega
      · simp only [h2, ↓reduceIte]
        have hsub : (t - 2 ^ k) + 1 < 2 ^ k := by
          rw [pow_succ] at ht
          omega
        have ⟨ha, hb⟩ := ih hsub
        rw [pow_succ]
        omega

theorem dropRStarStar_bounds {k t : ℕ} (ht : t + 1 < 2 ^ k) :
    1 ≤ dropRStarStar k t ∧ dropRStarStar k t < 3 ^ k := by
  induction k generalizing t with
  | zero => simp at ht
  | succ k ih =>
    have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    unfold dropRStarStar
    by_cases h1 : t + 1 < 2 ^ k
    · simp only [h1, ↓reduceIte]
      have ⟨ha, hb⟩ := ih h1
      rw [pow_succ]
      omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t + 1 = 2 ^ k
      · simp only [h2, ↓reduceIte]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [hk0, ↓reduceIte]
          have h3k_ge3 : 3 ≤ 3 ^ k := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [pow_succ]
            have : 1 ≤ 3 ^ k' := Nat.one_le_pow k' 3 (by omega)
            omega
          rw [pow_succ]
          omega
      · simp only [h2, ↓reduceIte]
        have hsub : (t - 2 ^ k) + 1 < 2 ^ k := by
          rw [pow_succ] at ht
          omega
        have ⟨ha, hb⟩ := ih hsub
        rw [pow_succ]
        omega

private theorem sum_range_two_choose_two_zmod3 :
    (∑ i ∈ Finset.range 2, ((2 : ℕ).choose i : ZMod 3)) = 0 := by
  decide

private theorem two_pow_zero_choose_two_one_zmod3 :
    (2 : ZMod 3) ^ 0 * (∑ i ∈ Finset.range 1, ((2 : ℕ).choose i : ZMod 3)) +
      ((2 : ℕ).choose 1 : ZMod 3) * 1 = 0 := by
  decide

private theorem two_pow_one_choose_one_one_zmod3 :
    (2 : ZMod 3) ^ 1 * (∑ i ∈ Finset.range 1, ((1 : ℕ).choose i : ZMod 3)) +
      ((1 : ℕ).choose 1 : ZMod 3) * ((0 : ZMod 3) + 1) = 0 := by
  decide

theorem weightVal_three_dropRStar_eq_zero {k t : ℕ} (ht : t + 1 < 2 ^ k) {ℓ : ℕ}
    (hgt : cantorMid 3 k t < ℓ) (hle : ℓ ≤ cantorVal 3 k (t + 1)) :
    weightVal (-1 : ZMod 3) (dropRStar k t) ℓ = 0 := by
  induction k generalizing t ℓ with
  | zero => simp at ht
  | succ k ih =>
    have hQ_pos : 0 < 3 ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by omega))
    unfold dropRStar
    by_cases h1 : t + 1 < 2 ^ k
    · have ht1 : ¬ 2 ^ k ≤ t + 1 := by omega
      have hm1 : (t + 1) % 2 ^ k = t + 1 := Nat.mod_eq_of_lt h1
      simp only [cantorMid, h1, ↓reduceIte] at hgt
      simp only [cantorVal, ht1, ↓reduceIte, zero_mul, zero_add, hm1] at hle
      simp only [h1, ↓reduceIte]
      have hrs_lt : dropRStar k t < 3 ^ k := (dropRStar_bounds h1).2
      have hℓ_lt : ℓ < 3 ^ k := lt_of_le_of_lt hle (cantorVal_lt (by omega) k (t + 1))
      have hr0 : dropRStar k t = 0 * 3 ^ k + dropRStar k t := by simp
      have hℓ0 : ℓ = 0 * 3 ^ k + ℓ := by simp
      rw [hr0, hℓ0, weightVal_two_scale k (-1 : ZMod 3) 0 0 hrs_lt hℓ_lt]
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul]
      exact ih h1 hgt hle
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t + 1 = 2 ^ k
      · simp only [h2, ↓reduceIte]
        have hmid_eq : cantorMid 3 (k + 1) t = 3 ^ k := by
          simp [cantorMid, h2]
        have hval_eq : cantorVal 3 (k + 1) (t + 1) = 2 * 3 ^ k := by
          rw [h2]
          simp [cantorVal]
        rw [hmid_eq] at hgt
        rw [hval_eq] at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · have hr0 : 2 * 3 ^ k = 2 * 3 ^ k + 0 := by simp
          rw [hr0, weightVal_two_scale k (-1 : ZMod 3) 2 2 hQ_pos hQ_pos,
            sum_range_two_choose_two_zmod3, mul_zero, zero_add, Nat.choose_self, Nat.cast_one,
            one_mul, weightVal_zero_ell]
          ring
        · have hsub_pos : 1 ≤ ℓ - 3 ^ k := by omega
          have hsub_lt : ℓ - 3 ^ k < 3 ^ k := by omega
          have hℓ_eq : ℓ = 1 * 3 ^ k + (ℓ - 3 ^ k) := by omega
          have hr_eq : 2 * 3 ^ k = 2 * 3 ^ k + 0 := by simp
          rw [hr_eq, hℓ_eq, weightVal_two_scale k (-1 : ZMod 3) 2 1 hQ_pos hsub_lt]
          have hW0 : weightVal (-1 : ZMod 3) 0 (ℓ - 3 ^ k) = 1 := by
            unfold weightVal
            rw [Nat.choose_eq_zero_of_lt (by omega : 0 < ℓ - 3 ^ k), Nat.cast_zero, mul_zero,
              zero_add]
            have hsplit : (ℓ - 3 ^ k) + 1 = 1 + (ℓ - 3 ^ k) := by omega
            rw [hsplit, Finset.sum_range_add]
            have hz : ∑ x ∈ Finset.range (ℓ - 3 ^ k),
                (((0 : ℕ).choose (1 + x) : ℕ) : ZMod 3) = 0 := by
              apply Finset.sum_eq_zero
              intro x _
              rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
            rw [hz, add_zero]
            simp
          rw [hW0]
          exact two_pow_zero_choose_two_one_zmod3
      · simp only [h2, ↓reduceIte]
        have hge1 : 2 ^ k ≤ t + 1 := by omega
        have hsub : (t - 2 ^ k) + 1 < 2 ^ k := by
          rw [pow_succ] at ht
          omega
        have hm1 : (t + 1) % 2 ^ k = (t - 2 ^ k) + 1 := by
          have hsub1 : t + 1 - 2 ^ k = (t - 2 ^ k) + 1 := by omega
          rw [Nat.mod_eq_sub_mod hge1, hsub1, Nat.mod_eq_of_lt hsub]
        have hmid_eq : cantorMid 3 (k + 1) t = 2 * 3 ^ k + cantorMid 3 k (t - 2 ^ k) := by
          simp [cantorMid, h1, h2]
        have hval_eq : cantorVal 3 (k + 1) (t + 1) =
            2 * 3 ^ k + cantorVal 3 k ((t - 2 ^ k) + 1) := by
          simp [cantorVal, hge1, hm1]
        rw [hmid_eq] at hgt
        rw [hval_eq] at hle
        have hℓ0_gt : cantorMid 3 k (t - 2 ^ k) < ℓ - 2 * 3 ^ k := by omega
        have hℓ0_le : ℓ - 2 * 3 ^ k ≤ cantorVal 3 k ((t - 2 ^ k) + 1) := by omega
        have hℓ0_lt : ℓ - 2 * 3 ^ k < 3 ^ k :=
          lt_of_le_of_lt hℓ0_le (cantorVal_lt (by omega) k ((t - 2 ^ k) + 1))
        have hrs_lt : dropRStar k (t - 2 ^ k) < 3 ^ k := (dropRStar_bounds hsub).2
        have hℓ_eq : ℓ = 2 * 3 ^ k + (ℓ - 2 * 3 ^ k) := by omega
        rw [hℓ_eq, weightVal_two_scale k (-1 : ZMod 3) 2 2 hrs_lt hℓ0_lt,
          sum_range_two_choose_two_zmod3, mul_zero, zero_add, Nat.choose_self, Nat.cast_one,
          one_mul]
        exact ih hsub hℓ0_gt hℓ0_le

theorem weightVal_three_dropRStarStar_eq_zero {k t : ℕ} (ht : t + 1 < 2 ^ k) :
    weightVal (0 : ZMod 3) (dropRStarStar k t) (cantorMid 3 k t) = 0 := by
  induction k generalizing t with
  | zero => simp at ht
  | succ k ih =>
    unfold dropRStarStar cantorMid
    by_cases h1 : t + 1 < 2 ^ k
    · simp only [h1, ↓reduceIte]
      have hrs_lt : dropRStarStar k t < 3 ^ k := (dropRStarStar_bounds h1).2
      have hℓ_lt : cantorMid 3 k t < 3 ^ k := cantorMid_lt (by omega) h1
      have hr0 : dropRStarStar k t = 0 * 3 ^ k + dropRStarStar k t := by simp
      have hℓ0 : cantorMid 3 k t = 0 * 3 ^ k + cantorMid 3 k t := by simp
      rw [hr0, hℓ0, weightVal_two_scale k (0 : ZMod 3) 0 0 hrs_lt hℓ_lt]
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul]
      exact ih h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t + 1 = 2 ^ k
      · simp only [h2, ↓reduceIte]
        by_cases hk0 : k = 0
        · subst hk0
          decide
        · simp only [hk0, ↓reduceIte]
          have hQ_gt1 : 1 < 3 ^ k := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [pow_succ]
            have : 1 ≤ 3 ^ k' := Nat.one_le_pow k' 3 (by omega)
            omega
          have hr_eq : 3 ^ k + 1 = 1 * 3 ^ k + 1 := by ring
          have hℓ_eq : (3 - 2) * 3 ^ k = 1 * 3 ^ k + 0 := by ring
          rw [hr_eq, hℓ_eq, weightVal_two_scale k (0 : ZMod 3) 1 1 hQ_gt1 (by omega : 0 < 3 ^ k),
            weightVal_zero_ell]
          exact two_pow_one_choose_one_one_zmod3
      · simp only [h2, ↓reduceIte]
        have hsub : (t - 2 ^ k) + 1 < 2 ^ k := by
          rw [pow_succ] at ht
          omega
        have hrs_lt : dropRStarStar k (t - 2 ^ k) < 3 ^ k := (dropRStarStar_bounds hsub).2
        have hℓ_lt : cantorMid 3 k (t - 2 ^ k) < 3 ^ k := cantorMid_lt (by omega) hsub
        have hℓ_eq : (3 - 1) * 3 ^ k + cantorMid 3 k (t - 2 ^ k) =
            2 * 3 ^ k + cantorMid 3 k (t - 2 ^ k) := by ring
        rw [hℓ_eq, weightVal_two_scale k (0 : ZMod 3) 2 2 hrs_lt hℓ_lt,
          sum_range_two_choose_two_zmod3, mul_zero, zero_add, Nat.choose_self, Nat.cast_one,
          one_mul]
        exact ih hsub

theorem dropStep_le_of_interval_zero {p : ℕ} [DecidableEq (ZMod p)] (c : ZMod p) (r v m : ℕ)
    (hz : ∀ ℓ, v < ℓ → ℓ ≤ m → weightVal c r ℓ = 0) :
    dropStep c r m ≤ v := by
  induction m with
  | zero => exact Nat.zero_le v
  | succ m ih =>
    by_cases hle : m + 1 ≤ v
    · exact (dropStep_le c r (m + 1)).trans hle
    · have hgt : v < m + 1 := by omega
      have htop : weightVal c r (m + 1) = 0 := hz (m + 1) hgt le_rfl
      have hds : dropStep c r (m + 1) = dropStep c r m := by simp [dropStep, htop]
      rw [hds]
      exact ih fun ℓ h1 h2 => hz ℓ h1 (h2.trans (Nat.le_succ m))

theorem macroPhi_le_of_interval_zero {p : ℕ} [DecidableEq (ZMod p)] {Q r v m : ℕ}
    (hr1 : 1 ≤ r) (hrQ : r < Q) {c : ZMod p}
    (hz : ∀ ℓ, v < ℓ → ℓ ≤ m → weightVal c r ℓ = 0) :
    macroPhi Q c m ≤ v := by
  have hr_le : r ≤ Q - 1 := by omega
  have htail : macroPhi Q c m ≤ dropRun c r m := by
    have hsplit : Q - 1 = (Q - 1 - r) + r := (Nat.sub_add_cancel hr_le).symm
    unfold macroPhi
    rw [hsplit]
    clear hsplit hr_le hrQ
    induction (Q - 1 - r) with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_add]
      exact (dropStep_le c _ _).trans ih
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hprev : dropRun c r' m ≤ m := dropRun_le c r' m
  have hstep : dropRun c (r' + 1) m ≤ v :=
    dropStep_le_of_interval_zero c (r' + 1) v (dropRun c r' m)
      fun ℓ h1 h2 => hz ℓ h1 (h2.trans hprev)
  exact htail.trans hstep

theorem macroPhi_three_cantorVal_eq {c : ZMod 3} (hc : c ≠ -1) (k t : ℕ) :
    macroPhi (3 ^ k) c (cantorVal 3 k t) = cantorVal 3 k t :=
  le_antisymm (macroPhi_le (3 ^ k) c _) (cantorVal_le_macroPhi (by omega) hc k t le_rfl)

theorem macroPhi_three_neg_one_eq_cantorMid {k t : ℕ} (ht : t + 1 < 2 ^ k) :
    macroPhi (3 ^ k) (-1 : ZMod 3) (cantorVal 3 k (t + 1)) = cantorMid 3 k t := by
  apply le_antisymm
  · have ⟨hr1, hrQ⟩ := dropRStar_bounds ht
    exact macroPhi_le_of_interval_zero hr1 hrQ fun ℓ h1 h2 =>
      weightVal_three_dropRStar_eq_zero ht h1 h2
  · have hlt := (cantorVal_lt_cantorMid_lt_succ (by omega : 3 ≤ 3) ht).2
    exact cantorMid_le_macroPhi (by omega) ht (le_of_lt hlt)

theorem macroPhi_three_zero_cantorMid_eq {k t : ℕ} (ht : t + 1 < 2 ^ k) :
    macroPhi (3 ^ k) (0 : ZMod 3) (cantorMid 3 k t) = cantorVal 3 k t := by
  have hmid : cantorMid 3 k t = cantorVal 3 k t + 1 := cantorMid_three_eq ht
  apply le_antisymm
  · have ⟨hr1, hrQ⟩ := dropRStarStar_bounds ht
    have hpos : 1 ≤ cantorMid 3 k t := by omega
    have hlt := macroPhi_lt_of_weightVal_zero hpos hr1 hrQ
      (weightVal_three_dropRStarStar_eq_zero ht)
    omega
  · have hle : cantorVal 3 k t ≤ cantorMid 3 k t := by omega
    have hc0 : (0 : ZMod 3) ≠ -1 := by decide
    exact cantorVal_le_macroPhi (by omega) hc0 k t hle

private theorem zero_ne_neg_one_zmod3 : (0 : ZMod 3) ≠ -1 := by decide
private theorem one_ne_neg_one_zmod3 : (1 : ZMod 3) ≠ -1 := by decide
private theorem one_add_one_eq_neg_one_zmod3 : (1 : ZMod 3) + 1 = -1 := by decide

/-- Exact Ternary Macro-Termination Theorem: for every `k : ℕ`, `macroOrbit (3^k)` starting from
`(3^k - 1, 0)` reaches `(0, -1)` at exact minimal step `3 * 2^k - 1`. -/
theorem macroOrbit_three_exact [Fact (Nat.Prime 3)] (k : ℕ) :
    macroOrbit (3 ^ k) (3 * 2 ^ k - 1) (3 ^ k - 1, (0 : ZMod 3)) = (0, -1) ∧
      ∀ u < 3 * 2 ^ k - 1,
        macroOrbit (3 ^ k) u (3 ^ k - 1, (0 : ZMod 3)) ≠ (0, -1) := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hc0_ne : (0 : ZMod 3) ≠ -1 := zero_ne_neg_one_zmod3
  have hc1_ne : (1 : ZMod 3) ≠ -1 := one_ne_neg_one_zmod3
  have h11 : (1 : ZMod 3) + 1 = -1 := one_add_one_eq_neg_one_zmod3
  have hm11 : (-1 : ZMod 3) + 1 = 0 := by ring
  have hcycle : ∀ j ≤ 2 ^ k - 1,
      macroOrbit (3 ^ k) (1 + 3 * j) (3 ^ k - 1, (0 : ZMod 3)) =
        (cantorVal 3 k (2 ^ k - 1 - j), (1 : ZMod 3)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hu0 : 3 ^ k - 1 = cantorVal 3 k (2 ^ k - 1) :=
        (cantorVal_two_pow_sub_one (by omega : 1 ≤ 3) k).symm
      have hidx0 : 1 + 3 * 0 = 1 := rfl
      rw [hidx0, Nat.sub_zero]
      simp only [macroOrbit, hu0, macroPhi_three_cantorVal_eq hc0_ne, zero_add]
    | succ j ih =>
      intro hj1
      have hprev := ih (by omega)
      have ht_lt : (2 ^ k - 1 - (j + 1)) + 1 < 2 ^ k := by omega
      have ht_succ : (2 ^ k - 1 - (j + 1)) + 1 = 2 ^ k - 1 - j := by omega
      have hstep1 : macroOrbit (3 ^ k) (2 + 3 * j) (3 ^ k - 1, (0 : ZMod 3)) =
          (cantorVal 3 k (2 ^ k - 1 - j), (-1 : ZMod 3)) := by
        have hidx : 2 + 3 * j = (1 + 3 * j) + 1 := by omega
        rw [hidx, macroOrbit, hprev, macroPhi_three_cantorVal_eq hc1_ne, h11]
      have hstep2 : macroOrbit (3 ^ k) (3 + 3 * j) (3 ^ k - 1, (0 : ZMod 3)) =
          (cantorMid 3 k (2 ^ k - 1 - (j + 1)), (0 : ZMod 3)) := by
        have hidx : 3 + 3 * j = (2 + 3 * j) + 1 := by omega
        rw [hidx, macroOrbit, hstep1, ← ht_succ, macroPhi_three_neg_one_eq_cantorMid ht_lt, hm11]
      have hidx3 : 1 + 3 * (j + 1) = (3 + 3 * j) + 1 := by omega
      rw [hidx3, macroOrbit, hstep2, macroPhi_three_zero_cantorMid_eq ht_lt, zero_add]
  have hat_end := hcycle (2 ^ k - 1) le_rfl
  rw [Nat.sub_self, cantorVal_zero] at hat_end
  have hlast_idx : 3 * 2 ^ k - 1 = (1 + 3 * (2 ^ k - 1)) + 1 := by omega
  have hend : macroOrbit (3 ^ k) (3 * 2 ^ k - 1) (3 ^ k - 1, (0 : ZMod 3)) = (0, -1) := by
    rw [hlast_idx, macroOrbit, hat_end]
    have hphi0 : macroPhi (3 ^ k) (1 : ZMod 3) 0 = 0 :=
      Nat.eq_zero_of_le_zero (macroPhi_le (3 ^ k) (1 : ZMod 3) 0)
    rw [hphi0, h11]
  exact ⟨hend, fun u hu => macroOrbit_ne_zero_neg_one_of_lt (by omega) k hu⟩

end PrimeThree

end TruthMines.Results.PolynomialCollatz
