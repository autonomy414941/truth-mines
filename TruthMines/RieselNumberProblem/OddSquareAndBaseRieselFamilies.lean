import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TruthMines.SierpinskiSelfridgeCoverings.MersenneOrderAndCardinalityBarriers

/-!
# Odd-Square Algebraic Riesel Families, Eighth-Residue Obstructions, and Settled Base-`b` Riesel Numbers

This module establishes three foundational structural results on the Riesel number problem
(`k * 2^n - 1` composite for all `n ≥ 1`):
- **Algebraic Difference-of-Squares Riesel Mechanism & Eighth-Residue Barrier**:
  Every odd square `k = m^2` (`m ≥ 2`) satisfies `IsComposite (m^2 * 2^(2*j) - 1)` for all `j ≥ 1`
  without covering primes on even exponents, while quadratic reciprocity forces every odd prime
  covering any odd exponent `n = 2*j + 1` of `m^2 * 2^n - 1` (`m ≥ 1`) to satisfy
  `p ≡ 1` or `7 [MOD 8]`.
- **Infinite Twenty-Prime Odd-Square Riesel Family**:
  Constructs an explicit arithmetic progression `m = oddSqRieselBaseRoot + t * oddSqRieselRootStep`
  divisible by `3` and `5` such that `IsRieselNumber (m^2)` holds for every `t : ℕ`, covered on odd
  exponents with period `720` exclusively by twenty primes `p ≡ ±1 [MOD 8]`.
- **Exact Smallest Generalized Base-`b` Riesel Numbers**:
  Proves both upper-bound coverings and exact minimality (`∀ k, 1 ≤ k → k < k* → ¬ IsBaseRieselNumber b k`)
  for `b = 20` (`k* = 8`), `b = 32` (`k* = 10`), and `b = 8` (`k* = 14`).
-/

set_option autoImplicit false

namespace TruthMines.RieselNumberProblem

open TruthMines.SierpinskiSelfridgeCoverings

/-- A finite set of primes `S` is a Riesel prime covering set for `k` if every term `k * 2^n - 1`
(`n ≥ 1`) is divisible by at least one prime `p ∈ S`. -/
def IsRieselPrimeCoveringSet (k : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧ ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S, p ∣ k * 2 ^ n - 1

/-- If `S` is a Riesel prime covering set for an odd integer `k` whose primes are all at most `k`,
then `k` is a Riesel number. -/
theorem isRieselNumber_of_isRieselPrimeCoveringSet {k : ℕ} {S : Finset ℕ}
    (hk : Odd k) (hcov : IsRieselPrimeCoveringSet k S) (hle : ∀ p ∈ S, p ≤ k) :
    IsRieselNumber k := by
  refine ⟨hk, fun n hn => ?_⟩
  rcases hcov.2 n hn with ⟨p, hpS, hdvd⟩
  have hp : Nat.Prime p := hcov.1 p hpS
  have hpk : p ≤ k := hle p hpS
  have hpow : 2 ≤ 2 ^ n := by
    have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    simpa using h1
  have hlt : p < k * 2 ^ n - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hmul : 2 * k ≤ k * 2 ^ n := by
      rw [mul_comm 2 k]
      exact Nat.mul_le_mul_left k hpow
    omega
  exact isComposite_of_dvd_of_lt hp.one_lt hlt hdvd

/-- The prime `2` never divides `k * 2^n - 1` for `k ≥ 1` and `n ≥ 1`. -/
theorem not_two_dvd_rieselTerm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ¬ (2 ∣ k * 2 ^ n - 1) := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  have heven : 2 ∣ k * 2 ^ (1 + m) := by
    rw [pow_add, pow_one]
    exact ⟨k * 2 ^ m, by ring⟩
  have hge1 : 1 ≤ k * 2 ^ (1 + m) := Nat.mul_le_mul hk Nat.one_le_two_pow
  intro hdvd
  have hsum : k * 2 ^ (1 + m) - 1 + 1 = k * 2 ^ (1 + m) := Nat.sub_add_cancel hge1
  have h1 : 2 ∣ 1 := by
    have h2 := heven
    rw [← hsum] at h2
    exact (Nat.dvd_add_right hdvd).mp h2
  exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by decide)

/-- No divisor `p > 1` of `k` can divide `k * 2^n - 1` (`k ≥ 1`). -/
theorem not_dvd_rieselTerm_of_dvd_multiplier {p k : ℕ}
    (hp : 1 < p) (hk : 1 ≤ k) (hpk : p ∣ k) (n : ℕ) :
    ¬ (p ∣ k * 2 ^ n - 1) := by
  intro hdvd
  have hmul : p ∣ k * 2 ^ n := dvd_mul_of_dvd_left hpk (2 ^ n)
  have hge1 : 1 ≤ k * 2 ^ n := Nat.mul_le_mul hk Nat.one_le_two_pow
  have hsum : k * 2 ^ n - 1 + 1 = k * 2 ^ n := Nat.sub_add_cancel hge1
  rw [← hsum] at hmul
  have h1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp hmul
  exact absurd (Nat.le_of_dvd Nat.one_pos h1) (not_le_of_gt hp)

/-- Difference-of-squares compositeness for even exponents of odd-square Riesel candidates:
for every `m ≥ 2` and `j ≥ 1`, `m^2 * 2^(2*j) - 1 = (m * 2^j - 1) * (m * 2^j + 1)` is composite. -/
theorem isComposite_odd_sq_riesel_even_exp {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) :
    IsComposite (m ^ 2 * 2 ^ (2 * j) - 1) := by
  have hpow : 2 ≤ 2 ^ j := by
    have h1 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    simpa using h1
  have hm2 : 4 ≤ m * 2 ^ j := Nat.mul_le_mul hm hpow
  have hfac : m ^ 2 * 2 ^ (2 * j) - 1 = (m * 2 ^ j - 1) * (m * 2 ^ j + 1) := by
    have hsq : m ^ 2 * 2 ^ (2 * j) = (m * 2 ^ j) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm 2 j]
    rw [hsq]
    have hge1 : 1 ≤ m * 2 ^ j := by omega
    zify [hge1, (show 1 ≤ (m * 2 ^ j) ^ 2 by nlinarith)]
    ring
  rw [hfac]
  exact isComposite_mul (by omega) (by omega)

/-- Quadratic-Reciprocity Eighth-Residue Obstruction:
if an odd prime `p` divides `m^2 * 2^(2*j + 1) - 1` (`m ≥ 1`), then `2` is a square modulo `p`,
so `p % 8 = 1 ∨ p % 8 = 7`. Hence no prime `p ≡ 3` or `5 [MOD 8]` can cover any odd exponent
for an odd-square Riesel candidate `k = m^2`. -/
theorem mod_eight_eq_one_or_seven_of_dvd_odd_sq_riesel_odd_exp
    {p m j : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (hdvd : p ∣ m ^ 2 * 2 ^ (2 * j + 1) - 1) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hge1 : 1 ≤ m ^ 2 * 2 ^ (2 * j + 1) := by
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
    exact Nat.mul_le_mul hm1 Nat.one_le_two_pow
  have hcast : ((m ^ 2 * 2 ^ (2 * j + 1) - 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_sub hge1] at hcast
  push_cast at hcast
  have heq : (m : ZMod p) ^ 2 * (2 : ZMod p) ^ (2 * j + 1) = 1 := sub_eq_zero.mp hcast
  have hpow : (m * 2 ^ j : ZMod p) ^ 2 * (2 : ZMod p) = 1 := by
    calc
      (m * 2 ^ j : ZMod p) ^ 2 * (2 : ZMod p)
          = (m : ZMod p) ^ 2 * ((2 : ZMod p) ^ (2 * j) * 2) := by
            rw [mul_pow, ← pow_mul, mul_comm j 2, mul_assoc]
      _ = (m : ZMod p) ^ 2 * (2 : ZMod p) ^ (2 * j + 1) := by rw [← pow_succ]
      _ = 1 := heq
  set u : ZMod p := (m * 2 ^ j : ZMod p)
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide), zero_mul] at hpow; exact zero_ne_one hpow
  have h2sq : (2 : ZMod p) = u⁻¹ * u⁻¹ := by
    have h1 : (2 : ZMod p) * u ^ 2 = 1 := by rw [mul_comm]; exact hpow
    have h2 : (2 : ZMod p) * (u * u) * u⁻¹ * u⁻¹ = 1 * u⁻¹ * u⁻¹ := by
      rw [← sq, h1]
    have h3 : (2 : ZMod p) * (u * u) * u⁻¹ * u⁻¹ = (2 : ZMod p) := by
      calc
        (2 : ZMod p) * (u * u) * u⁻¹ * u⁻¹
            = (2 : ZMod p) * u * (u * u⁻¹) * u⁻¹ := by ring
        _ = (2 : ZMod p) * u * 1 * u⁻¹ := by rw [ZMod.mul_inv_of_unit u (IsUnit.mk0 u hu_ne)]
        _ = (2 : ZMod p) * (u * u⁻¹) := by ring
        _ = (2 : ZMod p) := by rw [ZMod.mul_inv_of_unit u (IsUnit.mk0 u hu_ne), mul_one]
    rw [← h3, h2, one_mul]
  exact (ZMod.exists_sq_eq_two_iff hp2).mp ⟨u⁻¹, h2sq⟩

/-! ## Low-Depth Tail-Recursive Modular Exponentiation & Binary-Tree Primality Certificates -/

/-- Tail-recursive binary modular exponentiation `(acc * b^e) % m` (stack depth `≤ fuel`). -/
def powModAcc (b e m acc : ℕ) : ℕ → ℕ
  | 0 => (acc * (b ^ e % m)) % m
  | fuel + 1 =>
      if e == 0 then acc % m
      else
        let accNext := if e % 2 == 1 then (acc * b) % m else acc
        powModAcc ((b * b) % m) (e / 2) m accNext fuel

theorem powModAcc_eq : ∀ (fuel b e m acc : ℕ), powModAcc b e m acc fuel = (acc * b ^ e) % m
  | 0, b, e, m, acc => by
      unfold powModAcc
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  | fuel + 1, b, e, m, acc => by
      unfold powModAcc
      by_cases he : e = 0
      · simp [he]
      · have hne : (e == 0) = false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte, powModAcc_eq fuel]
        have hpow_sq : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
          rw [← Nat.pow_mod, ← sq, ← pow_mul]
        by_cases hodd : e % 2 = 1
        · have hb1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
          simp only [hb1, ↓reduceIte]
          rw [Nat.mul_mod, Nat.mod_mod, hpow_sq, ← Nat.mul_mod, mul_assoc,
            ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        · have hb0 : (e % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hb0, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.mul_mod, hpow_sq, ← Nat.mul_mod, show 2 * (e / 2) = e by omega]

theorem powModAcc_one (fuel b e m : ℕ) : powModAcc b e m 1 fuel = (b ^ e) % m := by
  rw [powModAcc_eq, one_mul]

/-- Balanced binary trial-division tree of depth `depth` (stack depth `≤ depth + 2`). -/
def checkNoDivTree (p : ℕ) : ℕ → ℕ → Bool
  | 0, f => if Nat.ble (p + 1) (f * f) then true else !(p % f == 0)
  | depth + 1, f =>
      if Nat.ble (p + 1) (f * f) then true
      else checkNoDivTree p depth f && checkNoDivTree p depth (f + pow2Rec depth)

theorem checkNoDivTree_sound {p : ℕ} :
    ∀ {depth base d : ℕ}, base ≤ d → d < base + 2 ^ depth → d * d ≤ p →
      checkNoDivTree p depth base = true → ¬ (d ∣ p)
  | 0, base, d, hle, hlt, hdd, hchk => by
      have hdeq : d = base := by simp at hlt; omega
      subst hdeq
      unfold checkNoDivTree at hchk
      by_cases hble : Nat.ble (p + 1) (d * d) = true
      · have := Nat.le_of_ble_eq_true hble; omega
      · have hnot : Nat.ble (p + 1) (d * d) = false := Bool.eq_false_iff.mpr hble
        rw [hnot] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        intro hdvd
        rw [Nat.mod_eq_zero_of_dvd hdvd] at hchk
        exact Bool.noConfusion hchk
  | depth + 1, base, d, hle, hlt, hdd, hchk => by
      unfold checkNoDivTree at hchk
      by_cases hble : Nat.ble (p + 1) (base * base) = true
      · have hp : p + 1 ≤ base * base := Nat.le_of_ble_eq_true hble
        have hbb : base * base ≤ d * d := Nat.mul_le_mul hle hle
        omega
      · have hnot : Nat.ble (p + 1) (base * base) = false := Bool.eq_false_iff.mpr hble
        rw [hnot] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases Bool.and_eq_true_iff.mp hchk with ⟨hL, hR⟩
        by_cases hmid : d < base + 2 ^ depth
        · exact checkNoDivTree_sound hle hmid hdd hL
        · rw [pow2Rec_eq depth] at hR
          have hltR : d < (base + 2 ^ depth) + 2 ^ depth := by
            rw [Nat.pow_succ] at hlt; omega
          exact checkNoDivTree_sound (Nat.le_of_not_lt hmid) hltR hdd hR

/-- Depth-`11` binary-tree primality checker covering all primes up to `2050^2 = 4,202,500`. -/
def checkPrimeMed (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble (p + 1) (2050 * 2050) && checkNoDivTree p 11 2

theorem prime_of_checkPrimeMed {p : ℕ} (h : checkPrimeMed p = true) : Nat.Prime p := by
  unfold checkPrimeMed at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hpre, htree⟩
  rcases Bool.and_eq_true_iff.mp hpre with ⟨h2_b, hlim_b⟩
  have h2 : 2 ≤ p := Nat.le_of_ble_eq_true h2_b
  have hlim : p + 1 ≤ 2050 * 2050 := Nat.le_of_ble_eq_true hlim_b
  have h211 : 2 + 2 ^ 11 = 2050 := by decide
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun d hd2 _ hdvd => ?_⟩
  rcases hdvd with ⟨q, hq⟩
  by_cases hle : d ≤ q
  · have hdd : d * d ≤ p := by rw [hq]; exact Nat.mul_le_mul_left d hle
    have hd_lt : d < 2 + 2 ^ 11 := by
      rw [h211]
      by_contra hge
      have hsq := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      omega
    exact checkNoDivTree_sound hd2 hd_lt hdd htree ⟨q, hq⟩
  · have hqlt : q < d := Nat.lt_of_not_le hle
    have hqq : q * q ≤ p := by rw [hq]; exact Nat.mul_le_mul_right q (le_of_lt hqlt)
    have hq2 : 2 ≤ q := by
      by_contra hq1
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> simp at hq <;> omega
    have hq_lt : q < 2 + 2 ^ 11 := by
      rw [h211]
      by_contra hge
      have hsq := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      omega
    exact checkNoDivTree_sound hq2 hq_lt hqq htree ⟨d, by rw [mul_comm]; exact hq⟩

/-- Single-Bool Lucas–Pratt primality step using `64`-bit `powModBin`. -/
def checkPrattStep (p g : ℕ) (ps : List ℕ) : Bool :=
  Nat.ble 3 p &&
  (listProd ps == p - 1) &&
  (powModBin g (p - 1) p 64 == 1) &&
  ps.all (fun q => powModBin g ((p - 1) / q) p 64 != 1)

theorem prime_of_checkPrattStep {p g : ℕ} {ps : List ℕ}
    (hprimes : ∀ q ∈ ps, Nat.Prime q)
    (h : checkPrattStep p g ps = true) : Nat.Prime p := by
  unfold checkPrattStep at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, hmax_b⟩
  rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, hpow_b⟩
  rcases Bool.and_eq_true_iff.mp h2 with ⟨hp3_b, hprod_b⟩
  have hp3 : 3 ≤ p := Nat.le_of_ble_eq_true hp3_b
  have hpow32 : powModBin g (p - 1) p 32 = 1 := by
    rw [powModBin_eq g 32 (p - 1) p, ← powModBin_eq g 64 (p - 1) p, beq_iff_eq.mp hpow_b]
  have hmax32 : ∀ q ∈ ps, powModBin g ((p - 1) / q) p 32 ≠ 1 := by
    intro q hq
    rw [powModBin_eq g 32 ((p - 1) / q) p, ← powModBin_eq g 64 ((p - 1) / q) p]
    exact bne_iff_ne.mp ((List.all_eq_true.mp hmax_b) q hq)
  exact prime_of_pratt_witness (by omega) hprimes (beq_iff_eq.mp hprod_b) hpow32 hmax32

/-- Single-Bool Pratt certificate when all prime factors of `p - 1` are `< 4,202,500`. -/
def checkPrattMed (p g : ℕ) (ps : List ℕ) : Bool :=
  ps.all checkPrimeMed && checkPrattStep p g ps

theorem prime_of_checkPrattMed {p g : ℕ} {ps : List ℕ}
    (h : checkPrattMed p g ps = true) : Nat.Prime p := by
  unfold checkPrattMed at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hps, hstep⟩
  exact prime_of_checkPrattStep
    (fun q hq => prime_of_checkPrimeMed ((List.all_eq_true.mp hps) q hq)) hstep

/-- Exact multiplicative-order step using `80`-bit tail-recursive `powModAcc`. -/
def checkMultOrderStep (p d : ℕ) (ps : List ℕ) : Bool :=
  Nat.ble 1 d &&
  (listProd ps == d) &&
  (powModBin 2 d p 64 == 1) &&
  ps.all (fun q => powModBin 2 (d / q) p 64 != 1)

theorem multOrderTwo_eq_of_checkMultOrderStep {p d : ℕ} {ps : List ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hprimes : ∀ q ∈ ps, Nat.Prime q)
    (h : checkMultOrderStep p d ps = true) :
    multOrderTwo p = d := by
  unfold checkMultOrderStep at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, hmax_b⟩
  rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, hpow_b⟩
  rcases Bool.and_eq_true_iff.mp h2 with ⟨hd1_b, hprod_b⟩
  have hd : 1 ≤ d := Nat.le_of_ble_eq_true hd1_b
  have hprod : listProd ps = d := beq_iff_eq.mp hprod_b
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  have hmod : 2 ^ d ≡ 1 [MOD p] := by
    change (2 ^ d) % p = 1 % p
    rw [← powModBin_eq 2 64 d p, beq_iff_eq.mp hpow_b, Nat.mod_eq_of_lt hp.one_lt]
  have hdvd : multOrderTwo p ∣ d := (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mp hmod
  have hle : multOrderTwo p ≤ d := Nat.le_of_dvd hd hdvd
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · rw [← hprod] at hdvd hlt
    rcases exists_mem_dvd_div_of_dvd_listProd hprimes hdvd hlt with ⟨q, hqmem, hmdq⟩
    rw [hprod] at hmdq
    have hmod_dq : 2 ^ (d / q) ≡ 1 [MOD p] :=
      (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mpr hmdq
    have heq1 : powModBin 2 (d / q) p 64 = 1 := by
      rw [powModBin_eq 2 64 (d / q) p, hmod_dq, Nat.mod_eq_of_lt hp.one_lt]
    exact absurd heq1 (bne_iff_ne.mp ((List.all_eq_true.mp hmax_b) q hqmem))

/-! ## Explicit Infinite Twenty-Prime Odd-Square Algebraic Riesel Family (`L = 720`) -/

def oddSqRieselBaseRoot : ℕ :=
  592891586222273239086168640638034057066301497065577091769611150130890145

def oddSqRieselRootStep : ℕ :=
  862473088453662576149636549722325263916780000555718427116454550632755090

def oddSqRieselTable : List (ℕ × ℕ × ℕ) :=
  [(7, 3, 0), (17, 8, 1), (31, 5, 0), (257, 16, 3), (73, 9, 1),
   (41, 20, 3), (241, 24, 5), (151, 15, 1), (61681, 40, 7), (97, 48, 11),
   (673, 48, 13), (1321, 60, 11), (433, 72, 13), (38737, 72, 61),
   (4278255361, 80, 39), (631, 45, 4), (23311, 45, 34), (18837001, 90, 7),
   (4562284561, 120, 119), (577, 144, 139)]

theorem prime_oddSq_large_alpha : Nat.Prime 4278255361 :=
  prime_of_checkPrattMed (g := 23) (ps := [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537]) (by decide)

theorem prime_oddSq_large_beta : Nat.Prime 18837001 :=
  prime_of_checkPrattMed (g := 19) (ps := [2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 23]) (by decide)

theorem prime_oddSq_large_gamma : Nat.Prime 4562284561 :=
  prime_of_checkPrattMed (g := 11) (ps := [2, 2, 2, 2, 3, 5, 17, 19, 229, 257]) (by decide)

theorem prime_of_mem_oddSqRieselTable {e : ℕ × ℕ × ℕ} (he : e ∈ oddSqRieselTable) :
    Nat.Prime e.1 := by
  simp only [oddSqRieselTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_oddSq_large_alpha
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_of_checkPrimeMed (by decide)
  · exact prime_oddSq_large_beta
  · exact prime_oddSq_large_gamma
  · exact prime_of_checkPrimeMed (by decide)

/-- Every prime in `oddSqRieselTable` lies in the quadratic-residue eighth-residue classes
`p ≡ 1` or `7 [MOD 8]`. -/
theorem mod_eight_of_mem_oddSqRieselTable {e : ℕ × ℕ × ℕ} (he : e ∈ oddSqRieselTable) :
    e.1 % 8 = 1 ∨ e.1 % 8 = 7 := by
  have hall : oddSqRieselTable.all (fun x => (x.1 % 8 == 1) || (x.1 % 8 == 7)) = true := by decide
  have hx := (List.all_eq_true.mp hall) e he
  rcases Bool.or_eq_true_iff.mp hx with h1 | h7
  · exact Or.inl (beq_iff_eq.mp h1)
  · exact Or.inr (beq_iff_eq.mp h7)

def checkOddSqEntry (baseRoot step L : ℕ) (entry : ℕ × ℕ × ℕ) : Bool :=
  let (p, d, r) := entry
  Nat.ble p baseRoot &&
  Nat.ble 1 d &&
  (L % d == 0) &&
  (step % p == 0) &&
  (powModAcc 2 d p 1 16 == 1) &&
  ((((baseRoot % p) * (baseRoot % p) % p) * powModAcc 2 r p 1 16) % p == 1)

def checkOddResiduesChunk (tbl : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | base, len + 1 =>
      let a := 2 * base + 1
      tbl.any (fun e => a % e.2.1 == e.2.2) && checkOddResiduesChunk tbl (base + 1) len

def checkOddResiduesBlocks (tbl : List (ℕ × ℕ × ℕ)) (chunk : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | base, outer + 1 =>
      checkOddResiduesChunk tbl base chunk &&
        checkOddResiduesBlocks tbl chunk (base + chunk) outer

theorem exists_entry_of_checkOddResiduesChunk {tbl : List (ℕ × ℕ × ℕ)} :
    ∀ {len base j : ℕ}, base ≤ j → j < base + len →
      checkOddResiduesChunk tbl base len = true →
      ∃ e ∈ tbl, (2 * j + 1) % e.2.1 = e.2.2
  | 0, _, _, hle, hlt, _ => by omega
  | len + 1, base, j, hle, hlt, hchk => by
      unfold checkOddResiduesChunk at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hany, hrest⟩
      rcases eq_or_lt_of_le hle with rfl | hgt
      · rcases List.any_eq_true.mp hany with ⟨e, he, hmod⟩
        exact ⟨e, he, beq_iff_eq.mp hmod⟩
      · exact exists_entry_of_checkOddResiduesChunk hgt (by omega) hrest

theorem exists_entry_of_checkOddResiduesBlocks {tbl : List (ℕ × ℕ × ℕ)} {chunk : ℕ} :
    ∀ {outer base j : ℕ}, base ≤ j → j < base + chunk * outer →
      checkOddResiduesBlocks tbl chunk base outer = true →
      ∃ e ∈ tbl, (2 * j + 1) % e.2.1 = e.2.2
  | 0, _, _, _, hlt, _ => by simp at hlt; omega
  | outer + 1, base, j, hle, hlt, hchk => by
      unfold checkOddResiduesBlocks at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hchunk, hrest⟩
      by_cases hin : j < base + chunk
      · exact exists_entry_of_checkOddResiduesChunk hle hin hchunk
      · have hge : base + chunk ≤ j := Nat.le_of_not_lt hin
        have hlt2 : j < (base + chunk) + chunk * outer := by
          have : chunk * (outer + 1) = chunk + chunk * outer := by ring
          omega
        exact exists_entry_of_checkOddResiduesBlocks hge hlt2 hrest

/-- Every root `m = oddSqRieselBaseRoot + t * oddSqRieselRootStep` is divisible by `15`, and its
square `m^2` is unconditionally a Riesel number whose sequence terms `m^2 * 2^n - 1` are all
coprime to `15` (never divisible by `3` or `5`). -/
theorem isRieselNumber_odd_sq_progression (t : ℕ) :
    let m := oddSqRieselBaseRoot + t * oddSqRieselRootStep
    15 ∣ m ∧ IsRieselNumber (m ^ 2) ∧
      ∀ n : ℕ, Nat.Coprime (m ^ 2 * 2 ^ n - 1) 15 ∧
        ¬ (3 ∣ m ^ 2 * 2 ^ n - 1) ∧ ¬ (5 ∣ m ^ 2 * 2 ^ n - 1) := by
  intro m
  have hm_ge2 : 2 ≤ m := by
    have : 2 ≤ oddSqRieselBaseRoot := by decide
    omega
  have hm_odd : Odd m := by
    refine Odd.add_even (Nat.odd_iff.mpr (by decide)) ?_
    exact Even.mul_left (Nat.even_iff.mpr (by decide)) t
  have hm3 : 3 ∣ m := by
    have hb : 3 ∣ oddSqRieselBaseRoot := by decide
    have hs : 3 ∣ oddSqRieselRootStep := by decide
    exact dvd_add hb (dvd_mul_of_dvd_right hs t)
  have hm5 : 5 ∣ m := by
    have hb : 5 ∣ oddSqRieselBaseRoot := by decide
    have hs : 5 ∣ oddSqRieselRootStep := by decide
    exact dvd_add hb (dvd_mul_of_dvd_right hs t)
  have hm15 : 15 ∣ m := by
    have hb : 15 ∣ oddSqRieselBaseRoot := by decide
    have hs : 15 ∣ oddSqRieselRootStep := by decide
    exact dvd_add hb (dvd_mul_of_dvd_right hs t)
  have hm2_ge1 : 1 ≤ m ^ 2 := by nlinarith
  refine ⟨hm15, ⟨Odd.pow hm_odd, fun n hn => ?_⟩, fun n => ?_⟩
  · rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · exact isComposite_odd_sq_riesel_even_exp hm_ge2 (by omega)
    · have htbl : oddSqRieselTable.all (checkOddSqEntry oddSqRieselBaseRoot oddSqRieselRootStep 720) = true := by
        decide
      have hcov : checkOddResiduesBlocks oddSqRieselTable 18 0 20 = true := by decide
      have hrem_odd : (2 * j + 1) % 720 = 2 * ((2 * j + 1) % 720 / 2) + 1 := by omega
      have hj_lt : (2 * j + 1) % 720 / 2 < 0 + 18 * 20 := by omega
      obtain ⟨e, he_mem, he_mod⟩ :=
        exists_entry_of_checkOddResiduesBlocks (Nat.zero_le _) hj_lt hcov
      rcases e with ⟨p, d, r⟩
      have hent : checkOddSqEntry oddSqRieselBaseRoot oddSqRieselRootStep 720 (p, d, r) = true :=
        (List.all_eq_true.mp htbl) (p, d, r) he_mem
      have hp : Nat.Prime p := prime_of_mem_oddSqRieselTable he_mem
      unfold checkOddSqEntry at hent
      rcases Bool.and_eq_true_iff.mp hent with ⟨hpre, hr_eq_b⟩
      rcases Bool.and_eq_true_iff.mp hpre with ⟨hpre2, hpowd_b⟩
      rcases Bool.and_eq_true_iff.mp hpre2 with ⟨hpre3, hstep_b⟩
      rcases Bool.and_eq_true_iff.mp hpre3 with ⟨hpre4, hLd_b⟩
      rcases Bool.and_eq_true_iff.mp hpre4 with ⟨hpm_b, _⟩
      have hLd : d ∣ 720 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hLd_b)
      have hn_mod_d : (2 * j + 1) % d = r := by
        calc
          (2 * j + 1) % d = ((2 * j + 1) % 720) % d := (Nat.mod_mod_of_dvd _ hLd).symm
          _ = r := by rw [hrem_odd]; exact he_mod
      have hpowd : 2 ^ d ≡ 1 [MOD p] := by
        change (2 ^ d) % p = 1 % p
        rw [← powModAcc_one 16 2 d p, beq_iff_eq.mp hpowd_b, Nat.mod_eq_of_lt hp.one_lt]
      have h2n_cong : 2 ^ (2 * j + 1) ≡ 2 ^ r [MOD p] := by
        rw [← Nat.div_add_mod (2 * j + 1) d, hn_mod_d, pow_add, pow_mul]
        simpa using (hpowd.pow ((2 * j + 1) / d)).mul_right (2 ^ r)
      have hm_cong : m ≡ oddSqRieselBaseRoot [MOD p] := by
        have hsp : p ∣ oddSqRieselRootStep := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hstep_b)
        rcases hsp with ⟨c, hc⟩
        dsimp [m]
        rw [hc, show oddSqRieselBaseRoot + t * (p * c) = oddSqRieselBaseRoot + (t * c) * p by ring]
        change (oddSqRieselBaseRoot + (t * c) * p) % p = oddSqRieselBaseRoot % p
        exact Nat.add_mul_mod_self_right _ _ _
      have hbase_mod : oddSqRieselBaseRoot ^ 2 * 2 ^ r ≡ 1 [MOD p] := by
        change (oddSqRieselBaseRoot ^ 2 * 2 ^ r) % p = 1 % p
        have hr_eq := beq_iff_eq.mp hr_eq_b
        rw [powModAcc_one 16 2 r p] at hr_eq
        rw [sq, Nat.mul_mod, Nat.mul_mod oddSqRieselBaseRoot, hr_eq, Nat.mod_eq_of_lt hp.one_lt]
      have hfull_mod : m ^ 2 * 2 ^ (2 * j + 1) ≡ 1 [MOD p] :=
        ((hm_cong.pow 2).mul h2n_cong).trans hbase_mod
      have hdvd : p ∣ m ^ 2 * 2 ^ (2 * j + 1) - 1 := by
        have hge : 1 ≤ m ^ 2 * 2 ^ (2 * j + 1) := Nat.mul_le_mul hm2_ge1 Nat.one_le_two_pow
        exact (Nat.modEq_iff_dvd' hge).mp hfull_mod.symm
      have hlt : p < m ^ 2 * 2 ^ (2 * j + 1) - 1 := by
        have hpm : p ≤ oddSqRieselBaseRoot := Nat.le_of_ble_eq_true hpm_b
        have hpm_m : p ≤ m := le_trans hpm (Nat.le_add_right _ _)
        have : p < m ^ 2 := by nlinarith
        have hpow2 : 2 ≤ 2 ^ (2 * j + 1) := by
          have h1 : 2 ^ 1 ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          simpa using h1
        have : 2 * m ^ 2 ≤ m ^ 2 * 2 ^ (2 * j + 1) := by
          rw [mul_comm 2 (m ^ 2)]; exact Nat.mul_le_mul_left _ hpow2
        omega
      exact isComposite_of_dvd_of_lt hp.one_lt hlt hdvd
  · have hnot3 : ¬ (3 ∣ m ^ 2 * 2 ^ n - 1) :=
      not_dvd_rieselTerm_of_dvd_multiplier (by decide) hm2_ge1 (dvd_pow hm3 (by decide)) n
    have hnot5 : ¬ (5 ∣ m ^ 2 * 2 ^ n - 1) :=
      not_dvd_rieselTerm_of_dvd_multiplier (by decide) hm2_ge1 (dvd_pow hm5 (by decide)) n
    have hcop3 : Nat.Coprime (m ^ 2 * 2 ^ n - 1) 3 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3).symm
    have hcop5 : Nat.Coprime (m ^ 2 * 2 ^ n - 1) 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hnot5).symm
    have hcop15 : Nat.Coprime (m ^ 2 * 2 ^ n - 1) 15 := by
      simpa using Nat.Coprime.mul_right hcop3 hcop5
    exact ⟨hcop15, hnot3, hnot5⟩

/-! ## Complete Exact Solutions for Smallest Generalized Base-`b` Riesel Numbers -/

/-- Base `b = 20`: `k = 8` is a base-`20` Riesel number (covered by `{3, 7}`). -/
theorem isBaseRieselNumber_twenty_eight : IsBaseRieselNumber 20 8 := by
  refine ⟨by decide, by decide, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have h7 : 7 ∣ 8 * 20 ^ (2 * j) - 1 := by
      have hm1 : 20 ^ 2 ≡ 1 [MOD 7] := by decide
      have hm2 : 8 * 20 ^ (2 * j) ≡ 1 [MOD 7] := by
        rw [pow_mul]
        have hpj : (20 ^ 2) ^ j ≡ 1 [MOD 7] := by simpa using hm1.pow j
        exact (hpj.mul_left 8).trans (by decide : 8 * 1 ≡ 1 [MOD 7])
      have hge : 1 ≤ 8 * 20 ^ (2 * j) :=
        Nat.succ_le_of_lt (by positivity)
      exact (Nat.modEq_iff_dvd' hge).mp hm2.symm
    have hpow : 20 ^ 2 ≤ 20 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (show 2 ≤ 2 * j by omega)
    exact isComposite_of_dvd_of_lt (by decide : 1 < 7) (by omega) h7
  · have h3 : 3 ∣ 8 * 20 ^ (2 * j + 1) - 1 := by
      have hm1 : 20 ^ 2 ≡ 1 [MOD 3] := by decide
      have hm2 : 8 * 20 ^ (2 * j + 1) ≡ 1 [MOD 3] := by
        rw [pow_add, pow_mul, pow_one]
        have hpj : (20 ^ 2) ^ j ≡ 1 [MOD 3] := by simpa using hm1.pow j
        exact ((hpj.mul_right 20).mul_left 8).trans (by decide : 8 * (1 * 20) ≡ 1 [MOD 3])
      have hge : 1 ≤ 8 * 20 ^ (2 * j + 1) :=
        Nat.succ_le_of_lt (by positivity)
      exact (Nat.modEq_iff_dvd' hge).mp hm2.symm
    have hpow : 20 ≤ 20 ^ (2 * j + 1) := by
      have h1 : 20 ^ 1 ≤ 20 ^ (2 * j + 1) := Nat.pow_le_pow_right (by decide) (show 1 ≤ 2 * j + 1 by omega)
      simpa using h1
    exact isComposite_of_dvd_of_lt (by decide : 1 < 3) (by omega) h3

set_option maxRecDepth 2048 in
private theorem chk_base_twenty_two :
    checkPrattMed 20479999999999 12 [2, 3, 7, 11, 19, 61, 251, 152381] = true := by decide

theorem prime_base_twenty_two : Nat.Prime (2 * 20 ^ 10 - 1) := by
  have heq : 2 * 20 ^ 10 - 1 = 20479999999999 := by norm_num
  rw [heq]
  exact prime_of_checkPrattMed chk_base_twenty_two

/-- Exact minimality of `k* = 8` in base `20`: no `1 ≤ k < 8` is a base-`20` Riesel number. -/
theorem not_isBaseRieselNumber_twenty_lt_eight {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k < 8) :
    ¬ IsBaseRieselNumber 20 k := by
  rintro ⟨_, hcop, hcomp⟩
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcop (by decide)
  · exact (hcomp 10 (by decide)).2 prime_base_twenty_two
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 2 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 2 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))

/-- Base `b = 32`: `k = 10` is a base-`32` Riesel number (covered by `{3, 11}`). -/
theorem isBaseRieselNumber_thirty_two_ten : IsBaseRieselNumber 32 10 := by
  refine ⟨by decide, by decide, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have h3 : 3 ∣ 10 * 32 ^ (2 * j) - 1 := by
      have hm1 : 32 ^ 2 ≡ 1 [MOD 3] := by decide
      have hm2 : 10 * 32 ^ (2 * j) ≡ 1 [MOD 3] := by
        rw [pow_mul]
        have hpj : (32 ^ 2) ^ j ≡ 1 [MOD 3] := by simpa using hm1.pow j
        exact (hpj.mul_left 10).trans (by decide : 10 * 1 ≡ 1 [MOD 3])
      have hge : 1 ≤ 10 * 32 ^ (2 * j) :=
        Nat.succ_le_of_lt (by positivity)
      exact (Nat.modEq_iff_dvd' hge).mp hm2.symm
    have hpow : 32 ^ 2 ≤ 32 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (show 2 ≤ 2 * j by omega)
    exact isComposite_of_dvd_of_lt (by decide : 1 < 3) (by omega) h3
  · have h11 : 11 ∣ 10 * 32 ^ (2 * j + 1) - 1 := by
      have hm1 : 32 ^ 2 ≡ 1 [MOD 11] := by decide
      have hm2 : 10 * 32 ^ (2 * j + 1) ≡ 1 [MOD 11] := by
        rw [pow_add, pow_mul, pow_one]
        have hpj : (32 ^ 2) ^ j ≡ 1 [MOD 11] := by simpa using hm1.pow j
        exact ((hpj.mul_right 32).mul_left 10).trans (by decide : 10 * (1 * 32) ≡ 1 [MOD 11])
      have hge : 1 ≤ 10 * 32 ^ (2 * j + 1) :=
        Nat.succ_le_of_lt (by positivity)
      exact (Nat.modEq_iff_dvd' hge).mp hm2.symm
    have hpow : 32 ≤ 32 ^ (2 * j + 1) := by
      have h1 : 32 ^ 1 ≤ 32 ^ (2 * j + 1) := Nat.pow_le_pow_right (by decide) (show 1 ≤ 2 * j + 1 by omega)
      simpa using h1
    exact isComposite_of_dvd_of_lt (by decide : 1 < 11) (by omega) h11

set_option maxRecDepth 2048 in
private theorem chk_base_thirty_two_two :
    checkPrattMed 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] = true := by decide

theorem prime_base_thirty_two_two : Nat.Prime (2 * 32 ^ 6 - 1) := by
  have heq : 2 * 32 ^ 6 - 1 = 2147483647 := by norm_num
  rw [heq]
  exact prime_of_checkPrattMed chk_base_thirty_two_two

set_option maxRecDepth 2048 in
set_option maxRecDepth 2048 in
private theorem chk_base_thirty_two_three_sub :
    checkPrattMed 64654019197 2 [2, 2, 3, 13, 2399, 172759] = true := by decide

theorem prime_base_thirty_two_three_sub : Nat.Prime 64654019197 :=
  prime_of_checkPrattMed chk_base_thirty_two_three_sub

set_option maxRecDepth 2048 in
private theorem chk_base_thirty_two_three :
    checkPrattStep 108086391056891903 5 [2, 61, 71, 193, 64654019197] = true := by decide

theorem prime_base_thirty_two_three : Nat.Prime (3 * 32 ^ 11 - 1) := by
  have hp : Nat.Prime 108086391056891903 := by
    refine prime_of_checkPrattStep ?_ chk_base_thirty_two_three
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide
    · exact prime_of_checkPrimeMed (by decide)
    · exact prime_of_checkPrimeMed (by decide)
    · exact prime_of_checkPrimeMed (by decide)
    · exact prime_base_thirty_two_three_sub
  have heq : 3 * 32 ^ 11 - 1 = 108086391056891903 := by norm_num
  rw [heq]
  exact hp

/-- Exact minimality of `k* = 10` in base `32`: no `1 ≤ k < 10` is a base-`32` Riesel number. -/
theorem not_isBaseRieselNumber_thirty_two_lt_ten {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k < 10) :
    ¬ IsBaseRieselNumber 32 k := by
  rintro ⟨_, hcop, hcomp⟩
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcop (by decide)
  · exact (hcomp 6 (by decide)).2 prime_base_thirty_two_two
  · exact (hcomp 11 (by decide)).2 prime_base_thirty_two_three
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 2 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 2 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · have hp : Nat.Prime 294911 :=
      prime_of_checkPrattMed (g := 14) (ps := [2, 5, 7, 11, 383]) (by decide)
    have heq : 9 * 32 ^ 3 - 1 = 294911 := by norm_num
    exact (hcomp 3 (by decide)).2 (heq.symm ▸ hp)

/-- Base `b = 8`: `k = 14` is a base-`8` Riesel number (covered by `{3, 5, 13}`). -/
theorem isBaseRieselNumber_eight_fourteen : IsBaseRieselNumber 8 14 := by
  refine ⟨by decide, by decide, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · have hexp : 2 * (2 * t) = 4 * t := by ring
      rw [hexp]
      have h13 : 13 ∣ 14 * 8 ^ (4 * t) - 1 := by
        have hm1 : 8 ^ 4 ≡ 1 [MOD 13] := by decide
        have hm2 : 14 * 8 ^ (4 * t) ≡ 1 [MOD 13] := by
          rw [pow_mul]
          have hpt : (8 ^ 4) ^ t ≡ 1 [MOD 13] := by simpa using hm1.pow t
          exact (hpt.mul_left 14).trans (by decide : 14 * 1 ≡ 1 [MOD 13])
        have hge : 1 ≤ 14 * 8 ^ (4 * t) :=
          Nat.succ_le_of_lt (by positivity)
        exact (Nat.modEq_iff_dvd' hge).mp hm2.symm
      have hpow : 8 ^ 4 ≤ 8 ^ (4 * t) := Nat.pow_le_pow_right (by decide) (show 4 ≤ 4 * t by omega)
      exact isComposite_of_dvd_of_lt (by decide : 1 < 13) (by omega) h13
    · have hexp : 2 * (2 * t + 1) = 4 * t + 2 := by ring
      rw [hexp]
      have h5 : 5 ∣ 14 * 8 ^ (4 * t + 2) - 1 := by
        have hm1 : 8 ^ 4 ≡ 1 [MOD 5] := by decide
        have hm2 : 14 * 8 ^ (4 * t + 2) ≡ 1 [MOD 5] := by
          rw [pow_add, pow_mul]
          have hpt : (8 ^ 4) ^ t ≡ 1 [MOD 5] := by simpa using hm1.pow t
          exact ((hpt.mul_right (8 ^ 2)).mul_left 14).trans (by decide : 14 * (1 * 8 ^ 2) ≡ 1 [MOD 5])
        have hge : 1 ≤ 14 * 8 ^ (4 * t + 2) :=
          Nat.succ_le_of_lt (by positivity)
        exact (Nat.modEq_iff_dvd' hge).mp hm2.symm
      have hpow : 8 ^ 2 ≤ 8 ^ (4 * t + 2) := Nat.pow_le_pow_right (by decide) (show 2 ≤ 4 * t + 2 by omega)
      exact isComposite_of_dvd_of_lt (by decide : 1 < 5) (by omega) h5
  · have h3 : 3 ∣ 14 * 8 ^ (2 * j + 1) - 1 := by
      have hm1 : 8 ^ 2 ≡ 1 [MOD 3] := by decide
      have hm2 : 14 * 8 ^ (2 * j + 1) ≡ 1 [MOD 3] := by
        rw [pow_add, pow_mul, pow_one]
        have hpj : (8 ^ 2) ^ j ≡ 1 [MOD 3] := by simpa using hm1.pow j
        exact ((hpj.mul_right 8).mul_left 14).trans (by decide : 14 * (1 * 8) ≡ 1 [MOD 3])
      have hge : 1 ≤ 14 * 8 ^ (2 * j + 1) :=
        Nat.succ_le_of_lt (by positivity)
      exact (Nat.modEq_iff_dvd' hge).mp hm2.symm
    have hpow : 8 ≤ 8 ^ (2 * j + 1) := by
      have h1 : 8 ^ 1 ≤ 8 ^ (2 * j + 1) := Nat.pow_le_pow_right (by decide) (show 1 ≤ 2 * j + 1 by omega)
      simpa using h1
    exact isComposite_of_dvd_of_lt (by decide : 1 < 3) (by omega) h3

theorem prime_base_eight_eleven_stage_alpha : Nat.Prime 9447271 :=
  prime_of_checkPrattMed (g := 6) (ps := [2, 3, 5, 7, 44987]) (by decide)

set_option maxRecDepth 2048 in
set_option maxRecDepth 2048 in
private theorem chk_base_eight_eleven_stage_beta :
    checkPrattStep 4912580921 3 [2, 2, 2, 5, 13, 9447271] = true := by decide

theorem prime_base_eight_eleven_stage_beta : Nat.Prime 4912580921 := by
  refine prime_of_checkPrattStep ?_ chk_base_eight_eleven_stage_beta
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_base_eight_eleven_stage_alpha

set_option maxRecDepth 2048 in
set_option maxRecDepth 2048 in
private theorem chk_base_eight_eleven_stage_gamma :
    checkPrattStep 501083253943 3 [2, 3, 17, 4912580921] = true := by decide

theorem prime_base_eight_eleven_stage_gamma : Nat.Prime 501083253943 := by
  refine prime_of_checkPrattStep ?_ chk_base_eight_eleven_stage_gamma
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_base_eight_eleven_stage_beta

set_option maxRecDepth 2048 in
private theorem chk_base_eight_eleven_stage_delta :
    checkPrattStep 65140823012591 14 [2, 5, 13, 501083253943] = true := by decide

theorem prime_base_eight_eleven_stage_delta : Nat.Prime 65140823012591 := by
  refine prime_of_checkPrattStep ?_ chk_base_eight_eleven_stage_delta
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_base_eight_eleven_stage_gamma

set_option maxRecDepth 4096 in
private theorem chk_base_eight_eleven :
    checkPrattStep 198158383604301823 5 [2, 3, 3, 13, 13, 65140823012591] = true := by decide

theorem prime_base_eight_eleven : Nat.Prime (11 * 8 ^ 18 - 1) := by
  have hp : Nat.Prime 198158383604301823 := by
    refine prime_of_checkPrattStep ?_ chk_base_eight_eleven
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact prime_base_eight_eleven_stage_delta
  have heq : 11 * 8 ^ 18 - 1 = 198158383604301823 := by norm_num
  rw [heq]
  exact hp

/-- Exact minimality of `k* = 14` in base `8`: no `1 ≤ k < 14` is a base-`8` Riesel number. -/
theorem not_isBaseRieselNumber_eight_lt_fourteen {k : ℕ} (hk1 : 1 ≤ k) (hk14 : k < 14) :
    ¬ IsBaseRieselNumber 8 k := by
  rintro ⟨_, hcop, hcomp⟩
  have hk_cases :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hcop (by decide)
  · exact (hcomp 2 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · have hp : Nat.Prime 20479 :=
      prime_of_checkPrattMed (g := 3) (ps := [2, 3, 3413]) (by decide)
    have heq : 5 * 8 ^ 4 - 1 = 20479 := by norm_num
    exact (hcomp 4 (by decide)).2 (heq.symm ▸ hp)
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 3 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact absurd hcop (by decide)
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 18 (by decide)).2 prime_base_eight_eleven
  · exact (hcomp 3 (by decide)).2 (prime_of_checkPrimeMed (by decide))
  · exact (hcomp 1 (by decide)).2 (prime_of_checkPrimeMed (by decide))

end TruthMines.RieselNumberProblem
