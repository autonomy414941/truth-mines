import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TruthMines.SierpinskiSelfridgeCoverings

/-- A natural number `m` is composite if `1 < m` and `m` is not prime. -/
def IsComposite (m : ℕ) : Prop :=
  1 < m ∧ ¬ Nat.Prime m

/-- Any strict proper divisor `1 < d < m` witnesses compositeness of `m`. -/
theorem isComposite_of_dvd_of_lt {d m : ℕ} (hd : 1 < d) (hdm : d < m) (hdvd : d ∣ m) :
    IsComposite m := by
  refine ⟨lt_trans hd hdm, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
  · exact Nat.lt_irrefl 1 hd
  · exact Nat.lt_irrefl d hdm

/-- Any product of two integers strictly greater than `1` is composite. -/
theorem isComposite_mul {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    IsComposite (a * b) := by
  have hlt : a < a * b := lt_mul_of_one_lt_right (lt_trans Nat.zero_lt_one ha) hb
  exact isComposite_of_dvd_of_lt ha hlt (dvd_mul_right a b)

/-- A classical Sierpiński number is an odd integer `k` such that `k * 2^n + 1` is composite
for every `n ≥ 1` (Sierpiński 1960; OEIS A076336). -/
def IsSierpinskiNumber (k : ℕ) : Prop :=
  Odd k ∧ ∀ n : ℕ, 1 ≤ n → IsComposite (k * 2 ^ n + 1)

/-- A classical Riesel number is an odd integer `k` such that `k * 2^n - 1` is composite
for every `n ≥ 1` (Riesel 1956; OEIS A101036). -/
def IsRieselNumber (k : ℕ) : Prop :=
  Odd k ∧ ∀ n : ℕ, 1 ≤ n → IsComposite (k * 2 ^ n - 1)

/-- A Brier number is an odd integer that is simultaneously a Sierpiński number and a Riesel
number (Brier 1998; Filaseta–Finch–Kozek 2008). -/
def IsBrierNumber (k : ℕ) : Prop :=
  IsSierpinskiNumber k ∧ IsRieselNumber k

/-- Generalized `b`-Sierpiński number in base `b ≥ 2` (Virbalas 2026, Definition 1.1). -/
def IsBaseSierpinskiNumber (b k : ℕ) : Prop :=
  2 ≤ b ∧ Nat.Coprime (k + 1) (b - 1) ∧ ∀ n : ℕ, 1 ≤ n → IsComposite (k * b ^ n + 1)

/-- Generalized `b`-Riesel number in base `b ≥ 2` (Virbalas 2026, Definition 1.2). -/
def IsBaseRieselNumber (b k : ℕ) : Prop :=
  2 ≤ b ∧ Nat.Coprime (k - 1) (b - 1) ∧ ∀ n : ℕ, 1 ≤ n → IsComposite (k * b ^ n - 1)

/-- Generalized `b`-Brier number in base `b ≥ 2` (Virbalas 2026, Definition 1.3). -/
def IsBaseBrierNumber (b k : ℕ) : Prop :=
  IsBaseSierpinskiNumber b k ∧ IsBaseRieselNumber b k

/-- A finite set of primes `S` is a prime covering set for `k` if every term `k * 2^n + 1` (`n ≥ 1`)
is divisible by at least one prime `p ∈ S`. -/
def IsPrimeCoveringSet (k : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧ ∀ n : ℕ, 1 ≤ n → ∃ p ∈ S, p ∣ k * 2 ^ n + 1

/-- If `S` is a prime covering set for an odd integer `k` whose primes are all at most `k`,
then `k` is a Sierpiński number. -/
theorem isSierpinskiNumber_of_isPrimeCoveringSet {k : ℕ} {S : Finset ℕ}
    (hk : Odd k) (hcov : IsPrimeCoveringSet k S) (hle : ∀ p ∈ S, p ≤ k) :
    IsSierpinskiNumber k := by
  refine ⟨hk, fun n hn => ?_⟩
  rcases hcov.2 n hn with ⟨p, hpS, hdvd⟩
  have hp : Nat.Prime p := hcov.1 p hpS
  have hpk : p ≤ k := hle p hpS
  have hpow : 2 ≤ 2 ^ n := by
    have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using h1
  have hlt : p < k * 2 ^ n + 1 := by
    have hkpos : 1 ≤ k := hk.pos
    have hmul : k ≤ k * 2 ^ n := Nat.le_mul_of_pos_right k (lt_of_lt_of_le (by decide) hpow)
    omega
  exact isComposite_of_dvd_of_lt hp.one_lt hlt hdvd

/-- The prime `2` never divides `k * 2^n + 1` for `n ≥ 1`. -/
theorem not_two_dvd_sierpinskiTerm (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ¬ (2 ∣ k * 2 ^ n + 1) := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  have heven : 2 ∣ k * 2 ^ (1 + m) := by
    rw [pow_add, pow_one]
    exact ⟨k * 2 ^ m, by ring⟩
  intro hdvd
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right heven).mp hdvd
  exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by decide)

/-- No divisor `p > 1` of `k` can divide `k * 2^n + 1`. -/
theorem not_dvd_sierpinskiTerm_of_dvd_multiplier {p k : ℕ} (hp : 1 < p) (hpk : p ∣ k) (n : ℕ) :
    ¬ (p ∣ k * 2 ^ n + 1) := by
  intro hdvd
  have hmul : p ∣ k * 2 ^ n := dvd_mul_of_dvd_left hpk (2 ^ n)
  have h1 : p ∣ 1 := (Nat.dvd_add_right hmul).mp hdvd
  exact absurd (Nat.le_of_dvd Nat.one_pos h1) (not_le_of_gt hp)

/-- Pure-`Nat` multiplicative order of `2` modulo `p`: the least `d > 0` with `2^d ≡ 1 [MOD p]`
(or `0` when no such `d` exists). -/
noncomputable def multOrderTwo (p : ℕ) : ℕ :=
  open Classical in
  if h : ∃ d : ℕ, 0 < d ∧ 2 ^ d ≡ 1 [MOD p] then Nat.find h else 0

theorem dvd_two_pow_sub_one_iff_modEq {p d : ℕ} :
    p ∣ 2 ^ d - 1 ↔ 2 ^ d ≡ 1 [MOD p] := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1]

theorem exists_pos_two_pow_modEq_one {p : ℕ} (hodd : Odd p) :
    ∃ d : ℕ, 0 < d ∧ 2 ^ d ≡ 1 [MOD p] := by
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  refine ⟨Nat.totient p, Nat.totient_pos.mpr hodd.pos, ?_⟩
  exact Nat.ModEq.pow_totient hcop

theorem odd_of_prime_ne_two {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) : Odd p :=
  hp.odd_of_ne_two hp2

/-- For every odd `p ≥ 1`, `multOrderTwo p > 0` and `2^(multOrderTwo p) ≡ 1 [MOD p]`. -/
theorem multOrderTwo_spec {p : ℕ} (hodd : Odd p) :
    0 < multOrderTwo p ∧ 2 ^ multOrderTwo p ≡ 1 [MOD p] := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ 2 ^ d ≡ 1 [MOD p] := exists_pos_two_pow_modEq_one hodd
  unfold multOrderTwo
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem multOrderTwo_le_of_modEq {p d : ℕ} (hd : 0 < d) (hm : 2 ^ d ≡ 1 [MOD p]) :
    multOrderTwo p ≤ d := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ 2 ^ d ≡ 1 [MOD p] := ⟨d, hd, hm⟩
  unfold multOrderTwo
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨hd, hm⟩

/-- Exact characterization: for odd `p`, `2^d ≡ 1 [MOD p]` iff `multOrderTwo p ∣ d`. -/
theorem two_pow_modEq_one_iff_multOrderTwo_dvd {p d : ℕ} (hodd : Odd p) :
    2 ^ d ≡ 1 [MOD p] ↔ multOrderTwo p ∣ d := by
  obtain ⟨hpos, hord⟩ := multOrderTwo_spec hodd
  set m := multOrderTwo p
  constructor
  · intro hd
    have hdiv : (d / m) * m + d % m = d := by
      rw [mul_comm]
      exact Nat.div_add_mod d m
    have hpow_q : 2 ^ ((d / m) * m) ≡ 1 [MOD p] := by
      rw [mul_comm, pow_mul]
      exact (hord.pow (d / m)).trans (by simp [Nat.ModEq])
    have hmul : 2 ^ ((d / m) * m) * 2 ^ (d % m) ≡ 1 * 2 ^ (d % m) [MOD p] :=
      hpow_q.mul_right (2 ^ (d % m))
    rw [← pow_add, hdiv, one_mul] at hmul
    have hrem : 2 ^ (d % m) ≡ 1 [MOD p] := hmul.symm.trans hd
    by_cases hr0 : d % m = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · have hle : m ≤ d % m := multOrderTwo_le_of_modEq (Nat.pos_of_ne_zero hr0) hrem
      exact absurd hle (not_le_of_gt (Nat.mod_lt d hpos))
  · rintro ⟨q, rfl⟩
    rw [pow_mul]
    exact (hord.pow q).trans (by simp [Nat.ModEq])

/-- For any odd prime `p`, `multOrderTwo p ∣ p - 1`. -/
theorem multOrderTwo_dvd_pred {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    multOrderTwo p ∣ p - 1 := by
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  rw [← two_pow_modEq_one_iff_multOrderTwo_dvd hodd]
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  have htot : Nat.totient p = p - 1 := Nat.totient_prime hp
  rw [← htot]
  exact Nat.ModEq.pow_totient hcop

/-- Periodicity of `p ∣ k * 2^n + 1` along any multiple of `multOrderTwo p`. -/
theorem dvd_sierpinskiTerm_add_mul {p k r q d : ℕ} (hodd : Odd p)
    (hd : multOrderTwo p ∣ d) :
    p ∣ k * 2 ^ (r + q * d) + 1 ↔ p ∣ k * 2 ^ r + 1 := by
  have hpow : 2 ^ (q * d) ≡ 1 [MOD p] :=
    (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mpr (dvd_mul_of_dvd_right hd q)
  have hterm : k * 2 ^ (r + q * d) + 1 ≡ k * 2 ^ r + 1 [MOD p] := by
    rw [pow_add, ← mul_assoc]
    exact ((hpow.mul_left (k * 2 ^ r)).add_right 1).trans (by simp [Nat.ModEq])
  exact hterm.dvd_iff (dvd_refl p)

/-- Each odd prime `p` divides `k * 2^n + 1` on at most one residue class modulo
`multOrderTwo p`. -/
theorem mod_multOrderTwo_eq_of_dvd_sierpinskiTerm {p k n₁ n₂ : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h1 : p ∣ k * 2 ^ n₁ + 1) (h2 : p ∣ k * 2 ^ n₂ + 1) :
    n₁ % multOrderTwo p = n₂ % multOrderTwo p := by
  have hodd : Odd p := odd_of_prime_ne_two hp hp2
  have hpk : ¬ (p ∣ k) := fun hdk => not_dvd_sierpinskiTerm_of_dvd_multiplier hp.one_lt hdk n₁ h1
  have hcop_k : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr hpk).symm
  have hcop_2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
  · exact (this h2 h1 (Nat.le_of_not_le hle)).symm
  rcases Nat.exists_eq_add_of_le hle with ⟨c, rfl⟩
  have hcong : k * 2 ^ n₁ + 1 ≡ k * 2 ^ (n₁ + c) + 1 [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
  have hmul1 : k * 2 ^ n₁ ≡ k * 2 ^ (n₁ + c) [MOD p] := Nat.ModEq.add_right_cancel' 1 hcong
  have hmul2 : (k * 2 ^ n₁) * 1 ≡ (k * 2 ^ n₁) * 2 ^ c [MOD p] := by
    simpa [pow_add, mul_assoc] using hmul1
  have hcop_kn : Nat.Coprime (k * 2 ^ n₁) p := hcop_k.mul_left (hcop_2.pow_left n₁)
  have hpowc : 2 ^ c ≡ 1 [MOD p] := (Nat.ModEq.cancel_left_of_coprime hcop_kn.symm hmul2).symm
  have hdvd : multOrderTwo p ∣ c := (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mp hpowc
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.add_mul_mod_self_left]

/-- Reciprocity between negative-exponent slices `n = u * M - e` of `k * 2^n + 1` and
Polignac sums `k + 2^e` for any odd `q` with `multOrderTwo q ∣ M`. -/
theorem dvd_negSlice_iff_dvd_polignac {q k e M u : ℕ} (hodd : Odd q)
    (hord : multOrderTwo q ∣ M) (he : e ≤ u * M) :
    q ∣ k * 2 ^ (u * M - e) + 1 ↔ q ∣ k + 2 ^ e := by
  have hpowM : 2 ^ (u * M) ≡ 1 [MOD q] :=
    (two_pow_modEq_one_iff_multOrderTwo_dvd hodd).mpr (dvd_mul_of_dvd_right hord u)
  have hcong : (k * 2 ^ (u * M - e) + 1) * 2 ^ e ≡ k + 2 ^ e [MOD q] := by
    have hEq : (k * 2 ^ (u * M - e) + 1) * 2 ^ e = k * 2 ^ (u * M) + 2 ^ e := by
      calc
        (k * 2 ^ (u * M - e) + 1) * 2 ^ e = k * (2 ^ (u * M - e) * 2 ^ e) + 2 ^ e := by ring
        _ = k * 2 ^ (u * M) + 2 ^ e := by rw [← pow_add, Nat.sub_add_cancel he]
    rw [hEq]
    exact ((hpowM.mul_left k).add_right (2 ^ e)).trans (by simp [Nat.ModEq])
  have hcop2 : Nat.Coprime (2 ^ e) q := (Nat.coprime_two_left.mpr hodd).pow_left e
  constructor
  · intro hd
    have hmul : q ∣ (k * 2 ^ (u * M - e) + 1) * 2 ^ e := dvd_mul_of_dvd_left hd (2 ^ e)
    exact (hcong.dvd_iff (dvd_refl q)).mp hmul
  · intro hd
    have hmul : q ∣ (k * 2 ^ (u * M - e) + 1) * 2 ^ e := (hcong.dvd_iff (dvd_refl q)).mpr hd
    exact hcop2.symm.dvd_of_dvd_mul_right hmul

end TruthMines.SierpinskiSelfridgeCoverings
