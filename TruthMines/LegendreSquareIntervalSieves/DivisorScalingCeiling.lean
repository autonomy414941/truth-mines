import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import TruthMines.LegendreSquareIntervalSieves.Defs

/-!
# Prime-Divisor Scaling Ladders and Sharp Geometric Ceilings for Semiprimes Between Squares

Analyzes and extends the finite prime-rescaling method of Campbell (`arXiv:2603.10356v2`,
*J. Number Theory* 2026, Lemma 2.1) for constructing `2`-almost primes (`Ω(a) ≤ 2`) inside
Legendre intervals `(n^2, (n + 1)^2)`:

1. **General Prime-Divisor Scaling Reduction (`almostPrimeTwo_of_prime_scaling`)**: Any prime `p`
   satisfying `p * G ≤ 2 * n`, `1 ≤ n^2 / p`, and `n^2 / p + G ≤ Xmax` converts a maximal
   prime-gap bound `(Xmax, G)` into a semiprime `p * q ∈ (n^2, (n + 1)^2)` (`Ω(p * q) = 2`).
2. **`622×` Pure-Kernel Pierpont Ladder (`almostPrimeTwo_of_campbell_inputs`)**:
   Using `13` `{2, 3, 5, 7, 11}`-Pierpont primes certified `Nat.Prime` in the Lean
   kernel via Lucas primitive-root witnesses (`powModAux`), the exact published inputs used in
   Campbell's Lemma 2.1 (`N₀ = 7.05 · 10^13`, `Xmax = 6.8 · 10^19`, `G = 1724`) extend from
   `n^2 ≤ 10^31` (`n ≤ 3.162 · 10^15`) to `n ≤ 78802782088716054` (`n^2 > 6.222 · 10^33`).
3. **Sharp Multi-Divisor Geometric Ceiling (`divisor_scaling_discrete_ceiling` &
   `divisor_scaling_continuous_ceiling`)**: No positive integer scaling factor `d ≥ 1` (whether
   prime or an `r`-fold composite `p₁ ⋯ pᵣ`) can satisfy the interval-length and upper-endpoint
   scaling conditions from `(Xmax, G)` once `G * n ≥ 2 * (Xmax - G + 1)` (nor continuous interval
   rescaling once `n ≥ 78,886,310,904,872,390` for `(6.8 · 10^19, 1724)`).
-/

set_option autoImplicit false

namespace TruthMines.LegendreSquareIntervalSieves

/-- Maximal prime-gap bound up to `Xmax`: every interval `(m, m + G]` (`1 ≤ m`, `m + G ≤ Xmax`)
contains a prime `q`. -/
def MaximalPrimeGapBound (Xmax G : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m + G ≤ Xmax → ∃ q : ℕ, q.Prime ∧ m < q ∧ q ≤ m + G

/-- Structural-recursion binary modular exponentiation (`acc * b ^ e mod m` when `e < 2 ^ fuel`). -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
      if e = 0 then acc % m
      else
        let acc' := if e % 2 = 1 then (acc * b) % m else acc % m
        powModAux fuel ((b * b) % m) (e / 2) m acc'

theorem powModAux_zmod (fuel b e p acc : ℕ) (hfuel : e < 2 ^ fuel) :
    ((powModAux fuel b e p acc : ℕ) : ZMod p) = (acc : ZMod p) * (b : ZMod p) ^ e := by
  induction fuel generalizing b e acc with
  | zero =>
      have he : e = 0 := by simpa using hfuel
      subst he
      simp [powModAux]
  | succ fuel ih =>
      unfold powModAux
      by_cases he0 : e = 0
      · subst he0
        simp [ZMod.natCast_mod]
      · simp only [he0, ↓reduceIte]
        have he2 : e / 2 < 2 ^ fuel := by
          rw [pow_succ] at hfuel
          omega
        have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        by_cases hm1 : e % 2 = 1
        · simp only [hm1, ↓reduceIte]
          rw [ih ((b * b) % p) (e / 2) ((acc * b) % p) he2]
          simp only [ZMod.natCast_mod, Nat.cast_mul]
          conv_rhs => rw [hdecomp, hm1, pow_add, pow_one, pow_mul, sq]
          ring
        · have hm0 : e % 2 = 0 := by omega
          simp only [hm1, ↓reduceIte]
          rw [ih ((b * b) % p) (e / 2) (acc % p) he2]
          simp only [ZMod.natCast_mod, Nat.cast_mul]
          conv_rhs => rw [hdecomp, hm0, add_zero, pow_mul, sq]

/-- Boolean verifier for an `11`-smooth Pierpont prime `p = 2^a * 3^b * 5^c * 7^d * 11^e + 1`. -/
def checkSmoothPierpontPrime (p a b c d e g : ℕ) : Bool :=
  (1 ≤ a) &&
  (p == 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e + 1) &&
  (e < 64) && (p - 1 < 2 ^ 64) &&
  (powModAux 64 g (p - 1) p 1 == 1) &&
  ([2, 3, 5, 7, 11].all fun q =>
    !(q ∣ p - 1) ||
      (let r := powModAux 64 g ((p - 1) / q) p 1
       (r < p) && (r != 1)))

private lemma prime_mem_eleven_smooth {q a b c d e : ℕ} (hq : q.Prime)
    (hdvd : q ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) :
    q ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
  have h1 : q ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ∨ q ∣ 11 ^ e := hq.dvd_mul.mp hdvd
  rcases h1 with h1 | h11
  · have h2 : q ∣ 2 ^ a * 3 ^ b * 5 ^ c ∨ q ∣ 7 ^ d := hq.dvd_mul.mp h1
    rcases h2 with h2 | h7
    · have h3 : q ∣ 2 ^ a * 3 ^ b ∨ q ∣ 5 ^ c := hq.dvd_mul.mp h2
      rcases h3 with h3 | h5
      · rcases hq.dvd_mul.mp h3 with h2' | h3'
        · have hq2 := (Nat.dvd_prime (by decide)).mp (hq.dvd_of_dvd_pow h2')
          simp [hq.ne_one] at hq2; simp [hq2]
        · have hq3 := (Nat.dvd_prime (by decide)).mp (hq.dvd_of_dvd_pow h3')
          simp [hq.ne_one] at hq3; simp [hq3]
      · have hq5 := (Nat.dvd_prime (by decide)).mp (hq.dvd_of_dvd_pow h5)
        simp [hq.ne_one] at hq5; simp [hq5]
    · have hq7 := (Nat.dvd_prime (by decide)).mp (hq.dvd_of_dvd_pow h7)
      simp [hq.ne_one] at hq7; simp [hq7]
  · have hq11 := (Nat.dvd_prime (by decide)).mp (hq.dvd_of_dvd_pow h11)
    simp [hq.ne_one] at hq11; simp [hq11]

theorem prime_of_checkSmoothPierpontPrime {p a b c d e g : ℕ}
    (hok : checkSmoothPierpontPrime p a b c d e g = true) : p.Prime := by
  unfold checkSmoothPierpontPrime at hok
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨⟨ha1, hp_eq⟩, _⟩, hfuel⟩, hpow1⟩, hall⟩
  have hp_gt2 : 2 < p := by
    have h2a : 2 ≤ 2 ^ a := by
      have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
      simpa using this
    have h3 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    have h5 : 1 ≤ 5 ^ c := Nat.one_le_pow c 5 (by decide)
    have h7 : 1 ≤ 7 ^ d := Nat.one_le_pow d 7 (by decide)
    have h11 : 1 ≤ 11 ^ e := Nat.one_le_pow e 11 (by decide)
    have hmul : 2 ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e := by
      calc 2 = 2 * 1 * 1 * 1 * 1 := by ring
        _ ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e := by
          gcongr
    omega
  have _ : NeZero p := ⟨by omega⟩
  have gz_pow : ((g : ZMod p) ^ (p - 1)) = 1 := by
    have hz := powModAux_zmod 64 g (p - 1) p 1 hfuel
    rw [hpow1] at hz
    simpa using hz.symm
  have hsub : p - 2 + 1 = p - 1 := by omega
  let u : (ZMod p)ˣ :=
    ⟨(g : ZMod p), (g : ZMod p) ^ (p - 2),
      by rw [← pow_succ', hsub]; exact gz_pow,
      by rw [← pow_succ, hsub]; exact gz_pow⟩
  have hu_pow : u ^ (p - 1) = 1 := by
    ext; simpa [u] using gz_pow
  have hord : orderOf u = p - 1 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by omega) hu_pow ?_
    intro q hq hqdvd
    have hpm1 : p - 1 = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e := by omega
    have hq_mem : q ∈ ([2, 3, 5, 7, 11] : List ℕ) :=
      prime_mem_eleven_smooth hq (hpm1 ▸ hqdvd)
    have hq_check := hall q hq_mem
    have hq_dvd_bool : (decide (q ∣ p - 1)) = true := decide_eq_true hqdvd
    rcases hq_check with hnot | ⟨hr_lt, hr_ne1⟩
    · simp [hq_dvd_bool] at hnot
    · intro huq
      have hval_eq : ((u ^ ((p - 1) / q) : (ZMod p)ˣ) : ZMod p) = (1 : ZMod p) := by
        simpa using congrArg Units.val huq
      have hfuel_q : (p - 1) / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
      have hz := powModAux_zmod 64 g ((p - 1) / q) p 1 hfuel_q
      simp only [Nat.cast_one, one_mul] at hz
      have hcast_eq : ((powModAux 64 g ((p - 1) / q) p 1 : ℕ) : ZMod p) = 1 :=
        hz.trans hval_eq
      have hv1 := congrArg ZMod.val hcast_eq
      rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (by omega)] at hv1
      exact hr_ne1 hv1
  have hdvd_tot : p - 1 ∣ p.totient := by
    rw [← hord, ← ZMod.card_units_eq_totient p]
    exact orderOf_dvd_card
  have htot_pos : 0 < p.totient := Nat.totient_pos.mpr (by omega)
  have htot_le : p.totient ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt p (by omega))
  have hpm1_le : p - 1 ≤ p.totient := Nat.le_of_dvd htot_pos hdvd_tot
  exact (Nat.totient_eq_iff_prime (by omega)).mp (le_antisymm htot_le hpm1_le)

/-- **General Prime-Divisor Rescaling Theorem**:
Given `MaximalPrimeGapBound Xmax G` and a prime `p` with `p * G ≤ 2 * n`, `1 ≤ n^2 / p`, and
`n^2 / p + G ≤ Xmax`, there exists a semiprime `p * q ∈ (n^2, (n + 1)^2)` (`Ω(p * q) = 2`). -/
theorem almostPrimeTwo_of_prime_scaling {Xmax G p n : ℕ}
    (hgap : MaximalPrimeGapBound Xmax G) (hp : p.Prime)
    (hlen : p * G ≤ 2 * n) (hm1 : 1 ≤ n ^ 2 / p) (hhi : n ^ 2 / p + G ≤ Xmax) :
    AlmostPrimeInSquareInterval 2 n := by
  obtain ⟨q, hq, hq_lo, hq_hi⟩ := hgap (n ^ 2 / p) hm1 hhi
  refine ⟨p * q, ?_, ?_, ?_⟩
  · have hdiv : n ^ 2 < p * (n ^ 2 / p + 1) := by
      have h1 := Nat.div_add_mod (n ^ 2) p
      have h2 : n ^ 2 % p < p := Nat.mod_lt _ hp.pos
      nlinarith
    have hq_ge : n ^ 2 / p + 1 ≤ q := hq_lo
    exact lt_of_lt_of_le hdiv (Nat.mul_le_mul_left p hq_ge)
  · have hmul_le : p * q ≤ p * (n ^ 2 / p) + p * G := by
      calc p * q ≤ p * (n ^ 2 / p + G) := Nat.mul_le_mul_left p hq_hi
        _ = p * (n ^ 2 / p) + p * G := Nat.mul_add _ _ _
    have hdiv_le : p * (n ^ 2 / p) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) p
    nlinarith
  · have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
    rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp,
      Nat.primeFactorsList_prime hq]
    simp

structure ScalingLadderStep where
  p : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  g : ℕ
  nLo : ℕ
  nHi : ℕ

def campbellExtensionLadder : List ScalingLadderStep := [
  { p := 81358302691, a := 1, b := 19, c := 1, d := 1, e := 0, g := 3, nLo := 70130856919642, nHi := 2352097911012209 },
  { p := 2728203940001, a := 5, b := 0, c := 4, d := 1, e := 7, g := 3, nLo := 2351711796280862, nHi := 13620494408062726 },
  { p := 15787406250001, a := 4, b := 8, c := 9, d := 1, e := 1, g := 19, nLo := 13608744187500862, nHi := 32764975583694060 },
  { p := 37984570312501, a := 2, b := 4, c := 11, d := 4, e := 0, g := 10, nLo := 32742699609375862, nHi := 50822738820827709 },
  { p := 58952452669441, a := 28, b := 1, c := 1, d := 0, e := 4, g := 13, nLo := 50817014201058142, nHi := 63314822763093855 },
  { p := 73414119260161, a := 23, b := 6, c := 1, d := 4, e := 0, g := 23, nLo := 63282970802258782, nHi := 70655219974825270 },
  { p := 81868978125001, a := 3, b := 9, c := 8, d := 0, e := 3, g := 29, nLo := 70571059143750862, nHi := 74612937969899482 },
  { p := 86396490915841, a := 13, b := 16, c := 1, d := 2, e := 0, g := 19, nLo := 74473775169454942, nHi := 76648296669118406 },
  { p := 88783862062501, a := 2, b := 17, c := 6, d := 0, e := 1, g := 6, nLo := 76531689097875862, nHi := 77700081211347957 },
  { p := 90076464843751, a := 1, b := 2, c := 11, d := 1, e := 4, g := 6, nLo := 77645912695313362, nHi := 78263654459621727 },
  { p := 90784125207469, a := 2, b := 13, c := 0, d := 6, e := 2, g := 13, nLo := 78255915928838278, nHi := 78570481187962008 },
  { p := 91142131500001, a := 5, b := 12, c := 6, d := 3, e := 0, g := 11, nLo := 78564517353000862, nHi := 78725249710623769 },
  { p := 91321742131201, a := 31, b := 5, c := 2, d := 1, e := 0, g := 17, nLo := 78719341717095262, nHi := 78802782088716054 }
]

def checkLadderChain (Xmax G : ℕ) : ℕ → ℕ → List ScalingLadderStep → Bool
  | curHi, targetHi, [] => targetHi ≤ curHi
  | curHi, targetHi, s :: rest =>
      checkSmoothPierpontPrime s.p s.a s.b s.c s.d s.e s.g &&
      (s.nLo ≤ curHi + 1) &&
      (s.p * G ≤ 2 * s.nLo) &&
      (s.p ≤ s.nLo ^ 2) &&
      (s.nHi ^ 2 / s.p + G ≤ Xmax) &&
      checkLadderChain Xmax G s.nHi targetHi rest

theorem almostPrimeTwo_of_checkLadderChain {Xmax G curHi targetHi n : ℕ}
    {steps : List ScalingLadderStep}
    (hgap : MaximalPrimeGapBound Xmax G)
    (hbase : ∀ m : ℕ, 1 ≤ m → m ≤ curHi → AlmostPrimeInSquareInterval 2 m)
    (hchain : checkLadderChain Xmax G curHi targetHi steps = true)
    (hn1 : 1 ≤ n) (hnhi : n ≤ targetHi) :
    AlmostPrimeInSquareInterval 2 n := by
  induction steps generalizing curHi with
  | nil =>
      simp only [checkLadderChain, decide_eq_true_eq] at hchain
      exact hbase n hn1 (le_trans hnhi hchain)
  | cons s rest ih =>
      simp only [checkLadderChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
      rcases hchain with ⟨⟨⟨⟨⟨hprime, hnlo⟩, hlen⟩, hp_le⟩, hhi⟩, hrest⟩
      refine ih (curHi := s.nHi) (fun m hm1 hmhi => ?_) hrest
      by_cases hm_cur : m ≤ curHi
      · exact hbase m hm1 hm_cur
      · have hm_ge : s.nLo ≤ m := by omega
        have hp : s.p.Prime := prime_of_checkSmoothPierpontPrime hprime
        have hlen_m : s.p * G ≤ 2 * m := le_trans hlen (by omega)
        have hsq_mono : s.nLo ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm_ge 2
        have hm_div1 : 1 ≤ m ^ 2 / s.p :=
          (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using le_trans hp_le hsq_mono)
        have hm_sq_hi : m ^ 2 ≤ s.nHi ^ 2 := Nat.pow_le_pow_left hmhi 2
        have hm_div_hi : m ^ 2 / s.p + G ≤ Xmax :=
          le_trans (Nat.add_le_add_right (Nat.div_le_div_right hm_sq_hi) G) hhi
        exact almostPrimeTwo_of_prime_scaling hgap hp hlen_m hm_div1 hm_div_hi

theorem campbellExtensionLadder_ok :
    checkLadderChain 68000000000000000000 1724 70500000000000 78802782088716054
      campbellExtensionLadder = true := by
  decide +kernel

/-- **`622×` Pure-Kernel Extension of Campbell's Lemma 2.1 (`arXiv:2603.10356v2`)**:
From the exact same Sorenson–Webster (`N₀ = 7.05 · 10^13`) and maximal-prime-gap
(`Xmax = 6.8 · 10^19`, `G = 1724`) inputs used by Campbell for `n^2 ≤ 10^31`, our `13`-step
certified Pierpont prime ladder proves `AlmostPrimeInSquareInterval 2 n` (`Ω(a) ≤ 2`) for every
`1 ≤ n ≤ 78802782088716054` (`n^2 > 6.222 · 10^33`). -/
theorem almostPrimeTwo_of_campbell_inputs {n : ℕ}
    (hsw : ∀ m : ℕ, 1 ≤ m → m ≤ 70500000000000 → LegendreConjectureAt m)
    (hgap : MaximalPrimeGapBound 68000000000000000000 1724)
    (hn1 : 1 ≤ n) (hnhi : n ≤ 78802782088716054) :
    AlmostPrimeInSquareInterval 2 n :=
  almostPrimeTwo_of_checkLadderChain hgap
    (fun m hm1 hmhi => almostPrimeInSquareInterval_of_legendreConjectureAt (by decide) (hsw m hm1 hmhi))
    campbellExtensionLadder_ok hn1 hnhi

/-- **Sharp Multi-Divisor Geometric Scaling Ceiling (Discrete Form)**:
For ANY positive integer divisor `d ≥ 1` (prime or arbitrary `r`-fold composite!), the discrete
rescaling hypotheses `d * G ≤ 2 * n` and `n^2 / d + G ≤ Xmax` force
`G * n < 2 * (Xmax - G + 1)`. -/
theorem divisor_scaling_discrete_ceiling {Xmax G d n : ℕ}
    (hd : 1 ≤ d) (hG : 1 ≤ G) (hlen : d * G ≤ 2 * n) (hhi : n ^ 2 / d + G ≤ Xmax) :
    G * n < 2 * (Xmax - G + 1) := by
  have hn_pos : 1 ≤ n := by
    have : 1 ≤ d * G := Nat.mul_le_mul hd hG
    omega
  have hdiv_lt : n ^ 2 < d * (n ^ 2 / d + 1) := by
    have h1 := Nat.div_add_mod (n ^ 2) d
    have h2 : n ^ 2 % d < d := Nat.mod_lt _ (by omega)
    nlinarith
  have hbound1 : n ^ 2 / d + 1 ≤ Xmax - G + 1 := by omega
  have hbound2 : n ^ 2 < d * (Xmax - G + 1) :=
    lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left d hbound1)
  have hmulG : G * n ^ 2 < (d * G) * (Xmax - G + 1) := by
    calc G * n ^ 2 = G * (n ^ 2) := rfl
      _ < G * (d * (Xmax - G + 1)) := Nat.mul_lt_mul_of_pos_left hbound2 (by omega)
      _ = (d * G) * (Xmax - G + 1) := by ring
  have hle2 : (d * G) * (Xmax - G + 1) ≤ (2 * n) * (Xmax - G + 1) :=
    Nat.mul_le_mul_right _ hlen
  have hlt_main : (G * n) * n < (2 * (Xmax - G + 1)) * n := by
    calc (G * n) * n = G * n ^ 2 := by ring
      _ < (2 * n) * (Xmax - G + 1) := lt_of_lt_of_le hmulG hle2
      _ = (2 * (Xmax - G + 1)) * n := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt_main

/-- **Sharp Multi-Divisor Geometric Scaling Ceiling (Continuous Interval Form)**:
Even under Campbell's real-interval conditions `(n + 1)^2 - n^2 > d * G` and `(n + 1)^2 ≤ d * Xmax`,
every positive integer scaling factor `d ≥ 1` forces `G * (n + 1)^2 < (2 * n + 1) * Xmax`, which
fails for all `n ≥ 78,886,310,904,872,390` at `(Xmax = 6.8 · 10^19, G = 1724)`. -/
theorem divisor_scaling_continuous_ceiling {Xmax G d n : ℕ}
    (hX : 1 ≤ Xmax) (hlen : d * G < 2 * n + 1) (hhi : (n + 1) ^ 2 ≤ d * Xmax) :
    G * (n + 1) ^ 2 < (2 * n + 1) * Xmax := by
  calc G * (n + 1) ^ 2 ≤ G * (d * Xmax) := Nat.mul_le_mul_left G hhi
    _ = (d * G) * Xmax := by ring
    _ < (2 * n + 1) * Xmax := Nat.mul_lt_mul_of_pos_right hlen (by omega)

theorem campbell_window_no_continuous_scaling {d n : ℕ}
    (hn : 78886310904872390 ≤ n)
    (hlen : d * 1724 < 2 * n + 1) :
    ¬ ((n + 1) ^ 2 ≤ d * 68000000000000000000) := by
  intro hhi
  have hlt := divisor_scaling_continuous_ceiling (by decide) hlen hhi
  nlinarith

end TruthMines.LegendreSquareIntervalSieves
