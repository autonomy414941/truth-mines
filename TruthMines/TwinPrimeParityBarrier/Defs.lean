module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Canonical Twin-Prime ($H_1 = 2$) and Parity-Threshold Definitions

Standard-model definitions and exact transfer equivalences for the Twin Prime Conjecture
($H_1 = 2$, matching `TruthMines.TwinPrimeActiveTubeBounds.TwinPrimeConjecture` definitionally),
the bounded prime-gap hierarchy $H_m = \liminf_{n \to \infty} (p_{n+m} - p_n)$, and the
Dickson–Hardy–Littlewood conjecture $\mathrm{DHL}[k, j]$, together with the twin-prime shift
tuple $\{0, 2\}$ ($k = 2$, diameter $2$) and the Selberg/Maynard–Tao parity-limit tuple
$\{0, 2, 6\}$ ($k = 3$, diameter $6$).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open Filter

/-- The `0`-indexed `n`-th prime number (`nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

/-- The `m`-step prime gap `p_{n+m} - p_n`. -/
noncomputable def primeGap (m n : ℕ) : ℕ :=
  nthPrime (n + m) - nthPrime n

/-- Infinitely many `m`-step prime gaps are at most `B` (`H_m ≤ B`). -/
def BoundedPrimeGapAtMost (m B : ℕ) : Prop :=
  ∃ᶠ n in atTop, primeGap m n ≤ B

/-- The **Twin Prime Conjecture**: arbitrarily large primes `p` have `p + 2` also prime
(definitionally identical to `TruthMines.TwinPrimeActiveTubeBounds.TwinPrimeConjecture`). -/
def TwinPrimeConjecture : Prop :=
  ∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ Nat.Prime (p + 2)

/-- An integer shift set `H ⊆ ℕ` is admissible if for every prime `p`, the reductions of `H`
modulo `p` omit at least one residue class (`(H.image (· % p)).card < p`). -/
def IsAdmissibleTuple (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → (H.image (· % p)).card < p

/-- The weak Dickson–Hardy–Littlewood conjecture `DHL[k, j]`: for every admissible `k`-tuple `H`,
infinitely many translates `n + H` contain at least `j` primes. -/
def DHL (k j : ℕ) : Prop :=
  ∀ H : Finset ℕ, H.card = k → IsAdmissibleTuple H →
    ∃ᶠ n in atTop, j ≤ (H.filter (fun h => Nat.Prime (n + h))).card

lemma infinite_setOf_prime : {p : ℕ | Nat.Prime p}.Infinite :=
  Set.infinite_iff_exists_gt.mpr fun n =>
    let ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (n + 1)
    ⟨p, hp, by omega⟩

lemma nthPrime_prime (n : ℕ) : Nat.Prime (nthPrime n) :=
  Nat.nth_mem_of_infinite infinite_setOf_prime n

lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono infinite_setOf_prime

lemma id_le_nthPrime (n : ℕ) : n ≤ nthPrime n :=
  nthPrime_strictMono.id_le n

lemma nthPrime_count {p : ℕ} (hp : Nat.Prime p) : nthPrime (Nat.count Nat.Prime p) = p :=
  Nat.nth_count hp

lemma count_lt_of_nthPrime_lt {n q : ℕ} (hq : Nat.Prime q) (hlt : nthPrime n < q) :
    n < Nat.count Nat.Prime q := by
  rw [← nthPrime_strictMono.lt_iff_lt, nthPrime_count hq]
  exact hlt

lemma nthPrime_le_of_prime_gt {n q : ℕ} (hq : Nat.Prime q) (hlt : nthPrime n < q) :
    nthPrime (n + 1) ≤ q := by
  have h1 : n + 1 ≤ Nat.count Nat.Prime q := count_lt_of_nthPrime_lt hq hlt
  calc
    nthPrime (n + 1) ≤ nthPrime (Nat.count Nat.Prime q) := nthPrime_strictMono.monotone h1
    _ = q := nthPrime_count hq

lemma nthPrime_odd_of_pos {n : ℕ} (hn : 1 ≤ n) : nthPrime n % 2 = 1 := by
  have hp : Nat.Prime (nthPrime n) := nthPrime_prime n
  have h0 : nthPrime 0 < nthPrime n := nthPrime_strictMono hn
  have hge2 : 2 ≤ nthPrime 0 := (nthPrime_prime 0).two_le
  have hgt2 : 2 < nthPrime n := lt_of_le_of_lt hge2 h0
  rcases hp.eq_two_or_odd with h2 | hodd
  · omega
  · exact hodd

/-- **Exact Equivalence `$H_1 \le 2 \iff$ Twin Prime Conjecture`**:
Infinitely many consecutive prime gaps are at most `2` if and only if there are arbitrarily
large twin prime pairs `(p, p + 2)`. -/
theorem boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture :
    BoundedPrimeGapAtMost 1 2 ↔ TwinPrimeConjecture := by
  rw [BoundedPrimeGapAtMost, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨n, hn_ge, hgap⟩ := h (max N 3)
    have hn1 : 1 ≤ n := by omega
    have hpn_ge : N ≤ nthPrime n := le_trans (le_max_left N 3) (le_trans hn_ge (id_le_nthPrime n))
    have hodd0 : nthPrime n % 2 = 1 := nthPrime_odd_of_pos hn1
    have hodd1 : nthPrime (n + 1) % 2 = 1 := nthPrime_odd_of_pos (by omega)
    have hlt : nthPrime n < nthPrime (n + 1) := nthPrime_strictMono (Nat.lt_succ_self n)
    unfold primeGap at hgap
    have heq : nthPrime (n + 1) = nthPrime n + 2 := by omega
    refine ⟨nthPrime n, hpn_ge, nthPrime_prime n, ?_⟩
    rw [← heq]
    exact nthPrime_prime (n + 1)
  · intro h n0
    obtain ⟨p, hp_ge, hp, hp2⟩ := h (nthPrime n0 + 1)
    let idx := Nat.count Nat.Prime p
    have hidx_eq : nthPrime idx = p := nthPrime_count hp
    have hlt0 : nthPrime n0 < nthPrime idx := by omega
    have hn0_lt : n0 < idx := nthPrime_strictMono.lt_iff_lt.mp hlt0
    have hnext_le : nthPrime (idx + 1) ≤ p + 2 :=
      nthPrime_le_of_prime_gt hp2 (by rw [hidx_eq]; omega)
    refine ⟨idx, Nat.le_of_lt hn0_lt, ?_⟩
    unfold primeGap
    rw [hidx_eq]
    omega

/-- **General Pigeonhole Transfer `DHL[k, m + 1] → H_m ≤ B`**:
If `DHL[k, m + 1]` holds and `H` is an admissible `k`-tuple contained in `[h₀, h₀ + B]`,
then infinitely many `m`-step prime gaps satisfy `p_{n+m} - p_n ≤ B`. -/
theorem boundedPrimeGapAtMost_of_dhl {k m B h₀ : ℕ}
    (hdhl : DHL k (m + 1)) {H : Finset ℕ} (hcard : H.card = k) (hadm : IsAdmissibleTuple H)
    (hdiam : ∀ h ∈ H, h₀ ≤ h ∧ h ≤ h₀ + B) :
    BoundedPrimeGapAtMost m B := by
  rw [BoundedPrimeGapAtMost, Filter.frequently_atTop]
  intro n0
  have hfreq := hdhl H hcard hadm
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hn_ge, hprimes⟩ := hfreq (nthPrime n0 + 1)
  set P := (H.filter (fun h => Nat.Prime (n + h))).image (fun h => n + h) with hP_def
  have hP_card : m + 1 ≤ P.card := by
    rw [hP_def, Finset.card_image_of_injective _ (add_right_injective n)]
    exact hprimes
  have hP_nonempty : P.Nonempty := Finset.card_pos.mp (by omega)
  let q_min := P.min' hP_nonempty
  let q_max := P.max' hP_nonempty
  have hq_min_mem : q_min ∈ P := Finset.min'_mem P hP_nonempty
  have hq_max_mem : q_max ∈ P := Finset.max'_mem P hP_nonempty
  have hP_prime : ∀ q ∈ P, Nat.Prime q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨h, hh, rfl⟩
    exact (Finset.mem_filter.mp hh).2
  have hP_bounds : ∀ q ∈ P, n + h₀ ≤ q ∧ q ≤ n + h₀ + B := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨h, hh, rfl⟩
    have hb := hdiam h (Finset.mem_filter.mp hh).1
    omega
  have hq_min_prime : Nat.Prime q_min := hP_prime q_min hq_min_mem
  let idx := Nat.count Nat.Prime q_min
  have hidx_eq : nthPrime idx = q_min := nthPrime_count hq_min_prime
  have hmin_bd := hP_bounds q_min hq_min_mem
  have hmax_bd := hP_bounds q_max hq_max_mem
  have hn0_lt : n0 < idx := by
    rw [← nthPrime_strictMono.lt_iff_lt, hidx_eq]
    omega
  have hinj : Set.InjOn (Nat.count Nat.Prime) (P : Set ℕ) := by
    intro a ha b hb hab
    have ha_p := hP_prime a ha
    have hb_p := hP_prime b hb
    calc
      a = nthPrime (Nat.count Nat.Prime a) := (nthPrime_count ha_p).symm
      _ = nthPrime (Nat.count Nat.Prime b) := by rw [hab]
      _ = b := nthPrime_count hb_p
  have hsub_idx : P.image (Nat.count Nat.Prime) ⊆
      Finset.Icc idx (Nat.count Nat.Prime q_max) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨q, hq, rfl⟩
    rw [Finset.mem_Icc]
    have hqp := hP_prime q hq
    have hqmax_p := hP_prime q_max hq_max_mem
    constructor
    · rw [← nthPrime_strictMono.le_iff_le, hidx_eq, nthPrime_count hqp]
      exact Finset.min'_le P q hq
    · rw [← nthPrime_strictMono.le_iff_le, nthPrime_count hqp, nthPrime_count hqmax_p]
      exact Finset.le_max' P q hq
  have hcard_le := Finset.card_le_card hsub_idx
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard_le
  have hidx_m_le : idx + m ≤ Nat.count Nat.Prime q_max := by omega
  have hnth_le : nthPrime (idx + m) ≤ q_max := by
    calc
      nthPrime (idx + m) ≤ nthPrime (Nat.count Nat.Prime q_max) :=
        nthPrime_strictMono.monotone hidx_m_le
      _ = q_max := nthPrime_count (hP_prime q_max hq_max_mem)
  refine ⟨idx, Nat.le_of_lt hn0_lt, ?_⟩
  unfold primeGap
  rw [hidx_eq]
  omega

/-- Admissibility only needs to be checked for primes `p ≤ H.card`: for `p > H.card`,
`(H.image (· % p)).card ≤ H.card < p` holds automatically. -/
lemma isAdmissibleTuple_of_le_card {H : Finset ℕ}
    (h : ∀ p ∈ Finset.Icc 2 H.card, (H.image (· % p)).card < p) :
    IsAdmissibleTuple H := by
  intro p hp
  by_cases hle : p ≤ H.card
  · exact h p (Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩)
  · exact lt_of_le_of_lt Finset.card_image_le (lt_of_not_ge hle)

/-- Twin-prime shift tuple `{0, 2}` (`k = 2`, diameter `2`). -/
def twinTuple : Finset ℕ := {0, 2}

theorem isAdmissibleTuple_twinTuple : IsAdmissibleTuple twinTuple := by
  apply isAdmissibleTuple_of_le_card
  decide

/-- GEH parity-limit shift tuple `{0, 2, 6}` (`k = 3`, diameter `6`). -/
def tripleTuple : Finset ℕ := {0, 2, 6}

theorem isAdmissibleTuple_tripleTuple : IsAdmissibleTuple tripleTuple := by
  apply isAdmissibleTuple_of_le_card
  decide

end TruthMines.TwinPrimeParityBarrier
