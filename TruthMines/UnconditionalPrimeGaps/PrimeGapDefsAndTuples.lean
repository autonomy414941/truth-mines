import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Canonical Bounded Prime-Gap Definitions, W-Trick CRT Basepoint, and Admissible $k$-Tuples

Self-contained standard-model definitions and transfer theorems for unconditional bounded prime
gaps (`TruthMines.UnconditionalPrimeGaps`):

1. `nthPrime`, `primeGap`, `BoundedPrimeGapAtMost m B` ($H_m \le B$), `TwinPrimeConjecture`,
   `IsAdmissibleTuple`, and `DHL k j`, with exact equivalence
   `boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture` and general pigeonhole transfer
   `boundedPrimeGapAtMost_of_dhl`.
2. `exists_wheel_translate_coprime`: Chinese Remainder Theorem W-trick basepoint existence — for
   every admissible tuple `H` and squarefree wheel modulus `W`, there exists `v₀ ∈ [1, W]` such
   that `Nat.Coprime (v₀ + h) W` for all `h ∈ H`.
3. Linear-time omitted-residue witness certification for narrowest admissible $k$-tuples
   (matching Engelsma / Sutherland / OEIS A008407) at:
   - $k = 105$, diameter $D = 600$ (`narrowTuple105`),
   - $k = 54$, diameter $D = 270$ (`narrowTuple54`),
   - $k = 51$, diameter $D = 252$ (`narrowTuple51`),
   - $k = 50$, diameter $D = 246$ (`narrowTuple50`),
   - $k = 49$, diameter $D = 242$ (`narrowTuple49`),
   - $k = 35$, diameter $D = 158$ (`narrowTuple35`),
   - $k = 34$, diameter $D = 156$ (`narrowTuple34`).
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

open Filter

/-! ### 1. Standard Prime-Gap & Dickson–Hardy–Littlewood Definitions -/

/-- The `0`-indexed `n`-th prime number (`nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

/-- The `m`-step prime gap `p_{n+m} - p_n`. -/
noncomputable def primeGap (m n : ℕ) : ℕ :=
  nthPrime (n + m) - nthPrime n

/-- Infinitely many `m`-step prime gaps are at most `B` (`H_m ≤ B`). -/
def BoundedPrimeGapAtMost (m B : ℕ) : Prop :=
  ∃ᶠ n in atTop, primeGap m n ≤ B

/-- The **Twin Prime Conjecture**: arbitrarily large primes `p` have `p + 2` also prime. -/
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

lemma boundedPrimeGapAtMost_mono {m B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (h : BoundedPrimeGapAtMost m B₁) : BoundedPrimeGapAtMost m B₂ :=
  h.mono fun _ hn => hn.trans hB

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

/-- Exact equivalence `$H_1 \le 2 \iff$ Twin Prime Conjecture`. -/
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

/-- **Direct Tuple-Prime Transfer `(∃ᶠ n, m + 1 ≤ #{h ∈ H : Prime (n + h)}) → H_m ≤ B`**:
Requires `m + 1` primes only for a *single* tuple `H` of diameter `≤ B` (not necessarily all
admissible `k`-tuples). -/
theorem boundedPrimeGapAtMost_of_tuple_frequently {m B h₀ : ℕ} {H : Finset ℕ}
    (hdiam : ∀ h ∈ H, h₀ ≤ h ∧ h ≤ h₀ + B)
    (hfreq : ∃ᶠ n in atTop, m + 1 ≤ (H.filter (fun h => Nat.Prime (n + h))).card) :
    BoundedPrimeGapAtMost m B := by
  rw [BoundedPrimeGapAtMost, Filter.frequently_atTop]
  rw [Filter.frequently_atTop] at hfreq
  intro n0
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

/-- General Pigeonhole Transfer `DHL[k, m + 1] → H_m ≤ B`. -/
theorem boundedPrimeGapAtMost_of_dhl {k m B h₀ : ℕ}
    (hdhl : DHL k (m + 1)) {H : Finset ℕ} (hcard : H.card = k) (hadm : IsAdmissibleTuple H)
    (hdiam : ∀ h ∈ H, h₀ ≤ h ∧ h ≤ h₀ + B) :
    BoundedPrimeGapAtMost m B :=
  boundedPrimeGapAtMost_of_tuple_frequently hdiam (hdhl H hcard hadm)

/-! ### 2. W-Trick Chinese Remainder Theorem Basepoint Existence -/

private lemma coprime_of_modEq {x y m : ℕ} (hm : 1 ≤ m) (hmod : x ≡ y [MOD m])
    (hcop : Nat.Coprime y m) : Nat.Coprime x m := by
  have : NeZero m := ⟨by omega⟩
  have hz : (x : ZMod m) = (y : ZMod m) := (ZMod.natCast_eq_natCast_iff x y m).mpr hmod
  have hu : IsUnit (y : ZMod m) := (ZMod.isUnit_iff_coprime y m).mpr hcop
  rw [← hz] at hu
  exact (ZMod.isUnit_iff_coprime x m).mp hu

private lemma exists_mod_translate_coprime {H : Finset ℕ} (hadm : IsAdmissibleTuple H) :
    ∀ (W : ℕ), Squarefree W → ∃ v < W, ∀ h ∈ H, Nat.Coprime (v + h) W := by
  intro W
  induction W using Nat.recOnPosPrimePosCoprime with
  | zero =>
      intro hsq
      exact absurd rfl hsq.ne_zero
  | one =>
      intro _
      exact ⟨0, Nat.zero_lt_one, fun h _ => Nat.coprime_one_right _⟩
  | prime_pow p k hp hk =>
      intro hsq
      have hk1 : k = 1 := by
        by_contra hne
        have hk2 : 2 ≤ k := by omega
        have hdvd : p * p ∣ p ^ k := by
          calc p * p = p ^ 2 := by ring
            _ ∣ p ^ k := Nat.pow_dvd_pow p hk2
        exact hp.not_isUnit (hsq p hdvd)
      subst hk1
      rw [pow_one]
      have hcard_lt : (H.image (· % p)).card < (Finset.range p).card := by
        rw [Finset.card_range]
        exact hadm p hp
      have hex_r : ∃ r ∈ Finset.range p, r ∉ H.image (· % p) := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card hall
        omega
      rcases hex_r with ⟨r, hr_range, hr_notMem⟩
      have hr_lt : r < p := Finset.mem_range.mp hr_range
      let v : ℕ := if r = 0 then 0 else p - r
      have hv_lt : v < p := by
        dsimp [v]; split_ifs <;> omega
      refine ⟨v, hv_lt, fun h hh => ?_⟩
      rw [Nat.coprime_comm]
      refine (hp.coprime_iff_not_dvd).mpr fun hdvd => ?_
      have hrem_eq : h % p = r := by
        have hlt_rem : h % p < p := Nat.mod_lt h hp.pos
        have hdvd_rem : p ∣ v + h % p := by
          have h1 : v + h = p * (h / p) + (v + h % p) := by
            have := Nat.div_add_mod h p; omega
          rw [h1] at hdvd
          exact (Nat.dvd_add_right (dvd_mul_right p (h / p))).mp hdvd
        rcases hdvd_rem with ⟨q, hq⟩
        dsimp [v] at hq
        split_ifs at hq with hr0
        · subst hr0
          have hq0 : q = 0 := by nlinarith
          subst hq0; omega
        · rcases q with _ | _ | q
          · omega
          · omega
          · have h2p : 2 * p ≤ p * (q + 1 + 1) := by nlinarith
            omega
      exact hr_notMem (Finset.mem_image.mpr ⟨h, hh, hrem_eq⟩)
  | coprime a b ha hb hcop iha ihb =>
      intro hsq
      rcases iha (hsq.squarefree_of_dvd (dvd_mul_right a b)) with ⟨v₁, _, hv₁⟩
      rcases ihb (hsq.squarefree_of_dvd (dvd_mul_left b a)) with ⟨v₂, _, hv₂⟩
      let c := Nat.chineseRemainder hcop v₁ v₂
      let v : ℕ := c.val % (a * b)
      have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
      have hv_mod_ab : v ≡ c.val [MOD a * b] := Nat.mod_modEq c.val (a * b)
      have hv_mod_a : v ≡ v₁ [MOD a] :=
        (hv_mod_ab.of_dvd (dvd_mul_right a b)).trans c.prop.1
      have hv_mod_b : v ≡ v₂ [MOD b] :=
        (hv_mod_ab.of_dvd (dvd_mul_left b a)).trans c.prop.2
      refine ⟨v, Nat.mod_lt _ hab_pos, fun h hh => ?_⟩
      have hca : Nat.Coprime (v + h) a :=
        coprime_of_modEq (by omega) (hv_mod_a.add_right h) (hv₁ h hh)
      have hcb : Nat.Coprime (v + h) b :=
        coprime_of_modEq (by omega) (hv_mod_b.add_right h) (hv₂ h hh)
      exact hca.mul_right hcb

/-- **W-Trick Chinese Remainder Basepoint Lemma**:
For every admissible tuple `H` and every squarefree wheel modulus `W`, there exists
`v₀ ∈ Finset.Icc 1 W` such that `Nat.Coprime (v₀ + h) W` for all `h ∈ H`. -/
theorem exists_wheel_translate_coprime {H : Finset ℕ} (hadm : IsAdmissibleTuple H)
    {W : ℕ} (hsq : Squarefree W) :
    ∃ v₀ ∈ Finset.Icc 1 W, ∀ h ∈ H, Nat.Coprime (v₀ + h) W := by
  rcases exists_mod_translate_coprime hadm W hsq with ⟨v, hv_lt, hv_cop⟩
  have hW_pos : 1 ≤ W := Nat.pos_of_ne_zero hsq.ne_zero
  let v₀ : ℕ := if v = 0 then W else v
  have hv₀_icc : v₀ ∈ Finset.Icc 1 W := by
    dsimp [v₀]; split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hv₀_mod : v₀ ≡ v [MOD W] := by
    dsimp [v₀]
    split_ifs with hv0
    · subst hv0; change W % W = 0 % W; simp
    · rfl
  refine ⟨v₀, hv₀_icc, fun h hh => ?_⟩
  exact coprime_of_modEq hW_pos (hv₀_mod.add_right h) (hv_cop h hh)

/-! ### 3. Fast Omitted-Residue Witness Certification for Admissible $k$-Tuples -/

/-- Decidable strict-increasing check for `List ℕ`. -/
def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlySorted (b :: rest)

lemma pairwise_lt_of_isStrictlySorted :
    ∀ (L : List ℕ), isStrictlySorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
      simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := pairwise_lt_of_isStrictlySorted (b :: rest) h.2
      refine List.Pairwise.cons ?_ ih
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hmem)

lemma nodup_of_isStrictlySorted (L : List ℕ) (h : isStrictlySorted L = true) : L.Nodup :=
  (pairwise_lt_of_isStrictlySorted L h).imp ne_of_lt

/-- Constructs a `Finset ℕ` directly from a strictly sorted `List ℕ` in `O(1)` without quadratic
insertion checks. -/
def tupleOfSortedList (L : List ℕ) (h : isStrictlySorted L = true) : Finset ℕ :=
  ⟨Multiset.ofList L, nodup_of_isStrictlySorted L h⟩

@[simp] lemma card_tupleOfSortedList (L : List ℕ) (h : isStrictlySorted L = true) :
    (tupleOfSortedList L h).card = L.length := rfl

@[simp] lemma mem_tupleOfSortedList {L : List ℕ} {h : isStrictlySorted L = true} {x : ℕ} :
    x ∈ tupleOfSortedList L h ↔ x ∈ L := Iff.rfl

lemma tuple_bounds_of_list_all {L : List ℕ} (hsort : isStrictlySorted L = true) {B : ℕ}
    (hall : L.all (fun x => decide (x ≤ B)) = true) :
    ∀ x ∈ tupleOfSortedList L hsort, 0 ≤ x ∧ x ≤ B := by
  intro x hx
  rw [mem_tupleOfSortedList] at hx
  rw [List.all_eq_true] at hall
  exact ⟨Nat.zero_le x, of_decide_eq_true (hall x hx)⟩

/-- Certifies a modulus `m ∈ [2, k]`: either `isComp = true` and `w` is a proper divisor of `m`,
or `isComp = false` and `w < m` is an omitted residue of `L` modulo `m`. -/
def checkModulusWitness (L : List ℕ) (entry : ℕ × Bool × ℕ) : Bool :=
  match entry with
  | (m, true, w) => (1 < w) && (w < m) && (m % w == 0)
  | (m, false, w) => (w < m) && L.all (fun h => h % m != w)

/-- Checks that `W` covers every `m ∈ [2, L.length]` with a valid composite or omitted-residue
witness. -/
def checkTupleWitnesses (L : List ℕ) (W : List (ℕ × Bool × ℕ)) : Bool :=
  (W.map Prod.fst == (List.range (L.length - 1)).map (· + 2)) && W.all (checkModulusWitness L)

theorem isAdmissibleTuple_of_witness (L : List ℕ) (hsort : isStrictlySorted L = true)
    (W : List (ℕ × Bool × ℕ)) (hw : checkTupleWitnesses L W = true) :
    IsAdmissibleTuple (tupleOfSortedList L hsort) := by
  simp only [checkTupleWitnesses, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hw
  rcases hw with ⟨hdom, hall⟩
  intro p hp
  by_cases hle : p ≤ L.length
  · have hp_mem : p ∈ W.map Prod.fst := by
      rw [hdom, List.mem_map]
      have hp2 : 2 ≤ p := hp.two_le
      exact ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩
    rcases List.mem_map.mp hp_mem with ⟨⟨m, b, w⟩, hmemW, hfst⟩
    dsimp only at hfst
    subst m
    have hchk := hall (p, b, w) hmemW
    cases b with
    | true =>
        simp only [checkModulusWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨hw1, hwp⟩, hmod0⟩
        have hdvd : w ∣ p := Nat.dvd_of_mod_eq_zero hmod0
        rcases hp.eq_one_or_self_of_dvd w hdvd with rfl | rfl <;> omega
    | false =>
        simp only [checkModulusWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          bne_iff_ne, ne_eq] at hchk
        rcases hchk with ⟨hwp, homit⟩
        have hsub : (tupleOfSortedList L hsort).image (· % p) ⊆ (Finset.range p).erase w := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨h, hh, rfl⟩
          rw [mem_tupleOfSortedList] at hh
          exact Finset.mem_erase.mpr ⟨homit h hh, Finset.mem_range.mpr (Nat.mod_lt h hp.pos)⟩
        calc ((tupleOfSortedList L hsort).image (· % p)).card
            ≤ ((Finset.range p).erase w).card := Finset.card_le_card hsub
          _ = p - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hwp), Finset.card_range]
          _ < p := Nat.sub_lt hp.pos zero_lt_one
  · calc ((tupleOfSortedList L hsort).image (· % p)).card
        ≤ (tupleOfSortedList L hsort).card := Finset.card_image_le
      _ = L.length := rfl
      _ < p := by omega

/-! ### 4. Narrowest Admissible $k$-Tuples ($k \in \{34, 35, 49, 50, 51, 54, 105\}$) -/

def narrowList105 : List ℕ := [0, 4, 10, 18, 22, 24, 28, 34, 42, 48, 52, 54, 64, 70, 88, 90, 94, 102, 108, 112, 118, 120, 124, 130, 132, 138, 144, 150, 160, 168, 172, 174, 178, 180, 190, 202, 204, 208, 210, 220, 222, 228, 232, 238, 252, 262, 264, 270, 274, 288, 294, 298, 300, 304, 312, 322, 328, 330, 334, 340, 348, 354, 358, 360, 364, 372, 378, 384, 388, 400, 402, 414, 418, 424, 430, 438, 442, 444, 460, 462, 468, 472, 484, 498, 502, 504, 508, 510, 514, 528, 532, 538, 540, 550, 558, 564, 568, 570, 574, 580, 582, 592, 594, 598, 600]

private def witnessList105 : List (ℕ × Bool × ℕ) := [(2, false, 1), (3, false, 2), (4, true, 2), (5, false, 1), (6, true, 2), (7, false, 2), (8, true, 2), (9, true, 3), (10, true, 2), (11, false, 5), (12, true, 2), (13, false, 6), (14, true, 2), (15, true, 3), (16, true, 2), (17, false, 12), (18, true, 2), (19, false, 2), (20, true, 2), (21, true, 3), (22, true, 2), (23, false, 14), (24, true, 2), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 2), (29, false, 26), (30, true, 2), (31, false, 29), (32, true, 2), (33, true, 3), (34, true, 2), (35, true, 5), (36, true, 2), (37, false, 36), (38, true, 2), (39, true, 3), (40, true, 2), (41, false, 39), (42, true, 2), (43, false, 19), (44, true, 2), (45, true, 3), (46, true, 2), (47, false, 13), (48, true, 2), (49, true, 7), (50, true, 2), (51, true, 3), (52, true, 2), (53, false, 3), (54, true, 2), (55, true, 5), (56, true, 2), (57, true, 3), (58, true, 2), (59, false, 15), (60, true, 2), (61, false, 5), (62, true, 2), (63, true, 3), (64, true, 2), (65, true, 5), (66, true, 2), (67, false, 8), (68, true, 2), (69, true, 3), (70, true, 2), (71, false, 21), (72, true, 2), (73, false, 5), (74, true, 2), (75, true, 3), (76, true, 2), (77, true, 7), (78, true, 2), (79, false, 3), (80, true, 2), (81, true, 3), (82, true, 2), (83, false, 20), (84, true, 2), (85, true, 5), (86, true, 2), (87, true, 3), (88, true, 2), (89, false, 9), (90, true, 2), (91, true, 7), (92, true, 2), (93, true, 3), (94, true, 2), (95, true, 5), (96, true, 2), (97, false, 1), (98, true, 2), (99, true, 3), (100, true, 2), (101, false, 12), (102, true, 2), (103, false, 1), (104, true, 2), (105, true, 3)]

/-- Narrowest admissible `105`-tuple of diameter `600` (OEIS A008407 `D(105) = 600`). -/
def narrowTuple105 : Finset ℕ :=
  tupleOfSortedList narrowList105 (by decide)

theorem card_narrowTuple105 : narrowTuple105.card = 105 := rfl

theorem isAdmissibleTuple_narrowTuple105 : IsAdmissibleTuple narrowTuple105 :=
  isAdmissibleTuple_of_witness narrowList105 (by decide) witnessList105 (by decide)

theorem bounds_narrowTuple105 : ∀ h ∈ narrowTuple105, 0 ≤ h ∧ h ≤ 600 :=
  tuple_bounds_of_list_all (L := narrowList105) (by decide) (by decide)

theorem boundedPrimeGapAtMost_600_of_dhl105 (h : DHL 105 2) :
    BoundedPrimeGapAtMost 1 600 :=
  boundedPrimeGapAtMost_of_dhl (h₀ := 0) h card_narrowTuple105
    isAdmissibleTuple_narrowTuple105 (by simpa using bounds_narrowTuple105)

def narrowList54 : List ℕ := [0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 40, 46, 48, 54, 60, 66, 70, 76, 84, 88, 94, 96, 100, 108, 114, 118, 126, 130, 136, 138, 144, 150, 154, 156, 160, 174, 178, 180, 184, 186, 196, 198, 208, 210, 214, 228, 238, 240, 244, 250, 258, 264, 268, 270]

private def witnessList54 : List (ℕ × Bool × ℕ) := [(2, false, 1), (3, false, 2), (4, true, 2), (5, false, 2), (6, true, 2), (7, false, 1), (8, true, 2), (9, true, 3), (10, true, 2), (11, false, 3), (12, true, 2), (13, false, 12), (14, true, 2), (15, true, 3), (16, true, 2), (17, false, 5), (18, true, 2), (19, false, 14), (20, true, 2), (21, true, 3), (22, true, 2), (23, false, 9), (24, true, 2), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 2), (29, false, 23), (30, true, 2), (31, false, 13), (32, true, 2), (33, true, 3), (34, true, 2), (35, true, 5), (36, true, 2), (37, false, 21), (38, true, 2), (39, true, 3), (40, true, 2), (41, false, 1), (42, true, 2), (43, false, 19), (44, true, 2), (45, true, 3), (46, true, 2), (47, false, 11), (48, true, 2), (49, true, 7), (50, true, 2), (51, true, 3), (52, true, 2), (53, false, 9), (54, true, 2)]

/-- Narrowest admissible `54`-tuple of diameter `270` (OEIS A008407 `D(54) = 270`). -/
def narrowTuple54 : Finset ℕ :=
  tupleOfSortedList narrowList54 (by decide)

theorem card_narrowTuple54 : narrowTuple54.card = 54 := rfl

theorem isAdmissibleTuple_narrowTuple54 : IsAdmissibleTuple narrowTuple54 :=
  isAdmissibleTuple_of_witness narrowList54 (by decide) witnessList54 (by decide)

theorem bounds_narrowTuple54 : ∀ h ∈ narrowTuple54, 0 ≤ h ∧ h ≤ 270 :=
  tuple_bounds_of_list_all (L := narrowList54) (by decide) (by decide)

theorem boundedPrimeGapAtMost_270_of_dhl54 (h : DHL 54 2) :
    BoundedPrimeGapAtMost 1 270 :=
  boundedPrimeGapAtMost_of_dhl (h₀ := 0) h card_narrowTuple54
    isAdmissibleTuple_narrowTuple54 (by simpa using bounds_narrowTuple54)

def narrowList51 : List ℕ := [0, 2, 6, 8, 12, 18, 20, 26, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 176, 180, 182, 186, 188, 198, 200, 210, 212, 216, 218, 230, 240, 242, 246, 252]

private def witnessList51 : List (ℕ × Bool × ℕ) := [(2, false, 1), (3, false, 1), (4, true, 2), (5, false, 4), (6, true, 2), (7, false, 3), (8, true, 2), (9, true, 3), (10, true, 2), (11, false, 5), (12, true, 2), (13, false, 1), (14, true, 2), (15, true, 3), (16, true, 2), (17, false, 7), (18, true, 2), (19, false, 16), (20, true, 2), (21, true, 3), (22, true, 2), (23, false, 7), (24, true, 2), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 2), (29, false, 5), (30, true, 2), (31, false, 15), (32, true, 2), (33, true, 3), (34, true, 2), (35, true, 5), (36, true, 2), (37, false, 7), (38, true, 2), (39, true, 3), (40, true, 2), (41, false, 3), (42, true, 2), (43, false, 21), (44, true, 2), (45, true, 3), (46, true, 2), (47, false, 13), (48, true, 2), (49, true, 7), (50, true, 2), (51, true, 3)]

/-- Narrowest admissible `51`-tuple of diameter `252` (OEIS A008407 `D(51) = 252`). -/
def narrowTuple51 : Finset ℕ :=
  tupleOfSortedList narrowList51 (by decide)

theorem card_narrowTuple51 : narrowTuple51.card = 51 := rfl

theorem isAdmissibleTuple_narrowTuple51 : IsAdmissibleTuple narrowTuple51 :=
  isAdmissibleTuple_of_witness narrowList51 (by decide) witnessList51 (by decide)

theorem bounds_narrowTuple51 : ∀ h ∈ narrowTuple51, 0 ≤ h ∧ h ≤ 252 :=
  tuple_bounds_of_list_all (L := narrowList51) (by decide) (by decide)

theorem boundedPrimeGapAtMost_252_of_dhl51 (h : DHL 51 2) :
    BoundedPrimeGapAtMost 1 252 :=
  boundedPrimeGapAtMost_of_dhl (h₀ := 0) h card_narrowTuple51
    isAdmissibleTuple_narrowTuple51 (by simpa using bounds_narrowTuple51)

def narrowList50 : List ℕ := [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 176, 180, 182, 186, 188, 198, 200, 210, 212, 216, 230, 240, 242, 246]

private def witnessList50 : List (ℕ × Bool × ℕ) := [(2, false, 1), (3, false, 1), (4, true, 2), (5, false, 4), (6, true, 2), (7, false, 3), (8, true, 2), (9, true, 3), (10, true, 2), (11, false, 5), (12, true, 2), (13, false, 1), (14, true, 2), (15, true, 3), (16, true, 2), (17, false, 7), (18, true, 2), (19, false, 16), (20, true, 2), (21, true, 3), (22, true, 2), (23, false, 11), (24, true, 2), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 2), (29, false, 5), (30, true, 2), (31, false, 15), (32, true, 2), (33, true, 3), (34, true, 2), (35, true, 5), (36, true, 2), (37, false, 7), (38, true, 2), (39, true, 3), (40, true, 2), (41, false, 3), (42, true, 2), (43, false, 21), (44, true, 2), (45, true, 3), (46, true, 2), (47, false, 13), (48, true, 2), (49, true, 7), (50, true, 2)]

/-- Narrowest admissible `50`-tuple of diameter `246` (OEIS A008407 `D(50) = 246`). -/
def narrowTuple50 : Finset ℕ :=
  tupleOfSortedList narrowList50 (by decide)

theorem card_narrowTuple50 : narrowTuple50.card = 50 := rfl

theorem isAdmissibleTuple_narrowTuple50 : IsAdmissibleTuple narrowTuple50 :=
  isAdmissibleTuple_of_witness narrowList50 (by decide) witnessList50 (by decide)

theorem bounds_narrowTuple50 : ∀ h ∈ narrowTuple50, 0 ≤ h ∧ h ≤ 246 :=
  tuple_bounds_of_list_all (L := narrowList50) (by decide) (by decide)

theorem boundedPrimeGapAtMost_246_of_dhl50 (h : DHL 50 2) :
    BoundedPrimeGapAtMost 1 246 :=
  boundedPrimeGapAtMost_of_dhl (h₀ := 0) h card_narrowTuple50
    isAdmissibleTuple_narrowTuple50 (by simpa using bounds_narrowTuple50)

def narrowList49 : List ℕ := [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 176, 180, 182, 186, 188, 198, 200, 210, 212, 216, 230, 240, 242]

private def witnessList49 : List (ℕ × Bool × ℕ) := [(2, false, 1), (3, false, 1), (4, true, 2), (5, false, 4), (6, true, 2), (7, false, 3), (8, true, 2), (9, true, 3), (10, true, 2), (11, false, 5), (12, true, 2), (13, false, 1), (14, true, 2), (15, true, 3), (16, true, 2), (17, false, 7), (18, true, 2), (19, false, 16), (20, true, 2), (21, true, 3), (22, true, 2), (23, false, 11), (24, true, 2), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 2), (29, false, 5), (30, true, 2), (31, false, 15), (32, true, 2), (33, true, 3), (34, true, 2), (35, true, 5), (36, true, 2), (37, false, 7), (38, true, 2), (39, true, 3), (40, true, 2), (41, false, 3), (42, true, 2), (43, false, 21), (44, true, 2), (45, true, 3), (46, true, 2), (47, false, 13), (48, true, 2), (49, true, 7)]

/-- Narrowest admissible `49`-tuple of diameter `242` (OEIS A008407 `D(49) = 242`). -/
def narrowTuple49 : Finset ℕ :=
  tupleOfSortedList narrowList49 (by decide)

theorem card_narrowTuple49 : narrowTuple49.card = 49 := rfl

theorem isAdmissibleTuple_narrowTuple49 : IsAdmissibleTuple narrowTuple49 :=
  isAdmissibleTuple_of_witness narrowList49 (by decide) witnessList49 (by decide)

theorem bounds_narrowTuple49 : ∀ h ∈ narrowTuple49, 0 ≤ h ∧ h ≤ 242 :=
  tuple_bounds_of_list_all (L := narrowList49) (by decide) (by decide)

theorem boundedPrimeGapAtMost_242_of_dhl49 (h : DHL 49 2) :
    BoundedPrimeGapAtMost 1 242 :=
  boundedPrimeGapAtMost_of_dhl (h₀ := 0) h card_narrowTuple49
    isAdmissibleTuple_narrowTuple49 (by simpa using bounds_narrowTuple49)

def narrowList35 : List ℕ := [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158]

private def witnessList35 : List (ℕ × Bool × ℕ) := [(2, false, 1), (3, false, 1), (4, true, 2), (5, false, 4), (6, true, 2), (7, false, 3), (8, true, 2), (9, true, 3), (10, true, 2), (11, false, 5), (12, true, 2), (13, false, 1), (14, true, 2), (15, true, 3), (16, true, 2), (17, false, 7), (18, true, 2), (19, false, 9), (20, true, 2), (21, true, 3), (22, true, 2), (23, false, 11), (24, true, 2), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 2), (29, false, 5), (30, true, 2), (31, false, 7), (32, true, 2), (33, true, 3), (34, true, 2), (35, true, 5)]

/-- Narrowest admissible `35`-tuple of diameter `158` (OEIS A008407 `D(35) = 158`). -/
def narrowTuple35 : Finset ℕ :=
  tupleOfSortedList narrowList35 (by decide)

theorem card_narrowTuple35 : narrowTuple35.card = 35 := rfl

theorem isAdmissibleTuple_narrowTuple35 : IsAdmissibleTuple narrowTuple35 :=
  isAdmissibleTuple_of_witness narrowList35 (by decide) witnessList35 (by decide)

theorem bounds_narrowTuple35 : ∀ h ∈ narrowTuple35, 0 ≤ h ∧ h ≤ 158 :=
  tuple_bounds_of_list_all (L := narrowList35) (by decide) (by decide)

theorem boundedPrimeGapAtMost_158_of_dhl35 (h : DHL 35 2) :
    BoundedPrimeGapAtMost 1 158 :=
  boundedPrimeGapAtMost_of_dhl (h₀ := 0) h card_narrowTuple35
    isAdmissibleTuple_narrowTuple35 (by simpa using bounds_narrowTuple35)

def narrowList34 : List ℕ := [0, 2, 6, 12, 14, 20, 24, 30, 32, 42, 44, 54, 56, 62, 66, 72, 74, 80, 84, 90, 96, 102, 104, 110, 116, 122, 126, 132, 140, 144, 146, 150, 152, 156]

private def witnessList34 : List (ℕ × Bool × ℕ) := [(2, false, 1), (3, false, 1), (4, true, 2), (5, false, 3), (6, true, 2), (7, false, 1), (8, true, 2), (9, true, 3), (10, true, 2), (11, false, 4), (12, true, 2), (13, false, 8), (14, true, 2), (15, true, 3), (16, true, 2), (17, false, 1), (18, true, 2), (19, false, 3), (20, true, 2), (21, true, 3), (22, true, 2), (23, false, 13), (24, true, 2), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 2), (29, false, 18), (30, true, 2), (31, false, 5), (32, true, 2), (33, true, 3), (34, true, 2)]

/-- Narrowest admissible `34`-tuple of diameter `156` (OEIS A008407 `D(34) = 156`). -/
def narrowTuple34 : Finset ℕ :=
  tupleOfSortedList narrowList34 (by decide)

theorem card_narrowTuple34 : narrowTuple34.card = 34 := rfl

theorem isAdmissibleTuple_narrowTuple34 : IsAdmissibleTuple narrowTuple34 :=
  isAdmissibleTuple_of_witness narrowList34 (by decide) witnessList34 (by decide)

theorem bounds_narrowTuple34 : ∀ h ∈ narrowTuple34, 0 ≤ h ∧ h ≤ 156 :=
  tuple_bounds_of_list_all (L := narrowList34) (by decide) (by decide)

theorem boundedPrimeGapAtMost_156_of_dhl34 (h : DHL 34 2) :
    BoundedPrimeGapAtMost 1 156 :=
  boundedPrimeGapAtMost_of_dhl (h₀ := 0) h card_narrowTuple34
    isAdmissibleTuple_narrowTuple34 (by simpa using bounds_narrowTuple34)

end TruthMines.UnconditionalPrimeGaps
