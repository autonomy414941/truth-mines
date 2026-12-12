import TruthMines.GrimmConjecture.Defs

set_option autoImplicit false

namespace TruthMines.GrimmConjecture

/-!
# Structural & Algorithmic Barriers in Grimm's Conjecture

Formalizes three unconditional structural and algorithmic barriers for Grimm's Conjecture and
Erdős–Selfridge's distinct-prime-divisor function `g(n)`:

1. **Infinite Hall-Margin-Zero Composite-Run Barrier**
   (`infinitely_many_hall_margin_zero_composite_runs`):
   for every `t ≥ 1`, setting `a = 6 * t + 3`, the block `[2 ^ a - 1, 2 ^ a, 2 ^ a + 1]` (`k = 3`)
   is a genuine composite run (`7 ∣ (2 ^ a - 1)`, `2 ∣ 2 ^ a`, `3 ∣ (2 ^ a + 1)`) whose
   `(k - 1)`-smooth kernel contains the nonempty subset `T = {2 ^ a}` with **zero Hall surplus**
   (`(T.biUnion Nat.primeFactors).card = T.card = 1`; cf. Arevalo 2026, Proposition 5.2). Thus no
   strict Hall-expansion method (`|N(T)| ≥ |T| + 1` for all nonempty `T ⊆ smoothKernel n k`) can
   succeed uniformly across composite runs.
2. **Sequential Greedy Prime-Assignment Deadlock Barrier**
   (`greedy_largest_and_smallest_prime_deadlocks_on_composite_runs`):
   formalizes sequential left-to-right prime assignment with certified minimum-unused-prime and
   maximum-unused-prime step specifications, and proves that **largest-prime-first** deadlocks on
   the composite run `[24, 25, 26, 27]` (`27 = 3 ^ 3` after `24` consumes `3`) while
   **smallest-prime-first** deadlocks on the composite run `[90, 91, 92, 93, 94, 95, 96]`
   (`96 = 2 ^ 5 * 3` after `90` and `93` consume `2` and `3`), even though both composite runs
   satisfy `HasDistinctPrimeDivisors`.
3. **Laishram–Murty Unconditional Dyadic Grimm-Function Barrier (`g(2 ^ m) < 2 ^ m` for `m ≥ 3`)**
   (`not_hasDistinctPrimeDivisors_dyadic_block`, sharp at `m = 2` via
   `hasDistinctPrimeDivisors_dyadic_two`):
   for every `m ≥ 3`, `[2 ^ m + 1, 2 ^ (m + 1)]` (`n = 2 ^ m + 1`, `k = 2 ^ m`) fails
   `HasDistinctPrimeDivisors` (Laishram and Murty, *Michigan Math. J.* **61**:151–160, 2012,
   Theorem 1.1), proved uniformly for all `m ≥ 5` by pitting the `2 ^ (m - 2)` multiples of `4`
   in `[2 ^ m + 1, 2 ^ (m + 1)]` against the `≤ 2 ^ (m - 2) - 1` primes `≤ 2 ^ (m - 1)` obtained
   after excluding `{1, 9}` from the `2 ^ (m - 2)` odd integers below `2 ^ (m - 1)`.
-/

/-! ## Part 1: Infinite Family of Hall-Margin-Zero Composite Runs -/

/-- Exponent `a(t) = 6 * t + 3` generating the Hall-margin-zero composite family
`[2 ^ a(t) - 1, 2 ^ a(t) + 1]`. -/
def hallMarginZeroExponent (t : ℕ) : ℕ :=
  6 * t + 3

theorem pow_hallMarginZeroExponent_mod_seven :
    ∀ t : ℕ, (2 ^ hallMarginZeroExponent t) % 7 = 1
  | 0 => by decide
  | t + 1 => by
      have hexp : hallMarginZeroExponent (t + 1) = hallMarginZeroExponent t + 6 := by
        unfold hallMarginZeroExponent
        omega
      rw [hexp, pow_add, Nat.mul_mod, pow_hallMarginZeroExponent_mod_seven t]
      decide

theorem pow_hallMarginZeroExponent_mod_three :
    ∀ t : ℕ, (2 ^ hallMarginZeroExponent t) % 3 = 2
  | 0 => by decide
  | t + 1 => by
      have hexp : hallMarginZeroExponent (t + 1) = hallMarginZeroExponent t + 6 := by
        unfold hallMarginZeroExponent
        omega
      rw [hexp, pow_add, Nat.mul_mod, pow_hallMarginZeroExponent_mod_three t]
      decide

theorem two_pow_hallMarginZeroExponent_ge {t : ℕ} (ht : 1 ≤ t) :
    512 ≤ 2 ^ hallMarginZeroExponent t := by
  have hexp : 9 ≤ hallMarginZeroExponent t := by
    unfold hallMarginZeroExponent
    omega
  calc
    512 = 2 ^ 9 := by decide
    _ ≤ 2 ^ hallMarginZeroExponent t := Nat.pow_le_pow_right (by decide) hexp

theorem isComposite_pred_two_pow_hallMarginZeroExponent {t : ℕ} (ht : 1 ≤ t) :
    IsComposite (2 ^ hallMarginZeroExponent t - 1) := by
  have hge := two_pow_hallMarginZeroExponent_ge ht
  have hmod := pow_hallMarginZeroExponent_mod_seven t
  have hdvd : 7 ∣ (2 ^ hallMarginZeroExponent t - 1) :=
    Nat.dvd_of_mod_eq_zero (by omega)
  refine ⟨by omega, fun hprime => ?_⟩
  rcases (Nat.dvd_prime hprime).mp hdvd with h1 | heq <;> omega

theorem isComposite_two_pow_hallMarginZeroExponent {t : ℕ} (ht : 1 ≤ t) :
    IsComposite (2 ^ hallMarginZeroExponent t) := by
  have hge := two_pow_hallMarginZeroExponent_ge ht
  have hdvd : 2 ∣ 2 ^ hallMarginZeroExponent t := by
    unfold hallMarginZeroExponent
    exact dvd_pow_self 2 (by omega)
  refine ⟨by omega, fun hprime => ?_⟩
  rcases (Nat.dvd_prime hprime).mp hdvd with h1 | heq <;> omega

theorem isComposite_succ_two_pow_hallMarginZeroExponent {t : ℕ} (ht : 1 ≤ t) :
    IsComposite (2 ^ hallMarginZeroExponent t + 1) := by
  have hge := two_pow_hallMarginZeroExponent_ge ht
  have hmod := pow_hallMarginZeroExponent_mod_three t
  have hdvd : 3 ∣ (2 ^ hallMarginZeroExponent t + 1) :=
    Nat.dvd_of_mod_eq_zero (by omega)
  refine ⟨by omega, fun hprime => ?_⟩
  rcases (Nat.dvd_prime hprime).mp hdvd with h1 | heq <;> omega

/-- For every `t ≥ 1`, `[2 ^ (6 * t + 3) - 1, 2 ^ (6 * t + 3) + 1]` is a composite block of
length `3`. -/
theorem isCompositeBlock_hallMarginZero_triple {t : ℕ} (ht : 1 ≤ t) :
    IsCompositeBlock (2 ^ hallMarginZeroExponent t - 1) 3 := by
  have hge := two_pow_hallMarginZeroExponent_ge ht
  intro x hx
  rw [Finset.mem_Ico] at hx
  have hcases :
      x = 2 ^ hallMarginZeroExponent t - 1 ∨
      x = 2 ^ hallMarginZeroExponent t ∨
      x = 2 ^ hallMarginZeroExponent t + 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact isComposite_pred_two_pow_hallMarginZeroExponent ht
  · exact isComposite_two_pow_hallMarginZeroExponent ht
  · exact isComposite_succ_two_pow_hallMarginZeroExponent ht

theorem primeFactors_two_pow_eq_singleton {a : ℕ} (ha : 1 ≤ a) :
    (2 ^ a).primeFactors = {2} := by
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    exact (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
  · rintro rfl
    have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    exact ⟨Nat.prime_two, dvd_pow_self 2 (by omega), by omega⟩

theorem hallMarginZero_singleton_subset_smoothKernel {t : ℕ} (ht : 1 ≤ t) :
    ({2 ^ hallMarginZeroExponent t} : Finset ℕ) ⊆
      smoothKernel (2 ^ hallMarginZeroExponent t - 1) 3 := by
  have hge := two_pow_hallMarginZeroExponent_ge ht
  intro x hx
  rw [Finset.mem_singleton.mp hx, mem_smoothKernel]
  refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have ha : 1 ≤ hallMarginZeroExponent t := by unfold hallMarginZeroExponent; omega
  rw [primeFactors_two_pow_eq_singleton ha]
  intro p hp
  rw [Finset.mem_singleton.mp hp]
  decide

/-- **Infinite Hall-Margin-Zero Composite-Run Barrier**:
There exists a strictly increasing sequence `t ↦ n(t)` (`t ≥ 1`) of starting points of length-`3`
composite blocks `[n(t), n(t) + 2]` such that every block satisfies `HasDistinctPrimeDivisors`,
yet contains a nonempty `(k - 1)`-smooth subset `T ⊆ smoothKernel (n(t)) 3` with **zero Hall
surplus** (`(T.biUnion Nat.primeFactors).card = T.card`). -/
theorem infinitely_many_hall_margin_zero_composite_runs :
    ∃ startSeq : ℕ → ℕ,
      (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ < t₂ → startSeq t₁ < startSeq t₂) ∧
      ∀ t : ℕ, 1 ≤ t →
        IsCompositeBlock (startSeq t) 3 ∧
        HasDistinctPrimeDivisors (startSeq t) 3 ∧
        ∃ T : Finset ℕ,
          T.Nonempty ∧
          T ⊆ smoothKernel (startSeq t) 3 ∧
          (T.biUnion Nat.primeFactors).card = T.card := by
  refine ⟨fun t => 2 ^ hallMarginZeroExponent t - 1, ?_, ?_⟩
  · intro t₁ t₂ ht₁ hlt
    have hexp_lt : hallMarginZeroExponent t₁ < hallMarginZeroExponent t₂ := by
      unfold hallMarginZeroExponent
      omega
    have hpow_lt : 2 ^ hallMarginZeroExponent t₁ < 2 ^ hallMarginZeroExponent t₂ :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hexp_lt
    have hge1 := two_pow_hallMarginZeroExponent_ge ht₁
    dsimp
    omega
  · intro t ht
    have hcomp := isCompositeBlock_hallMarginZero_triple ht
    refine ⟨hcomp, grimm_of_length_le_three (by decide) hcomp,
      {2 ^ hallMarginZeroExponent t}, Finset.singleton_nonempty _,
      hallMarginZero_singleton_subset_smoothKernel ht, ?_⟩
    have ha : 1 ≤ hallMarginZeroExponent t := by unfold hallMarginZeroExponent; omega
    simp [primeFactors_two_pow_eq_singleton ha]

/-! ## Part 2: Sequential Greedy Prime-Assignment Deadlocks -/

/-- Structurally recursive trial-division helper (`∀ q ∈ [d, d + rem), ¬ (q ∣ p)`). -/
private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, d => !(p % d == 0) && noDivFrom p rem (d + 1)

/-- Structurally recursive primality predicate (zero `WellFounded.fix`, kernel-reducible by `rfl`). -/
def isPrimeBool : ℕ → Bool
  | 0 => false
  | 1 => false
  | p + 2 => noDivFrom (p + 2) p 2

private theorem noDivFrom_eq_true_iff (p : ℕ) :
    ∀ (rem d : ℕ), noDivFrom p rem d = true ↔ ∀ q : ℕ, d ≤ q → q < d + rem → ¬ (q ∣ p)
  | 0, _ => by
      simp only [noDivFrom, true_iff]
      intro q hlo hhi
      omega
  | rem + 1, d => by
      simp only [noDivFrom, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
        noDivFrom_eq_true_iff p rem (d + 1)]
      constructor
      · rintro ⟨hnd, hrest⟩ q hlo hhi hdvd
        by_cases hqd : q = d
        · subst hqd
          exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
        · exact hrest q (by omega) (by omega) hdvd
      · intro hall
        refine ⟨fun hmod => hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hmod), ?_⟩
        intro q hlo hhi
        exact hall q (by omega) (by omega)

theorem isPrimeBool_eq_true_iff : ∀ p : ℕ, isPrimeBool p = true ↔ p.Prime
  | 0 => by decide
  | 1 => by decide
  | p + 2 => by
      simp only [isPrimeBool, noDivFrom_eq_true_iff]
      constructor
      · intro hnodiv
        by_contra hnp
        have hmf_p : (p + 2).minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_d : (p + 2).minFac ∣ (p + 2) := Nat.minFac_dvd (p + 2)
        have hmf_lt : (p + 2).minFac < p + 2 :=
          lt_of_le_of_ne (Nat.le_of_dvd (by omega) hmf_d) (fun heq => hnp (heq ▸ hmf_p))
        exact hnodiv (p + 2).minFac hmf_p.two_le (by omega) hmf_d
      · intro hp q hq2 hqp hqd
        rcases (Nat.dvd_prime hp).mp hqd with h1 | heq <;> omega

/-- Structurally recursive upward scan returning the smallest unused prime divisor of `x` in
`[cand, cand + fuel)`. -/
def scanSmallestUnusedPrime (used : List ℕ) (x : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, cand =>
      if decide (isPrimeBool cand = true ∧ x % cand = 0 ∧ cand ∉ used) then some cand
      else scanSmallestUnusedPrime used x fuel (cand + 1)

/-- Structurally recursive downward scan returning the largest unused prime divisor of `x` in
`[1, top]`. -/
def scanLargestUnusedPrime (used : List ℕ) (x : ℕ) : ℕ → Option ℕ
  | 0 => none
  | cand + 1 =>
      if decide (isPrimeBool (cand + 1) = true ∧ x % (cand + 1) = 0 ∧ (cand + 1) ∉ used) then
        some (cand + 1)
      else
        scanLargestUnusedPrime used x cand

/-- Certified smallest-unused-prime step selector on `x`. -/
def greedySmallestStep (used : List ℕ) (x : ℕ) : Option ℕ :=
  scanSmallestUnusedPrime used x (x + 1) 0

/-- Certified largest-unused-prime step selector on `x`. -/
def greedyLargestStep (used : List ℕ) (x : ℕ) : Option ℕ :=
  scanLargestUnusedPrime used x x

theorem scanSmallestUnusedPrime_eq_some_spec (used : List ℕ) (x : ℕ) :
    ∀ (fuel cand p : ℕ),
      scanSmallestUnusedPrime used x fuel cand = some p →
        cand ≤ p ∧ p.Prime ∧ p ∣ x ∧ p ∉ used ∧
        ∀ q : ℕ, cand ≤ q → q < p → ¬ (q.Prime ∧ q ∣ x ∧ q ∉ used)
  | 0, _, _, h => by simp [scanSmallestUnusedPrime] at h
  | fuel + 1, cand, p, h => by
      unfold scanSmallestUnusedPrime at h
      split_ifs at h with hok
      · injection h with hpeq
        subst hpeq
        have hdec := of_decide_eq_true hok
        exact ⟨le_rfl, (isPrimeBool_eq_true_iff _).mp hdec.1,
          Nat.dvd_of_mod_eq_zero hdec.2.1, hdec.2.2, fun q hlo hhi _ => by omega⟩
      · obtain ⟨hle, hp, hdvd, hnu, hmin⟩ :=
          scanSmallestUnusedPrime_eq_some_spec used x fuel (cand + 1) p h
        refine ⟨by omega, hp, hdvd, hnu, fun q hlo hhi hq => ?_⟩
        by_cases hqc : q = cand
        · subst hqc
          exact hok (decide_eq_true
            ⟨(isPrimeBool_eq_true_iff _).mpr hq.1, Nat.mod_eq_zero_of_dvd hq.2.1, hq.2.2⟩)
        · exact hmin q (by omega) hhi hq

/-- Whenever `greedySmallestStep used x = some p`, `p` is the unique minimum prime divisor of `x`
outside `used`. -/
theorem greedySmallestStep_picks_minimum {used : List ℕ} {x p : ℕ}
    (h : greedySmallestStep used x = some p) :
    p.Prime ∧ p ∣ x ∧ p ∉ used ∧
      ∀ q : ℕ, q.Prime → q ∣ x → q ∉ used → p ≤ q := by
  obtain ⟨_, hp, hdvd, hnu, hmin⟩ :=
    scanSmallestUnusedPrime_eq_some_spec used x (x + 1) 0 p h
  refine ⟨hp, hdvd, hnu, fun q hqp hqd hqu => ?_⟩
  by_contra hlt
  exact hmin q (Nat.zero_le q) (by omega) ⟨hqp, hqd, hqu⟩

theorem scanLargestUnusedPrime_eq_some_spec (used : List ℕ) (x : ℕ) :
    ∀ (top p : ℕ),
      scanLargestUnusedPrime used x top = some p →
        p ≤ top ∧ p.Prime ∧ p ∣ x ∧ p ∉ used ∧
        ∀ q : ℕ, p < q → q ≤ top → ¬ (q.Prime ∧ q ∣ x ∧ q ∉ used)
  | 0, _, h => by simp [scanLargestUnusedPrime] at h
  | cand + 1, p, h => by
      unfold scanLargestUnusedPrime at h
      split_ifs at h with hok
      · injection h with hpeq
        subst hpeq
        have hdec := of_decide_eq_true hok
        exact ⟨le_rfl, (isPrimeBool_eq_true_iff _).mp hdec.1,
          Nat.dvd_of_mod_eq_zero hdec.2.1, hdec.2.2, fun q hlo hhi _ => by omega⟩
      · obtain ⟨hle, hp, hdvd, hnu, hmax⟩ :=
          scanLargestUnusedPrime_eq_some_spec used x cand p h
        refine ⟨by omega, hp, hdvd, hnu, fun q hlo hhi hq => ?_⟩
        by_cases hqc : q = cand + 1
        · subst hqc
          exact hok (decide_eq_true
            ⟨(isPrimeBool_eq_true_iff _).mpr hq.1, Nat.mod_eq_zero_of_dvd hq.2.1, hq.2.2⟩)
        · exact hmax q hlo (by omega) hq

/-- Whenever `greedyLargestStep used x = some p` (`1 ≤ x`), `p` is the unique maximum prime
divisor of `x` outside `used`. -/
theorem greedyLargestStep_picks_maximum {used : List ℕ} {x p : ℕ} (hx : 1 ≤ x)
    (h : greedyLargestStep used x = some p) :
    p.Prime ∧ p ∣ x ∧ p ∉ used ∧
      ∀ q : ℕ, q.Prime → q ∣ x → q ∉ used → q ≤ p := by
  obtain ⟨_, hp, hdvd, hnu, hmax⟩ :=
    scanLargestUnusedPrime_eq_some_spec used x x p h
  refine ⟨hp, hdvd, hnu, fun q hqp hqd hqu => ?_⟩
  have hqx : q ≤ x := Nat.le_of_dvd (by omega) hqd
  by_contra hlt
  exact hmax q (by omega) hqx ⟨hqp, hqd, hqu⟩

/-- Left-to-right sequential greedy runner over `[n, n + rem)` accumulating assigned primes. -/
def greedyRunAux (step : List ℕ → ℕ → Option ℕ) (n : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, used => some used.reverse
  | rem + 1, used =>
      match step used n with
      | none => none
      | some p => greedyRunAux step (n + 1) rem (p :: used)

/-- Left-to-right smallest-prime-first greedy assignment on `[n, n + k - 1]`. -/
def greedySmallestRun (n k : ℕ) : Option (List ℕ) :=
  greedyRunAux greedySmallestStep n k []

/-- Left-to-right largest-prime-first greedy assignment on `[n, n + k - 1]`. -/
def greedyLargestRun (n k : ℕ) : Option (List ℕ) :=
  greedyRunAux greedyLargestStep n k []

/-- Kernel-decidable certificate for `HasDistinctPrimeDivisors n k` from an explicit list of `k`
primes. -/
def validPrimeWitnessList (n k : ℕ) (ps : List ℕ) : Bool :=
  decide (ps.length = k ∧
    (∀ i : Fin ps.length, isPrimeBool (ps.get i) = true ∧ (n + i.1) % (ps.get i) = 0) ∧
    (∀ i j : Fin ps.length, ps.get i = ps.get j → i = j))

theorem hasDistinctPrimeDivisors_of_validPrimeWitnessList {n k : ℕ} {ps : List ℕ}
    (h : validPrimeWitnessList n k ps = true) : HasDistinctPrimeDivisors n k := by
  unfold validPrimeWitnessList at h
  rcases of_decide_eq_true h with ⟨hlen, hall, hinj⟩
  subst hlen
  rw [hasDistinctPrimeDivisors_iff_fin]
  refine ⟨ps.get, fun i => ?_, hinj⟩
  exact ⟨(isPrimeBool_eq_true_iff _).mp (hall i).1, Nat.dvd_of_mod_eq_zero (hall i).2⟩

/-- **Sequential Greedy Prime-Assignment Deadlock Barrier**:
Both natural left-to-right greedy heuristics deadlock on genuine composite blocks where Grimm's
Conjecture holds:
* **Largest-prime-first** deadlocks (`greedyLargestRun 24 4 = none`) on the composite block
  `[24, 25, 26, 27]` (`24 → 3, 25 → 5, 26 → 13`, leaving `27 = 3 ^ 3` with no unused prime
  divisor), while `HasDistinctPrimeDivisors 24 4` and `greedySmallestRun 24 4 = some [2, 5, 13, 3]`
  both succeed.
* **Smallest-prime-first** deadlocks (`greedySmallestRun 90 7 = none`) on the composite block
  `[90, 91, 92, 93, 94, 95, 96]` (`90 → 2, 91 → 7, 92 → 23, 93 → 3, 94 → 47, 95 → 5`, leaving
  `96 = 2 ^ 5 * 3` with no unused prime divisor), while `HasDistinctPrimeDivisors 90 7` and
  `greedyLargestRun 90 7 = some [5, 13, 23, 31, 47, 19, 3]` both succeed. -/
theorem greedy_largest_and_smallest_prime_deadlocks_on_composite_runs :
    (IsCompositeBlock 24 4 ∧ HasDistinctPrimeDivisors 24 4 ∧
      greedyLargestRun 24 4 = none ∧ greedySmallestRun 24 4 = some [2, 5, 13, 3]) ∧
    (IsCompositeBlock 90 7 ∧ HasDistinctPrimeDivisors 90 7 ∧
      greedySmallestRun 90 7 = none ∧
      greedyLargestRun 90 7 = some [5, 13, 23, 31, 47, 19, 3]) := by
  refine ⟨⟨by decide, ?_, rfl, rfl⟩, ⟨by decide, ?_, rfl, rfl⟩⟩
  · exact hasDistinctPrimeDivisors_of_validPrimeWitnessList (ps := [2, 5, 13, 3]) rfl
  · exact hasDistinctPrimeDivisors_of_validPrimeWitnessList
      (ps := [3, 7, 23, 31, 47, 5, 2]) rfl

/-! ## Part 3: Laishram–Murty Unconditional Dyadic Grimm-Function Barrier (`g(2 ^ m) < 2 ^ m`) -/

/-- Any subset `T ⊆ [n, n + k - 1]` (`n ≥ 1`) of a block admitting pairwise distinct prime divisors
satisfies `T.card ≤ (T.biUnion Nat.primeFactors).card`. -/
theorem subset_card_le_biUnion_of_hasDistinctPrimeDivisors {n k : ℕ} (hn : 1 ≤ n)
    (h : HasDistinctPrimeDivisors n k) {T : Finset ℕ} (hT : T ⊆ Finset.Ico n (n + k)) :
    T.card ≤ (T.biUnion Nat.primeFactors).card := by
  rcases h with ⟨f, hf, hinj⟩
  let g : { x // x ∈ T } → ℕ := fun x => f ⟨x.1, hT x.2⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    have heq := hinj hxy
    exact Subtype.ext (Subtype.mk.inj heq)
  have hsub : Finset.univ.image g ⊆ T.biUnion Nat.primeFactors := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    have hx_ico := Finset.mem_Ico.mp (hT x.2)
    exact Finset.mem_biUnion.mpr
      ⟨x.1, x.2, Nat.mem_primeFactors.mpr ⟨(hf ⟨x.1, hT x.2⟩).1, (hf ⟨x.1, hT x.2⟩).2, by omega⟩⟩
  calc
    T.card = (Finset.univ : Finset { x // x ∈ T }).card := by simp
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
    _ ≤ (T.biUnion Nat.primeFactors).card := Finset.card_le_card hsub

theorem not_hasDistinctPrimeDivisors_dyadic_three :
    ¬ HasDistinctPrimeDivisors (2 ^ 3 + 1) (2 ^ 3) := by
  intro h
  let T : Finset ℕ := {9, 12, 16}
  have hT_sub : T ⊆ Finset.Ico (2 ^ 3 + 1) ((2 ^ 3 + 1) + 2 ^ 3) := by decide
  have hle := subset_card_le_biUnion_of_hasDistinctPrimeDivisors (by decide) h hT_sub
  have hP_sub : T.biUnion Nat.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x, hx, hpx⟩
    have hpp := Nat.prime_of_mem_primeFactors hpx
    have hpd := Nat.dvd_of_mem_primeFactors hpx
    have hple : p ≤ 16 := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact le_trans (Nat.le_of_dvd (by decide) hpd) (by decide)
    have hcheck :
        ∀ q ∈ Finset.Icc 2 16, ∀ y ∈ ({9, 12, 16} : Finset ℕ),
          q.Prime → q ∣ y → q ∈ ({2, 3} : Finset ℕ) := by decide
    exact hcheck p (Finset.mem_Icc.mpr ⟨hpp.two_le, hple⟩) x hx hpp hpd
  have hcard_T : T.card = 3 := by decide
  have hcard_P : (T.biUnion Nat.primeFactors).card ≤ 2 :=
    le_trans (Finset.card_le_card hP_sub) (by decide)
  omega

theorem not_hasDistinctPrimeDivisors_dyadic_four :
    ¬ HasDistinctPrimeDivisors (2 ^ 4 + 1) (2 ^ 4) := by
  intro h
  let T : Finset ℕ := {18, 24, 27, 32}
  have hT_sub : T ⊆ Finset.Ico (2 ^ 4 + 1) ((2 ^ 4 + 1) + 2 ^ 4) := by decide
  have hle := subset_card_le_biUnion_of_hasDistinctPrimeDivisors (by decide) h hT_sub
  have hP_sub : T.biUnion Nat.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x, hx, hpx⟩
    have hpp := Nat.prime_of_mem_primeFactors hpx
    have hpd := Nat.dvd_of_mem_primeFactors hpx
    have hple : p ≤ 32 := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact le_trans (Nat.le_of_dvd (by decide) hpd) (by decide)
    have hcheck :
        ∀ q ∈ Finset.Icc 2 32, ∀ y ∈ ({18, 24, 27, 32} : Finset ℕ),
          q.Prime → q ∣ y → q ∈ ({2, 3} : Finset ℕ) := by decide
    exact hcheck p (Finset.mem_Icc.mpr ⟨hpp.two_le, hple⟩) x hx hpp hpd
  have hcard_T : T.card = 4 := by decide
  have hcard_P : (T.biUnion Nat.primeFactors).card ≤ 2 :=
    le_trans (Finset.card_le_card hP_sub) (by decide)
  omega

theorem not_hasDistinctPrimeDivisors_dyadic_ge_five {m : ℕ} (hm : 5 ≤ m) :
    ¬ HasDistinctPrimeDivisors (2 ^ m + 1) (2 ^ m) := by
  intro h
  set q := 2 ^ (m - 2)
  have hq8 : 8 ≤ q := by
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2m_eq : 2 ^ m = 4 * q := by
    have hm_eq : m = (m - 2) + 2 := by omega
    conv_lhs => rw [hm_eq]
    rw [pow_add]
    dsimp [q]
    ring
  let T : Finset ℕ := (Finset.Icc (q + 1) (2 * q)).image (fun j => 4 * j)
  have hmul4_inj : Function.Injective (fun j : ℕ => 4 * j) := by
    intro a b hab
    dsimp at hab
    omega
  have hT_card : T.card = q := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ hmul4_inj, Nat.card_Icc]
    omega
  have hT_sub : T ⊆ Finset.Ico (2 ^ m + 1) ((2 ^ m + 1) + 2 ^ m) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico, h2m_eq]
    omega
  let O : Finset ℕ := (Finset.range q).image (fun i => 2 * i + 1)
  have hodd_inj : Function.Injective (fun i : ℕ => 2 * i + 1) := by
    intro a b hab
    dsimp at hab
    omega
  have hO_card : O.card = q := by
    dsimp [O]
    rw [Finset.card_image_of_injective _ hodd_inj, Finset.card_range]
  have h19_sub : ({1, 9} : Finset ℕ) ⊆ O := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by ring⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_range.mpr (by omega), by ring⟩
  let U : Finset ℕ := insert 2 (O \ {1, 9})
  have hU_card : U.card ≤ q - 1 := by
    have hpart : (O \ {1, 9}) ∪ {1, 9} = O := Finset.sdiff_union_of_subset h19_sub
    have hdisj : Disjoint (O \ {1, 9}) {1, 9} := Finset.sdiff_disjoint
    have hcard_union : ((O \ {1, 9}) ∪ {1, 9}).card = (O \ {1, 9}).card + ({1, 9} : Finset ℕ).card :=
      Finset.card_union_of_disjoint hdisj
    rw [hpart, hO_card] at hcard_union
    have hc19 : ({1, 9} : Finset ℕ).card = 2 := by decide
    have hcard_sdiff : (O \ {1, 9}).card = q - 2 := by omega
    have hins : U.card ≤ (O \ {1, 9}).card + 1 := Finset.card_insert_le 2 (O \ {1, 9})
    omega
  have hP_sub : T.biUnion Nat.primeFactors ⊆ U := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x, hxT, hpx⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpx
    have hpd : p ∣ x := Nat.dvd_of_mem_primeFactors hpx
    rcases Finset.mem_image.mp hxT with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    by_cases hp2 : p = 2
    · subst hp2
      exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      have h4j : 4 * j = 2 * (2 * j) := by ring
      rw [h4j] at hpd
      have hp_dvd_j : p ∣ j := by
        rcases hpp.dvd_mul.mp hpd with hd2 | hd2j
        · exfalso
          exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hpp.ne_one)
        · rcases hpp.dvd_mul.mp hd2j with hd2 | hdj
          · exfalso
            exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hpp.ne_one)
          · exact hdj
      have hp_le : p ≤ 2 * q := le_trans (Nat.le_of_dvd (by omega) hp_dvd_j) hj.2
      have hp_odd : p % 2 = 1 := by
        rcases hpp.eq_two_or_odd with rfl | hodd
        · exact False.elim (hp2 rfl)
        · exact hodd
      have hp_in_O : p ∈ O := by
        refine Finset.mem_image.mpr ⟨p / 2, Finset.mem_range.mpr (by omega), ?_⟩
        omega
      refine Finset.mem_sdiff.mpr ⟨hp_in_O, ?_⟩
      intro hp19
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp19
      rcases hp19 with rfl | rfl
      · exact absurd hpp (by decide)
      · exact absurd hpp (by decide)
  have hhall := subset_card_le_biUnion_of_hasDistinctPrimeDivisors (by omega) h hT_sub
  have hP_card : (T.biUnion Nat.primeFactors).card ≤ U.card := Finset.card_le_card hP_sub
  omega

/-- **Laishram–Murty Unconditional Dyadic Grimm-Function Barrier (`g(2 ^ m) < 2 ^ m`)**:
For every `m ≥ 3`, the dyadic interval `[2 ^ m + 1, 2 ^ (m + 1)]` (`n = 2 ^ m + 1`, `k = 2 ^ m`)
does **not** admit pairwise distinct prime divisors (Laishram and Murty, *Michigan Math. J.*
**61**:151–160, 2012, Theorem 1.1). Thus Grimm's property necessarily fails at length `k = n - 1`
along every dyadic scale `2 ^ m` (`m ≥ 3`) once the compositeness hypothesis is dropped. -/
theorem not_hasDistinctPrimeDivisors_dyadic_block {m : ℕ} (hm : 3 ≤ m) :
    ¬ HasDistinctPrimeDivisors (2 ^ m + 1) (2 ^ m) := by
  by_cases hm5 : 5 ≤ m
  · exact not_hasDistinctPrimeDivisors_dyadic_ge_five hm5
  · interval_cases m
    · exact not_hasDistinctPrimeDivisors_dyadic_three
    · exact not_hasDistinctPrimeDivisors_dyadic_four

/-- **Sharpness of `m ≥ 3` in the Laishram–Murty Dyadic Barrier (`m = 2`)**:
At `m = 2`, the dyadic block `[5, 6, 7, 8]` (`n = 5`, `k = 4`) *does* admit pairwise distinct
prime divisors (`5 ∣ 5`, `3 ∣ 6`, `7 ∣ 7`, `2 ∣ 8`). -/
theorem hasDistinctPrimeDivisors_dyadic_two :
    HasDistinctPrimeDivisors (2 ^ 2 + 1) (2 ^ 2) :=
  hasDistinctPrimeDivisors_of_validPrimeWitnessList (ps := [5, 3, 7, 2]) rfl

end TruthMines.GrimmConjecture
