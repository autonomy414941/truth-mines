import TruthMines.Frontier
import TruthMines.RieselNumberProblem.PrimeGridRieselCandidateBarriers

/-!
# Named Questions and Frontier for the Riesel Number Problem

A positive odd integer `k` is a **Riesel number** (Hans Riesel, *Nordisk Mat. Tidskr.* 4:20–21,
1956; OEIS A101036) if `k * 2^n - 1` is composite for every integer `n ≥ 1`. Riesel discovered the
6-prime periodic covering set `{3, 5, 7, 13, 17, 241}` of period `24` for `k = 509203`, and the
Riesel Problem conjectures that `509203` is the smallest Riesel number. Currently, fewer than
50 odd candidates `k < 509203` remain open in PrimeGrid (including `23669`, `31859`, `81041`,
`121889`, and `129007`).
-/

set_option autoImplicit false

namespace TruthMines.RieselNumberProblem

open TruthMines.SierpinskiSelfridgeCoverings

/-! ## Settled questions -/

/-- **Unconditional Six-Prime Minimum Covering Cardinality Barrier and Sharpness**:
Every Riesel (and every Sierpiński) prime covering set `S` for any odd integer `k ≥ 1` has
cardinality at least `6`, and this bound is sharp for Riesel's `k = 509203` via the 6-prime
covering set `{3, 5, 7, 13, 17, 241}`. -/
@[open_question, search_keys "Riesel number" "minimum covering set" "6 primes" "509203" "OEIS A101036"]
def RieselMinimumCoveringCardinalityBarrier : Prop :=
  (∀ (k : ℕ) (S : Finset ℕ), 1 ≤ k → IsRieselPrimeCoveringSet k S → 6 ≤ S.card) ∧
  (∀ (k : ℕ) (S : Finset ℕ), IsPrimeCoveringSet k S → 6 ≤ S.card) ∧
  (IsRieselPrimeCoveringSet 509203 ({3, 5, 7, 13, 17, 241} : Finset ℕ) ∧
    ({3, 5, 7, 13, 17, 241} : Finset ℕ).card = 6)

/-- Proof of `RieselMinimumCoveringCardinalityBarrier`. -/
theorem rieselMinimumCoveringCardinalityBarrier_proved :
    RieselMinimumCoveringCardinalityBarrier :=
  ⟨fun _ _ hk h => six_le_card_of_isRieselPrimeCoveringSet hk h,
   fun _ _ h => six_le_card_of_isPrimeCoveringSet h,
   card_six_riesel_covering_landmark⟩

/-- **Exact Odd-Square Progression Riesel Family with Roots Divisible by `15` and Sequence Terms Coprime to `15`**:
Infinitely many odd squares `k = m^2` (specifically `m = oddSqRieselBaseRoot + t * oddSqRieselRootStep`,
where `15` divides every root `m` and odd exponents are covered with period `720`) are Riesel
numbers whose sequence terms `m^2 * 2^n - 1` are all coprime to `15` (never admitting `3` or `5`
as prime factors). -/
@[open_question, search_keys "Riesel number" "odd square" "covering set" "avoiding 3 and 5"]
def OddSquareProgressionRieselFamily : Prop :=
  ∀ t : ℕ,
    let m := oddSqRieselBaseRoot + t * oddSqRieselRootStep
    15 ∣ m ∧ IsRieselNumber (m ^ 2) ∧
      ∀ n : ℕ, Nat.Coprime (m ^ 2 * 2 ^ n - 1) 15 ∧
        ¬ 3 ∣ m ^ 2 * 2 ^ n - 1 ∧ ¬ 5 ∣ m ^ 2 * 2 ^ n - 1

/-- Proof of `OddSquareProgressionRieselFamily`. -/
theorem oddSquareProgressionRieselFamily_proved : OddSquareProgressionRieselFamily :=
  fun t => isRieselNumber_odd_sq_progression t

/-- **Quantitative High-Order Prime-Covering Barriers on Open PrimeGrid Riesel Candidates**:
Any Riesel prime covering set `S` for the open PrimeGrid candidates `k ∈ {23669, 31859, 81041,
121889, 129007}` requires astronomically many high-order primes (`P^2 ∣ multOrderTwo r` or
`P^3 ∣ multOrderTwo r`), ruling out all small-period covering systems. -/
@[open_question, search_keys "Riesel number" "PrimeGrid Riesel candidates" "23669" "31859" "81041" "121889" "129007"]
def PrimeGridRieselCandidatesOrderBarrier : Prop :=
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 23669 S →
    8051910836802838693919063 ≤
      (S.filter (fun r => r ≠ 2 ∧ 7365083296027 ^ 2 ∣ multOrderTwo r)).card) ∧
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 31859 S →
    64778 ≤ (S.filter (fun r => r ≠ 2 ∧ 661 ^ 2 ∣ multOrderTwo r)).card) ∧
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 81041 S →
    7293177618656599084266 ≤
      (S.filter (fun r => r ≠ 2 ∧ 33513911 ^ 3 ∣ multOrderTwo r)).card) ∧
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 121889 S →
    1493633013314520208287467705232 ≤
      (S.filter (fun r => r ≠ 2 ∧ 23902424041 ^ 3 ∣ multOrderTwo r)).card) ∧
  (∀ S : Finset ℕ, IsRieselPrimeCoveringSet 129007 S →
    42269329822029 ≤
      (S.filter (fun r => r ≠ 2 ∧ 64439 ^ 3 ∣ multOrderTwo r)).card)

/-- Proof of `PrimeGridRieselCandidatesOrderBarrier`. -/
theorem primeGridRieselCandidatesOrderBarrier_proved :
    PrimeGridRieselCandidatesOrderBarrier :=
  ⟨fun _ h => card_primes_sq_dvd_multOrderTwo_two_three_six_six_nine_ge h,
   fun _ h => card_primes_sq_dvd_multOrderTwo_three_one_eight_five_nine_ge h,
   fun _ h => card_primes_cube_dvd_multOrderTwo_eight_one_zero_four_one_ge h,
   fun _ h => card_primes_cube_dvd_multOrderTwo_one_two_one_eight_eight_nine_ge h,
   fun _ h => card_primes_cube_dvd_multOrderTwo_one_two_nine_zero_zero_seven_ge h⟩

/-! ## Open questions -/

/-- **Riesel's Conjecture (Smallest Riesel Number)**: `509203` is the smallest Riesel number;
every positive odd integer `k < 509203` admits at least one `n ≥ 1` with `k * 2^n - 1` prime. -/
@[open_question, search_keys "Riesel conjecture" "509203" "smallest Riesel number" "OEIS A101036"]
def RieselSmallestNumberConjecture : Prop :=
  ∀ k : ℕ, Odd k → k < 509203 → ¬ IsRieselNumber k

/-- **Smallest Brier Number Problem (Clavier Record Minimality Question, OEIS A076335)**:
Clavier's `22`-digit record `3316923598096294713661` is proved to be a Brier number
(simultaneously Sierpiński and Riesel) by `isBrierNumber_clavier`; is `3316923598096294713661`
the smallest Brier number, i.e., does every positive odd integer `k < 3316923598096294713661`
fail `IsBrierNumber k`? -/
@[open_question, search_keys "Brier number" "smallest Brier number" "Clavier Brier number" "3316923598096294713661" "OEIS A076335"]
def ClavierSmallestBrierNumberConjecture : Prop :=
  IsBrierNumber 3316923598096294713661 ∧
    ∀ k : ℕ, Odd k → k < 3316923598096294713661 → ¬ IsBrierNumber k

end TruthMines.RieselNumberProblem
