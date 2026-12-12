import TruthMines.Frontier
import TruthMines.SierpinskiSelfridgeCoverings.SelfridgeCandidateOrderBounds

/-!
# Named Questions and Frontier for the Sierpiński Number Problem and Selfridge's Conjecture

A positive odd integer `k` is a **Sierpiński number** (Wacław Sierpiński, *Elem. Math.* 15:73–74,
1960; OEIS A076336) if `k * 2^n + 1` is composite for every integer `n ≥ 1`. In 1962, John
Selfridge discovered the 7-prime periodic covering set `{3, 5, 7, 13, 19, 37, 73}` of period `36`
for `k = 78557` and conjectured that `78557` is the smallest Sierpiński number, with five odd
candidates remaining unresolved in PrimeGrid: `{21181, 22699, 24737, 55459, 67607}`.
-/

set_option autoImplicit false

namespace TruthMines.SierpinskiSelfridgeCoverings

/-! ## Settled questions -/

/-- **High-Order and Multi-Thousand Cardinality Prime-Covering Barriers on Selfridge Candidates**:
Every finite prime covering set `S` for any `k ∈ {10223, 21181, 22699, 24737, 55459, 67607}` must
contain a prime `p ∈ S` with `multOrderTwo p > 300`; for `k ∈ {21181, 24737, 55459, 67607}` must
contain a prime with `multOrderTwo p ≥ 99,008` (`≥ 2,750×` Selfridge's period `36`); and for
`k ∈ {10223, 21181, 24737, 55459}` must satisfy `S.card ≥ 7,574` and `max multOrderTwo ≥ 292,681`. -/
@[open_question, search_keys "Sierpinski number problem" "Selfridge conjecture" "PrimeGrid Selfridge candidates" "prime covering set order bound" "OEIS A076336"]
def SelfridgeCandidatesHighOrderCoveringBarrier : Prop :=
  (∀ (k : ℕ) (S : Finset ℕ),
    (k = 10223 ∨ k = 21181 ∨ k = 22699 ∨ k = 24737 ∨ k = 55459 ∨ k = 67607) →
    IsPrimeCoveringSet k S → ∃ p ∈ S, 300 < multOrderTwo p) ∧
  (∀ (k : ℕ) (S : Finset ℕ),
    (k = 21181 ∨ k = 24737 ∨ k = 55459 ∨ k = 67607) →
    IsPrimeCoveringSet k S → ∃ p ∈ S, 99008 ≤ multOrderTwo p) ∧
  (∀ (k : ℕ) (S : Finset ℕ),
    (k = 10223 ∨ k = 21181 ∨ k = 24737 ∨ k = 55459) →
    IsPrimeCoveringSet k S → 7574 ≤ S.card ∧ ∃ p ∈ S, 292681 ≤ multOrderTwo p)

/-- Proof of `SelfridgeCandidatesHighOrderCoveringBarrier`. -/
theorem selfridgeCandidatesHighOrderCoveringBarrier_proved :
    SelfridgeCandidatesHighOrderCoveringBarrier :=
  ⟨fun _ _ hk hcov => exists_prime_multOrderTwo_gt_three_hundred_all_candidates hk hcov,
   fun _ _ hk hcov => four_selfridge_candidates_order_ge_99008 hk hcov,
   fun _ _ hk hcov => zero_loop_polignac_candidates_card_ge_7574 hk hcov⟩

/-- **Quintillion Cubic-Order Prime-Covering Lower Bound on Lowest Candidate `k = 21181`**:
Every finite prime covering set `S` for the smallest remaining Selfridge candidate `k = 21181`
contains at least `61,253,081,766,942,584,707` (`> 6.12 × 10^19`) odd primes `r ∈ S` whose
multiplicative order `multOrderTwo r` is divisible by `9587737^3`. -/
@[open_question, search_keys "21181 Sierpinski candidate" "Selfridge conjecture 21181" "quintillion prime covering bound" "Polignac negative slice Sierpinski"]
def QuintillionCubicOrderCoveringBoundLowestCandidate : Prop :=
  ∀ S : Finset ℕ, IsPrimeCoveringSet 21181 S →
    61253081766942584707 ≤ (S.filter (fun r => r ≠ 2 ∧ 9587737 ^ 3 ∣ multOrderTwo r)).card

/-- Proof of `QuintillionCubicOrderCoveringBoundLowestCandidate`. -/
theorem quintillionCubicOrderCoveringBoundLowestCandidate_proved :
    QuintillionCubicOrderCoveringBoundLowestCandidate :=
  fun _ hcov => card_primes_cube_order_covering_21181 hcov

/-- **Unconditional Zero-Loop Million Prime-Covering Lower Bound on Candidate `k = 55459`**:
Every finite prime covering set `S` for `k = 55459` contains at least `1,113,551` odd primes
`r ∈ S` whose multiplicative order `multOrderTwo r` is divisible by `2113^2`, proved analytically
in the Lean kernel with zero external C++ deficit checks (compare Yi Yu, December 2026,
Zenodo `24804270`). -/
@[open_question, search_keys "55459 Sierpinski candidate" "Selfridge conjecture 55459" "Yi Yu Zenodo 24804270" "prime slice valuation Sierpinski"]
def UnconditionalQuadraticOrderCoveringBoundPenultimateCandidate : Prop :=
  ∀ S : Finset ℕ, IsPrimeCoveringSet 55459 S →
    1113551 ≤ (S.filter (fun r => r ≠ 2 ∧ 2113 ^ 2 ∣ multOrderTwo r)).card

/-- Proof of `UnconditionalQuadraticOrderCoveringBoundPenultimateCandidate`. -/
theorem unconditionalQuadraticOrderCoveringBoundPenultimateCandidate_proved :
    UnconditionalQuadraticOrderCoveringBoundPenultimateCandidate :=
  fun _ hcov => card_primes_sq_order_covering_55459 hcov

/-- **Landmark Sierpiński, Riesel, Brier, and Fourth-Power Aurifeuillean Families**:
`78557` is a Sierpiński number, `271129` is a prime Sierpiński number, `509203` is a Riesel
number, Clavier's progression consists entirely of simultaneous Sierpiński–Riesel (Brier) numbers,
and `(702235206985 + m * 2062087741470)^4` consists entirely of fourth-power Sierpiński numbers. -/
@[open_question, search_keys "Brier numbers" "Clavier Brier number" "Izotov fourth power Sierpinski" "Aurifeuillean Sierpinski" "Riesel 509203" "Selfridge 78557"]
def LandmarkBrierAndFourthPowerSierpinskiFamilies : Prop :=
  IsSierpinskiNumber 78557 ∧
  (Nat.Prime 271129 ∧ IsSierpinskiNumber 271129) ∧
  IsRieselNumber 509203 ∧
  (∀ m : ℕ, IsBrierNumber (clavierBrierBase + m * clavierBrierStep)) ∧
  (∀ m : ℕ, IsSierpinskiNumber ((izotovBaseRoot + m * izotovRootStep) ^ 4))

/-- Proof of `LandmarkBrierAndFourthPowerSierpinskiFamilies`. -/
theorem landmarkBrierAndFourthPowerSierpinskiFamilies_proved :
    LandmarkBrierAndFourthPowerSierpinskiFamilies :=
  ⟨isSierpinskiNumber_selfridge,
   ⟨prime_mendelsohn, isSierpinskiNumber_mendelsohn⟩,
   isRieselNumber_riesel,
   isBrierNumber_clavier_progression,
   (fun m => (isSierpinskiNumber_filaseta_izotov_fourth_power m).1)⟩

/-! ## Open next questions in the vein -/

/-- **Selfridge's Conjecture (1962) / The Sierpiński Number Problem**:
Is `78557` the smallest odd Sierpiński number? -/
@[open_question, search_keys "Selfridge conjecture 78557" "smallest Sierpinski number" "Sierpinski problem 78557" "OEIS A076336"]
def SelfridgeSmallestSierpinskiConjecture : Prop :=
  IsSierpinskiNumber 78557 ∧
    ∀ k : ℕ, Odd k → k < 78557 → ¬ IsSierpinskiNumber k

/-- **Five-Candidate PrimeGrid Reduction of Selfridge's Conjecture**:
Does every remaining PrimeGrid candidate `k ∈ {21181, 22699, 24737, 55459, 67607}` admit an
exponent `n ≥ 1` such that `k * 2^n + 1` is prime? -/
@[open_question, search_keys "Seventeen or Bust" "PrimeGrid Sierpinski five candidates" "21181 22699 24737 55459 67607"]
def FiveRemainingSelfridgeCandidatesPrimeExistence : Prop :=
  ∀ k : ℕ, (k = 21181 ∨ k = 22699 ∨ k = 24737 ∨ k = 55459 ∨ k = 67607) →
    ∃ n : ℕ, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1)

/-- **Riesel's Conjecture (1956)**:
Is `509203` the smallest odd Riesel number? -/
@[open_question, search_keys "Riesel conjecture 509203" "smallest Riesel number" "Riesel problem" "OEIS A101036"]
def RieselSmallestNumberConjecture : Prop :=
  IsRieselNumber 509203 ∧
    ∀ k : ℕ, Odd k → k < 509203 → ¬ IsRieselNumber k

end TruthMines.SierpinskiSelfridgeCoverings
