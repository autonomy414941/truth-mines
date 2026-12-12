import TruthMines.Frontier
import TruthMines.LonelyRunnerSpectralGap.FejerFastestRunner

set_option autoImplicit false

/-!
# Fastest-Runner Spectral-Gap Bounds and Open Questions for the Lonely Runner Conjecture

Kernel-checked summary theorems and open frontier questions for the Lonely Runner problem:

* `FastestRunnerFejerWeightElimination` (settled): asymmetric Fejér weight elimination of the
  fastest runner (`δ_m < 1 / (m + 1)`, `∑_{j < m} tan²(π δ_j) < 1`), explicit finite-`N` Lebesgue
  measure lower bound, and strengthened odd signed-relation count across all `k = m + 1 ≥ 3`
  (including the arXiv-open regime `k ≥ 15`).
* `BorderlineEightAndTenRunnerOddSignedRelations` (settled): unconditional odd signed relations at
  the two borderline thresholds `k = 8, ML(v) ≤ 1 / 9` (odd support `≤ 7`) and
  `k = 10, ML(v) ≤ 1 / 10` (odd support `≤ 9`), extending Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`,
  Dec 2026) Theorem 1.14 to all `k ≥ 8` and Corollary 1.16(b) to all `k ≥ 10` while removing the
  support-`4` hypothesis of Corollary 18.4 in both cases.
* `SupercriticalWeightSurplusWithoutOddRelations` (settled): supercritical Riesz-weight surplus,
  threshold surplus, and good-times Lebesgue measure bounds for all `k = m + 1 ≥ 3` runners without
  odd signed relations, advancing Theorem 18.2 of Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`) and Jung
  (`doi:10.5281/zenodo.24979345`, Dec 2026) while distinguishing the three asymptotic scales:
  order-`k^{-3}` surplus `1 / (16 k (k - 1)²)` in total Riesz weight `k tan²(π δ)`, strictly
  smaller order-`k^{-7/2}` surplus in `δ` over `baselineLonelinessThreshold k`, and actual
  good-times Lebesgue measure (lower bound carrying `2^{-k}` vs. lacunary dyadic dissociated upper
  bound `(1 - 2 · 2^{-h})^k ≤ exp(-k δ)`).
* `LonelyRunnerConjectureFromSixteenRunners` (open): the Wills–Goddyn Lonely Runner Conjecture in
  its arXiv-open regime `k ≥ 15` moving runners (`16+` total runners; `15 ≤ k ≤ 18` currently rest
  on unrefereed Zenodo computer-assisted preprints).
* `UniformPositiveLonelinessForDissociatedSpeeds` (open): uniform positive lower bound on maximum
  loneliness for dissociated (quasi-independent) speed sets (Yi–Gill–Kim–Bu Question 21.1).
* `BarelyLonelySumFreeConjectureFromEightSpeeds` (open): Yi–Gill–Kim–Bu Conjecture 1.20 for
  distinct-pair sum-free speeds (no speed is the sum of two other speeds) in its open range
  `k ≥ 8`.
-/

namespace TruthMines.LonelyRunnerSpectralGap

open scoped BigOperators
open MeasureTheory

/-- **Theorem A (Fastest-Runner Fejér Weight Elimination and Odd-Relation Count)**:
for all `k = m + 1 ≥ 3` ordered positive integer speeds without odd signed relations, the fastest
runner's weight `tan²(π δ_m)` is eliminated whenever `δ_m < 1 / (m + 1)` and
`∑_{j < m} tan²(π δ_j) < 1`, yielding positive good-times measure, an explicit finite-`N` Lebesgue
measure bound on `δ_m ≤ 1 / (m + 2)`, and a strengthened `(k - 1) tan²(π δ)` odd-relation counting
lower bound across all `k ≥ 3`. -/
@[open_question, search_keys "Lonely Runner Conjecture" "odd signed relations" "Riesz product"
  "fastest runner spectral gap" "Fejer minorant"]
def FastestRunnerFejerWeightElimination : Prop :=
  (∀ (m : ℕ), 2 ≤ m → ∀ (v : Fin (m + 1) → ℤ),
    IsPositiveStrictMono v → NoOddSignedRelation v →
    ∀ (δ : Fin (m + 1) → ℝ),
      (∀ j : Fin m, δ (Fin.castSucc j) < 1 / 2) →
      δ (Fin.last m) < 1 / ((m + 1 : ℕ) : ℝ) →
      (∑ j : Fin m, Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2) < 1 →
      0 < (volume (goodTimesOpen v δ)).toReal ∧ HasStrictLonelyTime v δ) ∧
  (∀ (m N : ℕ), 2 ≤ m → 2 ≤ N → ∀ (v : Fin (m + 1) → ℤ),
    IsPositiveStrictMono v → NoOddSignedRelation v →
    ∀ (δ : Fin (m + 1) → ℝ),
      (∀ j : Fin m, δ (Fin.castSucc j) < 1 / 2) →
      δ (Fin.last m) ≤ 1 / ((m + 2 : ℕ) : ℝ) →
      (∑ j : Fin m, Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2) ≤ 1 - 2 / (N : ℝ) →
      ((2 : ℝ)⁻¹ ^ (m + 1) / (N : ℝ)) *
          (1 - 2 / (N : ℝ) - ∑ j : Fin m, Real.tan (Real.pi * δ (Fin.castSucc j)) ^ 2) ≤
        (volume (goodTimesOpen v δ)).toReal) ∧
  (∀ (m s : ℕ), 2 ≤ m → ∀ (v : Fin (m + 1) → ℤ),
    IsPositiveStrictMono v →
    ∀ (δ : ℝ), δ < 1 / ((m + 1 : ℕ) : ℝ) →
      (m : ℝ) * Real.tan (Real.pi * δ) ^ 2 < 1 →
      MaxLonelinessAtMost v δ →
      (∀ c : Fin (m + 1) → ℤ, IsOddSignedRelation v c → s ≤ (signedSupport c).card) →
      (2 : ℝ) ^ s * (1 - (m : ℝ) * Real.tan (Real.pi * δ) ^ 2) ≤
        (1 + (m : ℝ) * Real.tan (Real.pi * δ) ^ 2) * ((oddRelationCubeSet v).card : ℝ))

theorem fastestRunnerFejerWeightElimination_proved : FastestRunnerFejerWeightElimination :=
  ⟨fun _ hm _ hv hno _ hlt hlast hW ↦
      fejer_fastest_runner_weight_elimination hm hv hno hlt hlast hW,
   fun _ _ hm hN _ hv hno _ hlt hlast hW ↦
      fejer_asymmetric_good_times_measure hm hN hv hno hlt hlast hW,
   fun _ _ hm _ hv _ hlt hW hml hmin ↦
      fastest_runner_odd_relation_count_ge hm hv hlt hW hml hmin⟩

/-- **Theorem B (Unconditional `k ≥ 8` LRC-Threshold and `k ≥ 10` Barely-Lonely Odd Signed Relations)**:
every `8` ordered positive integer speeds with `ML(v) ≤ 1 / 9` satisfy an odd signed relation of
support `≤ 7`, every `10` ordered positive integer speeds with `ML(v) ≤ 1 / 10` satisfy an odd
signed relation of support `≤ 9`, `ML(v) ≤ 1 / (k + 1)` forces an odd signed relation for all
`k ≥ 8`, and `ML(v) ≤ 1 / k` forces an odd signed relation for all `k ≥ 10`. -/
@[open_question, search_keys "barely lonely runners" "short odd relations" "eight speeds 1/9"
  "ten speeds 1/10" "Corollary 18.4"]
def BorderlineEightAndTenRunnerOddSignedRelations : Prop :=
  (∀ v : Fin 8 → ℤ, IsPositiveStrictMono v → MaxLonelinessAtMost v (1 / 9 : ℝ) →
    ∃ c : Fin 8 → ℤ, IsOddSignedRelation v c ∧ (signedSupport c).card ≤ 7) ∧
  (∀ v : Fin 10 → ℤ, IsPositiveStrictMono v → MaxLonelinessAtMost v (1 / 10 : ℝ) →
    ∃ c : Fin 10 → ℤ, IsOddSignedRelation v c ∧ (signedSupport c).card ≤ 9) ∧
  (∀ m : ℕ, 7 ≤ m → ∀ v : Fin (m + 1) → ℤ,
    IsPositiveStrictMono v → MaxLonelinessAtMost v (1 / ((m + 2 : ℕ) : ℝ)) →
    ∃ c : Fin (m + 1) → ℤ, IsOddSignedRelation v c) ∧
  (∀ k : ℕ, 10 ≤ k → ∀ v : Fin k → ℤ,
    IsPositiveStrictMono v → MaxLonelinessAtMost v (1 / (k : ℝ)) →
    ∃ c : Fin k → ℤ, IsOddSignedRelation v c)

theorem borderlineEightAndTenRunnerOddSignedRelations_proved :
    BorderlineEightAndTenRunnerOddSignedRelations :=
  ⟨fun _ hv hml ↦ eight_runners_short_odd_signed_relation hv hml,
   fun _ hv hml ↦ ten_runners_barely_lonely_odd_signed_relation hv hml,
   fun _ hm _ hv hml ↦ lrc_threshold_odd_signed_relation hm hv hml,
   fun _ hk _ hv hml ↦ barely_lonely_odd_signed_relation hk hv hml⟩

/-- **Theorem C (Supercritical Riesz-Weight Surplus, `Θ(k^{-7/2})` Threshold Surplus, and Lacunary Measure Separation)**:
for every `k = m + 1 ≥ 3` and ordered positive integer speeds `0 < v₀ < ⋯ < v_m` without odd signed
relations:
1. `|goodTimesOpen v δ| ≥ 2^{-(m + 1)} (2 cubicGapMean m δ - ((m + 1) tan²(π δ) - 1))` for all
   `δ ≤ 1 / 4` with `((m + 1 : ℝ) - 8) * tan²(π δ) ≤ 1`, where
   `2 cubicGapMean m δ ≥ tan²(π δ) / (16 m²)` (giving `≥ 2^{-k} / (16 k (k - 1)²)` at `W = 1`).
2. `weightSurplusLonelinessThreshold m` achieves an exact order-`k^{-3}` surplus
   `(m + 1) tan²(π δ) - 1 = 1 / (16 (m + 1) m²)` in total Riesz weight, a strictly smaller
   two-sided order-`k^{-7/2}` surplus
   `1 / (96 π k (k - 1)² √k) ≤ δ - δ₀(k) ≤ 1 / (32 π k (k - 1)² √k)` in `δ` itself over
   `baselineLonelinessThreshold k`, and positive good-times measure.
3. Conversely, for every `k : ℕ` and `δ ∈ (0, 1 / 2]`, lacunary dyadic speeds `v_j = 2^{h j}`
   (`h = ⌈log₂(1 / δ)⌉`) are dissociated (`IsDissociated v`) yet satisfy
   `|goodTimesOpen v δ| ≤ (1 - 2 · 2^{-h})^k ≤ (1 - δ)^k ≤ exp(-k δ)`. -/
@[open_question, search_keys "good times for integer runners" "without odd signed relations"
  "Riesz weight surplus" "Theorem 18.2" "lacunary dyadic speeds"]
def SupercriticalWeightSurplusWithoutOddRelations : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∀ v : Fin (m + 1) → ℤ,
    IsPositiveStrictMono v → NoOddSignedRelation v →
    ∀ δ : ℝ, δ ≤ 1 / 4 →
      (((m + 1 : ℕ) : ℝ) - 8) * Real.tan (Real.pi * δ) ^ 2 ≤ 1 →
      (2 : ℝ)⁻¹ ^ (m + 1) *
          (2 * cubicGapMean m δ - (((m + 1 : ℕ) : ℝ) * Real.tan (Real.pi * δ) ^ 2 - 1)) ≤
        (volume (goodTimesOpen v (fun _ ↦ δ))).toReal) ∧
  (∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ,
    Real.tan (Real.pi * δ) ^ 2 / (16 * (m : ℝ) ^ 2) ≤ 2 * cubicGapMean m δ) ∧
  (∀ m : ℕ, 2 ≤ m →
    ((m + 1 : ℕ) : ℝ) * Real.tan (Real.pi * weightSurplusLonelinessThreshold m) ^ 2 - 1 =
      1 / (16 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) ∧
    1 / (96 * Real.pi * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
      weightSurplusLonelinessThreshold m - baselineLonelinessThreshold (m + 1) ∧
    weightSurplusLonelinessThreshold m - baselineLonelinessThreshold (m + 1) ≤
      1 / (32 * Real.pi * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) ∧
  (∀ m : ℕ, 2 ≤ m → ∀ v : Fin (m + 1) → ℤ,
    IsPositiveStrictMono v → NoOddSignedRelation v →
    (2 : ℝ)⁻¹ ^ (m + 1) / (16 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) ≤
        (volume (goodTimesOpen v (fun _ ↦ baselineLonelinessThreshold (m + 1)))).toReal ∧
      0 < (volume (goodTimesOpen v (fun _ ↦ weightSurplusLonelinessThreshold m))).toReal ∧
      HasStrictLonelyTime v (fun _ ↦ weightSurplusLonelinessThreshold m) ∧
      ¬ MaxLonelinessAtMost v (weightSurplusLonelinessThreshold m)) ∧
  (∀ (k : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∃ h : ℕ, 1 ≤ h ∧
      IsPositiveStrictMono (dyadicLacunarySpeeds k h) ∧
      IsDissociated (dyadicLacunarySpeeds k h) ∧
      (volume (goodTimesOpen (dyadicLacunarySpeeds k h) (fun _ ↦ δ))).toReal ≤
        (1 - 2 * (2 : ℝ)⁻¹ ^ h) ^ k ∧
      (1 - 2 * (2 : ℝ)⁻¹ ^ h) ^ k ≤ (1 - δ) ^ k ∧
      (1 - δ) ^ k ≤ Real.exp (-(k : ℝ) * δ))

theorem supercriticalWeightSurplusWithoutOddRelations_proved :
    SupercriticalWeightSurplusWithoutOddRelations :=
  ⟨fun _ hm _ hv hno _ hδ hcap ↦ cubicGap_good_times_measure_bound hm hv hno hδ hcap,
   fun _ hm δ ↦ two_mul_cubicGapMean_ge (by omega) δ,
   fun _ hm ↦
     ⟨weightSurplus_tan_sq_sub_one (by omega),
      (weightSurplusLonelinessThreshold_sub_baseline_bounds hm).1,
      (weightSurplusLonelinessThreshold_sub_baseline_bounds hm).2⟩,
   fun _ hm _ hv hno ↦
     ⟨baseline_good_times_measure_ge hm hv hno,
      weightSurplus_good_times_pos hm hv hno,
      (weightSurplus_max_loneliness hm hv hno).1,
      (weightSurplus_max_loneliness hm hv hno).2⟩,
   fun k _ hδ0 hδ_half ↦ exists_dissociated_goodTimesOpen_measure_le_exp k hδ0 hδ_half⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier — Wills–Goddyn Lonely Runner Conjecture for `16+` Total Runners (`k ≥ 15` Moving Runners)**:
every `k ≥ 15` distinct positive integer speeds `0 < v₀ < ⋯ < v_{k-1}` admit a simultaneous lonely
time `t ∈ [0, 1)` where every runner lies at torus distance at least `1 / (k + 1)` from `0`.
(ArXiv preprints reach `15` total runners / `k ≤ 14` moving speeds via Allikvere `arXiv:2609.02604v2`;
cases `15 ≤ k ≤ 18` currently rest on unrefereed Zenodo computer-assisted preprints, including
Allikvere `doi:10.5281/zenodo.23304361`, Toner `doi:10.5281/zenodo.23552885`, and Silver
`doi:10.5281/zenodo.24641893` / `doi:10.5281/zenodo.24822931`, whose Lean 4 repository proves
unconditional Lean theorems through `8` runners and uses a parameterized assembly with explicit
finite-cover and reduced-basis hypotheses above `8` runners.) -/
@[open_question, search_keys "Lonely Runner Conjecture" "sixteen runners" "15 moving runners"
  "Wills Goddyn"]
def LonelyRunnerConjectureFromSixteenRunners : Prop :=
  ∀ k : ℕ, 15 ≤ k → ∀ v : Fin k → ℤ, IsPositiveStrictMono v →
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin k, (1 / ((k + 1 : ℕ) : ℝ)) ≤ distInt (t * (v i : ℝ))

/-- **Open Frontier — Uniform Positive Loneliness Floor for Dissociated Speeds**
(Yi–Gill–Kim–Bu `arXiv:2610.40694v3`, Question 21.1): does there exist an absolute constant
`c > 0` independent of `k` such that every dissociated (quasi-independent) tuple of `k` distinct
positive integers (`IsDissociated v`, i.e., having no nonzero `{-1, 0, 1}`-linear relation)
achieves simultaneous loneliness at least `c`? (Question 21.1 also asks the analogous question under
`NoOddSignedRelation v`, and Section 21's Proposition 21.4 and Corollary 21.5—as well as Theorems A
and C above—hold under the strictly weaker hypothesis `NoOddSignedRelation v`, whereas
Proposition 21.2 and Corollary 21.3 establish an exponential good-times measure floor `(1 - 1 / r)^k`
at small constant `δ` for lacunary / bounded-dyadic-density sequences.) -/
@[open_question, search_keys "dissociated sets" "quasi-independent sets"
  "uniform loneliness lower bound" "Question 21.1"]
def UniformPositiveLonelinessForDissociatedSpeeds : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ v : Fin k → ℤ,
    IsPositiveStrictMono v → IsDissociated v →
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin k, c ≤ distInt (t * (v i : ℝ))

/-- **Open Frontier — Distinct-Pair Sum-Free Barely-Lonely Conjecture for `k ≥ 8` Moving Speeds**
(Yi–Gill–Kim–Bu `arXiv:2610.40694v3`, Conjecture 1.20 in its open range `k ≥ 8`): every
distinct-pair sum-free set of `k ≥ 8` distinct positive integers (no speed is the sum of two other
speeds, `i ≠ j → v i + v j ≠ v l`) achieves simultaneous loneliness at least `1 / k`. -/
@[open_question, search_keys "barely lonely runners" "distinct-pair sum-free speeds"
  "Conjecture 1.20" "maximum loneliness 1/n"]
def BarelyLonelySumFreeConjectureFromEightSpeeds : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∀ v : Fin k → ℤ, IsPositiveStrictMono v →
    (∀ i j l : Fin k, i ≠ j → v i + v j ≠ v l) →
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin k, (1 / (k : ℝ)) ≤ distInt (t * (v i : ℝ))

end TruthMines.LonelyRunnerSpectralGap
