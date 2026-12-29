module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false

/-!
# Statements: Fastest-Runner Spectral-Gap Bounds and Odd Signed Relations

Public definitions and claim statements for `TruthMines.Results.LonelyRunnerSpectralGap`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerSpectralGap

/-- Distance from a real number `x` to the nearest integer `ℤ`. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- Open good-times set on `[0, 1)`: times `t ∈ [0, 1)` where every runner `i` has torus distance
strictly greater than `δ i`. -/
def goodTimesOpen {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) : Set ℝ :=
  {t ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin k, δ i < distInt (t * (v i : ℝ))}

/-- Upper bound `ML(v) ≤ δ` on the maximum simultaneous loneliness of `v`: at every time `t : ℝ`,
at least one runner lies within torus distance `δ` of the origin. -/
def MaxLonelinessAtMost {k : ℕ} (v : Fin k → ℤ) (δ : ℝ) : Prop :=
  ∀ t : ℝ, ∃ i : Fin k, distInt (t * (v i : ℝ)) ≤ δ

/-- Existence of a strict simultaneous lonely time `t ∈ [0, 1)` with `‖t v_i‖ > δ_i` for all `i`. -/
def HasStrictLonelyTime {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) : Prop :=
  ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin k, δ i < distInt (t * (v i : ℝ))

/-- A vector `m : Fin k → ℤ` has entries in `{-1, 0, 1}`. -/
def IsSignedVec {k : ℕ} (m : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, m i = -1 ∨ m i = 0 ∨ m i = 1

/-- Support `{i : m i ≠ 0}` of an integer vector `m : Fin k → ℤ`. -/
def signedSupport {k : ℕ} (m : Fin k → ℤ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ m i ≠ 0

/-- A nonzero `{-1, 0, 1}`-linear relation `∑ i, m i * v i = 0`. -/
def IsSignedRelation {k : ℕ} (v m : Fin k → ℤ) : Prop :=
  IsSignedVec m ∧ m ≠ 0 ∧ ∑ i : Fin k, m i * v i = 0

/-- An odd signed relation: a `{-1, 0, 1}`-linear relation of odd support cardinality. -/
def IsOddSignedRelation {k : ℕ} (v m : Fin k → ℤ) : Prop :=
  IsSignedRelation v m ∧ Odd (signedSupport m).card

/-- Absence of odd signed relations among the speeds `v`. -/
def NoOddSignedRelation {k : ℕ} (v : Fin k → ℤ) : Prop :=
  ∀ m : Fin k → ℤ, ¬ IsOddSignedRelation v m

/-- Dissociated (quasi-independent) speeds: absence of all nonzero `{-1, 0, 1}`-linear relations
among the speeds `v`. -/
def IsDissociated {k : ℕ} (v : Fin k → ℤ) : Prop :=
  ∀ m : Fin k → ℤ, ¬ IsSignedRelation v m

/-- Strictly increasing positive integer speeds `0 < v₀ < v₁ < ⋯ < v_{k-1}`. -/
def IsPositiveStrictMono {k : ℕ} (v : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, 0 < v i) ∧ StrictMono v

/-- Bijection from `Fin 3` onto `{-1, 0, 1} ⊂ ℤ` with `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def signVal : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- Signed vector `Fin m → ℤ` associated to `ε : Fin m → Fin 3`. -/
def signVec {m : ℕ} (ε : Fin m → Fin 3) : Fin m → ℤ :=
  fun j ↦ signVal (ε j)

/-- Constant Fourier term `q₀(m, δ) = ∫₀¹ Q_m(δ, y) dy`. -/
noncomputable def cubicGapMean (m : ℕ) (δ : ℝ) : ℝ :=
  (Real.tan (Real.pi * δ) ^ 2 / (8 * (m : ℝ) ^ 2)) *
    ((Real.cos (2 * Real.pi * (m : ℝ) * δ) + (-1 : ℝ) ^ m / 2) ^ 2 + 1 / 4)

/-- Critical `{-1, 0, 1}^k` baseline threshold `δ₀(k) = (1 / π) arctan(1 / √k)` where
`k tan²(π δ₀(k)) = 1` (Yi–Gill–Kim–Bu `arXiv:2610.40694v3`, Corollary 1.16(a) and
Proposition 18.1). -/
noncomputable def baselineLonelinessThreshold (k : ℕ) : ℝ :=
  (1 / Real.pi) * Real.arctan (1 / Real.sqrt (k : ℝ))

/-- Supercritical loneliness threshold for `k = m + 1 ≥ 3` runners without odd signed relations,
attaining total Riesz weight `k tan²(π δ) = 1 + 1 / (16 k (k - 1)²)` (an order-`k^{-3}` surplus
in `k tan²(π δ)`, which translates to a strictly smaller order-`k^{-7/2}` surplus in `δ` over
`baselineLonelinessThreshold k`). -/
noncomputable def weightSurplusLonelinessThreshold (m : ℕ) : ℝ :=
  (1 / Real.pi) * Real.arctan (Real.sqrt
    ((1 + 1 / (16 * ((m + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)) / ((m + 1 : ℕ) : ℝ)))

/-- Lacunary dyadic integer speeds `v_j = 2^{h j}` (`j = 0, …, k - 1`). -/
def dyadicLacunarySpeeds (k h : ℕ) (j : Fin k) : ℤ :=
  ((2 ^ (h * (j : ℕ)) : ℕ) : ℤ)

/-- Set of odd signed-relation cube vectors `ε : Fin (m + 1) → Fin 3` for `v`. -/
def oddRelationCubeSet {m : ℕ} (v : Fin (m + 1) → ℤ) : Finset (Fin (m + 1) → Fin 3) :=
  Finset.univ.filter fun ε ↦
    Odd (signedSupport (signVec ε)).card ∧ (∑ i : Fin (m + 1), signVec ε i * v i) = 0

end TruthMines.LonelyRunnerSpectralGap

namespace TruthMines.Results.LonelyRunnerSpectralGap.Claim

open MeasureTheory
open TruthMines.LonelyRunnerSpectralGap

/-- **Theorem A (Fastest-Runner Fejér Weight Elimination and Odd-Relation Count)**:
for all `k = m + 1 ≥ 3` ordered positive integer speeds without odd signed relations, the fastest
runner's weight `tan²(π δ_m)` is eliminated whenever `δ_m < 1 / (m + 1)` and
`∑_{j < m} tan²(π δ_j) < 1`, yielding positive good-times measure, an explicit finite-`N` Lebesgue
measure bound on `δ_m ≤ 1 / (m + 2)`, and a strengthened `(k - 1) tan²(π δ)` odd-relation counting
lower bound across all `k ≥ 3`. -/
def fastestRunnerFejerWeightElimination : Prop :=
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

/-- **Theorem B (Unconditional `k ≥ 8` LRC-Threshold and `k ≥ 10` Barely-Lonely Odd Signed Relations)**:
every `8` ordered positive integer speeds with `ML(v) ≤ 1 / 9` satisfy an odd signed relation of
support `≤ 7`, every `10` ordered positive integer speeds with `ML(v) ≤ 1 / 10` satisfy an odd
signed relation of support `≤ 9`, `ML(v) ≤ 1 / (k + 1)` forces an odd signed relation for all
`k ≥ 8`, and `ML(v) ≤ 1 / k` forces an odd signed relation for all `k ≥ 10`. -/
def borderline8And10RunnerOddSignedRelations : Prop :=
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
def supercriticalWeightSurplusWithoutOddRelations : Prop :=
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

end TruthMines.Results.LonelyRunnerSpectralGap.Claim
