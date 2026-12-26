module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

/-!
# Statements for Exact Acyclic Order Cost of Cyclic Three-Moment Phase-Type Matching

Declares continuous-time Markov sub-generators, acyclicity, phase-type representations `PHRep`,
raw absorption-time moments, minimal PH / APH order predicates, the Bobbio–Horváth–Telek compact
strip envelope definitions, and the formally settled claims (`Claim.*`).
-/

@[expose] public section

namespace TruthMines.Results.CyclicPhaseMomentMatching

open scoped BigOperators
open Matrix Equiv

/-- All-ones column vector on `Fin n`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- A transient continuous-time Markov chain sub-generator on `Fin n`: negative diagonal rates,
nonnegative off-diagonal jump rates, nonpositive row sums, and no nonempty closed subset without
positive exit or escape (equivalently, every transient state reaches absorption). -/
structure IsSubgenerator {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop where
  diag_neg : ∀ i : Fin n, T i i < 0
  offDiag_nonneg : ∀ i j : Fin n, i ≠ j → 0 ≤ T i j
  rowSum_nonpos : ∀ i : Fin n, ∑ j : Fin n, T i j ≤ 0
  noClosedSubset :
    ∀ C : Finset (Fin n), C.Nonempty →
      ∃ i ∈ C, (∑ j : Fin n, T i j < 0) ∨ (∃ j ∉ C, 0 < T i j)

/-- A matrix `T` is acyclic (admits a topological state ordering) if some permutation `σ` puts all
positive off-diagonal transitions strictly above the diagonal (`σ i ≤ σ j`). -/
def IsAcyclic {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ σ : Perm (Fin n), ∀ i j : Fin n, σ j < σ i → T i j ≤ 0

/-- A phase-type representation of order `n`, allowing an optional initial atom `1 - ∑ α_i` at `0`. -/
structure PHRep (n : ℕ) where
  α : Fin n → ℝ
  T : Matrix (Fin n) (Fin n) ℝ
  α_nonneg : ∀ i : Fin n, 0 ≤ α i
  α_sum_le_one : ∑ i : Fin n, α i ≤ 1
  subgen : IsSubgenerator T

namespace PHRep

/-- Atom-free initial law: total initial mass on transient states is `1`. -/
def IsAtomFree {n : ℕ} (P : PHRep n) : Prop :=
  ∑ i : Fin n, P.α i = 1

/-- State-conditioned `k`-th raw moment vector `k! ((-T)⁻ᵏ *ᵥ 1)`. -/
noncomputable def momentVec {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ)
  | 0 => onesVec n
  | k + 1 => ((k + 1 : ℝ)) • ((-T)⁻¹ *ᵥ momentVec T k)

/-- The `k`-th raw moment `E[X^k]` of `P : PHRep n` (`1` at `k = 0`, `α ⬝ᵥ momentVec T k` for `k ≥ 1`). -/
noncomputable def rawMoment {n : ℕ} (P : PHRep n) : ℕ → ℝ
  | 0 => 1
  | k + 1 => P.α ⬝ᵥ momentVec P.T (k + 1)

noncomputable abbrev m1 {n : ℕ} (P : PHRep n) : ℝ := P.rawMoment 1
noncomputable abbrev m2 {n : ℕ} (P : PHRep n) : ℝ := P.rawMoment 2
noncomputable abbrev m3 {n : ℕ} (P : PHRep n) : ℝ := P.rawMoment 3

end PHRep

/-- Under `allowAtom = true`, any initial sub-probability `∑ α_i ≤ 1` is permitted;
under `allowAtom = false`, the initial law must be atom-free (`∑ α_i = 1`). -/
def AdmissibleInit (allowAtom : Bool) {n : ℕ} (P : PHRep n) : Prop :=
  if allowAtom then True else P.IsAtomFree

/-- Three-moment realizability by a phase-type representation of order `n`. -/
def MatchesPH (allowAtom : Bool) (n : ℕ) (μ₁ μ₂ μ₃ : ℝ) : Prop :=
  ∃ P : PHRep n, AdmissibleInit allowAtom P ∧ P.m1 = μ₁ ∧ P.m2 = μ₂ ∧ P.m3 = μ₃

/-- Three-moment realizability by an acyclic phase-type representation of order `n`. -/
def MatchesAPH (allowAtom : Bool) (n : ℕ) (μ₁ μ₂ μ₃ : ℝ) : Prop :=
  ∃ P : PHRep n, AdmissibleInit allowAtom P ∧ IsAcyclic P.T ∧
    P.m1 = μ₁ ∧ P.m2 = μ₂ ∧ P.m3 = μ₃

/-- Minimal PH order `n` for a positive-mean three-moment triple `(μ₁, μ₂, μ₃)`. -/
def IsMinPHOrder (allowAtom : Bool) (n : ℕ) (μ₁ μ₂ μ₃ : ℝ) : Prop :=
  0 < μ₁ ∧ MatchesPH allowAtom n μ₁ μ₂ μ₃ ∧
    ∀ m : ℕ, m < n → ¬ MatchesPH allowAtom m μ₁ μ₂ μ₃

/-- Minimal APH order `n` for a positive-mean three-moment triple `(μ₁, μ₂, μ₃)`. -/
def IsMinAPHOrder (allowAtom : Bool) (n : ℕ) (μ₁ μ₂ μ₃ : ℝ) : Prop :=
  0 < μ₁ ∧ MatchesAPH allowAtom n μ₁ μ₂ μ₃ ∧
    ∀ m : ℕ, m < n → ¬ MatchesAPH allowAtom m μ₁ μ₂ μ₃

/-- Radical parameter `t = √(1 + n (x - 2) / (n - 1))` on the compact strip
`(n + 1) / n ≤ x ≤ n / (n - 1)` (`n ≥ 2`). -/
noncomputable def aphStripT (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (1 + (n : ℝ) * (x - 2) / ((n : ℝ) - 1))

/-- Numerator polynomial `N_n(t) = (n+1)(n+2) + 3(n-1)(n+2) t^2 + 2(n-1)(n-2) t^3` of the
sharp Bobbio–Horváth–Telek `APH(n)` third-moment upper envelope `m₃ / m₁^3 ≤ N_n(t) / n^2`. -/
def aphCapNum (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ((n : ℝ) + 2) +
    3 * ((n : ℝ) - 1) * ((n : ℝ) + 2) * t ^ 2 +
    2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * t ^ 3

/-- Under either consistent initial-atom convention, a triple of moments with minimal PH order `n`
has minimal acyclic order `n` or `n + 1`. Orders `1` and `2` require no extra phase. For every
`n ≥ 3` some triple has minimal PH order `n` and minimal acyclic order `n + 1` under both
conventions. One example at `n = 3` is `(4, 24, 200)`. -/
def Claim.cyclicPhaseThreeMomentOrderGap : Prop :=
  (∀ (allowAtom : Bool) (n : ℕ), 1 ≤ n → ∀ μ₁ μ₂ μ₃ : ℝ,
    IsMinPHOrder allowAtom n μ₁ μ₂ μ₃ →
      IsMinAPHOrder allowAtom n μ₁ μ₂ μ₃ ∨ IsMinAPHOrder allowAtom (n + 1) μ₁ μ₂ μ₃) ∧
  (∀ (allowAtom : Bool) (μ₁ μ₂ μ₃ : ℝ),
    (MatchesAPH allowAtom 1 μ₁ μ₂ μ₃ ↔ MatchesPH allowAtom 1 μ₁ μ₂ μ₃) ∧
    (MatchesAPH allowAtom 2 μ₁ μ₂ μ₃ ↔ MatchesPH allowAtom 2 μ₁ μ₂ μ₃)) ∧
  (∀ n : ℕ, 3 ≤ n → ∃ μ₁ μ₂ μ₃ : ℝ,
    IsMinPHOrder false n μ₁ μ₂ μ₃ ∧
    IsMinPHOrder true n μ₁ μ₂ μ₃ ∧
    IsMinAPHOrder false (n + 1) μ₁ μ₂ μ₃ ∧
    IsMinAPHOrder true (n + 1) μ₁ μ₂ μ₃) ∧
  (IsMinPHOrder false 3 4 24 200 ∧
    IsMinPHOrder true 3 4 24 200 ∧
    IsMinAPHOrder false 4 4 24 200 ∧
    IsMinAPHOrder true 4 4 24 200)

/-- Sharp Bobbio–Horváth–Telek third-moment upper envelope for `n`-phase acyclic phase-type
distributions (`n ≥ 2`, with or without an initial atom at zero) on the compact normalized
second-moment strip `(n + 1) / n ≤ m₂ / m₁^2 ≤ n / (n - 1)`. -/
def Claim.acyclicPhaseCompactStripUpperBound : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (P : PHRep n),
    IsAcyclic P.T → 0 < P.m1 → P.m2 / P.m1 ^ 2 ≤ (n : ℝ) / ((n : ℝ) - 1) →
      P.m3 / P.m1 ^ 3 ≤ aphCapNum n (aphStripT n (P.m2 / P.m1 ^ 2)) / (n : ℝ) ^ 2

/-- Removing an initial atom at zero while passing from `n`-phase cyclic distributions to
atom-free acyclic distributions always succeeds in at most `n + 2` phases, and on the ratio
boundary `m₁ m₃ = ((n + 2) / (n + 1)) m₂^2` above `(n + 1) / n` the minimal atom-free acyclic
order switches from `n + 1` to `n + 2` at the exact crossover `m₂ / m₁^2 = (n + 5) / (n + 2)`. -/
def Claim.phaseTypeAtomRemovalOrderCrossover : Prop :=
  (∀ (n : ℕ), 1 ≤ n → ∀ μ₁ μ₂ μ₃ : ℝ,
    0 < μ₁ → MatchesPH true n μ₁ μ₂ μ₃ → MatchesAPH false (n + 2) μ₁ μ₂ μ₃) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ μ₁ μ₂ μ₃ : ℝ,
    0 < μ₁ → ((n + 1 : ℝ) / n) < μ₂ / μ₁ ^ 2 →
    μ₁ * μ₃ = ((n + 2 : ℝ) / (n + 1)) * μ₂ ^ 2 →
      IsMinPHOrder true n μ₁ μ₂ μ₃ ∧
      (μ₂ / μ₁ ^ 2 < ((n + 5 : ℝ) / (n + 2)) → IsMinAPHOrder false (n + 1) μ₁ μ₂ μ₃) ∧
      (((n + 5 : ℝ) / (n + 2)) ≤ μ₂ / μ₁ ^ 2 → IsMinAPHOrder false (n + 2) μ₁ μ₂ μ₃)) ∧
  (∀ (n : ℕ), 1 ≤ n → ∃ μ₁ μ₂ μ₃ : ℝ,
    IsMinPHOrder true n μ₁ μ₂ μ₃ ∧ IsMinAPHOrder false (n + 2) μ₁ μ₂ μ₃)

end TruthMines.Results.CyclicPhaseMomentMatching
