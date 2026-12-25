module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

/-!
# Statements for Positive Fourier Coefficients of the Green–Sawhney Lower Measure

Defines the killed lower walk from Green–Sawhney (arXiv:2604.28116), its cosine coefficients
`coeff`, the narrow-frequency predicate `Narrow`, and the headline claims `Claim.coeff_lower`
and `Claim.lowerMeasure_modes`.
-/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Topology

namespace TruthMines.Results.Green87LowerMeasure

/-- All distinct subset sums, with one binary choice per entry. -/
def sums : List ℤ → Finset ℤ
  | [] => {0}
  | x :: a => sums a ∪ (sums a).image (x + ·)

/-- The statistic `τ*` at a block boundary, equation (6.1). -/
def tau (a : List ℤ) : ℝ := (sums a).card / (2 : ℝ) ^ a.length

/-- CDF for the rounded location in block `(i, i + 1]`. -/
def cdf (i k : ℕ) : ℝ :=
  min 1 (max 0 ((harmonic k : ℝ) / log 2 - i))

def atom (i k : ℕ) : ℝ := cdf i (k + 1) - cdf i k

/-- Append `j` independent rounded locations from block `(i, i + 1]`.
Index `k` represents the integer `k + 1`. -/
def draws (i : ℕ) (f : List ℤ → ℝ) : ℕ → List ℤ → ℝ
  | 0, a => f a
  | j + 1, a => ∑ k ∈ range (2 ^ (i + 1)), atom i k * draws i f j (((k : ℤ) + 1) :: a)

/-- The lower harmonic function `h'/h'(0)`, solved successively for the
unique upward step in the killed Poisson recurrence (8.5). -/
def renew : ℕ → ℝ
  | 0 => 1
  | n + 1 => exp 1 * renew n - ∑ j ∈ range (n + 1), renew (n - j) / (j + 1).factorial
termination_by n => n
decreasing_by all_goals omega

/-- Expectation killed below `-m`. The flag records a visit to `-m`, so
the retained paths have minimum exactly `-m`. The first argument to `f` at
time `i` is `m + i`. Subtracting the list length gives height above `-m`. -/
def killed (m : ℕ) (f : ℕ → List ℤ → ℝ) : ℕ → ℕ → Bool → List ℤ → ℝ
  | 0, i, hit, a => if hit then f (m + i) a else 0
  | l + 1, i, hit, a =>
    (∑ j ∈ range (m + i + 2 - a.length), draws i
      (killed m f l (i + 1) (hit || (a.length + j == m + i + 1))) j a / j.factorial) / exp 1

def phase (k : ℤ) (x : ℝ) : ℝ := k * (2 * π * (log x / log 2))

def wave (c : ℝ) (k : ℤ) (i : ℕ) (a : List ℤ) : ℝ :=
  renew (i - a.length) * tau a ^ c * cos (phase k (tau a))

/-- The sum from (15.24) through minimum `-M`, divided by `h'(0)`, on a cosine. -/
def coeff (c : ℝ) (L M : ℕ) (k : ℤ) : ℝ :=
  ∑ m ∈ range (M + 1), killed m (wave c k) L 0 (m == 0) []

/-- Every pairwise frequency difference fits in the indicated window. -/
def Narrow (n : ℕ) (s : Finset ℤ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, |((i - j : ℤ) : ℝ)| * 32 ≤ (2 : ℝ) ^ (370 * n)

/-- The exponent in (15.24). -/
def exponent : ℝ := -log (log 2) / log 2

/-- Distinct differences with strictly positive real Fourier coefficient. -/
def modes (C : ℤ → ℝ) (s : Finset ℤ) : Finset ℤ :=
  ((s ×ˢ s).image (fun z => z.1 - z.2)).filter (fun k => 0 < C k)

/-! ## Claims -/

/-- Unconditional finite-cutoff lower bound on the cosine kernel sum. -/
def Claim.coeff_lower : Prop :=
  ∀ {n L : ℕ}, 1 ≤ n → 1060 + 1000 * n ≤ L →
    ∀ {c : ℝ}, c ≤ 1 → ∀ {s : Finset ℤ}, Narrow n s → ∀ (M : ℕ),
    (s.card : ℝ) ^ 2 / 2 * ((1 / 3 : ℝ) ^ 1060 * ((1 / 2 : ℝ) ^ 120) ^ n) ≤
      ∑ z ∈ s ×ˢ s, coeff c L M (z.1 - z.2)

/-- Let `C` be the real Fourier coefficients of `μ'/h'(0)`, specified by the
successive limits in (15.24) and Proposition 15.6. Any nonempty frequency
set of diameter at most `2^(370n)/32` forces this many distinct positive modes
in its difference set. -/
def Claim.lowerMeasure_modes : Prop :=
  ∀ (A : ℕ → ℤ → ℝ) (C : ℤ → ℝ),
    (∀ L k, Tendsto (fun M => coeff exponent L M k) atTop (𝓝 (A L k))) →
    (∀ k, Tendsto (fun L => A L k) atTop (𝓝 (C k))) →
    ∀ (n : ℕ), 1 ≤ n → ∀ (s : Finset ℤ), Narrow n s → s.Nonempty →
    (s.card : ℝ) / 2 * ((1 / 3 : ℝ) ^ 1060 * ((1 / 2 : ℝ) ^ 120) ^ n) ≤
      (modes C s).card * C 0

end TruthMines.Results.Green87LowerMeasure
