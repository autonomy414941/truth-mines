module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Statements for Cyclic Lonely Positive-Definite Tiles, Prime-Triple Phase Transitions, and `1D` Non-Spectrality

Core definitions for finite cyclic weak/positive-definite tiling and spectrality (`cyclicPhase`,
`cyclicChar`, `cyclicConv`, `cyclicFourier`, `cyclicSetFourier`, `IsWeakComplement`,
`IsPositiveDefiniteComplement`, `IsPdWeakTile`, `IsCyclicTileComplement`, `IsCyclicTile`,
`IsCyclicSpectrum`, `IsCyclicSpectral`, `IsLonelyPdTile`), continuous `L²(Ω_A)` spectrality
(`unitIntervalUnion`, `realExpWave`, `IsRealUnitIntervalSpectrum`, `IsRealUnitIntervalSpectral`),
the prime-triple branch tiles and Pullagurla's `60`-element cyclic and real anchor sets, together
with the five closed `Claim.*` propositions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.FugledeLonelyPdTiles

open scoped BigOperators
open MeasureTheory

/-- Complex root-of-unity phase `exp(2π i m / n)` at modulus `n` and integer exponent `m`. -/
noncomputable def cyclicPhase (n : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (n : ℂ))

/-- Canonical additive character `(k, x) ↦ exp(-2π i · k.val · x.val / n)` on `ZMod n`. -/
noncomputable def cyclicChar (n : ℕ) (freq elem : ZMod n) : ℂ :=
  cyclicPhase n (-((freq.val * elem.val : ℕ) : ℤ))

/-- Cyclic convolution `(w * 1_A)(x) = ∑_{a ∈ A} w(x - a)` on `ZMod n`. -/
def cyclicConv (n : ℕ) (weight : ZMod n → ℝ) (support : Finset (ZMod n))
    (shift : ZMod n) : ℝ :=
  ∑ elem ∈ support, weight (shift - elem)

/-- Discrete Fourier transform `ŵ(k) = ∑_{x ∈ ZMod n} w(x) exp(-2π i k x / n)` of a real weight on
`ZMod n`. -/
noncomputable def cyclicFourier (n : ℕ) [NeZero n] (weight : ZMod n → ℝ) (freq : ZMod n) : ℂ :=
  ∑ elem : ZMod n, (weight elem : ℂ) * cyclicChar n freq elem

/-- Discrete Fourier transform `1̂_A(k) = ∑_{a ∈ A} exp(-2π i k a / n)` of a subset `A ⊆ ZMod n`. -/
noncomputable def cyclicSetFourier (n : ℕ) (support : Finset (ZMod n)) (freq : ZMod n) : ℂ :=
  ∑ elem ∈ support, cyclicChar n freq elem

/-- A nonnegative weight `w : ZMod n → ℝ` with `w(0) = 1` is a weak complement to `A ⊆ ZMod n` when
`1_A * w = 1` everywhere on `ZMod n`. -/
def IsWeakComplement (n : ℕ) (support : Finset (ZMod n)) (weight : ZMod n → ℝ) : Prop :=
  (∀ elem : ZMod n, 0 ≤ weight elem) ∧
    weight 0 = 1 ∧
    ∀ shift : ZMod n, cyclicConv n weight support shift = 1

/-- A positive-definite weak complement on `ZMod n` is a weak complement whose discrete Fourier
transform is real and nonnegative everywhere on the dual group. -/
def IsPositiveDefiniteComplement (n : ℕ) [NeZero n] (support : Finset (ZMod n))
    (weight : ZMod n → ℝ) : Prop :=
  IsWeakComplement n support weight ∧
    ∀ freq : ZMod n,
      (cyclicFourier n weight freq).im = 0 ∧ 0 ≤ (cyclicFourier n weight freq).re

/-- `A ⊆ ZMod n` is a positive-definite weak tile (`pd-tile`) if it admits a positive-definite weak
complement on `ZMod n`. -/
def IsPdWeakTile (n : ℕ) [NeZero n] (support : Finset (ZMod n)) : Prop :=
  ∃ weight : ZMod n → ℝ, IsPositiveDefiniteComplement n support weight

/-- Direct-sum translational tiling `A ⊕ B = ZMod n`. -/
def IsCyclicTileComplement (n : ℕ) (tile complement : Finset (ZMod n)) : Prop :=
  tile.card * complement.card = n ∧
    ∀ target : ZMod n,
      ∃! pair : ZMod n × ZMod n,
        pair.1 ∈ tile ∧ pair.2 ∈ complement ∧ pair.1 + pair.2 = target

/-- `A ⊆ ZMod n` tiles `ZMod n` by translation. -/
def IsCyclicTile (n : ℕ) (tile : Finset (ZMod n)) : Prop :=
  ∃ complement : Finset (ZMod n), IsCyclicTileComplement n tile complement

/-- `Λ ⊆ ZMod n` is a cyclic spectrum for `A ⊆ ZMod n` if `A` is nonempty, `|Λ| = |A|`, and distinct
frequencies in `Λ` have mutually orthogonal character restrictions on `A`. -/
def IsCyclicSpectrum (n : ℕ) (support spectrum : Finset (ZMod n)) : Prop :=
  support.Nonempty ∧
    spectrum.card = support.card ∧
    ∀ leftFreq ∈ spectrum, ∀ rightFreq ∈ spectrum,
      leftFreq ≠ rightFreq → cyclicSetFourier n support (leftFreq - rightFreq) = 0

/-- `A ⊆ ZMod n` is spectral in `ZMod n` if it admits a cyclic spectrum. -/
def IsCyclicSpectral (n : ℕ) (support : Finset (ZMod n)) : Prop :=
  ∃ spectrum : Finset (ZMod n), IsCyclicSpectrum n support spectrum

/-- Following Fan and Kiss (`arXiv:2612.15147v1`), `A ⊆ ZMod n` is a lonely positive-definite tile
if it positive-definitely weak-tiles `ZMod n` yet neither tiles `ZMod n` by translation nor is
spectral in `ZMod n`. -/
def IsLonelyPdTile (n : ℕ) [NeZero n] (support : Finset (ZMod n)) : Prop :=
  IsPdWeakTile n support ∧ ¬ IsCyclicTile n support ∧ ¬ IsCyclicSpectral n support

/-- Separated open unit-interval union `Ω_A = ⋃_{a ∈ A} (a, a + 1) ⊂ ℝ` indexed by integer left
endpoints `A ⊂ ℤ`. -/
def unitIntervalUnion (anchors : Finset ℤ) : Set ℝ :=
  ⋃ anchor ∈ anchors, Set.Ioo (anchor : ℝ) ((anchor : ℝ) + 1)

/-- Continuous exponential wave `x ↦ exp(2π i ξ x)` on `ℝ`. -/
noncomputable def realExpWave (freq : ℝ) (pos : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (freq : ℂ) * (pos : ℂ))

/-- `Λ ⊆ ℝ` is a continuous `L²(Ω_A)`-spectrum for `Ω_A = ⋃_{a ∈ A} (a, a + 1)` when `A` is
nonempty, distinct frequencies in `Λ` yield orthogonal exponential waves on `Ω_A`, and no nonzero
function in `L²(Ω_A)` is orthogonal to all exponential waves `{exp(2π i ξ ·) : ξ ∈ Λ}`. -/
def IsRealUnitIntervalSpectrum (anchors : Finset ℤ) (spectrum : Set ℝ) : Prop :=
  anchors.Nonempty ∧
    (∀ leftFreq ∈ spectrum, ∀ rightFreq ∈ spectrum, leftFreq ≠ rightFreq →
      ∫ pos in unitIntervalUnion anchors,
        realExpWave leftFreq pos * star (realExpWave rightFreq pos) = 0) ∧
    ∀ fn : ℝ → ℂ,
      MemLp fn 2 (volume.restrict (unitIntervalUnion anchors)) →
      (∀ freq ∈ spectrum,
        ∫ pos in unitIntervalUnion anchors, fn pos * star (realExpWave freq pos) = 0) →
      fn =ᵐ[volume.restrict (unitIntervalUnion anchors)] 0

/-- `Ω_A = ⋃_{a ∈ A} (a, a + 1) ⊂ ℝ` is spectral in `L²(Ω_A)` over arbitrary real frequency sets
`Λ ⊆ ℝ`. -/
def IsRealUnitIntervalSpectral (anchors : Finset ℤ) : Prop :=
  ∃ spectrum : Set ℝ, IsRealUnitIntervalSpectrum anchors spectrum

/-- Interval tile `{0, 1, ..., prime - 1} ⊂ ZMod (prime ^ 2)` of cardinality `prime`. -/
def primeIntervalTile (prime : ℕ) : Finset (ZMod (prime ^ 2)) :=
  (Finset.range prime).image Nat.cast

/-- Subgroup tile `prime · ZMod (prime ^ 2) = {0, prime, ..., prime(prime - 1)}` of cardinality
`prime`. -/
def primeSubgroupTile (prime : ℕ) : Finset (ZMod (prime ^ 2)) :=
  (Finset.range prime).image (fun idx => ((prime * idx : ℕ) : ZMod (prime ^ 2)))

/-- Ordered triple of primes `2 ≤ p < q < r`. -/
structure PrimeTriple where
  p : ℕ
  q : ℕ
  r : ℕ
  hp : Nat.Prime p
  hq : Nat.Prime q
  hr : Nat.Prime r
  hpq : p < q
  hqr : q < r

/-- Squared product modulus `M = p² q² r²`. -/
def tripleMod (T : PrimeTriple) : ℕ :=
  T.p ^ 2 * T.q ^ 2 * T.r ^ 2

instance instNeZeroTripleMod (T : PrimeTriple) : NeZero (tripleMod T) :=
  ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 T.hp.ne_zero) (pow_ne_zero 2 T.hq.ne_zero))
    (pow_ne_zero 2 T.hr.ne_zero)⟩

/-- Spatial CRT projection `ZMod (p² q² r²) → ZMod p² × ZMod q² × ZMod r²`. -/
def tripleProj (T : PrimeTriple) (elem : ZMod (tripleMod T)) :
    ZMod (T.p ^ 2) × ZMod (T.q ^ 2) × ZMod (T.r ^ 2) :=
  ((elem.val : ZMod (T.p ^ 2)), (elem.val : ZMod (T.q ^ 2)), (elem.val : ZMod (T.r ^ 2)))

/-- First branch tile `I_p × I_q × H_r ⊂ ZMod (p² q² r²)` of cardinality `p q r`. -/
def firstBranchTile (T : PrimeTriple) : Finset (ZMod (tripleMod T)) :=
  Finset.univ.filter fun elem =>
    (tripleProj T elem).1 ∈ primeIntervalTile T.p ∧
      (tripleProj T elem).2.1 ∈ primeIntervalTile T.q ∧
      (tripleProj T elem).2.2 ∈ primeSubgroupTile T.r

/-- Second branch tile `H_p × H_q × I_r ⊂ ZMod (p² q² r²)` of cardinality `p q r`. -/
def secondBranchTile (T : PrimeTriple) : Finset (ZMod (tripleMod T)) :=
  Finset.univ.filter fun elem =>
    (tripleProj T elem).1 ∈ primeSubgroupTile T.p ∧
      (tripleProj T elem).2.1 ∈ primeSubgroupTile T.q ∧
      (tripleProj T elem).2.2 ∈ primeIntervalTile T.r

/-- Doubling map `elem ↦ 2 * elem.val` from `ZMod modulus` into even residues of `ZMod (2 * modulus)`. -/
def evenDoubledEmbed (modulus : ℕ) (elem : ZMod modulus) : ZMod (2 * modulus) :=
  ((2 * elem.val : ℕ) : ZMod (2 * modulus))

/-- Shifted doubling map `elem ↦ 2 * elem.val + 1` into odd residues of `ZMod (2 * modulus)`. -/
def oddDoubledEmbed (modulus : ℕ) (elem : ZMod modulus) : ZMod (2 * modulus) :=
  ((2 * elem.val + 1 : ℕ) : ZMod (2 * modulus))

/-- Interleaved subset `2 · firstSet ∪ (2 · secondSet + 1) ⊆ ZMod (2 * modulus)`. -/
def interleavedTile (modulus : ℕ) (firstSet secondSet : Finset (ZMod modulus)) :
    Finset (ZMod (2 * modulus)) :=
  firstSet.image (evenDoubledEmbed modulus) ∪ secondSet.image (oddDoubledEmbed modulus)

/-- Odd prime pair `(q, r)` with `3 ≤ q < r < 2 * q`. -/
structure BertrandOddPrimePair where
  q : ℕ
  r : ℕ
  hq : Nat.Prime q
  hr : Nat.Prime r
  h3Le : 3 ≤ q
  hLt : q < r
  hLtDouble : r < 2 * q

/-- Associated prime triple `(2, q, r)` satisfying `r < p * q = 2 * q`. -/
def BertrandOddPrimePair.toPrimeTriple (P : BertrandOddPrimePair) : PrimeTriple where
  p := 2
  q := P.q
  r := P.r
  hp := Nat.prime_two
  hq := P.hq
  hr := P.hr
  hpq := by have := P.h3Le; omega
  hqr := P.hLt

/-- Cyclic ambient order `8 q² r² = 2 * tripleMod (2, q, r)`. -/
abbrev bertrandModulus (P : BertrandOddPrimePair) : ℕ :=
  2 * tripleMod P.toPrimeTriple

/-- The interleaved subset `2 · A₁ ∪ (2 · A₂ + 1) ⊆ ZMod (8 q² r²)` of cardinality `4 q r`. -/
def bertrandLonelyTile (P : BertrandOddPrimePair) : Finset (ZMod (bertrandModulus P)) :=
  interleavedTile (tripleMod P.toPrimeTriple)
    (firstBranchTile P.toPrimeTriple) (secondBranchTile P.toPrimeTriple)

/-- Minimal Bertrand odd-prime pair `(q, r) = (3, 5)`, giving `ZMod 1800` and size `60`. -/
def minimalBertrandPair : BertrandOddPrimePair where
  q := 3
  r := 5
  hq := by decide
  hr := by decide
  h3Le := by decide
  hLt := by decide
  hLtDouble := by decide

/-- Pullagurla's `60`-element subset `2 · A₁ ∪ (2 · A₂ + 1) ⊆ ZMod 1800`. -/
def pullagurlaCyclicTile : Finset (ZMod 1800) :=
  bertrandLonelyTile minimalBertrandPair

/-- Base residues `{0, 20, 45, 65, 100, 145}` of `A₁`. -/
def baseFirstAnchors : Finset ℕ := {0, 20, 45, 65, 100, 145}

/-- Arithmetic progression `{0, 180, 360, 540, 720}` of `A₁`. -/
def stepFirstAnchors : Finset ℕ := {0, 180, 360, 540, 720}

/-- Base residues `{0, 54, 78, 102, 126, 150, 204, 228, 252, 276}` of `A₂`. -/
def baseSecondAnchors : Finset ℕ := {0, 54, 78, 102, 126, 150, 204, 228, 252, 276}

/-- Arithmetic progression `{0, 300, 600}` of `A₂`. -/
def stepSecondAnchors : Finset ℕ := {0, 300, 600}

/-- Pullagurla's `30`-element first component `A₁ ⊂ ℕ`. -/
def firstSubAnchors : Finset ℕ :=
  (stepFirstAnchors ×ˢ baseFirstAnchors).image fun pair => pair.1 + pair.2

/-- Pullagurla's `30`-element second component `A₂ ⊂ ℕ`. -/
def secondSubAnchors : Finset ℕ :=
  (stepSecondAnchors ×ˢ baseSecondAnchors).image fun pair => pair.1 + pair.2

/-- Canonical `[0, 1800)` left endpoints `A_can = 2 A₁ ∪ (2 A₂ + 1) ⊂ ℤ` (`|A_can| = 60`). -/
def pullagurlaCanonicalAnchors : Finset ℤ :=
  firstSubAnchors.image (fun a : ℕ => ((2 * a : ℕ) : ℤ)) ∪
    secondSubAnchors.image (fun b : ℕ => ((2 * b + 1 : ℕ) : ℤ))

/-- Pullagurla's §4 shifted left endpoints `A_pull = 2 A₁ ∪ (2 A₂ + 1801) ⊂ ℤ` (`|A_pull| = 60`). -/
def pullagurlaShiftedAnchors : Finset ℤ :=
  firstSubAnchors.image (fun a : ℕ => ((2 * a : ℕ) : ℤ)) ∪
    secondSubAnchors.image (fun b : ℕ => ((2 * b + 1801 : ℕ) : ℤ))

/-! ## Claims -/

/-- Negative settlement of Pullagurla's `ZMod 1800` cyclic spectrality question. -/
def Claim.pullagurlaCyclicWitnessSpectralQuestion_refuted : Prop :=
  ¬ IsCyclicSpectral 1800 pullagurlaCyclicTile

/-- Negative settlement of Pullagurla's real `60`-interval union spectrality question. -/
def Claim.pullagurlaReal60IntervalSpectralQuestion_refuted : Prop :=
  ¬ IsRealUnitIntervalSpectral pullagurlaShiftedAnchors

/-- Negative settlement of the canonical `[0, 1800)` `60`-interval union spectrality question. -/
def Claim.pullagurlaCanonical60IntervalSpectralQuestion_refuted : Prop :=
  ¬ IsRealUnitIntervalSpectral pullagurlaCanonicalAnchors

/-- Exact prime-triple phase transition (`r < p * q`) for common positive-definite weak complements. -/
def Claim.primeTripleCommonPdComplementPhaseTransition_proved : Prop :=
  ∀ T : PrimeTriple,
    (∃ weight : ZMod (tripleMod T) → ℝ,
      IsPositiveDefiniteComplement (tripleMod T) (firstBranchTile T) weight ∧
      IsPositiveDefiniteComplement (tripleMod T) (secondBranchTile T) weight) ↔
    T.r < T.p * T.q

/-- Infinite Bertrand family of cyclic lonely pd-tiles and `180×` `ZMod 1800` record. -/
def Claim.infiniteBertrandLonelyPdTilesAndRecord_proved : Prop :=
  (∀ bound : ℕ, ∃ modulus : ℕ, ∃ _ : NeZero modulus,
    ∃ tile : Finset (ZMod modulus),
      bound < modulus ∧ bound < tile.card ∧ IsLonelyPdTile modulus tile) ∧
  IsLonelyPdTile 1800 pullagurlaCyclicTile ∧
  pullagurlaCyclicTile.card = 60

end TruthMines.Results.FugledeLonelyPdTiles
