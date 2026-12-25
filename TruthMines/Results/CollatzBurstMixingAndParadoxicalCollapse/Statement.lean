module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Statements for Collatz Burst Mixing, Map Balance, and Valuation-Reserve Collapse

Self-contained definitions and headline claims for
`TruthMines.Results.CollatzBurstMixingAndParadoxicalCollapse`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.CollatzBurstMixingAndParadoxicalCollapse

open scoped BigOperators

/-- Exact `2`-adic valuation `v₂(n)` (`0` when `n = 0`), defined directly by well-founded
halving recursion. -/
def twoValuation : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        twoValuation ((n + 1) / 2) + 1
      else
        0

/-- Odd part `n / 2 ^ v₂(n)` of a natural number `n`. -/
def oddPart (n : ℕ) : ℕ :=
  n / 2 ^ twoValuation n

/-- Syracuse halving exponent `v₂(3 n + 1)`. -/
def syracuseHalving (n : ℕ) : ℕ :=
  twoValuation (3 * n + 1)

/-- Compressed odd-to-odd Syracuse map `S(n) = (3 n + 1) / 2 ^ v₂(3 n + 1)`. -/
def syracuseStep (n : ℕ) : ℕ :=
  oddPart (3 * n + 1)

/-- `step`-fold iterate of `syracuseStep` starting from `n`. -/
def syracuseOrbit (n step : ℕ) : ℕ :=
  (syracuseStep^[step]) n

/-- Cumulative Syracuse halvings `V_K(n) = ∑_{i < K} v₂(3 S^i(n) + 1)`. -/
def cumulativeHalvings (n steps : ℕ) : ℕ :=
  ∑ idx ∈ Finset.range steps, syracuseHalving (syracuseOrbit n idx)

/-- Burst indicator `X(n) = 1[v₂(3 n + 1) ≥ 2]` on odd integers (`arXiv:2603.25753v1`, Eq. 1). -/
def isBurstOdd (n : ℕ) : Bool :=
  decide (2 ≤ syracuseHalving n)

/-- Gap indicator `1 - X(n) = 1[v₂(3 n + 1) = 1]` on odd integers. -/
def isGapOdd (n : ℕ) : Bool :=
  decide (syracuseHalving n = 1)

/-- `step` is a burst-ending time in the Syracuse orbit of `n` (`X_step = 1` and `X_{step+1} = 0`). -/
def isBurstEndingStep (n step : ℕ) : Bool :=
  isBurstOdd (syracuseOrbit n step) && isGapOdd (syracuseOrbit n (step + 1))

/-- Decidable predicate for a residue `r` whose burst-end gap initiation is determined modulo
`2 ^ depth` (`2 ≤ v₂(3 r + 1) ≤ depth - 2` and `S(r) % 4 = 3`). -/
def isDepthGapBurst (depth r : ℕ) : Bool :=
  decide (2 ≤ syracuseHalving r ∧ syracuseHalving r + 2 ≤ depth ∧ syracuseStep r % 4 = 3)

/-- Short-gap (`S(r) % 8 = 3`) depth-determined burst residue predicate. -/
def isDepthShortGapBurst (depth r : ℕ) : Bool :=
  isDepthGapBurst depth r && decide (syracuseStep r % 8 = 3)

/-- Long-gap (`S(r) % 8 = 7`) depth-determined burst residue predicate. -/
def isDepthLongGapBurst (depth r : ℕ) : Bool :=
  isDepthGapBurst depth r && decide (syracuseStep r % 8 = 7)

/-- Finset of depth-determined gap-initiating burst residues in `{0, ..., 2 ^ depth - 1}`. -/
def depthGapBurstResidues (depth : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ depth)).filter (fun r => isDepthGapBurst depth r = true)

/-- Finset of short-gap (`S(r) % 8 = 3`) burst residues in `{0, ..., 2 ^ depth - 1}`. -/
def depthShortGapResidues (depth : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ depth)).filter (fun r => isDepthShortGapBurst depth r = true)

/-- Finset of long-gap (`S(r) % 8 = 7`) burst residues in `{0, ..., 2 ^ depth - 1}`. -/
def depthLongGapResidues (depth : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ depth)).filter (fun r => isDepthLongGapBurst depth r = true)

/-- Finset of burst-ending times `t < stopStep` along the Syracuse orbit of `n`. -/
def orbitBurstEndSteps (n stopStep : ℕ) : Finset ℕ :=
  (Finset.range stopStep).filter (fun t => isBurstEndingStep n t = true)

/-- Dominant `n_t ≡ 1 (mod 8)` burst-ending times `t < stopStep` (`arXiv:2603.25753v1`, §5.9). -/
def dominantMod32BurstEnds (n stopStep : ℕ) : Finset ℕ :=
  (orbitBurstEndSteps n stopStep).filter (fun t => syracuseOrbit n t % 8 = 1)

/-- Subset of dominant burst-ending times landing in `n_t ≡ 9 (mod 32)` (bit `4` equal to `0`). -/
def longGap9Mod32BurstEnds (n stopStep : ℕ) : Finset ℕ :=
  (dominantMod32BurstEnds n stopStep).filter (fun t => syracuseOrbit n t % 32 = 9)

/-- Exact cross-multiplied statement of Edward Y. Chang's March 2026 One-Bit Orbit-Mixing Open
Problem (`arXiv:2603.25753v1`, §5.9 Open Problem Eq. 16). -/
def ChangOneBitBurstEndBalanceStatement : Prop :=
  ∃ (numDelta denDelta : ℕ), 2 * numDelta < denDelta ∧
    ∀ (n stopStep : ℕ),
      2 ^ 68 < n →
      n % 2 = 1 →
      syracuseOrbit n stopStep = 1 →
      (∀ t < stopStep, 1 < syracuseOrbit n t) →
      1 ≤ (dominantMod32BurstEnds n stopStep).card →
      denDelta * (dominantMod32BurstEnds n stopStep).card ≤
        2 * denDelta * (longGap9Mod32BurstEnds n stopStep).card +
          2 * numDelta * (dominantMod32BurstEnds n stopStep).card ∧
      2 * denDelta * (longGap9Mod32BurstEnds n stopStep).card ≤
        (denDelta + 2 * numDelta) * (dominantMod32BurstEnds n stopStep).card

/-- **Chang's One-Bit Orbit-Mixing Open Problem (`arXiv:2603.25753v1`, §5.9 Eq. 16)** (refuted). -/
def ChangDominantModThirtyTwoBurstEndBalanceQuestion : Prop :=
  ChangOneBitBurstEndBalanceStatement

/-- Unconditional refutation of `ChangDominantModThirtyTwoBurstEndBalanceQuestion`. -/
def Claim.changDominantModThirtyTwoBurstEndBalanceQuestion_refuted : Prop :=
  ¬ ChangDominantModThirtyTwoBurstEndBalanceQuestion

/-- **Chang's All-Depth Map Balance and Mod-`32` Dominant-Class Dichotomy Theorem**. -/
def ChangAllDepthMapBalanceAndParityAlternationSettlement : Prop :=
  (∀ n : ℕ,
    (n % 32 = 9 →
      syracuseStep n % 8 = 7 ∧
      isGapOdd (syracuseStep n) = true ∧
      isGapOdd (syracuseStep (syracuseStep n)) = true) ∧
    (n % 32 = 25 →
      syracuseStep n % 8 = 3 ∧
      isGapOdd (syracuseStep n) = true ∧
      isBurstOdd (syracuseStep (syracuseStep n)) = true)) ∧
  (∀ {r depth : ℕ}, syracuseHalving r + 2 ≤ depth →
    ∀ lift : ℕ,
      syracuseHalving (r + 2 ^ depth * lift) = syracuseHalving r ∧
      syracuseStep (r + 2 ^ depth * lift) % 4 = syracuseStep r % 4 ∧
      (syracuseHalving r + 3 ≤ depth →
        syracuseStep (r + 2 ^ depth * lift) % 8 = syracuseStep r % 8)) ∧
  (∀ depth : ℕ, 5 ≤ depth →
    (depthGapBurstResidues depth).card = 2 ^ (depth - 3) - 1 ∧
    ((depthShortGapResidues depth).card : ℤ) - ((depthLongGapResidues depth).card : ℤ) =
      if depth % 2 = 1 then 1 else -1)

/-- Unconditional proof of `ChangAllDepthMapBalanceAndParityAlternationSettlement`. -/
def Claim.changAllDepthMapBalanceAndParityAlternationSettlement_proved : Prop :=
  ChangAllDepthMapBalanceAndParityAlternationSettlement

/-- **Dual-Polarity Convergent Extremes, Two-Sided `3`-Adic Exponent Bracket, and Floor-Sustained
Diophantine Collapse Theorem**. -/
def ChangDualPolarityConvergentExtremesAndApertureSettlement : Prop :=
  (∀ {a b : ℕ}, a % 3 ≠ 0 → b % 3 ≠ 0 →
    ∀ k minExp : ℕ, 1 ≤ k →
      ∃ exp : ℕ, minExp ≤ exp ∧ exp < minExp + 2 * 3 ^ (k - 1) ∧ 3 ^ k ∣ a * 2 ^ exp + b) ∧
  (∀ minStart minBurstEnds : ℕ,
    ∃ n stopStep : ℕ,
      minStart < n ∧ n % 2 = 1 ∧ syracuseOrbit n stopStep = 1 ∧
      (∀ t < stopStep, 1 < syracuseOrbit n t) ∧
      minBurstEnds ≤ (dominantMod32BurstEnds n stopStep).card ∧
      1 ≤ (dominantMod32BurstEnds n stopStep).card ∧
      orbitBurstEndSteps n stopStep = dominantMod32BurstEnds n stopStep ∧
      longGap9Mod32BurstEnds n stopStep = ∅) ∧
  (∀ minStart minBurstEnds : ℕ,
    ∃ n stopStep : ℕ,
      minStart < n ∧ n % 2 = 1 ∧ syracuseOrbit n stopStep = 1 ∧
      (∀ t < stopStep, 1 < syracuseOrbit n t) ∧
      minBurstEnds ≤ (dominantMod32BurstEnds n stopStep).card ∧
      1 ≤ (dominantMod32BurstEnds n stopStep).card ∧
      orbitBurstEndSteps n stopStep = dominantMod32BurstEnds n stopStep ∧
      longGap9Mod32BurstEnds n stopStep =
        dominantMod32BurstEnds n stopStep) ∧
  (∀ {n steps : ℕ}, 1 ≤ n → (∀ t ≤ steps, n ≤ syracuseOrbit n t) →
    2 ^ cumulativeHalvings n steps * n ^ steps ≤ (3 * n + 1) ^ steps ∧
    (1 ≤ steps → 2 * steps ≤ cumulativeHalvings n steps → n = 1))

/-- Unconditional proof of `ChangDualPolarityConvergentExtremesAndApertureSettlement`. -/
def Claim.changDualPolarityConvergentExtremesAndApertureSettlement_proved : Prop :=
  ChangDualPolarityConvergentExtremesAndApertureSettlement

end TruthMines.Results.CollatzBurstMixingAndParadoxicalCollapse

end
