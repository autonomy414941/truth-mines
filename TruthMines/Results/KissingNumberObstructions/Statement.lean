module

public import TruthMines.Core.Analysis.HarmonicTensors

/-!
# Statements for Low-Dimensional Kissing Number Obstructions (`5 ≤ d ≤ 8`)

Self-contained definitions and headline claims for
`TruthMines.Results.KissingNumberObstructions`.
-/

set_option autoImplicit false

noncomputable section

@[expose] public section

namespace TruthMines.Results.KissingNumberObstructions

open TruthMines.Core.Analysis
open scoped Classical

/-- A finite set `X ⊂ S^(d-1) ⊂ ℝ^d` is a kissing configuration if every vector in `X` has unit
Euclidean norm and distinct vectors in `X` have inner product at most `1 / 2`. -/
def IsKissingConfiguration (d : ℕ) (X : Finset (Fin d → ℝ)) : Prop :=
  (∀ x ∈ X, euclidDot x x = 1) ∧
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → euclidDot x y ≤ 1 / 2

/-- The maximal antipodal subset `{x ∈ X | -x ∈ X}` of `X`. -/
def antipodalPart {d : ℕ} (X : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  X.filter fun x => -x ∈ X

/-- **Quantitative near-antipodal pair cap in dimension 5 (`p ≤ 20` for `ε ≤ 1 / 8000`)**. -/
def DimensionFiveNearAntipodalPairCapTwenty : Prop :=
  ∀ (p : ℕ) (X : Finset (Fin 5 → ℝ)), IsKissingConfiguration 5 X →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 8000 →
      ∀ (x y : Fin p → Fin 5 → ℝ),
        (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, euclidDot (x i) (y i) ≤ -1 + ε) →
        Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 5 → ℝ))) →
        p ≤ 20

def Claim.dimension5NearAntipodalPairCap20_proved : Prop :=
  DimensionFiveNearAntipodalPairCapTwenty

/-- **Quantitative near-antipodal pair caps in dimensions 6, 7, and 8**. -/
def NearAntipodalPairCapsDimensionsSixThroughEight : Prop :=
  (∀ (p : ℕ) (X : Finset (Fin 6 → ℝ)), IsKissingConfiguration 6 X →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 190 →
      ∀ (x y : Fin p → Fin 6 → ℝ),
        (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, euclidDot (x i) (y i) ≤ -1 + ε) →
        Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 6 → ℝ))) →
        p ≤ 36) ∧
  (∀ (p : ℕ) (X : Finset (Fin 7 → ℝ)), IsKissingConfiguration 7 X →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 525 →
      ∀ (x y : Fin p → Fin 7 → ℝ),
        (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, euclidDot (x i) (y i) ≤ -1 + ε) →
        Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 7 → ℝ))) →
        p ≤ 63) ∧
  (∀ (p : ℕ) (X : Finset (Fin 8 → ℝ)), IsKissingConfiguration 8 X →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 1940 →
      ∀ (x y : Fin p → Fin 8 → ℝ),
        (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, euclidDot (x i) (y i) ≤ -1 + ε) →
        Function.Injective (fun i : Fin p => ({x i, y i} : Finset (Fin 8 → ℝ))) →
        p ≤ 120)

def Claim.nearAntipodalPairCapsDimensions6Through8_proved : Prop :=
  NearAntipodalPairCapsDimensionsSixThroughEight

/-- **Above-`E₆` antipodal pair caps in dimension 6 (`73 ≤ |X| ≤ 76`)**. -/
def DimensionSixAboveRecordAntipodalPairCaps : Prop :=
  (∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X →
    73 ≤ X.card → (antipodalPart X).card ≤ 56) ∧
  (∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X →
    74 ≤ X.card → (antipodalPart X).card ≤ 48) ∧
  (∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X →
    75 ≤ X.card → (antipodalPart X).card ≤ 42) ∧
  (∀ X : Finset (Fin 6 → ℝ), IsKissingConfiguration 6 X →
    76 ≤ X.card → (antipodalPart X).card ≤ 38)

def Claim.dimension6AboveRecordAntipodalPairCaps_proved : Prop :=
  DimensionSixAboveRecordAntipodalPairCaps

/-- **Above-`E₇` antipodal pair caps in dimension 7 (`127 ≤ |X| ≤ 132`)**. -/
def DimensionSevenAboveRecordAntipodalPairCaps : Prop :=
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    127 ≤ X.card → (antipodalPart X).card ≤ 110) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    128 ≤ X.card → (antipodalPart X).card ≤ 102) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    129 ≤ X.card → (antipodalPart X).card ≤ 96) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    130 ≤ X.card → (antipodalPart X).card ≤ 92) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    131 ≤ X.card → (antipodalPart X).card ≤ 88) ∧
  (∀ X : Finset (Fin 7 → ℝ), IsKissingConfiguration 7 X →
    132 ≤ X.card → (antipodalPart X).card ≤ 84)

def Claim.dimension7AboveRecordAntipodalPairCaps_proved : Prop :=
  DimensionSevenAboveRecordAntipodalPairCaps

end TruthMines.Results.KissingNumberObstructions

end
