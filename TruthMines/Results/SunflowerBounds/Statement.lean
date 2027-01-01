module

public import TruthMines.Core.Combinatorics.ChvatalHanson
public import Mathlib.Data.Finset.Card

/-! # Statements for Rank-3 Sunflower Upper and Lower Bounds -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.SunflowerBounds

open TruthMines.Core.Combinatorics.ChvatalHanson

/-- A family `F` of finite sets is `3`-uniform if every member has cardinality `3`. -/
def IsThreeUniform {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∀ T ∈ F, T.card = 3

/-- A family `S` of finite sets is a sunflower (or `Δ`-system) if there exists a core `C`
such that every two distinct members of `S` intersect in `C`. -/
def IsSunflower {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∃ C : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C

/-- A family `F` is `r`-sunflower-free if it contains no `r`-element subfamily forming a
sunflower. -/
def IsSunflowerFree {α : Type*} [DecidableEq α] (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, S.card = r → ¬ IsSunflower S

/-- Maximum vertex degree bound `h(D) = C(D, D)` from Chvátal–Hanson. -/
def sunflowerH (D : ℕ) : ℕ :=
  chvatalHanson D D

/-- Reduced link edge bound `g(D) = C(D, D - 1)` from Chvátal–Hanson. -/
def sunflowerG (D : ℕ) : ℕ :=
  chvatalHanson D (D - 1)

/-- Closed-neighborhood upper bound `B(D) = ⌊(3h(D) + 3g(D) - 1) / 2⌋`. -/
def sunflowerB (D : ℕ) : ℕ :=
  (3 * sunflowerH D + 3 * sunflowerG D - 1) / 2

/-- Case-0 upper bound (`0` large anchors): `⌊D(B(D) + 4D) / 2⌋`. -/
def boundNone (D : ℕ) : ℕ :=
  (D * (sunflowerB D + 4 * D)) / 2

/-- Case-1 upper bound (`1` large anchor):
`min(⌊(D·B(D) + (D - 1)·4D + h(D)) / 2⌋, h(D) + ⌊(D - 1)(B(D) + h(D)) / 2⌋)`. -/
def boundOne (D : ℕ) : ℕ :=
  min ((D * sunflowerB D + (D - 1) * (4 * D) + sunflowerH D) / 2)
      (sunflowerH D + ((D - 1) * (sunflowerB D + sunflowerH D)) / 2)

/-- Case-2 upper bound (`≥ 2` large anchors):
`2h(D) + ⌊(D - 2)(B(D) + h(D)) / 2⌋`. -/
def boundTwo (D : ℕ) : ℕ :=
  2 * sunflowerH D + ((D - 2) * (sunflowerB D + sunflowerH D)) / 2

/-- Combined upper bound on `|F|` for any `3`-uniform `(D + 1)`-sunflower-free family (`D ≥ 4`). -/
def sunflowerUpperBound (D : ℕ) : ℕ :=
  max (boundNone D) (max (boundOne D) (boundTwo D))

/-- Numerator and denominator of the bound on twice the family size per anchor.
At a useful step the two weights make the coefficients of retained and
removed anchors equal. If either weight would be nonpositive, skip the step. -/
def deletionRatio (D : ℕ) : ℕ → ℕ × ℕ
  | 0 => (sunflowerB D + sunflowerH D, 1)
  | k + 1 =>
    let p := deletionRatio D k
    let h := sunflowerH D
    let t := (2 * (4 * 2 ^ k) - 2) * D
    if 2 * h * p.2 < p.1 ∧ t < h then
      let x := p.1 - 2 * h * p.2
      let y := h - t
      (x * (sunflowerB D + t) + y * p.1, x + y * p.2)
    else p

/-- An explicit bound for every depth. One can minimize over depths and
combine it with the older bound for small petal counts. -/
def iteratedUpperBound (D k : ℕ) : ℕ :=
  D * (deletionRatio D k).1 / (2 * (deletionRatio D k).2)

/-- Five-petal rank-3 sunflower bounds `86 ≤ f(3, 5) ≤ 132`. -/
def Claim.rankThreeFivePetalSunflowerBounds : Prop :=
  (∃ F : Finset (Finset (Fin 22)), IsThreeUniform F ∧ IsSunflowerFree 5 F ∧ F.card = 86) ∧
  (∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    IsThreeUniform F → IsSunflowerFree 5 F → F.card ≤ 132)

/-- Six-petal rank-3 sunflower upper bound `f(3, 6) ≤ 232`. -/
def Claim.rankThreeSixPetalSunflowerUpperBound : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    IsThreeUniform F → IsSunflowerFree 6 F → F.card ≤ 232

/-- Seven-petal rank-3 sunflower bounds `266 ≤ f(3, 7) ≤ 417`. -/
def Claim.rankThreeSevenPetalSunflowerBounds : Prop :=
  (∃ F : Finset (Finset (Fin 44)), IsThreeUniform F ∧ IsSunflowerFree 7 F ∧ F.card = 266) ∧
  (∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    IsThreeUniform F → IsSunflowerFree 7 F → F.card ≤ 417)

/-- Explicit upper bounds at all depths and a strict improvement from eleven petals on. -/
def Claim.rankThreeIteratedSunflowerBounds : Prop :=
  ∀ D : ℕ, 4 ≤ D →
    (∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
      IsThreeUniform F → IsSunflowerFree (D + 1) F →
      (∀ k, F.card ≤ iteratedUpperBound D k) ∧
      (∀ n, D ≤ n * n → 4 * F.card ≤ D ^ 2 * (6 * D + 6 + 7 * n))) ∧
    (10 ≤ D → iteratedUpperBound D 1 < sunflowerUpperBound D ∧
      iteratedUpperBound D 1 < D * (3 * sunflowerH D + sunflowerG D - 1) / 2)

/-- Comparisons in the module README, in the order (Axante et al., earlier
repository bound, iterated bound). The parameter `D` is the petal count minus one. -/
def Claim.iterated_bound_values : Prop :=
  let bounds := fun D k => (D * (3 * sunflowerH D + sunflowerG D - 1) / 2,
    sunflowerUpperBound D, iteratedUpperBound D k)
  bounds 10 1 = (2120, 1888, 1885) ∧
  bounds 11 1 = (2706, 2443, 2415) ∧
  bounds 12 1 = (3630, 3292, 3187) ∧
  bounds 20 1 = (16490, 15546, 14162) ∧
  bounds 50 2 = (253100, 247188, 208545) ∧
  bounds 100 2 = (2012450, 1988726, 1617951) ∧
  bounds 1000 4 = (2001249500, 1998874751, 1536814908)

end TruthMines.Results.SunflowerBounds
