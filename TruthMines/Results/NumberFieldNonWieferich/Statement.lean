module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TruthMines.Core.NumberTheory.Arith.Place.Budget
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.AbcRadical

set_option autoImplicit false

/-!
# Statements: Non-Wieferich Primes in Arithmetic Progressions over Number Fields

Public definitions and claim statements for `TruthMines.Results.NumberFieldNonWieferich`.
-/

@[expose] public section

open TruthMines.Core.NumberTheory (logarithmicRadical)

namespace TruthMines.NumberFieldNonWieferich

open scoped Classical NumberField
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith

/-- A finite place `𝔭 : FinPlace K` is **non-Wieferich in base `α`** (`α : 𝓞 K`) if `α ∉ 𝔭.asIdeal`
and `α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∉ 𝔭.asIdeal ^ 2`. -/
def IsNonWieferichPlace {K : Type*} [Field K] [NumberField K] (α : 𝓞 K) (𝔭 : FinPlace K) : Prop :=
  α ∉ 𝔭.asIdeal ∧ α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∉ 𝔭.asIdeal ^ 2

/-- Fixed-field Oesterlé–Masser–Vojta unramified-radical `abc` conjecture on a number field `K`. -/
def NumberFieldAbcOn (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        absoluteLogHeight x ≤ (1 + ε) * logarithmicRadical x + C

/-- Masser's ramified support `𝒬_K(a, b, c) = ∏_{𝔭 : not all ‖a‖_𝔭, ‖b‖_𝔭, ‖c‖_𝔭 equal} N(𝔭)^{e_𝔭}`
of a nonzero triple `(a, b, c) ∈ (Kˣ)³` (Masser 2002; Fellini–Murty, *J. Number Theory* 278 (2026),
§3). -/
noncomputable def masserRamifiedSupport {K : Type*} [Field K] [NumberField K]
    (a b c : K) : ℝ :=
  ∏ᶠ (v : FinPlace K),
    if ¬ (v.abv a = v.abv b ∧ v.abv b = v.abv c) then
      (Ideal.absNorm v.asIdeal : ℝ) ^ v.e
    else 1

/-- Fixed-field Masser `abc` conjecture on `K` (Masser 2002; Fellini–Murty 2026, §3):
for every `ε > 0`, there exists `C_ε > 0` such that for all `a, b, c ∈ K \ {0}` with `a + b = c`,
`Height.mulHeight ![a, b, c] ≤ C_ε * (|(NumberField.discr K : ℝ)| * masserRamifiedSupport a b c) ^ (1 + ε)`. -/
def MasserNumberFieldAbcOn (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
        Height.mulHeight ![a, b, c] ≤
          C * (|(NumberField.discr K : ℝ)| * masserRamifiedSupport a b c) ^ (1 + ε)

/-- The set of base-`α` non-Wieferich finite places `𝔭` of `K` with `Nm(𝔭) ≤ x` and
`Nm(𝔭) ≡ 1 [MOD k]`. -/
def nonWieferichPlacesUpTo {K : Type*} [Field K] [NumberField K]
    (α : 𝓞 K) (k : ℕ) (x : ℝ) : Set (FinPlace K) :=
  {𝔭 : FinPlace K |
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x ∧
    Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧
    IsNonWieferichPlace α 𝔭}

end TruthMines.NumberFieldNonWieferich

namespace TruthMines.Results.NumberFieldNonWieferich.Claim

open scoped NumberField
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.NumberFieldNonWieferich

/-- **Quantitative Progression Lower Bound for Base-`α` Non-Wieferich Places under `abc`**:
Assuming `NumberFieldAbcOn K`, for every algebraic number field `K : Type` (`[Field K]
[NumberField K]`), every `k ≥ 1`, and every nonzero non-root-of-unity `α : 𝓞 K`, there exists
`C ≥ 0` such that for all `x > 0`,
`Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) - C ≤ (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ)`. -/
def numberFieldNonWieferichProgressionBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    NumberFieldAbcOn K →
      ∀ (k : ℕ), 0 < k →
        ∀ (α : 𝓞 K), α ≠ 0 → ¬ IsOfFinOrder α →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ x : ℝ, 0 < x →
              Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) - C ≤
                (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ)

/-- **Masser-`abc` Quantitative Progression Lower Bound for Non-Wieferich Places**:
Assuming `MasserNumberFieldAbcOn K`, the same `≫ log x` progression lower bound holds for every
number field `K`, every `k ≥ 1`, and every nonzero non-root-of-unity `α : 𝓞 K`. -/
def numberFieldNonWieferichProgressionBoundMasser : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    MasserNumberFieldAbcOn K →
      ∀ (k : ℕ), 0 < k →
        ∀ (α : 𝓞 K), α ≠ 0 → ¬ IsOfFinOrder α →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ x : ℝ, 0 < x →
              Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) - C ≤
                (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ)

/-- **Exact `iff` Characterization of Infinitely Many Non-Wieferich Places under `abc`**:
Assuming `NumberFieldAbcOn K`, for every algebraic number field `K : Type`, every `k ≥ 1`, and
every `α : 𝓞 K`, there are infinitely many base-`α` non-Wieferich places `𝔭` with
`Nm(𝔭) ≡ 1 [MOD k]` if and only if `α ≠ 0` and `¬ IsOfFinOrder α`. -/
def numberFieldNonWieferichInfiniteIff : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    NumberFieldAbcOn K →
      ∀ (k : ℕ), 0 < k →
        ∀ (α : 𝓞 K),
          {𝔭 : FinPlace K |
            Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭}.Infinite ↔
            α ≠ 0 ∧ ¬ IsOfFinOrder α

end TruthMines.Results.NumberFieldNonWieferich.Claim
