module

public import TruthMines.Results.NumberFieldNonWieferich.Statement

set_option autoImplicit false

/-!
# Statements: Lucas Non-Wieferich Primes in Arithmetic Progressions over Number Fields

Public definitions and claim statements for `TruthMines.Results.NumberFieldLucasNonWieferich`.
-/

@[expose] public section

namespace TruthMines.NumberFieldLucasNonWieferich

open scoped Classical NumberField
open NumberField
open TruthMines.Core.NumberTheory.Arith

/-- Lucas sequence of the first kind `U_n(P, Q)` in `𝓞 K`. -/
def lucasU {K : Type*} [Field K] [NumberField K] (P Q : 𝓞 K) : ℕ → 𝓞 K
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- Discriminant `Δ = P ^ 2 - 4 * Q` of a Lucas pair `(P, Q)`. -/
def lucasDisc {K : Type*} [Field K] [NumberField K] (P Q : 𝓞 K) : 𝓞 K :=
  P ^ 2 - 4 * Q

/-- Existence of a positive index `m` with `lucasU P Q m ∈ 𝔭.asIdeal`. -/
def HasLucasRank {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (𝔭 : FinPlace K) : Prop :=
  ∃ m : ℕ, 0 < m ∧ lucasU P Q m ∈ 𝔭.asIdeal

/-- Rank of apparition `ω_U(𝔭)`: the least `m ≥ 1` such that `lucasU P Q m ∈ 𝔭.asIdeal`. -/
noncomputable def rankOfApparition {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (𝔭 : FinPlace K) : ℕ :=
  if h : HasLucasRank P Q 𝔭 then Nat.find h else 0

/-- A finite place `𝔭 : FinPlace K` is **Lucas non-Wieferich** for `(P, Q)` if `Q ∉ 𝔭.asIdeal`,
`lucasDisc P Q ∉ 𝔭.asIdeal`, and `lucasU P Q (rankOfApparition P Q 𝔭) ∉ 𝔭.asIdeal ^ 2`. -/
def IsLucasNonWieferichPlace {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (𝔭 : FinPlace K) : Prop :=
  Q ∉ 𝔭.asIdeal ∧ lucasDisc P Q ∉ 𝔭.asIdeal ∧
    lucasU P Q (rankOfApparition P Q 𝔭) ∉ 𝔭.asIdeal ^ 2

/-- A finite place `𝔭 : FinPlace K` is a **`k`-progression Lucas non-Wieferich place** for `(P, Q)`
if `IsLucasNonWieferichPlace P Q 𝔭` (`Q ∉ 𝔭.asIdeal`, `lucasDisc P Q ∉ 𝔭.asIdeal`, and
`lucasU P Q (rankOfApparition P Q 𝔭) ∉ 𝔭.asIdeal ^ 2`), `k ∣ rankOfApparition P Q 𝔭`, and
either `Nm_K(𝔭) ≡ 1 [MOD k]` with `U_{Nm_K(𝔭) - 1}(P, Q) ∈ 𝔭 \ 𝔭²`, or
`k ∣ Nm_K(𝔭) + 1` with `U_{Nm_K(𝔭) + 1}(P, Q) ∈ 𝔭 \ 𝔭²`. -/
def IsProgressionLucasNonWieferichPlace {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (k : ℕ) (𝔭 : FinPlace K) : Prop :=
  IsLucasNonWieferichPlace P Q 𝔭 ∧
  k ∣ rankOfApparition P Q 𝔭 ∧
  ((Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧
      lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∈ 𝔭.asIdeal ∧
      lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∉ 𝔭.asIdeal ^ 2) ∨
    (k ∣ Ideal.absNorm 𝔭.asIdeal + 1 ∧
      lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∈ 𝔭.asIdeal ∧
      lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∉ 𝔭.asIdeal ^ 2))

/-- The set of `k`-progression Lucas non-Wieferich finite places `𝔭` of `K` with `Nm_K(𝔭) ≤ x`. -/
def lucasNonWieferichPlacesUpTo {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (k : ℕ) (x : ℝ) : Set (FinPlace K) :=
  {𝔭 : FinPlace K |
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x ∧
    IsProgressionLucasNonWieferichPlace P Q k 𝔭}

end TruthMines.NumberFieldLucasNonWieferich

namespace TruthMines.Results.NumberFieldLucasNonWieferich.Claim

open scoped NumberField
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.NumberFieldNonWieferich
open TruthMines.NumberFieldLucasNonWieferich

/-- **Quantitative Progression Lower Bound for Number-Field Lucas Non-Wieferich Places under `abc`**:
For every number field extension `L / K` containing integral roots `α, β : 𝓞 L` of `X ^ 2 - P * X + Q`,
assuming `NumberFieldAbcOn L`, for every `k ≥ 1` and every non-degenerate Lucas pair `(P, Q) ∈ (𝓞 K)²`,
there exists `C ≥ 0` such that for all `x > 0`,
`Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) * absoluteLogHeight ((α : L) / (β : L))) - C ≤ (Nat.card (lucasNonWieferichPlacesUpTo P Q k x) : ℝ)`. -/
def numberFieldLucasNonWieferichProgressionBound : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    NumberFieldAbcOn L →
      ∀ (k : ℕ), 0 < k →
        ∀ (P Q : 𝓞 K) (α β : 𝓞 L),
          α + β = algebraMap (𝓞 K) (𝓞 L) P →
          α * β = algebraMap (𝓞 K) (𝓞 L) Q →
          Q ≠ 0 →
          lucasDisc P Q ≠ 0 →
          ¬ IsOfFinOrder ((α : L) / (β : L)) →
            ∃ C : ℝ, 0 ≤ C ∧
              ∀ x : ℝ, 0 < x →
                Real.log x /
                    (2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) *
                      absoluteLogHeight ((α : L) / (β : L))) - C ≤
                  (Nat.card (lucasNonWieferichPlacesUpTo P Q k x) : ℝ)

/-- **Masser-`abc` Quantitative Progression Lower Bound for Number-Field Lucas Non-Wieferich Places**:
Assuming `MasserNumberFieldAbcOn L`, the same `≫ log x` progression lower bound holds for every
number field `K`, every `k ≥ 1`, and every non-degenerate Lucas pair `(P, Q) ∈ (𝓞 K)²`. -/
def numberFieldLucasNonWieferichProgressionBoundMasser : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    MasserNumberFieldAbcOn L →
      ∀ (k : ℕ), 0 < k →
        ∀ (P Q : 𝓞 K) (α β : 𝓞 L),
          α + β = algebraMap (𝓞 K) (𝓞 L) P →
          α * β = algebraMap (𝓞 K) (𝓞 L) Q →
          Q ≠ 0 →
          lucasDisc P Q ≠ 0 →
          ¬ IsOfFinOrder ((α : L) / (β : L)) →
            ∃ C : ℝ, 0 ≤ C ∧
              ∀ x : ℝ, 0 < x →
                Real.log x /
                    (2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) *
                      absoluteLogHeight ((α : L) / (β : L))) - C ≤
                  (Nat.card (lucasNonWieferichPlacesUpTo P Q k x) : ℝ)

/-- **Exact `iff` Characterization of Infinitely Many Number-Field Lucas Non-Wieferich Places**:
Assuming `NumberFieldAbcOn L`, for every number field `K`, every `k ≥ 1`, and every `(P, Q) ∈ (𝓞 K)²`,
there are infinitely many `k`-progression Lucas non-Wieferich places of `K` if and only if `Q ≠ 0`,
`lucasDisc P Q ≠ 0`, and `(α : L) / (β : L)` is not a root of unity. -/
def numberFieldLucasNonWieferichInfiniteIff : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    NumberFieldAbcOn L →
      ∀ (k : ℕ), 0 < k →
        ∀ (P Q : 𝓞 K) (α β : 𝓞 L),
          α + β = algebraMap (𝓞 K) (𝓞 L) P →
          α * β = algebraMap (𝓞 K) (𝓞 L) Q →
            ({𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭}.Infinite ↔
              Q ≠ 0 ∧ lucasDisc P Q ≠ 0 ∧ ¬ IsOfFinOrder ((α : L) / (β : L)))

end TruthMines.Results.NumberFieldLucasNonWieferich.Claim
