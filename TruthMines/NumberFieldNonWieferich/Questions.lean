import TruthMines.Frontier
import TruthMines.NumberFieldNonWieferich.Main

/-!
# Named Questions and Frontier for Non-Wieferich Places over Number Fields

Let `K` be an arbitrary algebraic number field (`[Field K] [NumberField K]`, with **no** Galois
hypothesis), `k ≥ 1`, and `α : 𝓞 K`. A finite place `𝔭 : FinPlace K` is **base-`α` non-Wieferich**
(`IsNonWieferichPlace α 𝔭`) if `α ∉ 𝔭.asIdeal` and `α ^ (Ideal.absNorm 𝔭.asIdeal - 1) - 1 ∉ 𝔭.asIdeal ^ 2`.

Prior literature under `abc` over number fields:
* Subham Bhakta (*arXiv:2002.11941v1*, 2020, Theorem 1.0.3) proved `≫ log x` in progressions
  `Nm(𝔭) ≡ 1 [MOD k]` over arbitrary number fields `K`, restricted to units `η ∈ 𝒪_Kˣ`.
* Hester Graves & Benjamin Weiss (*arXiv:2503.19144v1*, 2025) proved `≫ log x / log log x` for any
  non-root-of-unity in Galois `K / ℚ` (Theorem 1), `≫ log x` in progressions `Nm(𝔭) ≡ 1 [MOD k]`
  assuming `K / ℚ` is Galois and `|σ(a)| ≥ 2` at all archimedean embeddings (Theorem 2), and
  `≫ log x` in imaginary quadratic fields with 31 explicit exceptions (Theorem 3).
* Nic Fellini & M. Ram Murty (*J. Number Theory* 278 (2026), `arXiv:2508.08472v2`) dropped the
  Galois and unit hypotheses under Masser's `abc` conjecture on `K` (and also under finiteness of
  super-Wieferich places), obtaining `≫ log x / log log x` without arithmetic progressions.

This module registers our formally verified conditional theorems over **every** number field `K`:

* `NumberFieldNonWieferichProgressionBound`:
  under `NumberFieldAbcOn K`, `log x / (2 * k * [K : ℚ] * h_K(α)) - C ≤ #{𝔭 : Nm(𝔭) ≤ x, Nm(𝔭) ≡ 1 [MOD k], IsNonWieferichPlace α 𝔭}`.
* `NumberFieldNonWieferichProgressionBoundMasser`:
  the same `≫ log x` progression lower bound under `MasserNumberFieldAbcOn K`.
* `NumberFieldNonWieferichInfiniteIff`:
  exact `iff` characterization `{𝔭 : Nm(𝔭) ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭}.Infinite ↔ α ≠ 0 ∧ ¬ IsOfFinOrder α`.

together with the remaining unconditional open questions for `#frontier`:

* `UnconditionalNonWieferichInfinitude`: unconditional infinitude of base-`2` non-Wieferich primes
  over `ℚ`.
* `UnconditionalNumberFieldNonWieferichInfinitude`: unconditional infinitude of base-`α`
  non-Wieferich finite places over arbitrary number fields `K`.
-/

set_option autoImplicit false

namespace TruthMines.NumberFieldNonWieferich

open NumberField
open TruthMines.NumberFieldNonWieferich.Arith
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Settled conditional theorems -/

/-- **Quantitative Progression Lower Bound for Base-`α` Non-Wieferich Places under `abc`**:
Assuming `NumberFieldAbcOn K`, for every algebraic number field `K : Type` (`[Field K]
[NumberField K]`), every `k ≥ 1`, and every nonzero non-root-of-unity `α : 𝓞 K`, there exists
`C ≥ 0` such that for all `x > 0`,
`Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) - C ≤ (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ)`. -/
@[open_question, search_keys "non-Wieferich" "number field" "abc conjecture" "Graves Weiss" "Fellini Murty" "arithmetic progression"]
def NumberFieldNonWieferichProgressionBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    NumberFieldAbcOn K →
      ∀ (k : ℕ), 0 < k →
        ∀ (α : 𝓞 K), α ≠ 0 → ¬ IsOfFinOrder α →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ x : ℝ, 0 < x →
              Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) - C ≤
                (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ)

/-- Proof of `NumberFieldNonWieferichProgressionBound` from
`numberField_nonWieferich_progression_lower_bound`. -/
theorem numberFieldNonWieferichProgressionBound_proved :
    NumberFieldNonWieferichProgressionBound :=
  fun _K _ _ habc _ hk _ hα0 hord =>
    numberField_nonWieferich_progression_lower_bound habc hk hα0 hord

/-- **Masser-`abc` Quantitative Progression Lower Bound for Non-Wieferich Places**:
Assuming `MasserNumberFieldAbcOn K`, the same `≫ log x` progression lower bound holds for every
number field `K`, every `k ≥ 1`, and every nonzero non-root-of-unity `α : 𝓞 K`. -/
@[open_question, search_keys "non-Wieferich" "Masser abc" "number field" "Fellini Murty" "log x"]
def NumberFieldNonWieferichProgressionBoundMasser : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    MasserNumberFieldAbcOn K →
      ∀ (k : ℕ), 0 < k →
        ∀ (α : 𝓞 K), α ≠ 0 → ¬ IsOfFinOrder α →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ x : ℝ, 0 < x →
              Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ K : ℝ) * absoluteLogHeight (α : K)) - C ≤
                (Nat.card (nonWieferichPlacesUpTo α k x) : ℝ)

/-- Proof of `NumberFieldNonWieferichProgressionBoundMasser` from
`numberField_nonWieferich_progression_lower_bound_of_masserAbc`. -/
theorem numberFieldNonWieferichProgressionBoundMasser_proved :
    NumberFieldNonWieferichProgressionBoundMasser :=
  fun _K _ _ hmasser _ hk _ hα0 hord =>
    numberField_nonWieferich_progression_lower_bound_of_masserAbc hmasser hk hα0 hord

/-- **Exact `iff` Characterization of Infinitely Many Non-Wieferich Places under `abc`**:
Assuming `NumberFieldAbcOn K`, for every algebraic number field `K : Type`, every `k ≥ 1`, and
every `α : 𝓞 K`, there are infinitely many base-`α` non-Wieferich places `𝔭` with
`Nm(𝔭) ≡ 1 [MOD k]` if and only if `α ≠ 0` and `¬ IsOfFinOrder α`. -/
@[open_question, search_keys "non-Wieferich" "infinitely many" "root of unity" "abc conjecture" "number field"]
def NumberFieldNonWieferichInfiniteIff : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    NumberFieldAbcOn K →
      ∀ (k : ℕ), 0 < k →
        ∀ (α : 𝓞 K),
          {𝔭 : FinPlace K |
            Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭}.Infinite ↔
            α ≠ 0 ∧ ¬ IsOfFinOrder α

/-- Proof of `NumberFieldNonWieferichInfiniteIff` from
`nonWieferichPlaces_progression_infinite_iff`. -/
theorem numberFieldNonWieferichInfiniteIff_proved :
    NumberFieldNonWieferichInfiniteIff :=
  fun _K _ _ habc _ hk α =>
    nonWieferichPlaces_progression_infinite_iff habc hk α

/-! ## Open unconditional questions -/

/-- **Unconditional Infinitude of Base-`2` Non-Wieferich Primes**:
Are there infinitely many primes `p` such that `2 ^ (p - 1) ≢ 1 [MOD p ^ 2]` without assuming `abc`? -/
@[open_question, search_keys "non-Wieferich primes" "Wieferich primes" "unconditional" "Silverman 1988"]
def UnconditionalNonWieferichInfinitude : Prop :=
  {p : ℕ | p.Prime ∧ ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ 2])}.Infinite

/-- **Unconditional Infinitude of Non-Wieferich Places over Number Fields**:
Without assuming `NumberFieldAbcOn K`, for every algebraic number field `K : Type` (`[Field K]
[NumberField K]`), every `k ≥ 1`, and every nonzero non-root-of-unity `α : 𝓞 K`, are there
infinitely many finite places `𝔭` with `Nm(𝔭) ≡ 1 [MOD k]` and `IsNonWieferichPlace α 𝔭`? -/
@[open_question, search_keys "non-Wieferich" "number field" "unconditional" "infinitely many"]
def UnconditionalNumberFieldNonWieferichInfinitude : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∀ (k : ℕ), 0 < k →
      ∀ (α : 𝓞 K), α ≠ 0 → ¬ IsOfFinOrder α →
        {𝔭 : FinPlace K |
          Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧ IsNonWieferichPlace α 𝔭}.Infinite

end TruthMines.NumberFieldNonWieferich
