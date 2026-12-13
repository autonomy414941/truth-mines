import TruthMines.Frontier
import TruthMines.NumberFieldLucasNonWieferich.Main

/-!
# Named Questions and Frontier for Lucas Non-Wieferich Places over Number Fields

Let `K` be an arbitrary algebraic number field (`[Field K] [NumberField K]`, with **no** Galois or
class-number-1 hypothesis), `k ≥ 1`, and `P, Q : 𝓞 K` (with **no** coprimality hypothesis on
`(P, Q)` and **no** archimedean root-dominance `|α|_σ > |β|_σ` hypothesis). Let `U_n(P, Q)`
(`lucasU P Q n`) be the Lucas sequence of the first kind with discriminant `Δ = P ^ 2 - 4 * Q`
(`lucasDisc P Q`), and let `L / K` be any number field extension containing integral roots
`α, β : 𝓞 L` of `X ^ 2 - P * X + Q` (for instance the canonical splitting field `L = K(√Δ)` of
degree `[L : K] ≤ 2`, constructed unconditionally in `exists_lucas_roots`).

Prior literature under `abc`:
* Over `K = ℚ`, qualitative infinitude of Fibonacci / Wall–Sun–Sun non-Wieferich primes was proved
  under rational `abc` (`arXiv:1511.01210v1`).
* K. Anitha, I. Mumtaj Fathima, and A. R. Vijayalakshmi (*arXiv:2101.04901v5*, 2022) proved
  `≫ log x` for rational Lucas non-Wieferich primes `p ≡ ±1 (mod k)` under `abc` for `ℚ(√Δ)`,
  assuming `P, Q ∈ ℤ` are coprime and `|α| > |β|`.
* S. Riasat (*arXiv:2611.20650v1*, Nov 2026, Corollary 1.2) proved `≫ log x` for rational Lucas
  non-Wieferich primes with prescribed rank divisibility under rational `abc` (from which rational
  specializations such as Fibonacci / Wall–Sun–Sun `(P, Q) = (1, -1)` also lift to unramified
  places of `K` above `p ≤ x^(1/[K:ℚ])` under rational `abc`).
* Over number fields `K ≠ ℚ`, prior work treated only the pure power sequence `α ^ n - 1`
  (Bhakta `arXiv:2002.11941v1` for units; Graves–Weiss `arXiv:2503.19144v1` for Galois `K / ℚ`;
  Fellini–Murty *J. Number Theory* 278 (2026) / `arXiv:2508.08472v2` without progressions; and
  `TruthMines.NumberFieldNonWieferich` for `α ^ n - 1` in progressions).

This module registers our formally verified conditional theorems over **every** number field `K`
(removing coprimality and `|α| > |β|` at `K = ℚ` as well as extending to non-rational
`(P, Q) ∈ (𝓞 K)²`):

* `NumberFieldLucasNonWieferichProgressionBound` (`numberFieldLucasNonWieferichProgressionBound_proved`):
  under `NumberFieldAbcOn L`, `log x / (2 * k * [L : ℚ] * h_L(α / β)) - C ≤ #(lucasNonWieferichPlacesUpTo P Q k x)`.
* `NumberFieldLucasNonWieferichProgressionBoundMasser` (`numberFieldLucasNonWieferichProgressionBoundMasser_proved`):
  the same `≫ log x` progression lower bound under `MasserNumberFieldAbcOn L`.
* `NumberFieldLucasNonWieferichInfiniteIff` (`numberFieldLucasNonWieferichInfiniteIff_proved`):
  exact `iff` characterization `{𝔭 : IsProgressionLucasNonWieferichPlace P Q k 𝔭}.Infinite ↔ Q ≠ 0 ∧ lucasDisc P Q ≠ 0 ∧ ¬ IsOfFinOrder ((α : L) / (β : L))`.

together with the remaining unconditional open questions for `#frontier`:

* `UnconditionalWallSunSunNonWieferichInfinitude`: unconditional infinitude of Fibonacci /
  Wall–Sun–Sun non-Wieferich places over `ℚ`.
* `UnconditionalNumberFieldLucasNonWieferichInfinitude`: unconditional infinitude of Lucas
  non-Wieferich finite places in progressions over arbitrary number fields `K`.
-/

set_option autoImplicit false

namespace TruthMines.NumberFieldLucasNonWieferich

open NumberField
open TruthMines.NumberFieldNonWieferich
open TruthMines.Core.NumberTheory.Arith
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Settled conditional theorems -/

/-- **Quantitative Progression Lower Bound for Number-Field Lucas Non-Wieferich Places under `abc`**:
For every number field extension `L / K` containing integral roots `α, β : 𝓞 L` of `X ^ 2 - P * X + Q`,
assuming `NumberFieldAbcOn L`, for every `k ≥ 1` and every non-degenerate Lucas pair `(P, Q) ∈ (𝓞 K)²`,
there exists `C ≥ 0` such that for all `x > 0`,
`Real.log x / (2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) * absoluteLogHeight ((α : L) / (β : L))) - C ≤ (Nat.card (lucasNonWieferichPlacesUpTo P Q k x) : ℝ)`. -/
@[open_question, search_keys "Lucas non-Wieferich" "Wall-Sun-Sun" "number field" "abc conjecture" "Anitha Fathima Vijayalakshmi" "Riasat 2611.20650" "rank of apparition"]
def NumberFieldLucasNonWieferichProgressionBound : Prop :=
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

/-- Proof of `NumberFieldLucasNonWieferichProgressionBound` from
`numberField_lucasNonWieferich_progression_lower_bound`. -/
theorem numberFieldLucasNonWieferichProgressionBound_proved :
    NumberFieldLucasNonWieferichProgressionBound :=
  fun _K _L _ _ _ _ _ habc _ hk _ _ _ _ hsum hprod hQ0 hΔ0 hord =>
    numberField_lucasNonWieferich_progression_lower_bound habc hk hsum hprod hQ0 hΔ0 hord

/-- **Masser-`abc` Quantitative Progression Lower Bound for Number-Field Lucas Non-Wieferich Places**:
Assuming `MasserNumberFieldAbcOn L`, the same `≫ log x` progression lower bound holds for every
number field `K`, every `k ≥ 1`, and every non-degenerate Lucas pair `(P, Q) ∈ (𝓞 K)²`. -/
@[open_question, search_keys "Lucas non-Wieferich" "Masser abc" "number field" "log x" "arithmetic progression"]
def NumberFieldLucasNonWieferichProgressionBoundMasser : Prop :=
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

/-- Proof of `NumberFieldLucasNonWieferichProgressionBoundMasser` from
`numberField_lucasNonWieferich_progression_lower_bound_of_masserAbc`. -/
theorem numberFieldLucasNonWieferichProgressionBoundMasser_proved :
    NumberFieldLucasNonWieferichProgressionBoundMasser :=
  fun _K _L _ _ _ _ _ hmasser _ hk _ _ _ _ hsum hprod hQ0 hΔ0 hord =>
    numberField_lucasNonWieferich_progression_lower_bound_of_masserAbc
      hmasser hk hsum hprod hQ0 hΔ0 hord

/-- **Exact `iff` Characterization of Infinitely Many Number-Field Lucas Non-Wieferich Places**:
Assuming `NumberFieldAbcOn L`, for every number field `K`, every `k ≥ 1`, and every `(P, Q) ∈ (𝓞 K)²`,
there are infinitely many `k`-progression Lucas non-Wieferich places of `K` if and only if `Q ≠ 0`,
`lucasDisc P Q ≠ 0`, and `(α : L) / (β : L)` is not a root of unity. -/
@[open_question, search_keys "Lucas non-Wieferich" "infinitely many" "root of unity" "abc conjecture" "number field"]
def NumberFieldLucasNonWieferichInfiniteIff : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    NumberFieldAbcOn L →
      ∀ (k : ℕ), 0 < k →
        ∀ (P Q : 𝓞 K) (α β : 𝓞 L),
          α + β = algebraMap (𝓞 K) (𝓞 L) P →
          α * β = algebraMap (𝓞 K) (𝓞 L) Q →
            ({𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭}.Infinite ↔
              Q ≠ 0 ∧ lucasDisc P Q ≠ 0 ∧ ¬ IsOfFinOrder ((α : L) / (β : L)))

/-- Proof of `NumberFieldLucasNonWieferichInfiniteIff` from
`lucasNonWieferichPlaces_progression_infinite_iff`. -/
theorem numberFieldLucasNonWieferichInfiniteIff_proved :
    NumberFieldLucasNonWieferichInfiniteIff := by
  intro K L _ _ _ _ _ habc k hk P Q α β hsum hprod
  exact lucasNonWieferichPlaces_progression_infinite_iff habc hk hsum hprod

/-! ## Open unconditional questions -/

/-- **Unconditional Infinitude of Fibonacci / Wall–Sun–Sun Non-Wieferich Places over `ℚ`**:
Without assuming `abc`, are there infinitely many finite places `𝔭` of `ℚ` that are Lucas
non-Wieferich (`IsLucasNonWieferichPlace (1 : 𝓞 ℚ) (-1 : 𝓞 ℚ) 𝔭`) for the Fibonacci sequence? -/
@[open_question, search_keys "Wall-Sun-Sun primes" "Fibonacci non-Wieferich" "unconditional" "infinitely many"]
def UnconditionalWallSunSunNonWieferichInfinitude : Prop :=
  {𝔭 : FinPlace ℚ | IsLucasNonWieferichPlace (1 : 𝓞 ℚ) (-1 : 𝓞 ℚ) 𝔭}.Infinite

/-- **Unconditional Infinitude of Number-Field Lucas Non-Wieferich Places**:
Without assuming `NumberFieldAbcOn L`, for every number field extension `L / K` containing integral
roots `α, β : 𝓞 L` of `X ^ 2 - P * X + Q`, every `k ≥ 1`, and every non-degenerate Lucas pair
`(P, Q) ∈ (𝓞 K)²`, are there infinitely many `k`-progression Lucas non-Wieferich places of `K`? -/
@[open_question, search_keys "Lucas non-Wieferich" "number field" "unconditional" "infinitely many"]
def UnconditionalNumberFieldLucasNonWieferichInfinitude : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    ∀ (k : ℕ), 0 < k →
      ∀ (P Q : 𝓞 K) (α β : 𝓞 L),
        α + β = algebraMap (𝓞 K) (𝓞 L) P →
        α * β = algebraMap (𝓞 K) (𝓞 L) Q →
        Q ≠ 0 →
        lucasDisc P Q ≠ 0 →
        ¬ IsOfFinOrder ((α : L) / (β : L)) →
          {𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭}.Infinite

end TruthMines.NumberFieldLucasNonWieferich
