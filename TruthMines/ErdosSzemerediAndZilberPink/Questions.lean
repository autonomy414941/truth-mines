import TruthMines.Frontier
import TruthMines.ErdosSzemerediAndZilberPink.ErdosSzemerediSumProductAndThresholds
import TruthMines.ErdosSzemerediAndZilberPink.ZilberPinkOptimalAtypicalAndCartan

/-!
# Named Questions and Frontier for Number-Field Erdős–Szemerédi and Effective Zilber–Pink

Registers the settled reductions, unconditional `n = 0` slices, exponential threshold lower bounds,
Habegger–Pila optimal-to-atypical collapse, and Cartan semisimplicity / abelian Lie-lattice
obstructions proved in `TruthMines.ErdosSzemerediAndZilberPink`, alongside the three underlying
open frontier conjectures from Levent Alpöge's 2026 41-statement release (`ErdosSzemeredi.lean`,
`ZilberPinkConjecture.lean`, and `ZilberPinkHeights.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ErdosSzemerediAndZilberPink

open Finset Module
open scoped Pointwise Classical

/-! ## Settled reductions, unconditional slices, and structural obstructions -/

/-- **Unconditional Reduction from `SumProductWith` to 2-Fold Number-Field Erdős–Szemerédi**:
For every threshold `N₀ : ℕ → ℕ → ℕ`, `SumProductWith N₀` unconditionally implies the `h = 2`
Erdős–Szemerédi sum-product bound `(#A)^(2 - 1 / (n + 1)) ≤ max 4 (N₀ d n ^ 2) * max (#(sums 2 A)) (#(prods 2 A))`
over all number fields `F` with `[F : ℚ] ≤ d` and all nonempty `A : Finset F` (including sets
containing `0`). -/
@[open_question, search_keys "Erdos-Szemeredi sum-product conjecture" "number field sum-product" "SumProductWith" "ManyFoldWith" "Alpoge 41 statements"]
def SumProductImpliesTwoFoldErdosSzemeredi : Prop :=
  ∀ (N₀ : ℕ → ℕ → ℕ), SumProductWith N₀ →
    ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
      ∀ (A : Finset F), A.Nonempty →
        (#A : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          ((max 4 (N₀ d n ^ 2) : ℕ) : ℝ) * max (#(sums 2 A) : ℝ) (#(prods 2 A) : ℝ)

theorem sumProductImpliesTwoFoldErdosSzemeredi_proved :
    SumProductImpliesTwoFoldErdosSzemeredi :=
  fun _ hSP d n F _ _ hd A hA => sumProductWith_implies_twoFold_manyFold hSP d n F hd A hA

/-- **Unconditional Verification of the `n = 0` Slice of `ThreeSets` Over Every Number Field**:
Via the torsion-free `ℚ`-lexicographic sumset inequality `#A + #B - 1 ≤ #(A + B)`, the `n = 0`
slice of Alpöge's `ThreeSets` (`ErdosSzemeredi.lean`) holds unconditionally across all degrees
`d : ℕ` and all number fields `F`. -/
@[open_question, search_keys "ErdosSzemeredi" "ThreeSets" "torsion-free sumset bound" "number field Cauchy-Davenport"]
def ErdosSzemerediThreeSetsHoldsAtNZero : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N → tower 9 (10 ^ 9 * (0 + 1) ^ 2 + d) ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / ((0 : ℕ) + 1 : ℝ))) < (#(A + B) : ℝ) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / ((0 : ℕ) + 1 : ℝ))) < (#(A * C) : ℝ)

theorem erdosSzemerediThreeSetsHoldsAtNZero_proved :
    ErdosSzemerediThreeSetsHoldsAtNZero :=
  fun d F _ _ hd A B C N hA hB hC h0A h0C hAN hBN hCN hN₀ =>
    threeSets_holds_at_n_zero d F hd A B C N hA hB hC h0A h0C hAN hBN hCN hN₀

/-- **Exponential Lower Bound `(8 / 5)^{n + 1} - 1 < N₀ d n` on Valid Sum-Product Thresholds**:
Evaluating `A = B = C = {1, 2, ..., 2^{M - 1}} ⊂ ℚ` (`#(A + A) = M(M + 1) / 2`, `#(A * A) = 2M - 1`)
forces every threshold `N₀` satisfying `SumProductWith N₀` to exceed `(8 / 5)^{n + 1} - 1` for all
`d ≥ 1` and `n ≥ 3`. -/
@[open_question, search_keys "Erdos-Szemeredi threshold lower bound" "SumProductWith" "geometric progression sumset" "exponential threshold"]
def SumProductThresholdExponentialLowerBound : Prop :=
  ∀ (N₀ : ℕ → ℕ → ℕ), SumProductWith N₀ →
    ∀ (d n : ℕ), 1 ≤ d → 3 ≤ n →
      (8 / 5 : ℝ) ^ ((n : ℝ) + 1) - 1 < (N₀ d n : ℝ)

theorem sumProductThresholdExponentialLowerBound_proved :
    SumProductThresholdExponentialLowerBound :=
  fun _ hSP _ _ hd hn => exponential_lower_bound_on_sumProduct_threshold hSP hd hn

/-- **Habegger–Pila Optimal-to-Atypical Finiteness Reduction (`OptFinite → AtypFinite`)**:
In Alpöge's `OptimalSubvarieties` framework (`ZilberPinkConjecture.lean`), if special sets are
subvarieties, chain lengths on `X` admit a greatest element `N`, and every subvariety admits a
least special closure, then `OptFinite X 𝓕 SpecialSet` unconditionally implies
`AtypFinite X 𝓕 SpecialSet`. -/
@[open_question, search_keys "Zilber-Pink conjecture" "Habegger-Pila optimal subvarieties" "atypical intersections" "OptFinite" "AtypFinite"]
def HabeggerPilaOptimalToAtypicalReduction : Prop :=
  ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop) (N : ℕ),
    (∀ S, SpecialSet S → OptimalSubvarieties.Subvariety X 𝓕 S) →
    IsGreatest (OptimalSubvarieties.chains X 𝓕 X) N →
    (∀ W, OptimalSubvarieties.Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S) →
    OptimalSubvarieties.OptFinite X 𝓕 SpecialSet →
      OptimalSubvarieties.AtypFinite X 𝓕 SpecialSet

theorem habeggerPilaOptimalToAtypicalReduction_proved :
    HabeggerPilaOptimalToAtypicalReduction :=
  fun _ _ _ _ _ hSpec hmax hLeast hOpt => optFinite_implies_atypFinite hSpec hmax hLeast hOpt

/-- **Exact Non-Weakening Collapse of `ZilberPinkConjectureStatement`**:
`ZilberPinkConjectureStatement` (all four qualitative and effective pure/mixed Shimura conjuncts)
is strictly equivalent (`↔`) to pure/mixed structural `WellDefined`ness together with
`PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound`, eliminating all four
qualitative `OptFinite` and `AtypFinite` conjuncts. -/
@[open_question, search_keys "ZilberPinkConjecture" "effective Zilber-Pink" "PureShimura" "MixedShimura" "EffectiveBound" "Alpoge 41 statements"]
def ZilberPinkConjectureExactEffectiveCollapse : Prop :=
  ZilberPinkConjectureStatement ↔
    PureShimuraWellDefinedOnly ∧ MixedShimuraWellDefinedOnly ∧
      PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound

theorem zilberPinkConjectureExactEffectiveCollapse_proved :
    ZilberPinkConjectureExactEffectiveCollapse :=
  zilberPinkConjectureStatement_iff_wellDefined_and_effectiveBounds

/-- **Cartan Involution, Killing Semisimplicity, and Abelian Obstruction on `PureShimura.periodPoints`**:
Every `J ∈ PureShimura.periodPoints L` satisfies `(1 + 2 (ad J)²)² = 1` and nondegeneracy
`det(killingMatrix L ℚ) ≠ 0`, and every positive-dimensional abelian Lie lattice (`1 ≤ n`,
`L.c = 0`) satisfies `PureShimura.periodPoints L = ∅`. -/
@[open_question, search_keys "PureShimura" "LieLattice" "Cartan Killing form semisimplicity" "Hermitian symmetric domain periodPoints"]
def PureShimuraCartanKillingAndAbelianObstruction : Prop :=
  (∀ (n : ℕ) (L : PureShimura.LieLattice n) (J : Fin n → ℝ),
    J ∈ PureShimura.periodPoints L →
      (1 + (2 : ℝ) • PureShimura.adjointMatrix L ℝ J ^ 2) ^ 2 = 1 ∧
      (PureShimura.killingMatrix L ℚ).det ≠ 0) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ (L : PureShimura.LieLattice n),
    (∀ i, L.c i = 0) → PureShimura.periodPoints L = ∅)

theorem pureShimuraCartanKillingAndAbelianObstruction_proved :
    PureShimuraCartanKillingAndAbelianObstruction :=
  ⟨fun _ L _ hJ => ⟨adjoint_sq_involution_of_periodPoint L hJ,
    killingMatrix_rat_det_ne_zero_of_periodPoint L hJ⟩,
   fun _ hn L hab => periodPoints_empty_of_abelian_lieLattice hn L hab⟩

/-! ## Open frontier conjectures (Alpöge 2026 release) -/

/-- **Alpöge's Explicit Number-Field Erdős–Szemerédi Sum-Product Conjecture (`ErdosSzemeredi.lean`)**:
Does `ErdosSzemerediStatement` (`ThreeSets ∧ ManyTerms` with height-9 exponential tower bounds)
hold unconditionally across all number fields? -/
@[open_question, search_keys "ErdosSzemeredi" "ThreeSets" "ManyTerms" "number field sum-product conjecture" "Alpoge 41 statements"]
def AlpogeErdosSzemerediConjecture : Prop :=
  ErdosSzemerediStatement

/-- **Alpöge's Pure & Mixed Shimura Effective Zilber–Pink Conjecture (`ZilberPinkConjecture.lean`)**:
Does `ZilberPinkConjectureStatement` (with `ack 22` pure Shimura and `ack 26` mixed Shimura bounds
depending only on weight `δ` and datum complexity `s`) hold unconditionally? -/
@[open_question, search_keys "ZilberPinkConjecture" "PureShimuraBounds" "MixedShimuraBounds" "effective Zilber-Pink" "Alpoge 41 statements"]
def AlpogeZilberPinkConjecture : Prop :=
  ZilberPinkConjectureStatement

/-- **Alpöge's Projective-Model & Pila–Zannier Height Zilber–Pink Conjecture (`ZilberPinkHeights.lean`)**:
Does `ZilberPinkHeightsStatement` (`ModelHeights ∧ AnyModelBounds ∧ MixedShimuraBounds.Models.Heights`)
hold unconditionally? -/
@[open_question, search_keys "ZilberPinkHeights" "ModelHeights" "AnyModelBounds" "Pila-Zannier Shimura heights" "Alpoge 41 statements"]
def AlpogeZilberPinkHeightsConjecture : Prop :=
  ZilberPinkHeightsStatement

end TruthMines.ErdosSzemerediAndZilberPink
