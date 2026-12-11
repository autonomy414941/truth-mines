import TruthMines.Frontier
import TruthMines.EffectiveRidoutSubspaceAndJetReductions.MaurerCartanArbitraryOrderJetIdentity
import TruthMines.EffectiveRidoutSubspaceAndJetReductions.RidoutToRothAndSUnitApproximation
import TruthMines.EffectiveRidoutSubspaceAndJetReductions.SplittingFieldSubspaceToRidout

/-!
# Named Questions and Frontier for Degree-`d ≥ 2` `EffectiveRidout`, Splitting-Field `EffectiveSubspace` Reduction, and Arbitrary-Order Maurer–Cartan `LogForms` Jets

Registers the machine-checked unconditional reductions, structural theorems, boundary obstructions,
and remaining open frontier statements for `EffectiveSubspace.lean`, `EffectiveRidout.lean`,
`EffectiveRoth.lean`, and `EffectiveFaltingsCosets.lean` from Levent Alpöge's December 7, 2026
release of 41 Lean 4 statement files.
-/

set_option autoImplicit false

namespace TruthMines.EffectiveRidoutSubspaceAndJetReductions

/-- **Unconditional Galois-Orbit Splitting-Field Deduction (`EffectiveSubspace → EffectiveRidout`)**:
Alpöge's `EffectiveSubspace.Statement` (`singleBound`) unconditionally implies the
single-exponential-in-`t` bound `RidoutWith subspaceRidoutBound` across all degrees `2 ≤ d` and
approximation parameters `t : ℕ`, `subspaceRidoutBound d t ≤ ridoutExplicit d t` holds for all
`2 ≤ d` and `t : ℕ`, and hence `EffectiveSubspace.Statement` unconditionally implies Alpöge's
verbatim `EffectiveRidout.Statement`. -/
@[open_question, search_keys "EffectiveSubspace" "EffectiveRidout" "splitting field" "Ridout theorem"]
def EffectiveSubspaceToRidoutSplittingFieldReduction : Prop :=
  (EffectiveSubspaceStatement → RidoutWith subspaceRidoutBound) ∧
  (∀ d t : ℕ, 2 ≤ d → subspaceRidoutBound d t ≤ ridoutExplicit d t) ∧
  (EffectiveSubspaceStatement → EffectiveRidoutStatement)

theorem effectiveSubspaceToRidoutSplittingFieldReduction_proved :
    EffectiveSubspaceToRidoutSplittingFieldReduction :=
  ⟨effectiveSubspace_implies_ridoutWith_subspaceBound,
    fun _ t hd => subspaceRidoutBound_le_ridoutExplicit hd t,
    effectiveSubspace_implies_effectiveRidout⟩

/-- **Non-Coprime / `x = 0` Deduction (`RidoutWith → EffectiveRothWith`) & Mahler–Ridout `S`-Unit Gap Bound**:
For every threshold schedule `C : ℕ → ℕ → ℕ`, `RidoutWith C` (which restricts to nonzero coprime
pairs `(x, y)`) unconditionally implies the all-pair effective Roth bound
`EffectiveRothWith (rothFromRidoutSchedule C)` via quantitative algebraic Liouville separation on
`gcd(x, y)`-reduced denominators, and `EffectiveRidoutStatement` bounds the logarithmic height
`Real.log y` of all coprime `S`-supported integer solutions to `|x - α * y| ≤ M` (`M ≥ 1`). -/
@[open_question, search_keys "EffectiveRidout" "EffectiveRoth" "S-unit linear form" "Liouville separation"]
def EffectiveRidoutToRothAndSUnitApproximationBounds : Prop :=
  (∀ C : ℕ → ℕ → ℕ, RidoutWith C → EffectiveRothWith (rothFromRidoutSchedule C)) ∧
  (EffectiveRidoutStatement →
    ∀ (f : Polynomial ℤ), 2 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ (α : ℝ), Polynomial.aeval α f = 0 →
        ∀ (S : Finset ℕ), (∀ l ∈ S, l.Prime) →
          ∀ (M : ℝ), 1 ≤ M →
            ∀ (x y : ℤ), x ≠ 0 → 0 < y → IsCoprime x y →
              x.natAbs.primeFactors ⊆ S → y.natAbs.primeFactors ⊆ S →
              |(x : ℝ) - α * (y : ℝ)| ≤ M →
              Real.log (y : ℝ) ≤
                max ((ridoutExplicit f.natDegree 1 : ℝ) *
                  (1 + Real.log (coefficientNorm f) + logSum S))
                  (2 * Real.log (2 * M / min |α| 1)))

theorem effectiveRidoutToRothAndSUnitApproximationBounds_proved :
    EffectiveRidoutToRothAndSUnitApproximationBounds :=
  ⟨fun _ h => ridoutWith_implies_effectiveRothWith h,
    fun hRid _ hd hf _ hα _ hS _ hM _ _ hx hy hcop hxS hyS hGap =>
      effectiveRidout_implies_s_unit_gap_bound hRid hd hf hα hS hM hx hy hcop hxS hyS hGap⟩

/-- **Unconditional All-Degree (`2 ≤ d`) Refutation of `RidoutBound d ε C` for Every `ε ≤ 0`**:
For every degree `2 ≤ d`, every `ε ≤ 0` (including the critical boundary `ε = 0`), and every
constant `C : ℝ`, `¬ RidoutBound d ε C`, witnessed on `S = {2, 3}` with Eisenstein polynomial
`X ^ d - 2 ∈ ℤ[X]` and dyadic bracket numerators around `2 ^ (1 / d) * 3 ^ b`. -/
@[open_question, search_keys "EffectiveRidout" "RidoutBound" "critical exponent" "two three S-units"]
def EffectiveRidoutNonpositiveExponentAllDegreesRefutation : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), ε ≤ 0 → ∀ (C : ℝ), ¬ RidoutBound d ε C

theorem effectiveRidoutNonpositiveExponentAllDegreesRefutation_proved :
    EffectiveRidoutNonpositiveExponentAllDegreesRefutation :=
  fun _ hd _ hε C => not_ridoutBound_of_nonpos_all_degrees hd hε C

/-- **Arbitrary-Order Characteristic-Free Maurer–Cartan `LogForms` Jet Permutation Invariance**:
Whenever `ω : LogForms ρ` satisfies `ω.Closed` and `ω.Spanning` (`EffectiveFaltingsCosets.lean`),
any permuted lists `List.Perm π₁ π₂` of arbitrary length of base-field-paired `k`-derivations agree
on `verticalInvariantField k x` (hence on all polynomial evaluations `MvPolynomial.aeval x P`, on
`IntermediateField.adjoin k (Set.range x)`, and globally on `K` at `ω.IsGenericPoint o ξ`), while
omitting `Closed` already breaks commutation on evaluated coordinate polynomials at order `2`. -/
@[open_question, search_keys "EffectiveFaltingsCosets" "Maurer Cartan" "arbitrary order jet" "LogForms"]
def MaurerCartanArbitraryOrderLogFormsJetInvariance : Prop :=
  (∀ {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ}, ω.Closed → ω.Spanning →
    ∀ {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L},
      ω.InChart o x →
      ∀ {π₁ π₂ : List (Derivation k L L)}, List.Perm π₁ π₂ →
        (∀ D ∈ π₁, HasBaseFieldPairing ω o x D) →
        ∀ {z : L}, z ∈ verticalInvariantField k x →
          iteratedJet π₁ z = iteratedJet π₂ z) ∧
  (∀ {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ}, ω.Closed → ω.Spanning →
    ∀ {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K},
      ω.IsGenericPoint o ξ →
      ∀ {π₁ π₂ : List (Derivation k K K)}, List.Perm π₁ π₂ →
        (∀ D ∈ π₁, HasBaseFieldPairing ω o ξ D) →
        ∀ (z : K), iteratedJet π₁ z = iteratedJet π₂ z) ∧
  (let R := MvPolynomial (Fin 2) ℚ
    let x : Fin 3 → R := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
    let c : Fin 2 → Fin 3 → MvPolynomial (Fin 3) ℚ :=
      ![![0, 1, 0], ![0, -MvPolynomial.X 2, 1]]
    (∀ D : Derivation ℚ R R, (∀ a : Fin 2, chartPairing c x a D = 0) → ∀ l : Fin 3, D (x l) = 0) ∧
      ∃ D₁ D₂ : Derivation ℚ R R,
        (∀ a : Fin 2, chartPairing c x a D₁ ∈ Set.range (algebraMap ℚ R)) ∧
        (∀ a : Fin 2, chartPairing c x a D₂ ∈ Set.range (algebraMap ℚ R)) ∧
        D₁ (D₂ (MvPolynomial.aeval x (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ))) ≠
          D₂ (D₁ (MvPolynomial.aeval x (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ))))

theorem maurerCartanArbitraryOrderLogFormsJetInvariance_proved :
    MaurerCartanArbitraryOrderLogFormsJetInvariance := by
  refine ⟨?_, ?_, chartSpanning_without_closed_noncommuting_aeval⟩
  · intro _ _ _ _ _ _ hClosed hSpan _ _ _ _ _ hChart _ _ hPerm hBase _ hz
    exact iteratedJet_perm_eq_on_verticalInvariantField hClosed hSpan hChart hPerm hBase hz
  · intro _ _ _ _ _ _ hClosed hSpan _ _ _ _ _ hGen _ _ hPerm hBase z
    exact iteratedJet_perm_eq_globally_of_isGenericPoint hClosed hSpan hGen hPerm hBase z

/-- **Open Frontier — Alpöge's `EffectiveSubspace.Statement` (`2026-12-07`)**:
Does `EffectiveSubspaceStatement` (with the explicit single-exponential threshold `singleBound`)
hold unconditionally across all number fields `K` and dimensions `2 ≤ r`? -/
@[open_question, search_keys "EffectiveSubspace" "Alpoge 2026" "Schlickewei subspace theorem" "singleBound"]
def AlpogeEffectiveSubspaceQuestion : Prop :=
  EffectiveSubspaceStatement

/-- **Open Frontier — Single-Exponential-in-`t` `EffectiveRidout` (`RidoutWith subspaceRidoutBound`)**:
Does `RidoutWith subspaceRidoutBound` (shown above to follow unconditionally from
`EffectiveSubspaceStatement` and to imply `EffectiveRidoutStatement`) hold unconditionally across
all degrees `2 ≤ d` and `t : ℕ`? -/
@[open_question, search_keys "EffectiveRidout" "subspaceRidoutBound" "single exponential Ridout" "Alpoge 2026"]
def AlpogeEffectiveRidoutSingleExpQuestion : Prop :=
  RidoutWith subspaceRidoutBound

/-- **Open Frontier — Alpöge's `EffectiveRoth.Statement` (`2026-12-07`)**:
Does `EffectiveRothStatement` (`EffectiveRothWith rothExplicitThreshold`) hold unconditionally
across all degrees `2 ≤ f.natDegree` and integer pairs `(x, y)` (`0 < y`)? -/
@[open_question, search_keys "EffectiveRoth" "Alpoge 2026" "rothExplicitThreshold" "effective Roth theorem"]
def AlpogeEffectiveRothQuestion : Prop :=
  EffectiveRothStatement

end TruthMines.EffectiveRidoutSubspaceAndJetReductions
