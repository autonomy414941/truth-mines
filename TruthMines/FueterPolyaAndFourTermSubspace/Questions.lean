import TruthMines.Frontier
import TruthMines.FueterPolyaAndFourTermSubspace.FourTermDegreeThreeAndSubsumBarriers
import TruthMines.FueterPolyaAndFourTermSubspace.FueterPolyaConstantSpineAndPairings
import TruthMines.FueterPolyaAndFourTermSubspace.FourTermSubspaceAndExplicitInjectivity

/-!
# Named Questions and Frontier for `FourTermEquation`, `FueterPolyaConjecture`, `FueterPolyaExplicit`, and 4-Term `EffectiveSubspace` Reductions

Registers the machine-checked Subspace reductions, height-9 constant-spine bridges, degree-3 Mahler
and vanishing-subsum obstructions, constructive Cantor pairings, affine-linear settlements, and
remaining open frontier statements for `FourTermEquation.lean`, `FueterPolyaConjecture.lean`, and
`FueterPolyaExplicit.lean` from Levent Alpöge's December 7, 2026 release.
-/

set_option autoImplicit false

namespace TruthMines.FueterPolyaAndFourTermSubspace

open scoped NumberField

/-- **Unconditional Bridge From `FourTermEquation.Statement` to `RatInjective (ack 13 31)` and Degree-3 / Vanishing-Subsum Barriers**:
`FourTermEquationStatement` (`OffLines`) over `ℚ` unconditionally implies
`RatInjective (ack 13 31)`, while `HeightLe n 3` fails for every `n : ℕ` on Mahler's off-line cubic
family `mahlerCoeffs = ![1, 1, 1, -1]` and any uniform height bound fails for every `N ≥ 1` on
`diagCoeffs = ![1, -1, 1, -1]` once 2-term subsum non-degeneracy is dropped. -/
@[open_question, search_keys "FourTermEquation" "RatInjective" "Mahler cubic family" "vanishing subsum"]
def FourTermToRatInjectiveAndDegreeThreeBarrier : Prop :=
  (FourTermEquationStatement → RatInjective (ack 13 31)) ∧
  (∀ n : ℕ, ¬ (∀ c x : Fin 4 → ℚ, (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ 3 = 0 →
    (∀ i j, i ≠ j → c i * x i ^ 3 + c j * x j ^ 3 ≠ 0) → HeightLe n 3 c x)) ∧
  (∀ N : ℕ, 1 ≤ N → ∀ B : ℝ, ∃ x : Fin 4 → ℚ,
    (∀ i, x i ≠ 0) ∧ ∑ i, diagCoeffs i * x i ^ N = 0 ∧ B < Height.logHeight x)

theorem fourTermToRatInjectiveAndDegreeThreeBarrier_proved :
    FourTermToRatInjectiveAndDegreeThreeBarrier :=
  ⟨fourTermEquation_implies_ratInjective_ack,
   fun n hall =>
     let ⟨t, _, hc, hsum, hsub, hnot⟩ := not_fourTerm_degree_three_heightLe n
     hnot (hall mahlerCoeffs (mahlerFamily t) hc hsum hsub),
   fun N _ B =>
     let ⟨m, hm2, _, hsum, hB⟩ := fourTerm_vanishing_subsum_unbounded_height N B
     ⟨diagFamily m,
      fun i => by
        fin_cases i
        · norm_num [diagFamily]
        · norm_num [diagFamily]
        · simp [diagFamily]; omega
        · simp [diagFamily]; omega,
      hsum, hB⟩⟩

/-- **Height-9 Tower Bound on `termsConst`, Explicit-to-General `FueterPolya` Bridge, Constructive Cantor Pairings, and Affine-Linear Non-Pairing**:
`(fun x => 2 ^ x)^[9] 421 ≤ subspaceConstant 2 1 0 ≤ termsConst`, `FueterPolyaExplicitStatement`
(`InjectiveFrom 421`) unconditionally implies `∀ A, A = termsConst → RatInjective (24 + 2 * A)`,
both Cantor quadratic polynomials realize `ℕ × ℕ ≃ ℕ` while failing `NotOntoNat` and injectivity on
`ℤ × ℤ`, and `NotOntoNat`, `NoIntPairing`, and `NoRatPairing` hold unconditionally for all
polynomials of total degree `≤ 1`. -/
@[open_question, search_keys "FueterPolyaConjecture" "FueterPolyaExplicit" "subspaceConstant" "Cantor pairing"]
def FueterPolyaTowerBridgeAndAffineSettlement : Prop :=
  ((fun x : ℕ => 2 ^ x)^[9] 421 ≤ subspaceConstant 2 1 0 ∧
    (fun x : ℕ => 2 ^ x)^[9] 421 ≤ termsConst) ∧
  (FueterPolyaExplicitStatement → ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A)) ∧
  (∀ {f : BinaryPolynomial}, f.totalDegree ≤ 1 →
    Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ) ∧
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ)) ∧
    ¬ Function.Bijective (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f))

theorem fueterPolyaTowerBridgeAndAffineSettlement_proved :
    FueterPolyaTowerBridgeAndAffineSettlement :=
  ⟨iter_two_pow_nine_le_subspaceConstant,
   fueterPolyaExplicit_implies_fueterPolya_ratInjective_clause,
   fun hf => ⟨notOntoNat_of_totalDegree_le_one hf,
              noIntPairing_of_totalDegree_le_one hf,
              noRatPairing_of_totalDegree_le_one hf⟩⟩

/-- **All-Number-Field 4-Term Non-Degenerate Linear Weak `abc` and Unconditional Deduction `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement`**:
`EffectiveSubspaceStatement` unconditionally implies both the two-stage `(r = 3, R = 4) + (r = 2, R = 3)`
non-degenerate 4-term linear weak `abc` bound across all algebraic number fields `K` and
`FueterPolyaExplicitStatement` (`InjectiveFrom 421`, with sharp double-exponential threshold
`2 ^ (2 ^ 568)`), hence also `∀ A, A = termsConst → RatInjective (24 + 2 * A)`. -/
@[open_question, search_keys "EffectiveSubspace" "four term weak abc" "FueterPolyaExplicit" "InjectiveFrom 421"]
def EffectiveSubspaceFourTermAbcAndFueterPolyaDeduction : Prop :=
  (EffectiveSubspaceStatement →
    ∀ (K : Type) [Field K] [NumberField K] {z₀ z₁ : K},
      z₀ ≠ 0 → z₁ ≠ 0 → z₀ + z₁ ≠ 1 → z₀ ≠ 1 → z₁ ≠ 1 → z₀ + z₁ ≠ 0 →
      ∀ (T : Finset (NumberField.FinitePlace K)),
        (∀ v : NumberField.FinitePlace K,
          (v z₀ ≠ 1 ∨ v z₁ ≠ 1 ∨ v (1 - z₀ - z₁) ≠ 1) → v ∈ T) →
        affineHeight ![z₀, z₁, (1 : K)] ≤
          ((singleBound 3 4 (Module.finrank ℚ K) 0 : ℝ) +
            8200 * (Module.finrank ℚ K : ℝ) * (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ)) *
            (1 + Real.log |(NumberField.discr K : ℝ)| +
              ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) ∧
  (EffectiveSubspaceStatement → FueterPolyaExplicitStatement) ∧
  (EffectiveSubspaceStatement → ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A))

theorem effectiveSubspaceFourTermAbcAndFueterPolyaDeduction_proved :
    EffectiveSubspaceFourTermAbcAndFueterPolyaDeduction :=
  ⟨fun hSub K _ _ _ _ hz0 hz1 hsum1 hz0_ne1 hz1_ne1 hsum0 T hT =>
     effectiveSubspace_implies_numberField_fourTerm_weak_abc
       hSub K hz0 hz1 hsum1 hz0_ne1 hz1_ne1 hsum0 T hT,
   effectiveSubspace_implies_fueterPolyaExplicit,
   effectiveSubspace_implies_fueterPolya_ratInjective_clause⟩

/-- **Open Frontier — Alpöge's `FourTermEquation.Statement` (`OffLines`, `2026-12-07`)**:
Does `FourTermEquationStatement` (`HeightLe 29 N c x` for all algebraic number fields `F`, all
`N ≥ 7` with `N ≠ 8`, and all non-degenerate 4-term solutions `∑ i, c i * x i ^ N = 0` with nonzero
2-term subsums) hold unconditionally? -/
@[open_question, search_keys "FourTermEquation" "Alpoge 2026" "PlaneOctic OffLines" "HeightLe 29"]
def AlpogeFourTermEquationQuestion : Prop :=
  FourTermEquationStatement

/-- **Open Frontier — The Fueter–Pólya Conjecture and Alpöge's Rational Extension (`2026-12-07`)**:
Do `FueterPolyaConjectureStatement` (`(PairingUnique ∧ NotOntoNat ∧ NoIntPairing) ∧ (NoRatPairing ∧ ∀ A, A = termsConst → RatInjective (24 + 2 * A))`)
and `FueterPolyaExplicitStatement` (`InjectiveFrom 421`) hold unconditionally? -/
@[open_question, search_keys "FueterPolyaConjecture" "FueterPolyaExplicit" "PairingUnique" "NoRatPairing"]
def AlpogeFueterPolyaConjectureQuestion : Prop :=
  FueterPolyaConjectureStatement ∧ FueterPolyaExplicitStatement

end TruthMines.FueterPolyaAndFourTermSubspace
