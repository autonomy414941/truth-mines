import TruthMines.Frontier
import TruthMines.MaurerCartanRidoutSkolemReductions.MaurerCartanAndVojtaAckermann
import TruthMines.MaurerCartanRidoutSkolemReductions.EffectiveRidoutDegreeOneBoundary
import TruthMines.MaurerCartanRidoutSkolemReductions.SkolemComputabilityReduction

/-!
# Named Questions and Frontier for `EffectiveFaltingsCosets` Maurer–Cartan / Ackermann Bounds, `EffectiveRidout`, and `SkolemProblem`

Registers the machine-checked reductions, unconditional computability/Ackermann clauses, boundary
obstructions, and remaining open frontier statements for `EffectiveFaltingsCosets.lean`,
`EffectiveRidout.lean`, and `SkolemProblem.lean` from Levent Alpöge's December 7, 2026 release.
-/

set_option autoImplicit false

namespace TruthMines.MaurerCartanRidoutSkolemReductions

open MvPolynomial

/-- **Pure-`Derivation` Maurer–Cartan Commutativity of Dual Logarithmic Vector Fields**:
Whenever `ω : VerbatimLogForms ρ` satisfies both `Closed` and `Spanning`, any two `k`-derivations
`D, D' : Derivation k L L` whose 1-form pairings at `(o, x)` lie in the base field `k` commute
identically across the entire coordinate polynomial algebra `k[X₀, ..., Xᵣ]`
(`D (D' (aeval x P)) = D' (D (aeval x P))`), yielding order-independent higher Stepanov–Taylor
jets without `p`-adic integration. -/
@[open_question, search_keys "EffectiveFaltingsCosets" "Maurer Cartan" "LogForms Closed" "Stepanov derivation"]
def MaurerCartanLogFormsDualCommutativity : Prop :=
  ∀ {k : Type} [Field k] {r : ℕ} {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : VerbatimLogForms ρ), ω.Closed → ω.Spanning →
    ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L),
      ω.InChart o x →
      ∀ (D D' : Derivation k L L),
        (∀ a : Fin ω.g, ∃ c : k, ω.value a o x D = algebraMap k L c) →
        (∀ a : Fin ω.g, ∃ c' : k, ω.value a o x D' = algebraMap k L c') →
        ∀ P : MvPolynomial (Fin (r + 1)) k,
          D (D' (aeval x P)) = D' (D (aeval x P))

theorem maurerCartanLogFormsDualCommutativity_proved :
    MaurerCartanLogFormsDualCommutativity :=
  fun _ ω hclosed hspan _ _ _ _ _ hchart D D' hD hD' P =>
    ω.maurerCartan_dualDerivations_commute_on_mvPolynomial hclosed hspan hchart D D' hD hD' P

/-- **Unconditional Settlement of the Computability and Ackermann Clauses of `ExplicitWith vojtaConst`**:
Both `∀ j : ℕ, Computable (jump^[j] vojtaConst)` and
`∀ j b : ℕ, jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5)` (the first two top-level conjuncts of
`EffectiveFaltingsCosets.ExplicitWith vojtaConst`, linking `jump^[5] vojtaConst` and
`jump^[6] vojtaConst` to `ack 17` and `ack 18` in `AckermannBounds`) hold unconditionally. -/
@[open_question, search_keys "EffectiveFaltingsCosets" "vojtaConst" "Ackermann hierarchy" "Grzegorczyk jump"]
def VojtaConstComputabilityAndAckermannHierarchy : Prop :=
  (∀ j : ℕ, Computable (jump^[j] vojtaConst)) ∧
  (∀ j b : ℕ, jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5))

theorem vojtaConstComputabilityAndAckermannHierarchy_proved :
    VojtaConstComputabilityAndAckermannHierarchy :=
  ⟨computable_iterate_jump_vojtaConst, iterate_jump_vojtaConst_le_ack⟩

/-- **The `d = 1` Boundary of `EffectiveRidout` — Asymmetric Linear Weak `abc` vs. Balanced Two-Variable Blindness**:
Extending `RidoutBound 1 ε C` (`C > 0`) even to `f(X) = X - 1` (`α = 1`) forces
`Real.log c < C * (1 + Real.log 2 + Real.log (natRadical (a * b * c)))` on every coprime positive
triple `a + b = c` with `b * c ^ ε ≤ a`, while holding trivially with zero radical lower bound on
every balanced triple `a < b * c ^ ε`, and `ridoutExplicit d t` strictly exceeds the height-3
quadratic-exponent tower `2 ^ 2 ^ 2 ^ (24 * (t + 1) ^ 2)`. -/
@[open_question, search_keys "EffectiveRidout" "Ridout theorem" "degree one boundary" "weak abc conjecture"]
def EffectiveRidoutDegreeOneBoundaryDichotomy : Prop :=
  (∀ {ε C : ℝ}, 0 < C → RidoutBound 1 ε C →
    ∀ {a b c : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (b : ℝ) * (c : ℝ) ^ ε ≤ (a : ℝ) →
      Real.log c < C * (1 + Real.log 2 + Real.log (natRadical (a * b * c)))) ∧
  (∀ {a b c : ℕ}, 0 < a → 0 < b → a + b = c →
    ∀ {ε : ℝ}, (a : ℝ) < (b : ℝ) * (c : ℝ) ^ ε →
      ((c : ℤ) : ℝ) ^ (-2 - ε) <
        |(1 : ℝ) - (a : ℤ) / (c : ℤ)| *
          ∏ l ∈ (a * c).primeFactors,
            ((padicNorm l ((a : ℤ) : ℚ) * padicNorm l ((c : ℤ) : ℚ) : ℚ) : ℝ)) ∧
  (∀ d t : ℕ, 2 ^ 2 ^ 2 ^ (24 * (t + 1) ^ 2) < ridoutExplicit d t)

theorem effectiveRidoutDegreeOneBoundaryDichotomy_proved :
    EffectiveRidoutDegreeOneBoundaryDichotomy := by
  refine ⟨?_, ?_, tower_three_quadratic_lt_ridoutExplicit⟩
  · intro _ _ hC hRid _ _ _ ha hb hcop habc hasym
    exact (ridout_degree_one_x_sub_one_forces_asymmetric_linear_weak_abc
      hC hRid ha hb hcop habc hasym).2
  · intro _ _ _ ha hb habc _ hbal
    exact ridout_degree_one_x_sub_one_holds_trivially_on_balanced_triples ha hb habc hbal

/-- **Exact Computability Elimination & Cyclotomic Torsion Bound for `SkolemProblem.Statement`**:
`computable_skolemExplicit` holds unconditionally, the 7-conjunct `SkolemStatement` is logically
equivalent without weakening to the 3 purely arithmetic bound conjuncts
`skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit`, and every `m ≥ 1`
with `Nat.totient m ≤ N.factorial` satisfies `m ≤ 2 * (Nat.totient m) ^ 2`,
`m ≤ torsionBound N.factorial`, and `m ∣ skolemPeriod N`. -/
@[open_question, search_keys "SkolemProblem" "Skolem Mahler Lech" "positivity problem" "linear recurrence decidability"]
def SkolemProblemArithmeticReductionAndTorsionBound : Prop :=
  computable_skolemExplicit ∧
  (SkolemStatement ↔
    skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit) ∧
  (∀ {m N : ℕ}, 0 < m → Nat.totient m ≤ N.factorial →
    m ≤ 2 * (Nat.totient m) ^ 2 ∧ m ≤ torsionBound N.factorial ∧ m ∣ skolemPeriod N)

theorem skolemProblemArithmeticReductionAndTorsionBound_proved :
    SkolemProblemArithmeticReductionAndTorsionBound := by
  refine ⟨computable_skolemExplicit_holds, skolemStatement_iff_arithmetic_bounds, ?_⟩
  intro _ _ hm hphi
  exact ⟨le_two_mul_totient_sq hm,
    totient_le_implies_le_torsionBound hm hphi,
    totient_le_factorial_implies_dvd_skolemPeriod hm hphi⟩

/-- **Open Frontier — Alpöge's Explicit Height-3 `EffectiveRidout` (`2026-12-07`)**:
Does `ridoutWith_explicit` (`RidoutWith ridoutExplicit` for all `d ≥ 2` and `t : ℕ` with
`ridoutExplicit d t = 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000`)
hold unconditionally? -/
@[open_question, search_keys "EffectiveRidout" "Alpoge 2026" "ridoutExplicit" "effective Ridout theorem"]
def AlpogeEffectiveRidoutQuestion : Prop :=
  ridoutWith_explicit

/-- **Open Frontier — Purely Arithmetic Core of Alpöge's `SkolemProblem.Statement` (`2026-12-07`)**:
Do the three explicit arithmetic recurrence bounds
`skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit` (shown above to be
logically equivalent to the full 7-conjunct `SkolemProblem.Statement`) hold unconditionally? -/
@[open_question, search_keys "SkolemProblem" "Alpoge 2026" "skolemExplicit" "signsExplicit"]
def AlpogeSkolemArithmeticBoundsQuestion : Prop :=
  skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit

end TruthMines.MaurerCartanRidoutSkolemReductions
