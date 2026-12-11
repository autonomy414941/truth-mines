/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.SzpiroAndSharpMordellCollapses.SzpiroConjectureCollapseAndMinimalModels
import TruthMines.SzpiroAndSharpMordellCollapses.SharpMordellPsiHeightAndTopLevelCollapses

/-!
# Frontier Questions: `SzpiroConjecture` & `SharpMordellConjecture` Clause Collapses, Global Minimal Models, and Boundary Barriers

Frontier tracking declarations for `TruthMines.SzpiroAndSharpMordellCollapses`:

1. `SzpiroConjectureCollapseAndCrossFileSuite` (**settled**):
   unconditional primitive-recursive settlement of `SzpiroConjecture.ConstantComputable`, exact
   non-weakening 3-to-2 clause collapse of `SzpiroConjecture.Statement`, symbolic domination of
   the `SzpiroConjectureSharp` height-2 factorial constant by the `SzpiroConjecture` tower constant
   across all `(d, m : ℕ)`, full cross-file deduction
   `SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`, and the sharp `ε = 1 / 5`
   `sizeRoot` degeneracy vs. `n + 5` positivity threshold.
2. `SzpiroGloballyMinimalModelAndTateTypeISuite` (**settled**):
   `1728 * |W.Δ| ≤ 2 * max (|W.c₄| ^ 3) (W.c₆ ^ 2)` over `ℤ`, unconditional existence of globally
   minimal integral Weierstrass models over `ℤ` for every elliptic curve `E / ℚ` with `E.Δ ≠ 0`,
   and all-prime (`p = 2, 3` included) Tate–Ogg conductor exponent laws (`f = 0` for Kodaira
   `.typeI 0` and Ogg value `1` with `f ≤ 1` for `.typeI (n + 1)`).
3. `SharpMordellNestedBoundAndTopLevelCollapseSuite` (**settled**):
   unconditional computability of `MilnorWood.nestedBound n` for all `n : ℕ` (settling
   `Computable (nestedBound 22)` in `PointHeightDiagonal`), Ackermann schedule domination
   `ack 19 (s + 5) ≤ alpogeNestedBound n s`, unconditional non-negativity of
   `SmoothCurve.Pair.conductor` across all number fields and arbitrary `bad` sets, the master
   non-weakening 19-to-7 top-level `PsiHeight`/`discHeight` equivalence
   `SharpMordellCoreSeven ↔ SharpMordellFullNineteen`, and the Euler-characteristic boundary
   obstruction at `2 * γ + n = 3` (`(γ = 1, n = 1)`).
4. `AlpogeSzpiroReducedTwoClauseConjecture` (**open**):
   the non-weakened surviving two-clause effective Szpiro conjecture
   `AlpogeSzpiroOverField ∧ AlpogeSzpiroOverRationals` (equivalent to `AlpogeSzpiroStatement` by
   `alpogeSzpiroStatement_iff_two_clauses`).
-/

set_option autoImplicit false

namespace TruthMines.SzpiroAndSharpMordellCollapses

open IsDedekindDomain NumberField

/-- **Settled Frontier Suite 1**: unconditional `SzpiroConjecture.ConstantComputable`, exact 3-to-2
collapse of `SzpiroConjecture.Statement`, symbolic factorial-vs-tower domination, cross-file
`SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`, and the `ε = 1 / 5` `sizeRoot`
degeneracy barrier. -/
@[open_question, search_keys "Alpoge 2026" "SzpiroConjecture" "ConstantComputable"
  "szpiroFieldSharpConst" "SzpiroConjectureSharp" "sizeRoot"]
def SzpiroConjectureCollapseAndCrossFileSuite : Prop :=
  AlpogeSzpiroConstantComputable ∧
  (AlpogeSzpiroStatement ↔ AlpogeSzpiroOverField ∧ AlpogeSzpiroOverRationals) ∧
  (∀ d m : ℕ,
    alpogeSzpiroSharpExplicitConst d m ≤
      alpogeSzpiroFieldSharpConst alpogeSharpConstant d m) ∧
  (AlpogeSzpiroSharpStatement → AlpogeSzpiroStatement) ∧
  (∀ (K : ℝ) (N : ℕ), alpogeSizeRoot (1 / 5) K N = 6) ∧
  (∀ n : ℕ, 0 < 2 * (1 - 5 * (1 / (((n + 5 : ℕ) : ℝ) + 1))))

/-- Unconditional proof settling `SzpiroConjectureCollapseAndCrossFileSuite`. -/
theorem szpiroConjectureCollapseAndCrossFileSuite_holds :
    SzpiroConjectureCollapseAndCrossFileSuite := by
  exact ⟨alpogeSzpiroConstantComputable_holds,
    alpogeSzpiroStatement_iff_two_clauses,
    szpiroSharpExplicitConst_le_szpiroTowerConst,
    alpogeSzpiroSharpStatement_imp_szpiroStatement,
    alpogeSizeRoot_degenerate_at_one_fifth,
    alpogeSizeRoot_denom_pos_shifted⟩

/-- **Settled Frontier Suite 2**: `1728` discriminant dominance, unconditional existence of
globally minimal integral Weierstrass models over `ℤ` for all `E / ℚ` with `E.Δ ≠ 0`, and
all-prime Tate–Ogg conductor exponent laws for Kodaira `.typeI 0` and `.typeI (n + 1)`. -/
@[open_question, search_keys "Alpoge 2026" "IsGloballyMinimal" "WeierstrassCurve"
  "IsTateForm" "conductorExponent" "KodairaSymbol typeI"]
def SzpiroGloballyMinimalModelAndTateTypeISuite : Prop :=
  (∀ W : WeierstrassCurve ℤ, 1728 * |W.Δ| ≤ 2 * max (|W.c₄| ^ 3) (W.c₆ ^ 2)) ∧
  (∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 →
    ∃ (C_min : WeierstrassCurve.VariableChange ℚ) (W_min : WeierstrassCurve ℤ),
      W_min.baseChange ℚ = C_min • E ∧ W_min.Δ ≠ 0 ∧ AlpogeIsGloballyMinimal W_min) ∧
  (∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]),
    AlpogeIsModelOf W E → AlpogeIsTateForm W (.typeI 0) →
      0 ∈ alpogeOggValues E ∧ alpogeConductorExponent E = 0) ∧
  (∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) (n : ℕ),
    AlpogeIsModelOf W E → AlpogeIsTateForm W (.typeI (n + 1)) →
      1 ∈ alpogeOggValues E ∧ alpogeConductorExponent E ≤ 1)

/-- Unconditional proof settling `SzpiroGloballyMinimalModelAndTateTypeISuite`. -/
theorem szpiroGloballyMinimalModelAndTateTypeISuite_holds :
    SzpiroGloballyMinimalModelAndTateTypeISuite := by
  refine ⟨discriminant_term_le_two_mul_max_c4_c6,
    exists_isGloballyMinimal_over_int, ?_, ?_⟩
  · intro p _ W E hmod hTate
    exact isTateForm_typeI_zero_conductorExponent_eq_zero W E hmod hTate
  · intro p _ W E n hmod hTate
    exact isTateForm_typeI_succ_ogg_eq_one W E n hmod hTate

/-- **Settled Frontier Suite 3**: unconditional computability of `MilnorWood.nestedBound`,
Ackermann schedule domination `ack 19 (s + 5) ≤ alpogeNestedBound n s`, unconditional
non-negativity of `SmoothCurve.Pair.conductor`, exact non-weakening 19-to-7 top-level `PsiHeight`
collapse `SharpMordellCoreSeven ↔ SharpMordellFullNineteen`, and the `2 * γ + n = 3` Euler
boundary obstruction. -/
@[open_question, search_keys "Alpoge 2026" "SharpMordellConjecture" "nestedBound"
  "IsPsiHeight" "DiscIsPsi" "SharpMordellAllWith"]
def SharpMordellNestedBoundAndTopLevelCollapseSuite : Prop :=
  (∀ n : ℕ, Computable (alpogeNestedBound n)) ∧
  Computable (alpogeNestedBound 22) ∧
  (∀ n s : ℕ, ack 19 (s + 5) ≤ alpogeNestedBound n s) ∧
  (∀ (F : Type) [Field F] [NumberField F] (bad : Set (HeightOneSpectrum (𝓞 F))),
    0 ≤ alpogePairConductor F bad) ∧
  (∀ S : AlpogeSmoothCurveSystem, S.SharpMordellCoreSeven ↔ S.SharpMordellFullNineteen) ∧
  (∀ (S : AlpogeSmoothCurveSystem) (F₀ : Type) [Field F₀] [NumberField F₀]
      (bad₀ : Set (HeightOneSpectrum (𝓞 F₀))) (P_seq : ℕ → S.Pair F₀),
    (∀ k, S.genus (P_seq k) = 1) →
    (∀ k, S.degree (P_seq k) = 0) →
    (∀ k, S.bad (P_seq k) = bad₀) →
    ∀ h : S.PairFunction,
      (∀ M : ℝ, ∃ k : ℕ, M < h F₀ (P_seq k)) →
      ∀ (ε : ℝ) (C : ℝ),
        ¬ (∀ P : S.Pair F₀, S.genus P = 1 → S.degree P = 0 →
            h F₀ P ≤ (1 + ε) * S.conductor P + C))

/-- Unconditional proof settling `SharpMordellNestedBoundAndTopLevelCollapseSuite`. -/
theorem sharpMordellNestedBoundAndTopLevelCollapseSuite_holds :
    SharpMordellNestedBoundAndTopLevelCollapseSuite := by
  refine ⟨computable_alpogeNestedBound,
    computable_alpogeNestedBound_22,
    ack_nineteen_le_alpogeNestedBound,
    ?_,
    AlpogeSmoothCurveSystem.sharpMordellCoreSeven_iff_fullNineteen,
    ?_⟩
  · intro F _ _ bad
    exact alpogePairConductor_nonneg F bad
  · intro S F₀ _ _ bad₀ P_seq hgen hdeg hbad h hunbdd ε C
    exact S.not_sharpMordell_at_euler_boundary_three F₀ bad₀ P_seq hgen hdeg hbad h hunbdd ε C

/-- **Open Reduced Frontier Target**: the surviving non-weakened two-clause effective Szpiro
conjecture (`AlpogeSzpiroOverField ∧ AlpogeSzpiroOverRationals`), equivalent without loss to
`SzpiroConjecture.Statement` by `alpogeSzpiroStatement_iff_two_clauses`. -/
@[open_question, search_keys "Effective Szpiro conjecture" "Alpoge 2026"
  "SzpiroConjecture OverField" "SzpiroConjecture OverRationals" "tame wild conductor"]
def AlpogeSzpiroReducedTwoClauseConjecture : Prop :=
  AlpogeSzpiroOverField ∧ AlpogeSzpiroOverRationals

end TruthMines.SzpiroAndSharpMordellCollapses
