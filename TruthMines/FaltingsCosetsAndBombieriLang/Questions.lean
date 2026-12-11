import TruthMines.Frontier
import TruthMines.FaltingsCosetsAndBombieriLang.EffectiveFaltingsCosetsAndVojtaCollapse
import TruthMines.FaltingsCosetsAndBombieriLang.BombieriLangAndUniformityReductions

/-!
# Named Questions and Frontier for `EffectiveFaltingsCosets`, `VojtaConjecture`, `BombieriLangHypersurface`, `BombieriLangConjecture`, and `UniformBombieriLang`

This module registers the pure-kernel non-weakening top-level clause collapses, cross-file
deductions, zero-dimensional general-type classifications, and singleton domination obstructions
across five of Levent Alpöge's forty-one public Lean 4 statement files (released December 7, 2026)
— `EffectiveFaltingsCosets.lean`, `VojtaConjecture.lean`, `BombieriLangHypersurface.lean`,
`BombieriLangConjecture.lean`, and `UniformBombieriLang.lean` — together with the isolated open
frontier remainders:

## Settled clause collapses, cross-file deductions, and structural barriers

* `EffectiveFaltingsCosetsThreeToTwoCollapse`:
  For every base schedule `V : ℕ → ℕ`, `ExplicitWith V → AckermannBounds`, `CutOutInWeight`
  implies the first clause of `AckermannBounds`, and `EffectiveFaltingsCosets.Statement` collapses
  without weakening to `ExplicitWith vojtaConst ∧ CutOutInWeight`.
* `VojtaConjectureTwoToOneCollapse`:
  For arbitrary growth schedules `(G, T)`, `VojtaExplicitWith G T → VojtaBothDegrees`, collapsing
  `VojtaConjecture.Statement` to `VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit`.
* `BombieriLangHypersurfaceToBombieriLangDeduction`:
  `BombieriLangHypersurface.Statement` unconditionally implies
  `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang` across all
  positive-dimensional projective varieties of general type and all number-field extensions.
* `UniformBombieriLangZeroDimAndSingletonStructure`:
  Every field `k` satisfies `UniformBombieriLang.BirationalTypes.GeneralType k k` (at `n = 0`), no
  singleton `{x₀} ⊆ k^N` satisfies `Dominates δ {x₀}`, and for any `B ≥ 1`, `(points K X).encard ≤ B`
  implies the full `Lang` decomposition at `(B, K, X)`.

## Open frontier questions

* `EffectiveFaltingsCosetsReducedQuestion`:
  `EffectiveFaltingsCosets.ExplicitWith vojtaConst ∧ EffectiveFaltingsCosets.CutOutInWeight`
  (strictly equivalent to `EffectiveFaltingsCosets.Statement`).
* `VojtaConjectureExplicitCoreQuestion`:
  `VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit` (strictly equivalent to
  `VojtaConjecture.Statement`).
* `BombieriLangHypersurfaceFrontierQuestion`:
  `BombieriLangHypersurface.Statement` (which unconditionally implies qualitative `BombieriLang`).
* `UniformBombieriLangFrontierQuestion`:
  `UniformBombieriLang.Statement` (`Uniform ∧ Lang ∧ Count`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.FaltingsCosetsAndBombieriLang

/-! ## Settled reductions, clause collapses, and structural barriers -/

/-- **Exact 3-to-2 Top-Level Clause Collapse of `EffectiveFaltingsCosets.Statement`**:
`ExplicitWith V` unconditionally implies `AckermannBounds` for every `V : ℕ → ℕ`, `CutOutInWeight`
implies `OffCosetsWith (ack 17 (· + 5)) (ack 17 (· + · + 5))`, and
`EffectiveFaltingsCosets.Statement` is equivalent to `ExplicitWith vojtaConst ∧ CutOutInWeight`. -/
@[open_question, search_keys "EffectiveFaltingsCosets" "Faltings theorem" "abelian variety cosets" "Alpoge 41 statements"]
def EffectiveFaltingsCosetsThreeToTwoCollapse : Prop :=
  (∀ V : ℕ → ℕ, EffectiveFaltingsCosets.ExplicitWith V → EffectiveFaltingsCosets.AckermannBounds) ∧
  (EffectiveFaltingsCosets.CutOutInWeight →
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith
      (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))) ∧
  (EffectiveFaltingsCosets.Statement ↔
    EffectiveFaltingsCosets.ExplicitWith
      EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ∧
    EffectiveFaltingsCosets.CutOutInWeight)

theorem effectiveFaltingsCosetsThreeToTwoCollapse_proved :
    EffectiveFaltingsCosetsThreeToTwoCollapse :=
  ⟨explicitWith_implies_ackermannBounds,
   cutOutInWeight_implies_ackermannOffCosets,
   effectiveFaltingsCosetsStatement_iff_two_clauses⟩

/-- **Exact 2-to-1 Top-Level Clause Collapse of `VojtaConjecture.Statement`**:
`VojtaExplicitWith G T` unconditionally implies `VojtaBothDegrees` for every `(G, T)`, collapsing
`VojtaConjecture.Statement` to `VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit`. -/
@[open_question, search_keys "Vojta conjecture" "normal crossings" "Weil functions" "Alpoge 41 statements"]
def VojtaConjectureTwoToOneCollapse : Prop :=
  (∀ (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ),
    VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T →
      VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees) ∧
  (VojtaConjecture.Statement ↔ VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit)

theorem vojtaConjectureTwoToOneCollapse_proved :
    VojtaConjectureTwoToOneCollapse :=
  ⟨vojtaExplicitWith_implies_vojtaBothDegrees, vojtaConjectureStatement_iff_vojtaExplicit⟩

/-- **Cross-File Deduction from `BombieriLangHypersurface` to Qualitative `BombieriLang`**:
`BombieriLangHypersurface.Statement` (and more generally `OneHypersurface G ∧ SizedDataExist` for
any `G : ℕ → ℕ`) unconditionally implies qualitative `BombieriLang`. -/
@[open_question, search_keys "Bombieri Lang conjecture" "varieties of general type" "hypersurface bound" "Alpoge 41 statements"]
def BombieriLangHypersurfaceToBombieriLangDeduction : Prop :=
  (∀ G : ℕ → ℕ,
    BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G →
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist →
      BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang) ∧
  (BombieriLangHypersurface.Statement →
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang)

theorem bombieriLangHypersurfaceToBombieriLangDeduction_proved :
    BombieriLangHypersurfaceToBombieriLangDeduction :=
  ⟨fun G hOne hSized => oneHypersurface_and_sizedDataExist_imply_bombieriLang G hOne hSized,
   bombieriLangHypersurfaceStatement_implies_bombieriLang⟩

/-- **Zero-Dimensional `GeneralType`, Universal Singleton `Dominates` Barrier, and Finite-Point
`Lang` Decomposition in `UniformBombieriLang`**:
Every field `k` satisfies `GeneralType k k`, no singleton `{x₀}` satisfies `Dominates δ {x₀}`, and
for every `B ≥ 1`, `(points K X).encard ≤ B` yields the full `Lang` decomposition via singletons. -/
@[open_question, search_keys "uniform Bombieri Lang" "Caporaso Harris Mazur" "general type domination" "Alpoge 41 statements"]
def UniformBombieriLangZeroDimAndSingletonStructure : Prop :=
  (∀ (k : Type) [Field k], UniformBombieriLang.BirationalTypes.GeneralType k k) ∧
  (∀ (k : Type) [Field k] (N δ : ℕ) (x₀ : Fin N → k),
    ¬ UniformBombieriLang.UniformBounds.GeneralPosition.Dominates δ ({x₀} : Set (Fin N → k))) ∧
  (∀ (k : Type) [Field k] (N B : ℕ), 1 ≤ B →
    ∀ (K : Set k) (X : Set (Fin N → k)),
      (UniformBombieriLang.UniformBounds.GeneralPosition.points K X).encard ≤ B →
      ∃ 𝒵 : Set (Set (Fin N → k)),
        𝒵.encard ≤ B ∧
        UniformBombieriLang.UniformBounds.GeneralPosition.points K X ⊆ ⋃₀ 𝒵 ∧
        ∀ Z ∈ 𝒵,
          UniformBombieriLang.DynamicalSetting.Irred X Z ∧
          UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight B Z ∧
          ∀ e, ¬ UniformBombieriLang.UniformBounds.GeneralPosition.Dominates e Z)

theorem uniformBombieriLangZeroDimAndSingletonStructure_proved :
    UniformBombieriLangZeroDimAndSingletonStructure :=
  ⟨fun k _ => generalType_self k,
   fun _ _ _ δ x₀ => not_dominates_singleton δ x₀,
   fun _ _ _ _ hB K X hCard => lang_decomposition_of_points_encard_le hB K X hCard⟩

/-! ## Open frontier questions -/

/-- **Reduced Two-Clause Effective Faltings Cosets Frontier Question**:
Do `EffectiveFaltingsCosets.ExplicitWith vojtaConst` and `EffectiveFaltingsCosets.CutOutInWeight`
hold? By `effectiveFaltingsCosetsStatement_iff_two_clauses`, this two-clause conjunction is
strictly equivalent to `EffectiveFaltingsCosets.Statement`. -/
@[open_question, search_keys "EffectiveFaltingsCosets" "Mordell Lang" "abelian variety cosets" "Alpoge 41 statements"]
def EffectiveFaltingsCosetsReducedQuestion : Prop :=
  EffectiveFaltingsCosets.ExplicitWith
    EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ∧
  EffectiveFaltingsCosets.CutOutInWeight

/-- **Explicit Tower Core of `VojtaConjecture.Statement`**:
Does `VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit` (`VojtaExplicitWith fiveExponentials threeFold`)
hold? By `vojtaConjectureStatement_iff_vojtaExplicit`, this single clause is strictly equivalent to
`VojtaConjecture.Statement`. -/
@[open_question, search_keys "Vojta conjecture" "fiveExponentials" "threeFold" "Alpoge 41 statements"]
def VojtaConjectureExplicitCoreQuestion : Prop :=
  VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit

/-- **Effective Bombieri–Lang Hypersurface Frontier Question**:
Does `BombieriLangHypersurface.Statement` (`WithForms ∧ FromEquations ∧ SizedDataExist`) hold?
By `bombieriLangHypersurfaceStatement_implies_bombieriLang`, an affirmative answer unconditionally
settles qualitative `BombieriLang`. -/
@[open_question, search_keys "BombieriLangHypersurface" "Bombieri Lang conjecture" "Alpoge 41 statements"]
def BombieriLangHypersurfaceFrontierQuestion : Prop :=
  BombieriLangHypersurface.Statement

/-- **Uniform Bombieri–Lang Frontier Question**:
Does `UniformBombieriLang.Statement` (`Uniform ∧ Lang ∧ Count` with Ackermann bound
`ack 23 (σ + 1)`) hold? -/
@[open_question, search_keys "UniformBombieriLang" "uniform rational points" "Caporaso Harris Mazur" "Alpoge 41 statements"]
def UniformBombieriLangFrontierQuestion : Prop :=
  UniformBombieriLang.Statement

end TruthMines.FaltingsCosetsAndBombieriLang
