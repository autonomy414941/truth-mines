/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.UniformBombieriLangBarriers.GeneralTypeObstructions
import TruthMines.UniformBombieriLangBarriers.PointBoundsReductions

/-!
# Named Questions and Frontier for `UniformBombieriLangBarriers`

Registers the three settled unconditional structural, obstruction, and low-dimensional theorems
proved in this package for Levent Alpöge's `UniformBombieriLang.lean` (7 December 2026 release),
together with the remaining open conjectures in `UniformBombieriLang.lean` starting at ambient
dimension `N ≥ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.UniformBombieriLangBarriers

open MvPolynomial IntermediateField Set

/-! ## Settled questions -/

/-- All-characteristic differential-form and Lüroth subfield obstructions for
`BirationalTypes.GeneralType` and `UniformBounds.GeneralPosition.Dominates`:
`GeneralType k k` holds for every field `k`, whereas `¬ GeneralType k (RatFunc k)` and
`¬ GeneralType k W` hold for every non-trivial subfield `W : IntermediateField k (RatFunc k)`
(`W ≠ ⊥`) in all characteristics, and finite subsets and `𝔸¹_k` satisfy `¬ Dominates δ`. -/
@[open_question, search_keys "UniformBombieriLang" "BirationalTypes.GeneralType" "Luroth"]
def RationalCurveGeneralTypeAndLurothObstructions : Prop :=
  (∀ (k : Type) [Field k], GeneralType k k ∧ ¬ GeneralType k (RatFunc k)) ∧
  (∀ (k : Type) [Field k] (W : IntermediateField k (RatFunc k)),
    W ≠ ⊥ → ¬ GeneralType k W) ∧
  (∀ (k : Type) [Field k] {N : ℕ} {X : Set (Fin N → k)},
    X.Finite → ∀ δ : ℕ, ¬ Dominates δ X) ∧
  (∀ (k : Type) [Field k] [Infinite k] (δ : ℕ),
    ¬ Dominates δ (Set.univ : Set (Fin 1 → k)))

theorem rationalCurveGeneralTypeAndLurothObstructions_proved :
    RationalCurveGeneralTypeAndLurothObstructions := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _; exact ⟨generalType_self k, not_generalType_ratFunc k⟩
  · intro _ _ W hW; exact not_generalType_intermediateField_ratFunc W hW
  · intro _ _ _ _ hfin δ; exact not_dominates_of_finite hfin δ
  · intro _ _ _ δ; exact not_dominates_univ_fin_one δ

/-- Quantitative `Lang → Uniform (B^2)` hypersurface-interpolation reduction and Ackermann
level-22 collapse (`(ack 22 (σ + 1))^2 ≤ ack 23 (σ + 1)` and `Lang₂₂ → Uniform`). -/
@[open_question, search_keys "UniformBombieriLang" "UniformPoints.PointBounds" "BombieriLang"]
def LangToUniformAckermannReduction : Prop :=
  (∀ (B : ℕ → ℕ),
    UniformlyWith B LangPred → UniformlyWith (fun σ => B σ ^ 2) UniformPred) ∧
  (∀ σ : ℕ, (ack 22 (σ + 1)) ^ 2 ≤ ack 23 (σ + 1)) ∧
  (UniformlyWith (fun σ => ack 22 (σ + 1)) LangPred → Uniform)

theorem langToUniformAckermannReduction_proved :
    LangToUniformAckermannReduction :=
  ⟨langWith_implies_uniformWith_sq,
   ack_twenty_two_sq_le_ack_twenty_three,
   lang_level_twenty_two_implies_uniform⟩

/-- Complete unconditional settlement of all three `UniformBombieriLang` point-bound predicates
(`UniformPred`, `LangPred`, `CountPred`) in ambient dimensions `N ≤ 1`, together with the
`𝔸¹`-curve dichotomy proving necessity of the general-type premise in `Count` in every dimension
`N ≥ 1`. -/
@[open_question, search_keys "UniformBombieriLang" "AffineLine" "CaporasoHarrisMazur"]
def LowDimensionalUniformBombieriLangAndA1Sharpness : Prop :=
  (∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ),
    N ≤ σ → N ≤ 1 →
    ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ →
    ∀ X : Set (Fin N → k), CutOutInWeight σ X →
      UniformPred (ack 23 (σ + 1)) (K : Set k) X ∧
      LangPred (ack 23 (σ + 1)) (K : Set k) X ∧
      CountPred (ack 23 (σ + 1)) (K : Set k) X) ∧
  (∀ (k : Type) [Field k] [CharZero k] {N : ℕ} (B : ℕ) (K : Subfield k)
    (X : Set (Fin N → k)) (γ : Fin N → Polynomial K),
    (∃ i : Fin N, 0 < (γ i).natDegree) →
    (∀ t : k, (fun i => ((γ i).map (algebraMap K k)).eval t) ∈ X) →
    CountPred B (K : Set k) X ∧
    (points (K : Set k) X).Infinite ∧
    ¬ (points (K : Set k) X).encard ≤ (B : ℕ∞))

theorem lowDimensionalUniformBombieriLangAndA1Sharpness_proved :
    LowDimensionalUniformBombieriLangAndA1Sharpness := by
  refine ⟨uniformBombieriLang_settled_le_dim_one, ?_⟩
  intro _ _ _ _ B K X γ hnc hin
  exact a1_curve_count_dichotomy B K X γ hnc hin

/-! ## Open next questions in the vein -/

/-- Exact top-level conjecture of Alpöge's `UniformBombieriLang.lean` (7 December 2026):
Ackermann-uniform (`ack 23 (σ + 1)`) hypersurface non-density (`Uniform`), exceptional-locus
stratification (`Lang`), and cardinal point bounds (`Count`) over finitely generated extensions of
purely transcendental fields in characteristic zero. -/
@[open_question, search_keys "UniformBombieriLang" "BombieriLangConjecture" "CaporasoHarrisMazur"]
def UniformBombieriLangConjecture : Prop :=
  UniformBombieriLangStatement

/-- First open ambient-dimension slice (`N = 2`, planar curves and surfaces in `𝔸²_k`) of
`UniformBombieriLang.lean`, encompassing effective/Ackermann-uniform Faltings (`Count` for general-type
planar curves) and planar Bombieri–Lang exceptional stratification (`Lang` and `Uniform` at `N = 2`). -/
@[open_question, search_keys "UniformBombieriLang" "UniformFaltings" "PlanarBombieriLang"]
def PlanarUniformBombieriLangConjecture : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ : ℕ), 2 ≤ σ →
    ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ →
    ∀ X : Set (Fin 2 → k), CutOutInWeight σ X →
      UniformPred (ack 23 (σ + 1)) (K : Set k) X ∧
      LangPred (ack 23 (σ + 1)) (K : Set k) X ∧
      CountPred (ack 23 (σ + 1)) (K : Set k) X

end TruthMines.UniformBombieriLangBarriers
