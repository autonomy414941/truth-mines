module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicCompactTests
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicLocalization
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicRowDual

/-!
# Actual Whittaker evaluations admit exact row cuts

The compact column groups act by the standard arithmetic row character.
Applying the compact coinvariant cutoff to this genuine action localizes
the Levi-coordinate Whittaker function, not a proxy for it.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Ov" => Place.subring (Place.fin v)

open scoped Matrix

/-- View a scaled integral column in the genuine additive column group. -/
noncomputable def scaledIntegerColumn (m : ℕ) (c : Fv) :
    (Fin m → Ov) →+ (Fin m → Fv) where
  toFun b i := c * (b i : Fv)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [mul_add]

/-- The compact integral column group acting at an arbitrary scale. -/
noncomputable def scaledMirabolicColumn (m : ℕ) (c : Fv) :
    Multiplicative (Fin m → Ov) →* mirabolicSubgroup (m + 1) Fv :=
  (mirabolicColumn m Fv).comp (scaledIntegerColumn v m c).toMultiplicative

theorem continuous_scaledMirabolicColumn (m : ℕ) (c : Fv) :
    Continuous (scaledMirabolicColumn v m c) := by
  apply continuous_mirabolicColumn.comp
  change Continuous (scaledIntegerColumn v m c)
  apply continuous_pi
  intro i
  change Continuous (fun b : Fin m → Ov => c * (b i : Fv))
  exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- At a genuine Levi matrix A, the last-column character is indexed
by the last row of A. -/
theorem mirabolicWhittakerEvaluation_scaledColumn
    (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V)
    (l : V →ₗ[ℂ] W) (hl : IsMirabolicWhittakerFunctional v ρ l)
    (c : Fv) (b : Multiplicative (Fin (n + 1) → Ov)) (w : V) (A : Gn (n + 1) Fv) :
    mirabolicWhittakerEvaluation v ρ l (ρ (scaledMirabolicColumn v (n + 1) c b) w) A =
      (integerColumnCharacter v c (lastMatrixRow A) b).val •
        mirabolicWhittakerEvaluation v ρ l w A := by
  let d : Fin (n + 1) → Fv := scaledIntegerColumn v (n + 1) c b.toAdd
  change l (ρ (mirabolicLevi (n + 1) Fv A)
    (ρ (mirabolicColumn (n + 1) Fv (Multiplicative.ofAdd d)) w)) = _
  rw [← Module.End.mul_apply, ← map_mul, mirabolicLevi_mul_mirabolicColumn,
    map_mul, Module.End.mul_apply, ← mirabolicUnipotentInclusion_column]
  rw [hl]
  change (upperUnipotentWhittakerCharacter v (n + 2)
    (mirabolicColumnUnipotent (n + 1) Fv (Multiplicative.ofAdd (A.val *ᵥ d)))).val •
      l (ρ (mirabolicLevi (n + 1) Fv A) w) = _
  rw [upperUnipotentWhittakerCharacter_column]
  have he : (A.val *ᵥ d) (Fin.last n) =
      integerColumnPairing v c (lastMatrixRow A) b.toAdd := by
    unfold integerColumnPairing
    change (∑ i, A.val (Fin.last n) i * (c * (b.toAdd i : Fv))) =
      ∑ i, (A.val (Fin.last n) i * c) * (b.toAdd i : Fv)
    simp only [mul_assoc]
  rw [he]
  rfl

/-- Exact localization of every vector's Whittaker evaluations to one
open column-character fiber. -/
theorem exists_mirabolicWhittaker_row_cut
    (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V)
    (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] W) (hl : IsMirabolicWhittakerFunctional v ρ l)
    (c : Fv) (y : Fin (n + 1) → Fv) (w : V) :
    ∃ z : V, ∀ A : Gn (n + 1) Fv,
      (integerColumnCharacter v c (lastMatrixRow A) = integerColumnCharacter v c y →
        mirabolicWhittakerEvaluation v ρ l z A = mirabolicWhittakerEvaluation v ρ l w A) ∧
      (integerColumnCharacter v c (lastMatrixRow A) ≠ integerColumnCharacter v c y →
        mirabolicWhittakerEvaluation v ρ l z A = 0) := by
  have hc : IsCompact (Ov : Set Fv) := (Place.fin v).isCompact_subring (by simp)
  let _ : CompactSpace Ov := isCompact_iff_compactSpace.mp hc
  let _ : CompactSpace (Multiplicative (Fin (n + 1) → Ov)) :=
    inferInstanceAs (CompactSpace (Fin (n + 1) → Ov))
  obtain ⟨z, hz⟩ := exists_compact_character_cut (W := W) ρ hρ
    (scaledMirabolicColumn v (n + 1) c) (continuous_scaledMirabolicColumn v (n + 1) c)
    (integerColumnCharacter v c y) (integerColumnCharacter_kernel_open v c y) w
  refine ⟨z, fun A => ?_⟩
  exact hz (integerColumnCharacter v c (lastMatrixRow A))
    (l ∘ₗ ρ (mirabolicLevi (n + 1) Fv A))
    (fun b x => by
      change mirabolicWhittakerEvaluation v ρ l (ρ (scaledMirabolicColumn v (n + 1) c b) x) A =
        (integerColumnCharacter v c (lastMatrixRow A) b).val • mirabolicWhittakerEvaluation v ρ l x A
      exact mirabolicWhittakerEvaluation_scaledColumn v ρ l hl c b x A)

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
