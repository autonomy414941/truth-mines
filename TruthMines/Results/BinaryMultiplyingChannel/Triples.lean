module

public import TruthMines.Results.BinaryMultiplyingChannel.Positions

/-!
# A triple with exactly one left heavy symbol

The left observation determines the heavy position. The right observation
is still an ordinary word in the original order, so that position is not
provided to the right terminal.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

abbrev Triple (U T D : Type) := Fin 3 × (D × U) × Light U T D × Light U T D

variable {U T D : Type}

def ax (z : Triple U T D) : Fin 3 × D × (T ⊕ U) × (T ⊕ U) :=
  (z.1, z.2.1.1, nx z.2.2.1, nx z.2.2.2)

def ay (z : Triple U T D) : Word (Letter U T D) 3 :=
  weave z.1 (.inr (.inr z.2.1.2)) (ny z.2.2.1) (ny z.2.2.2)

theorem joint_triple : Joint (ax : Triple U T D → _) ay := by
  rintro ⟨i, ⟨a, b⟩, p, q⟩ ⟨j, ⟨c, d⟩, r, s⟩ he
  simp only [both, ax, ay, Prod.mk.injEq] at he
  obtain ⟨⟨rfl, rfl, h₁, h₂⟩, he⟩ := he
  obtain ⟨h₃, h₄, h₅⟩ := (weave_eq _ _ _ _ _ _ _).mp he
  have hp : p = r := joint_light (Prod.ext h₁ h₄)
  have hq : q = s := joint_light (Prod.ext h₂ h₅)
  simp_all

private def wordOf (z : Triple U T D) : Word (Elbow U T D) 3 :=
  weave z.1 (.inl z.2.1) (.inr z.2.2.1) (.inr z.2.2.2)

private theorem word_inj : Function.Injective (wordOf : Triple U T D → _) := by
  rintro ⟨i, a, b, c⟩ ⟨j, d, e, f⟩ he
  exact (weave_letter_eq i j a d b c e f).mp he

private theorem word_mem (z : Triple U T D) : oneMark heavy 3 (wordOf z) := by
  simp [oneMark, wordOf, weave_weight, heavy]

private theorem word_covers (w : Word (Elbow U T D) 3) (hw : oneMark heavy 3 w) :
    ∃ z, wordOf z = w := by
  rw [oneMark, weight, Fintype.card_subtype, card_eq_one] at hw
  obtain ⟨i, hi⟩ := hw
  have he (j : Fin 3) : heavy (w j) ↔ j = i := by
    simpa using show j ∈ ({k | (heavy ∘ w) k} : Finset (Fin 3)) ↔ j ∈ ({i} : Finset (Fin 3))
      from hi ▸ Iff.rfl
  have h₀ := (he i).mpr rfl
  have h₁ := (he (i + 1)).not.mpr (by simp)
  have h₂ := (he (i + 2)).not.mpr (by simp)
  cases e₀ : w i with
  | inr v => simp [e₀, heavy] at h₀
  | inl a =>
    cases e₁ : w (i + 1) with
    | inl v => simp [e₁, heavy] at h₁
    | inr b =>
      cases e₂ : w (i + 2) with
      | inl v => simp [e₂, heavy] at h₂
      | inr c =>
        exact ⟨(i, a, b, c), (weave_ext i _ _ _ w).mpr ⟨e₀.symm, e₁.symm, e₂.symm⟩⟩

private def tripleEquiv : Triple U T D ≃ Subtype (oneMark (heavy : Elbow U T D → _) 3) :=
  branchEquiv wordOf word_inj word_mem word_covers

theorem triple_nonempty [Nonempty U] [Nonempty D] :
    Nonempty (Subtype (oneMark (heavy : Elbow U T D → _) 3)) :=
  Nonempty.map tripleEquiv inferInstance

variable [Fintype U] [Fintype T] [Fintype D]

theorem triple_credit [Nonempty U] [Nonempty D] :
    credit (ax : Triple U T D → _) ay =
      credit (branch (oneMark heavy 3) (block 3 (lx : Elbow U T D → _)))
        (branch (oneMark heavy 3) (block 3 ly)) := by
  apply credit_congr tripleEquiv
  · rintro ⟨i, a, b, c⟩ ⟨j, d, e, f⟩
    change ax _ = ax _ ↔ lx ∘ wordOf (i, a, b, c) = lx ∘ wordOf (j, d, e, f)
    simp only [wordOf, weave_map, lx, weave_letter_eq]
    rfl
  · intro w v
    change ay w = ay v ↔ ly ∘ wordOf w = ly ∘ wordOf v
    simp only [wordOf, weave_map]
    rfl

theorem mass_triple :
    mass (Triple U T D) = 3 * (mass D * mass U) * mass (Light U T D) ^ 2 := by
  have h : mass (Fin 3) = 3 := by simp [mass]
  rw [mass_prod, mass_prod, mass_prod, mass_prod, h]
  ring

end TruthMines.BMC
