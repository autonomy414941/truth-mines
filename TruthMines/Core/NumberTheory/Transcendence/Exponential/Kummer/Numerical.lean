-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include Kummer/Spec. Retain the logarithm argument, including LogAI from Headline, LogAIScaled from LogScaled, and the descent from Numerical/Descend.
module

public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer.Group
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.Character
public import TruthMines.Core.NumberTheory.Transcendence.Shared.TatePeriod
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Logs
public import TruthMines.Core.NumberTheory.Arith.Scale.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TruthMines.Core.NumberTheory.Arith.Scale.Quotient
import TruthMines.Core.NumberTheory.Transcendence.Groups.Affine.Descent
import TruthMines.Core.NumberTheory.Transcendence.Groups.Affine.Independence
import TruthMines.Core.NumberTheory.Transcendence.Shared.LogSpan
import TruthMines.Core.NumberTheory.Transcendence.Fields.Core
import TruthMines.Core.NumberTheory.Transcendence.Fields.Linear

/-! Path-system application for Kummer periods. -/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer

/-- Character obstruction on a Kummer group at a Kummer matrix. -/
def Obstruction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ℓ : ι → ℂ),
    (∀ i, Complex.exp (ℓ i) ∈ qbar) →
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) →
    CharObstruction (group ι) (elt tatePeriodUnit ℓ)

end TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer

end

/-! From Kummer character obstruction to numerical independence. -/

noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Exponential

open Kummer Groups Arith IntermediateField Matrix Complex Set

@[expose] public section

def LogAIScaled.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    ∀ σ : Scale, AlgebraicIndependent σ.S (σ.ι ∘ ℓ)

def LogAI.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    AlgebraicIndependent qbar ℓ

end

section Finite

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Option ι → ℂ}

private def entries (i : ι) (g : GL (Rows ι) ℂ) (j : Option ι) : ℂ :=
  j.elim (g.val ⟨i, 0⟩ ⟨i, 0⟩) (fun k => g.val ⟨k, 0⟩ ⟨k, 1⟩)

private theorem entries_point (i : ι) (a : ℂˣ) (b : ι → ℂ) (j : Option ι) :
    entries i (point a b) j = j.elim a.val b := by
  simp [entries]

private theorem entries_image (i : ι) :
    zClosure (entries i '' (group ι : Set (GL (Rows ι) ℂ))) = univ := by
  have h : ∀ _ : Option ι, Set.Infinite ({0}ᶜ : Set ℂ) := fun _ => (finite_singleton _).infinite_compl
  refine eq_univ_of_univ_subset ?_
  rw [← zClosure_pi_grid h]
  apply zClosure_mono
  intro y hy
  refine ⟨point (Units.mk0 (y none) (hy none)) (y ∘ some), point_mem .., funext fun j => ?_⟩
  rw [entries_point]
  cases j <;> rfl

variable [Nonempty ι]

/-- Genericity on this group means independence of the parameters. -/
private theorem finite_core (h : Obstruction)
    (ht : x none = tatePeriod) (hm : ∀ i, x i ∈ logSpace)
    (hi : LinearIndependent ℚ x) (σ : Scale) :
    AlgebraicIndependent σ.S (σ.ι ∘ x) := by
  let i : ι := Classical.ofNonempty
  have hl : (fun k : Option ι => k.elim tatePeriod (x ∘ some)) = x :=
    funext (by rintro (_ | _); exact ht.symm; rfl)
  have ho := h ι (x ∘ some) (fun k => hm _) (hl.symm ▸ hi) σ σ.S le_rfl
  let g := point tatePeriodUnit (x ∘ some)
  have he : entries i g = x := (funext (entries_point i tatePeriodUnit (x ∘ some))).trans hl
  have he' : entries i (GeneralLinearGroup.map σ.ι.toRingHom g) = σ.ι ∘ x := by
    rw [← he]
    exact funext (by rintro (_ | _) <;> rfl)
  have hr : Regular (entries i) := regular_pi (by
    rintro (_ | k)
    all_goals simp only [entries, Option.elim_none, Option.elim_some]; fun_prop)
  have heq : EquivariantOver σ.S (entries i) := by
    intro τ _ g'
    exact funext (by rintro (_ | _) <;> rfl)

  rw [ai_iff_zClosureOver, ← he']
  exact (hr.zClosureOver_eq_image heq ho.generic).trans (entries_image i)

end Finite

/-- Pass to a (possibly infinite) basis of the log space by finite character. -/
private theorem full_core (h : Obstruction)
    {ι : Type} [Nonempty ι] {x : Option ι → ℂ}
    (ht : x none = tatePeriod) (hi : LinearIndependent ℚ x)
    (hs : Submodule.span ℚ (range x) = logSpace) (σ : Scale) :
    AlgebraicIndependent σ.S (σ.ι ∘ x) := by
  classical
  let y := σ.ι ∘ x
  have hm (i) : x i ∈ logSpace :=
    hs ▸ Submodule.subset_span (mem_range_self _)
  have fin (t : Set (Option ι)) (hf : t.Finite) :
      AlgebraicIndependent σ.S (y ∘ (Subtype.val : t → _)) := by
    -- Enlarge the finite subset so it includes τ and one other log.
    let a : ι := Classical.ofNonempty
    let s := insert a (some ⁻¹' t)
    let : Fintype s :=
      ((hf.preimage (Option.some_injective _).injOn).insert a).fintype
    have : Nonempty s := ⟨a, mem_insert _ _⟩
    let g : Option s → Option ι := Option.map Subtype.val
    have hg : t ⊆ range g := by
      rintro (_ | i) hi'
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, mem_insert_of_mem _ hi'⟩, rfl⟩

    have hi' := finite_core h (x := x ∘ g) ht (fun i => hm _)
      (hi.comp g (Option.map_injective Subtype.val_injective)) σ
    choose f hf using fun i : t => hg i.prop
    have eq : g ∘ f = Subtype.val := funext hf
    rw [← eq]
    exact hi'.comp f (Function.Injective.of_comp (f := g)
      (eq.symm ▸ Subtype.val_injective))
  exact algebraicIndependent_of_finite_type fin

public theorem LogAIScaled.assemblyStep.{u} : Obstruction → LogAIScaled.{u} := by
  intro h ι ℓ hm hi σ
  obtain ⟨_, _, x, ht, hi', hs⟩ := exists_logBasis
  let g := σ.ι.toLinearMap.restrictScalars ℚ
  exact ((full_core h ht hi' hs σ).of_linearIndependent
    (hi.map' g (LinearMap.ker_eq_bot.mpr σ.ι.injective)) (by
      intro i
      change g (ℓ i) ∈ Submodule.span ℚ (range (g ∘ x))
      rw [range_comp, ← Submodule.map_span, hs]
      exact ⟨_, hm i, rfl⟩))

public theorem LogAI.assemblyStep.{u} (h : LogAIScaled.{u}) : LogAI.{u} := by
  intro ι ℓ hℓ li
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  exact (ai_bot.mp ((h ι ℓ hℓ li σ).mono_base bot_le)).of_comp σ.ι

end TruthMines.Core.NumberTheory.Transcendence.Exponential
