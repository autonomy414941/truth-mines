module

public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Recovering an ordered pair by supplying its orientation

Suppose an output identifies each unordered pair of unequal
inputs and is injective on the diagonal. Three labels suffice
for the remaining ambiguity, even when a diagonal output also
occurs off the diagonal.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ : Type} [Fintype Ω]

def UniquePairs (f : Ω × Ω → Γ) : Prop :=
  ∀ a b c d, a ≠ b → c ≠ d → f (a,b) = f (c,d) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private def tag (z : Ω × Ω) : Fin 3 :=
  if z.1 = z.2 then 0
  else if Fintype.equivFin Ω z.1 < Fintype.equivFin Ω z.2 then 1 else 2

private theorem flip {a b : Ω} (h : a ≠ b) : tag (a,b) ≠ tag (b,a) := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin Ω).injective.ne h) with hl | hl
  · simp [tag,h,h.symm,hl,hl.not_gt]
  · simp [tag,h,h.symm,hl,hl.not_gt]

private theorem tag_injective (f : Ω × Ω → Γ) (hu : UniquePairs f)
    (hd : Function.Injective (fun a ↦ f (a,a))) :
    Function.Injective (Law.join f tag) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨he,ht⟩ := Prod.ext_iff.mp h
  change f (a,b) = f (c,d) at he
  change tag (a,b) = tag (c,d) at ht
  by_cases hab : a = b
  · subst b
    by_cases hcd : c = d
    · subst d
      rw [hd he]
    simp [tag,hcd] at ht
    split at ht <;> contradiction
  by_cases hcd : c = d
  · subst d
    simp [tag,hab] at ht
    split at ht <;> contradiction
  rcases hu a b c d hab hcd he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact False.elim (flip hab ht)

theorem info_card (p : Law Ω) (f : Ω → Γ) [Fintype Γ] [Nonempty Γ] :
    p.info f ≤ log (Fintype.card Γ) := by
  have hh := p.code f (Law.uniform Γ).w (Law.uniform Γ).nonneg (Law.uniform Γ).total.le
    (by intro a _; change 0 < (Fintype.card Γ : ℝ)⁻¹; positivity)
  simpa [Law.uniform] using hh

theorem pair_cost (p : Law (Ω × Ω)) (f : Ω × Ω → Γ) [Fintype Γ]
    (hu : UniquePairs f) (hd : Function.Injective (fun a ↦ f (a,a))) :
    p.entropy ≤ p.info f + log 3 := by
  have hh := p.subadd f tag
  rw [p.info_injective _ (tag_injective f hu hd)] at hh
  have ht := info_card p (tag (Ω := Ω))
  norm_num at ht
  linarith only [hh,ht]


end TruthMines.RecoveringSets
