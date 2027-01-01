/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.Logic.Relation
public import TruthMines.Core.Logic.GentzenCutElimination.SequentCalculus

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.GentzenCutElimination

open FirstOrder FirstOrder.Language

universe u v w

/-!
# Gentzen's Hauptsatz (Cut Elimination), Syntactic Consistency, and Subformula Property

This module proves Gentzen's Cut-Elimination Theorem (`Hauptsatz`, Gentzen 1935) for the
first-order classical sequent calculus with equality `G3c=` (Negri & von Plato 2001,
*Structural Proof Theory*, Ch. 6 §6.5, Theorem 6.5.1; Troelstra & Schwichtenberg 2000, Ch. 4),
together with its core proof-theoretic consequences:

* **Cut Admissibility & Elimination** (`cut_admissible`, `cut_elimination`,
  `provable_iff_provableWithCut`): proved by lexicographic strong induction on
  `(formulaSize φ, h₁ + h₂)`.
* **General Identity, Modus Ponens, and Equality Axioms** (`ax_general`, `modus_ponens`,
  `provable_eq_refl`, `provable_eq_symm`, `provable_eq_trans`, `provable_eq_func`,
  `provable_eq_rel`).
* **Purely Syntactic Consistency** (`not_derivable_empty`, `not_provable_empty`,
  `not_provableWithCut_empty`): proved syntactically without constructing any model.
* **Subformula Property**:
  - `subformula_property_G3cEq` (and `provableWithCut_subformula_property`): every non-atomic
    formula occurring anywhere in a cut-free `G3c=` derivation of `Γ ⇒ Δ` is a subformula
    instance of `Γ ∪ Δ` (Negri & von Plato Ch. 6 §6.5).
  - `subformula_property_noEq`: in equality-free cut-free derivations (`DerivableNoEq`),
    every formula (atomic or compound) occurring anywhere in the derivation is a subformula
    instance of `Γ ∪ Δ` (Gentzen 1935).
-/

section CutAdmissibility

variable {L : Language.{u, v}} {α : Type w}

private theorem list_subset_cons_of_mem {γ : Type*} {a : γ} {l : List γ} (h : a ∈ l) :
    (a :: l) ⊆ l := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact h
  · exact hx'

private theorem list_swap_subset' {γ : Type*} (a b : γ) (l : List γ) :
    (a :: b :: l) ⊆ (b :: a :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx' with rfl | hx''
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'')

private theorem list_cons_subset_cons' {γ : Type*} {a : γ} {l₁ l₂ : List γ} (h : l₁ ⊆ l₂) :
    (a :: l₁) ⊆ (a :: l₂) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h hx')

/-- **Gentzen's Cut-Admissibility Theorem (`G3c=`)**: if `Γ ⇒ φ, Δ` and `φ, Γ ⇒ Δ` are both
cut-free derivable, then `Γ ⇒ Δ` is cut-free derivable.

Proved by nested strong induction on `(formulaSize φ, h₁ + h₂)`. In principal `imp` cuts we
cross-cut and apply `impL_inv`; in principal `all` cuts we permute through `d₂`, cross-cut
on both premises, instantiate the eigenvariable via `derivable_subst_fresh`, and cut on the
strictly smaller instance `instTerm ψ t`. All equality rules are left-only, so they permute
unconditionally above any cut. -/
theorem cut_admissible [Infinite α] :
    ∀ {h₁ h₂ : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.Formula α},
      Derivable h₁ Γ (φ :: Δ) → Derivable h₂ (φ :: Γ) Δ → Provable Γ Δ := by
  suffices main : ∀ (sz : ℕ),
      ∀ (sumH : ℕ),
      ∀ {h₁ h₂ : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.Formula α},
        formulaSize φ = sz → h₁ + h₂ = sumH →
        Derivable h₁ Γ (φ :: Δ) → Derivable h₂ (φ :: Γ) Δ → Provable Γ Δ by
    intro h₁ h₂ Γ Δ φ d₁ d₂
    exact main (formulaSize φ) (h₁ + h₂) rfl rfl d₁ d₂
  intro sz
  induction sz using Nat.strong_induction_on with
  | h sz ihSize =>
    intro sumH
    induction sumH using Nat.strong_induction_on with
    | h sumH ihSum =>
      intro h₁ h₂ Γ Δ φ hsz hsum d₁ d₂
      have cutInner : ∀ {h₁' h₂' : ℕ} {Γ' Δ' : List (L.Formula α)},
          h₁' + h₂' < sumH →
          Derivable h₁' Γ' (φ :: Δ') → Derivable h₂' (φ :: Γ') Δ' → Provable Γ' Δ' :=
        fun hlt e₁ e₂ => ihSum _ hlt hsz rfl e₁ e₂
      have cutSmaller : ∀ {Γ' Δ' : List (L.Formula α)} {ψ : L.Formula α},
          formulaSize ψ < sz →
          Provable Γ' (ψ :: Δ') → Provable (ψ :: Γ') Δ' → Provable Γ' Δ' := by
        rintro Γ' Δ' ψ hlt ⟨k₁, e₁⟩ ⟨k₂, e₂⟩
        exact ihSize _ hlt (k₁ + k₂) rfl rfl e₁ e₂
      cases d₁ with
      | ax_rel R ts hL hR =>
        rcases List.mem_cons.mp hR with hEq | hR'
        · rw [hEq] at hL
          exact ⟨h₂, derivable_weak (list_subset_cons_of_mem hL) (List.Subset.refl _) d₂⟩
        · exact ⟨0, .ax_rel R ts hL hR'⟩
      | ax_eq t₁ t₂ hL hR =>
        rcases List.mem_cons.mp hR with hEq | hR'
        · rw [hEq] at hL
          exact ⟨h₂, derivable_weak (list_subset_cons_of_mem hL) (List.Subset.refl _) d₂⟩
        · exact ⟨0, .ax_eq t₁ t₂ hL hR'⟩
      | botL hL =>
        exact ⟨0, .botL hL⟩
      | @impL h₁' _ _ ψ₁ ψ₂ hL d₁a d₁b =>
        have hlt : h₁' + h₂ < sumH := by omega
        have ⟨ka, da⟩ := cutInner hlt
          (derivable_weak (List.Subset.refl _) (list_swap_subset' ψ₁ φ Δ) d₁a)
          (derivable_weak (List.Subset.refl _) (List.subset_cons_of_subset _ (List.Subset.refl _)) d₂)
        have ⟨kb, db⟩ := cutInner hlt d₁b
          (derivable_weak (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
            (List.Subset.refl _) d₂)
        exact ⟨max ka kb + 1, .impL hL
          (derivable_mono_height (Nat.le_max_left _ _) da)
          (derivable_mono_height (Nat.le_max_right _ _) db)⟩
      | @impR h₁' _ _ ψ₁ ψ₂ hR d₁' =>
        have hlt : h₁' + h₂ < sumH := by omega
        rcases List.mem_cons.mp hR with hEq | hR'
        · subst hEq
          have h₁_clean : Provable (ψ₁ :: Γ) (ψ₂ :: Δ) := cutInner hlt
            (derivable_weak (List.Subset.refl _) (list_swap_subset' ψ₂ (ψ₁.imp ψ₂) Δ) d₁')
            (derivable_weak (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
              (List.subset_cons_of_subset _ (List.Subset.refl _)) d₂)
          have ⟨d₂a, d₂b⟩ := impL_inv d₂
          have hlt₁ : formulaSize ψ₁ < sz := by simp [← hsz]
          have hlt₂ : formulaSize ψ₂ < sz := by simp [← hsz]
          have hmid : Provable Γ (ψ₂ :: Δ) := cutSmaller hlt₁
            ⟨h₂, derivable_weak (List.Subset.refl _)
              (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _))) d₂a⟩
            h₁_clean
          exact cutSmaller hlt₂ hmid ⟨h₂, d₂b⟩
        · have ⟨k, dk⟩ := cutInner hlt
            (derivable_weak (List.Subset.refl _) (list_swap_subset' ψ₂ φ Δ) d₁')
            (derivable_weak (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
              (List.subset_cons_of_subset _ (List.Subset.refl _)) d₂)
          exact ⟨k + 1, .impR hR' dk⟩
      | @allL h₁' _ _ ψ t hL d₁' =>
        have hlt : h₁' + h₂ < sumH := by omega
        have ⟨k, dk⟩ := cutInner hlt d₁'
          (derivable_weak (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
            (List.Subset.refl _) d₂)
        exact ⟨k + 1, .allL t hL dk⟩
      | @allR h₁' _ _ ψ y hR hfresh d₁' =>
        have hlt₁ : h₁' + h₂ < sumH := by omega
        rcases List.mem_cons.mp hR with hEq | hR'
        · subst hEq
          have d₁_orig : Derivable (h₁' + 1) Γ (ψ.all :: Δ) := .allR y List.mem_cons_self hfresh d₁'
          cases d₂ with
          | ax_rel R ts hL₂ hR₂ =>
            rcases List.mem_cons.mp hL₂ with hAbs | hL₂'
            · cases hAbs
            · exact ⟨0, .ax_rel R ts hL₂' hR₂⟩
          | ax_eq t₁ t₂ hL₂ hR₂ =>
            rcases List.mem_cons.mp hL₂ with hAbs | hL₂'
            · cases hAbs
            · exact ⟨0, .ax_eq t₁ t₂ hL₂' hR₂⟩
          | botL hL₂ =>
            rcases List.mem_cons.mp hL₂ with hAbs | hL₂'
            · cases hAbs
            · exact ⟨0, .botL hL₂'⟩
          | @impL h₂' _ _ χ₁ χ₂ hL₂ d₂a d₂b =>
            rcases List.mem_cons.mp hL₂ with hAbs | hL₂'
            · cases hAbs
            · have hlt₂ : (h₁' + 1) + h₂' < sumH := by omega
              have ⟨ka, da⟩ := cutInner hlt₂
                (derivable_weak (List.Subset.refl _)
                  (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _))) d₁_orig)
                d₂a
              have ⟨kb, db⟩ := cutInner hlt₂
                (derivable_weak (List.subset_cons_of_subset _ (List.Subset.refl _))
                  (List.Subset.refl _) d₁_orig)
                (derivable_weak (list_swap_subset' χ₂ ψ.all Γ) (List.Subset.refl _) d₂b)
              exact ⟨max ka kb + 1, .impL hL₂'
                (derivable_mono_height (Nat.le_max_left _ _) da)
                (derivable_mono_height (Nat.le_max_right _ _) db)⟩
          | @impR h₂' _ _ χ₁ χ₂ hR₂ d₂' =>
            have hlt₂ : (h₁' + 1) + h₂' < sumH := by omega
            have ⟨k, dk⟩ := cutInner hlt₂
              (derivable_weak (List.subset_cons_of_subset _ (List.Subset.refl _))
                (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _))) d₁_orig)
              (derivable_weak (list_swap_subset' χ₁ ψ.all Γ) (List.Subset.refl _) d₂')
            exact ⟨k + 1, .impR hR₂ dk⟩
          | @allL h₂' _ _ χ t hL₂ d₂' =>
            have hlt₂ : (h₁' + 1) + h₂' < sumH := by omega
            rcases List.mem_cons.mp hL₂ with hEqχ | hL₂'
            · cases hEqχ
              have hd₂_clean : Provable (instTerm ψ t :: Γ) Δ := cutInner hlt₂
                (derivable_weak (List.subset_cons_of_subset _ (List.Subset.refl _))
                  (List.Subset.refl _) d₁_orig)
                (derivable_weak (list_swap_subset' (instTerm ψ t) ψ.all Γ) (List.Subset.refl _) d₂')
              have d₂_orig : Derivable (h₂' + 1) (ψ.all :: Γ) Δ :=
                .allL t List.mem_cons_self d₂'
              have ⟨k₁, dk₁⟩ : Provable Γ (instTerm ψ (Term.var y) :: Δ) := cutInner hlt₁
                (derivable_weak (List.Subset.refl _) (list_swap_subset' (instTerm ψ (Term.var y)) ψ.all Δ) d₁')
                (derivable_weak (List.Subset.refl _) (List.subset_cons_of_subset _ (List.Subset.refl _)) d₂_orig)
              have hfresh' : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ ∪ freeVarSet ψ := by
                rintro ((h1 | h2) | h3)
                · exact hfresh (Or.inl h1)
                · exact hfresh (Or.inr (mem_freeVarSetList.mpr (by
                    rcases mem_freeVarSetList.mp h2 with ⟨θ, hθ, hx⟩
                    exact ⟨θ, List.mem_cons_of_mem _ hθ, hx⟩)))
                · exact hfresh (Or.inr (mem_freeVarSetList.mpr ⟨ψ.all, List.mem_cons_self, h3⟩))
              have hd₁_t : Derivable k₁ Γ (instTerm ψ t :: Δ) :=
                derivable_subst_fresh t hfresh' dk₁
              have hlt_sz : formulaSize (instTerm ψ t) < sz := by
                rw [formulaSize_instTerm, ← hsz]
                exact Nat.lt_succ_self _
              exact cutSmaller hlt_sz ⟨k₁, hd₁_t⟩ hd₂_clean
            · have ⟨k, dk⟩ := cutInner hlt₂
                (derivable_weak (List.subset_cons_of_subset _ (List.Subset.refl _))
                  (List.Subset.refl _) d₁_orig)
                (derivable_weak (list_swap_subset' (instTerm χ t) ψ.all Γ) (List.Subset.refl _) d₂')
              exact ⟨k + 1, .allL t hL₂' dk⟩
          | @allR h₂' _ _ χ z hR₂ hfresh₂ d₂' =>
            have hlt₂ : (h₁' + 1) + h₂' < sumH := by omega
            have hfresh₂' : z ∉ freeVarSetList Γ ∪ freeVarSetList Δ := by
              rintro (h1 | h2)
              · exact hfresh₂ (Or.inl (freeVarSetList_subset_of_subset (List.subset_cons_of_subset _ (List.Subset.refl _)) h1))
              · exact hfresh₂ (Or.inr h2)
            have ⟨k, dk⟩ := cutInner hlt₂
              (derivable_weak (List.Subset.refl _)
                (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _))) d₁_orig)
              d₂'
            exact ⟨k + 1, .allR z hR₂ hfresh₂' dk⟩
          | @eqRefl h₂' _ _ t d₂' =>
            have hlt₂ : (h₁' + 1) + h₂' < sumH := by omega
            have ⟨k, dk⟩ := cutInner hlt₂
              (derivable_weak (List.subset_cons_of_subset _ (List.Subset.refl _))
                (List.Subset.refl _) d₁_orig)
              (derivable_weak (list_swap_subset' (BoundedFormula.equal t t) ψ.all Γ) (List.Subset.refl _) d₂')
            exact ⟨k + 1, .eqRefl t dk⟩
          | @eqReplEqL h₂' _ _ t s u C heq hctx d₂' =>
            rcases List.mem_cons.mp heq with hAbs | heq'
            · cases hAbs
            · rcases List.mem_cons.mp hctx with hAbs | hctx'
              · cases hAbs
              · have hlt₂ : (h₁' + 1) + h₂' < sumH := by omega
                have ⟨k, dk⟩ := cutInner hlt₂
                  (derivable_weak (List.subset_cons_of_subset _ (List.Subset.refl _))
                    (List.Subset.refl _) d₁_orig)
                  (derivable_weak (list_swap_subset' (BoundedFormula.equal (substHole C s) u) ψ.all Γ)
                    (List.Subset.refl _) d₂')
                exact ⟨k + 1, .eqReplEqL t s u C heq' hctx' dk⟩
          | @eqReplEqR h₂' _ _ t s u C heq hctx d₂' =>
            rcases List.mem_cons.mp heq with hAbs | heq'
            · cases hAbs
            · rcases List.mem_cons.mp hctx with hAbs | hctx'
              · cases hAbs
              · have hlt₂ : (h₁' + 1) + h₂' < sumH := by omega
                have ⟨k, dk⟩ := cutInner hlt₂
                  (derivable_weak (List.subset_cons_of_subset _ (List.Subset.refl _))
                    (List.Subset.refl _) d₁_orig)
                  (derivable_weak (list_swap_subset' (BoundedFormula.equal u (substHole C s)) ψ.all Γ)
                    (List.Subset.refl _) d₂')
                exact ⟨k + 1, .eqReplEqR t s u C heq' hctx' dk⟩
          | @eqReplRel h₂' _ _ _ R t s Cs heq hctx d₂' =>
            rcases List.mem_cons.mp heq with hAbs | heq'
            · cases hAbs
            · rcases List.mem_cons.mp hctx with hAbs | hctx'
              · cases hAbs
              · have hlt₂ : (h₁' + 1) + h₂' < sumH := by omega
                have ⟨k, dk⟩ := cutInner hlt₂
                  (derivable_weak (List.subset_cons_of_subset _ (List.Subset.refl _))
                    (List.Subset.refl _) d₁_orig)
                  (derivable_weak (list_swap_subset' (BoundedFormula.rel R (fun i => substHole (Cs i) s)) ψ.all Γ)
                    (List.Subset.refl _) d₂')
                exact ⟨k + 1, .eqReplRel R t s Cs heq' hctx' dk⟩
        · have hfresh' : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ := by
            rintro (h1 | h2)
            · exact hfresh (Or.inl h1)
            · exact hfresh (Or.inr (freeVarSetList_subset_of_subset (List.subset_cons_of_subset _ (List.Subset.refl _)) h2))
          have ⟨k, dk⟩ := cutInner hlt₁
            (derivable_weak (List.Subset.refl _) (list_swap_subset' (instTerm ψ (Term.var y)) φ Δ) d₁')
            (derivable_weak (List.Subset.refl _) (List.subset_cons_of_subset _ (List.Subset.refl _)) d₂)
          exact ⟨k + 1, .allR y hR' hfresh' dk⟩
      | @eqRefl h₁' _ _ t d₁' =>
        have hlt : h₁' + h₂ < sumH := by omega
        have ⟨k, dk⟩ := cutInner hlt d₁'
          (derivable_weak (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
            (List.Subset.refl _) d₂)
        exact ⟨k + 1, .eqRefl t dk⟩
      | @eqReplEqL h₁' _ _ t s u C heq hctx d₁' =>
        have hlt : h₁' + h₂ < sumH := by omega
        have ⟨k, dk⟩ := cutInner hlt d₁'
          (derivable_weak (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
            (List.Subset.refl _) d₂)
        exact ⟨k + 1, .eqReplEqL t s u C heq hctx dk⟩
      | @eqReplEqR h₁' _ _ t s u C heq hctx d₁' =>
        have hlt : h₁' + h₂ < sumH := by omega
        have ⟨k, dk⟩ := cutInner hlt d₁'
          (derivable_weak (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
            (List.Subset.refl _) d₂)
        exact ⟨k + 1, .eqReplEqR t s u C heq hctx dk⟩
      | @eqReplRel h₁' _ _ _ R t s Cs heq hctx d₁' =>
        have hlt : h₁' + h₂ < sumH := by omega
        have ⟨k, dk⟩ := cutInner hlt d₁'
          (derivable_weak (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
            (List.Subset.refl _) d₂)
        exact ⟨k + 1, .eqReplRel R t s Cs heq hctx dk⟩

/-- Cut admissibility packaged for `Provable`. -/
theorem cut_provable [Infinite α] {Γ Δ : List (L.Formula α)} {φ : L.Formula α}
    (h₁ : Provable Γ (φ :: Δ)) (h₂ : Provable (φ :: Γ) Δ) : Provable Γ Δ :=
  let ⟨_, d₁⟩ := h₁
  let ⟨_, d₂⟩ := h₂
  cut_admissible d₁ d₂

/-- **Gentzen's Hauptsatz (Cut-Elimination Theorem)** for full first-order classical logic
with equality (`G3c=`, Gentzen 1935; Negri & von Plato 2001, Ch. 6 Thm. 6.5.1): every sequent
provable with the `cut` rule is provable without `cut`. -/
theorem cut_elimination [Infinite α] {Γ Δ : List (L.Formula α)}
    (d : ProvableWithCut Γ Δ) : Provable Γ Δ := by
  induction d with
  | ax_rel R ts hL hR => exact ⟨0, .ax_rel R ts hL hR⟩
  | ax_eq t₁ t₂ hL hR => exact ⟨0, .ax_eq t₁ t₂ hL hR⟩
  | botL hL => exact ⟨0, .botL hL⟩
  | impL hL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨h₁, d₁⟩
    rcases ih₂ with ⟨h₂, d₂⟩
    exact ⟨max h₁ h₂ + 1, .impL hL
      (derivable_mono_height (Nat.le_max_left _ _) d₁)
      (derivable_mono_height (Nat.le_max_right _ _) d₂)⟩
  | impR hR _ ih =>
    rcases ih with ⟨h, d⟩
    exact ⟨h + 1, .impR hR d⟩
  | allL t hL _ ih =>
    rcases ih with ⟨h, d⟩
    exact ⟨h + 1, .allL t hL d⟩
  | allR y hR hfresh _ ih =>
    rcases ih with ⟨h, d⟩
    exact ⟨h + 1, .allR y hR hfresh d⟩
  | eqRefl t _ ih =>
    rcases ih with ⟨h, d⟩
    exact ⟨h + 1, .eqRefl t d⟩
  | eqReplEqL t s u C heq hctx _ ih =>
    rcases ih with ⟨h, d⟩
    exact ⟨h + 1, .eqReplEqL t s u C heq hctx d⟩
  | eqReplEqR t s u C heq hctx _ ih =>
    rcases ih with ⟨h, d⟩
    exact ⟨h + 1, .eqReplEqR t s u C heq hctx d⟩
  | eqReplRel R t s Cs heq hctx _ ih =>
    rcases ih with ⟨h, d⟩
    exact ⟨h + 1, .eqReplRel R t s Cs heq hctx d⟩
  | cut _ _ _ ih₁ ih₂ =>
    exact cut_provable ih₁ ih₂

/-- Equivalence between cut-free and cut-allowing provability in `G3c=`. -/
theorem provable_iff_provableWithCut [Infinite α] {Γ Δ : List (L.Formula α)} :
    Provable Γ Δ ↔ ProvableWithCut Γ Δ :=
  ⟨Provable.toWithCut, cut_elimination⟩

end CutAdmissibility

section DerivedRulesAndEquality

variable {L : Language.{u, v}} {α : Type w}

/-- General identity axiom: every formula `φ` (atomic or compound) satisfies `⊢ φ ⇒ φ`. -/
theorem ax_general [Infinite α] (φ : L.Formula α) : Provable [φ] [φ] := by
  suffices main : ∀ (n : ℕ) (ψ : L.Formula α), formulaSize ψ = n → Provable [ψ] [ψ] from
    main (formulaSize φ) φ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ψ hsz
    cases ψ with
    | falsum => exact ⟨0, .botL List.mem_cons_self⟩
    | equal t₁ t₂ => exact ⟨0, .ax_eq t₁ t₂ List.mem_cons_self List.mem_cons_self⟩
    | rel R ts => exact ⟨0, .ax_rel R ts List.mem_cons_self List.mem_cons_self⟩
    | imp ψ₁ ψ₂ =>
      have hlt₁ : formulaSize ψ₁ < n := by rw [← hsz]; simp
      have hlt₂ : formulaSize ψ₂ < n := by rw [← hsz]; simp
      rcases ih _ hlt₁ ψ₁ rfl with ⟨h₁, d₁⟩
      rcases ih _ hlt₂ ψ₂ rfl with ⟨h₂, d₂⟩
      refine ⟨max h₁ h₂ + 2,
        .impR List.mem_cons_self (.impL (List.mem_cons_of_mem _ List.mem_cons_self) ?_ ?_)⟩
      · exact derivable_mono_height (Nat.le_max_left _ _)
          (derivable_weak (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h
            · exact List.mem_cons_self
            · cases h)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h
              · exact List.mem_cons_self
              · cases h) d₁)
      · exact derivable_mono_height (Nat.le_max_right _ _)
          (derivable_weak (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h
            · exact List.mem_cons_self
            · cases h)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h
              · exact List.mem_cons_self
              · cases h) d₂)
    | all ψ =>
      obtain ⟨y, hy⟩ := exists_fresh_var_sequent [ψ.all] [ψ.all]
      have hlt : formulaSize (instTerm ψ (Term.var y)) < n := by
        rw [formulaSize_instTerm, ← hsz]
        exact Nat.lt_succ_self _
      rcases ih _ hlt (instTerm ψ (Term.var y)) rfl with ⟨h, d⟩
      refine ⟨h + 2, .allR y List.mem_cons_self hy (.allL (Term.var y) List.mem_cons_self ?_)⟩
      exact derivable_weak
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h'
          · exact List.mem_cons_self
          · cases h')
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h'
          · exact List.mem_cons_self
          · cases h') d

/-- General identity in arbitrary contexts: if `φ ∈ Γ` and `φ ∈ Δ`, then `Provable Γ Δ`. -/
theorem ax_general_mem [Infinite α] {Γ Δ : List (L.Formula α)} {φ : L.Formula α}
    (hL : φ ∈ Γ) (hR : φ ∈ Δ) : Provable Γ Δ :=
  (ax_general φ).weak
    (fun _ hx => by rcases List.mem_cons.mp hx with rfl | h; exact hL; cases h)
    (fun _ hx => by rcases List.mem_cons.mp hx with rfl | h; exact hR; cases h)

/-- Modus Ponens is admissible in cut-free `G3c=`. -/
theorem modus_ponens [Infinite α] {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
    (h₁ : Provable Γ (φ :: Δ)) (h₂ : Provable Γ ((φ.imp ψ) :: Δ)) :
    Provable Γ (ψ :: Δ) := by
  rcases h₂ with ⟨h₂, d₂⟩
  have d₂' := impR_inv d₂
  exact cut_provable (h₁.weak (List.Subset.refl _) (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))) ⟨h₂, d₂'⟩

/-- Reflexivity of equality is cut-free provable: `⊢ ⇒ (t =' t)`. -/
theorem provable_eq_refl (t : L.Term α) : Provable [] [Term.equal t t] :=
  ⟨1, .eqRefl (t.relabel Sum.inl) (.ax_eq _ _ List.mem_cons_self List.mem_cons_self)⟩

/-- Symmetry of equality is cut-free provable: `⊢ (t =' s) ⇒ (s =' t)`. -/
theorem provable_eq_symm (t s : L.Term α) :
    Provable [Term.equal t s] [Term.equal s t] := by
  refine ⟨2, .eqRefl (t.relabel Sum.inl) ?_⟩
  refine .eqReplEqL (t.relabel Sum.inl) (s.relabel Sum.inl) (t.relabel Sum.inl)
    (Term.var none) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self ?_
  exact .ax_eq _ _ List.mem_cons_self List.mem_cons_self

/-- Transitivity of equality is cut-free provable: `⊢ (t =' s), (s =' u) ⇒ (t =' u)`. -/
theorem provable_eq_trans (t s u : L.Term α) :
    Provable [Term.equal t s, Term.equal s u] [Term.equal t u] := by
  refine ⟨1, .eqReplEqR (s.relabel Sum.inl) (u.relabel Sum.inl) (t.relabel Sum.inl)
    (Term.var none) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self ?_⟩
  exact .ax_eq _ _ List.mem_cons_self List.mem_cons_self

private theorem substHole_relabel_some {γ : Type*} (u t : L.Term γ) :
    substHole (u.relabel some) t = u := by
  rw [substHole, term_subst_relabel]
  have h : Option.elim' t (Term.var (L := L)) ∘ some = Term.var := by funext x; rfl
  rw [h, term_subst_id]

/-- Function congruence is cut-free provable:
`⊢ (ts 0 =' ss 0), …, (ts (n-1) =' ss (n-1)) ⇒ (f ts =' f ss)`. -/
theorem provable_eq_func [Infinite α] {n : ℕ} (f : L.Functions n)
    (ts ss : Fin n → L.Term α) :
    Provable (List.ofFn fun i => Term.equal (ts i) (ss i))
      [Term.equal (Term.func f ts) (Term.func f ss)] := by
  let Γ : List (L.Formula α) := List.ofFn fun i => Term.equal (ts i) (ss i)
  let mix (k : ℕ) : Fin n → L.Term (α ⊕ Fin 0) :=
    fun i => if i.val < k then (ss i).relabel Sum.inl else (ts i).relabel Sum.inl
  have hmix0 : Term.func f (mix 0) = (Term.func f ts).relabel Sum.inl := by
    simp [mix, Term.relabel]
  have hmixn : Term.func f (mix n) = (Term.func f ss).relabel Sum.inl := by
    simp only [mix, Term.relabel]
    congr 1
    funext i
    simp [i.isLt]
  have step : ∀ m : ℕ, m ≤ n →
      Provable (BoundedFormula.equal (Term.func f (mix 0)) (Term.func f (mix (n - m))) :: Γ)
        [Term.equal (Term.func f ts) (Term.func f ss)] := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hmix0, hmixn]
      exact ⟨0, .ax_eq _ _ List.mem_cons_self List.mem_cons_self⟩
    | succ m ih =>
      intro hm
      have hk_lt : n - (m + 1) < n := by omega
      let idx : Fin n := ⟨n - (m + 1), hk_lt⟩
      let C : L.Term (Option (α ⊕ Fin 0)) :=
        Term.func f fun i =>
          if i.val < idx.val then ((ss i).relabel Sum.inl).relabel some
          else if i.val = idx.val then Term.var none
          else ((ts i).relabel Sum.inl).relabel some
      have hCt : substHole C ((ts idx).relabel Sum.inl) = Term.func f (mix (n - (m + 1))) := by
        simp only [substHole, C, Term.subst, mix]
        congr 1
        funext i
        split_ifs with h1 h2
        · exact substHole_relabel_some _ _
        · have hi : i = idx := Fin.ext h2
          subst hi; rfl
        · exact substHole_relabel_some _ _
      have hCs : substHole C ((ss idx).relabel Sum.inl) = Term.func f (mix (n - m)) := by
        have hsucc : n - m = idx.val + 1 := by simp only [idx]; omega
        simp only [substHole, C, Term.subst, mix, hsucc]
        congr 1
        funext i
        by_cases h1 : i.val < idx.val
        · have h1' : i.val < idx.val + 1 := by omega
          simp only [h1, h1', ↓reduceIte]
          exact substHole_relabel_some _ _
        · by_cases h2 : i.val = idx.val
          · have h2' : i.val < idx.val + 1 := by omega
            have hi : i = idx := Fin.ext h2
            subst hi
            simp [h2']
          · have h3 : ¬ (i.val < idx.val + 1) := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            exact substHole_relabel_some _ _
      have heq_mem : BoundedFormula.equal ((ts idx).relabel Sum.inl) ((ss idx).relabel Sum.inl) ∈
          BoundedFormula.equal (Term.func f (mix 0)) (Term.func f (mix (n - (m + 1)))) :: Γ :=
        List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨idx, rfl⟩)
      have hctx_mem : BoundedFormula.equal (Term.func f (mix 0))
          (substHole C ((ts idx).relabel Sum.inl)) ∈
          BoundedFormula.equal (Term.func f (mix 0)) (Term.func f (mix (n - (m + 1)))) :: Γ := by
        rw [hCt]
        exact List.mem_cons_self
      rcases ih (by omega) with ⟨h, d⟩
      refine ⟨h + 1, .eqReplEqR ((ts idx).relabel Sum.inl) ((ss idx).relabel Sum.inl)
        (Term.func f (mix 0)) C heq_mem hctx_mem ?_⟩
      rw [hCs]
      exact derivable_weak
        (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
        (List.Subset.refl _) d
  rcases step n (Nat.le_refl n) with ⟨h, d⟩
  rw [Nat.sub_self] at d
  exact ⟨h + 1, .eqRefl (Term.func f (mix 0)) d⟩

/-- Relation congruence is cut-free provable:
`⊢ R ts, (ts 0 =' ss 0), …, (ts (n-1) =' ss (n-1)) ⇒ R ss`. -/
theorem provable_eq_rel [Infinite α] {n : ℕ} (R : L.Relations n)
    (ts ss : Fin n → L.Term α) :
    Provable (R.formula ts :: List.ofFn fun i => Term.equal (ts i) (ss i))
      [R.formula ss] := by
  let Γ : List (L.Formula α) := List.ofFn fun i => Term.equal (ts i) (ss i)
  let mix (k : ℕ) : Fin n → L.Term (α ⊕ Fin 0) :=
    fun i => if i.val < k then (ss i).relabel Sum.inl else (ts i).relabel Sum.inl
  have hmix0 : BoundedFormula.rel R (mix 0) = R.formula ts := by
    simp [mix, Relations.formula, Relations.boundedFormula]
  have hmixn : BoundedFormula.rel R (mix n) = R.formula ss := by
    simp only [mix, Relations.formula, Relations.boundedFormula]
    congr 1
    funext i
    simp [i.isLt]
  have step : ∀ m : ℕ, m ≤ n →
      Provable (BoundedFormula.rel R (mix (n - m)) :: Γ) [R.formula ss] := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hmixn]
      exact ⟨0, .ax_rel R _ List.mem_cons_self List.mem_cons_self⟩
    | succ m ih =>
      intro hm
      have hk_lt : n - (m + 1) < n := by omega
      let idx : Fin n := ⟨n - (m + 1), hk_lt⟩
      let Cs : Fin n → L.Term (Option (α ⊕ Fin 0)) := fun i =>
        if i.val < idx.val then ((ss i).relabel Sum.inl).relabel some
        else if i.val = idx.val then Term.var none
        else ((ts i).relabel Sum.inl).relabel some
      have hCt : (fun i => substHole (Cs i) ((ts idx).relabel Sum.inl)) = mix (n - (m + 1)) := by
        funext i
        simp only [Cs, mix]
        split_ifs with h1 h2
        · exact substHole_relabel_some _ _
        · have hi : i = idx := Fin.ext h2
          subst hi; rfl
        · exact substHole_relabel_some _ _
      have hCs : (fun i => substHole (Cs i) ((ss idx).relabel Sum.inl)) = mix (n - m) := by
        have hsucc : n - m = idx.val + 1 := by simp only [idx]; omega
        funext i
        simp only [Cs, mix, hsucc]
        by_cases h1 : i.val < idx.val
        · have h1' : i.val < idx.val + 1 := by omega
          simp only [h1, h1', ↓reduceIte]
          exact substHole_relabel_some _ _
        · by_cases h2 : i.val = idx.val
          · have h2' : i.val < idx.val + 1 := by omega
            have hi : i = idx := Fin.ext h2
            subst hi
            simp [h2']
          · have h3 : ¬ (i.val < idx.val + 1) := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            exact substHole_relabel_some _ _
      have heq_mem : BoundedFormula.equal ((ts idx).relabel Sum.inl) ((ss idx).relabel Sum.inl) ∈
          BoundedFormula.rel R (mix (n - (m + 1))) :: Γ :=
        List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨idx, rfl⟩)
      have hctx_mem : BoundedFormula.rel R (fun i => substHole (Cs i) ((ts idx).relabel Sum.inl)) ∈
          BoundedFormula.rel R (mix (n - (m + 1))) :: Γ := by
        rw [hCt]
        exact List.mem_cons_self
      rcases ih (by omega) with ⟨h, d⟩
      refine ⟨h + 1, .eqReplRel R ((ts idx).relabel Sum.inl) ((ss idx).relabel Sum.inl)
        Cs heq_mem hctx_mem ?_⟩
      rw [hCs]
      exact derivable_weak
        (list_cons_subset_cons' (List.subset_cons_of_subset _ (List.Subset.refl _)))
        (List.Subset.refl _) d
  have h0 := step n (Nat.le_refl n)
  rw [Nat.sub_self, hmix0] at h0
  exact h0

end DerivedRulesAndEquality

section SyntacticConsistency

variable {L : Language.{u, v}} {α : Type w}

/-- Purely syntactic invariant: a list containing only atomic equality formulas cannot derive
the empty succedent `[]` in cut-free `G3c=`. -/
private theorem not_derivable_allEq_empty {h : ℕ} {Γ : List (L.Formula α)}
    (hEq : ∀ φ ∈ Γ, ∃ t₁ t₂, φ = BoundedFormula.equal t₁ t₂)
    (d : Derivable h Γ []) : False := by
  induction h generalizing Γ with
  | zero =>
    cases d with
    | ax_rel _ _ _ hR => cases hR
    | ax_eq _ _ _ hR => cases hR
    | botL hL =>
      rcases hEq _ hL with ⟨_, _, h⟩
      cases h
  | succ h ih =>
    cases d with
    | ax_rel _ _ _ hR => cases hR
    | ax_eq _ _ _ hR => cases hR
    | botL hL =>
      rcases hEq _ hL with ⟨_, _, h⟩
      cases h
    | impL hL _ _ =>
      rcases hEq _ hL with ⟨_, _, h⟩
      cases h
    | impR hR _ => cases hR
    | allL _ hL _ =>
      rcases hEq _ hL with ⟨_, _, h⟩
      cases h
    | allR _ hR _ _ => cases hR
    | eqRefl t d' =>
      exact ih (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact ⟨t, t, rfl⟩
        · exact hEq φ hφ') d'
    | eqReplEqL t s u C _ _ d' =>
      exact ih (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact ⟨substHole C s, u, rfl⟩
        · exact hEq φ hφ') d'
    | eqReplEqR t s u C _ _ d' =>
      exact ih (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact ⟨u, substHole C s, rfl⟩
        · exact hEq φ hφ') d'
    | eqReplRel _ _ _ _ _ hctx _ =>
      rcases hEq _ hctx with ⟨_, _, h⟩
      cases h

/-- Purely syntactic consistency of cut-free `G3c=` at any height `h`. -/
theorem not_derivable_empty {h : ℕ} : ¬ Derivable (L := L) (α := α) h [] [] :=
  not_derivable_allEq_empty fun _ hφ => by cases hφ

/-- Purely syntactic consistency of cut-free `G3c=`: the empty sequent `⇒` is not provable. -/
theorem not_provable_empty : ¬ Provable (L := L) (α := α) [] [] :=
  fun ⟨_, d⟩ => not_derivable_empty d

/-- Purely syntactic consistency of `G3c=` with cut, deduced purely from `cut_elimination`
without constructing any model. -/
theorem not_provableWithCut_empty [Infinite α] :
    ¬ ProvableWithCut (L := L) (α := α) [] [] :=
  fun d => not_provable_empty (cut_elimination d)

end SyntacticConsistency

section SubformulaProperty

variable {L : Language.{u, v}} {α : Type w}

/-- Immediate subformula (including term-instantiation of universal quantifiers) relation on
`L.Formula α`. -/
inductive ImmediateSubformula : L.Formula α → L.Formula α → Prop
  | imp_left (φ ψ : L.Formula α) : ImmediateSubformula φ (φ.imp ψ)
  | imp_right (φ ψ : L.Formula α) : ImmediateSubformula ψ (φ.imp ψ)
  | all_inst (φ : L.BoundedFormula α 1) (t : L.Term α) :
      ImmediateSubformula (instTerm φ t) φ.all

/-- Subformula relation (reflexive-transitive closure of `ImmediateSubformula`, matching
Gentzen's notion of subformula instance for first-order logic). -/
def Subformula : L.Formula α → L.Formula α → Prop :=
  Relation.ReflTransGen ImmediateSubformula

theorem Subformula.refl (φ : L.Formula α) : Subformula φ φ :=
  Relation.ReflTransGen.refl

theorem Subformula.trans {φ ψ χ : L.Formula α}
    (h₁ : Subformula φ ψ) (h₂ : Subformula ψ χ) : Subformula φ χ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem Subformula.of_immediate {φ ψ : L.Formula α} (h : ImmediateSubformula φ ψ) :
    Subformula φ ψ :=
  Relation.ReflTransGen.single h

/-- `χ` is a subformula instance of some formula occurring in the sequent `Γ ⇒ Δ`. -/
def SubformulaOfSequent (Γ Δ : List (L.Formula α)) (χ : L.Formula α) : Prop :=
  ∃ φ, (φ ∈ Γ ∨ φ ∈ Δ) ∧ Subformula χ φ

/-- `G3c=` cut-free derivation tree in which EVERY formula of EVERY sequent occurring anywhere
in the tree satisfies the predicate `P : L.Formula α → Prop`. -/
inductive DerivableIn (P : L.Formula α → Prop) :
    ℕ → List (L.Formula α) → List (L.Formula α) → Prop
  | ax_rel {h : ℕ} {Γ Δ : List (L.Formula α)} {k : ℕ} (R : L.Relations k)
      (ts : Fin k → L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.rel R ts ∈ Γ) (hR : BoundedFormula.rel R ts ∈ Δ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ) :
      DerivableIn P h Γ Δ
  | ax_eq {h : ℕ} {Γ Δ : List (L.Formula α)} (t₁ t₂ : L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.equal t₁ t₂ ∈ Γ) (hR : BoundedFormula.equal t₁ t₂ ∈ Δ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ) :
      DerivableIn P h Γ Δ
  | botL {h : ℕ} {Γ Δ : List (L.Formula α)}
      (hL : BoundedFormula.falsum ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ) :
      DerivableIn P h Γ Δ
  | impL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hL : BoundedFormula.imp φ ψ ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d₁ : DerivableIn P h Γ (φ :: Δ))
      (d₂ : DerivableIn P h (ψ :: Γ) Δ) :
      DerivableIn P (h + 1) Γ Δ
  | impR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hR : BoundedFormula.imp φ ψ ∈ Δ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableIn P h (φ :: Γ) (ψ :: Δ)) :
      DerivableIn P (h + 1) Γ Δ
  | allL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (t : L.Term α)
      (hL : BoundedFormula.all φ ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableIn P h (instTerm φ t :: Γ) Δ) :
      DerivableIn P (h + 1) Γ Δ
  | allR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (y : α)
      (hR : BoundedFormula.all φ ∈ Δ)
      (hfresh : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableIn P h Γ (instTerm φ (Term.var y) :: Δ)) :
      DerivableIn P (h + 1) Γ Δ
  | eqRefl {h : ℕ} {Γ Δ : List (L.Formula α)} (t : L.Term (α ⊕ Fin 0))
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableIn P h (BoundedFormula.equal t t :: Γ) Δ) :
      DerivableIn P (h + 1) Γ Δ
  | eqReplEqL {h : ℕ} {Γ Δ : List (L.Formula α)}
      (t s u : L.Term (α ⊕ Fin 0)) (C : L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.equal (substHole C t) u ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableIn P h (BoundedFormula.equal (substHole C s) u :: Γ) Δ) :
      DerivableIn P (h + 1) Γ Δ
  | eqReplEqR {h : ℕ} {Γ Δ : List (L.Formula α)}
      (t s u : L.Term (α ⊕ Fin 0)) (C : L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.equal u (substHole C t) ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableIn P h (BoundedFormula.equal u (substHole C s) :: Γ) Δ) :
      DerivableIn P (h + 1) Γ Δ
  | eqReplRel {h : ℕ} {Γ Δ : List (L.Formula α)} {k : ℕ}
      (R : L.Relations k) (t s : L.Term (α ⊕ Fin 0))
      (Cs : Fin k → L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.rel R (fun i => substHole (Cs i) t) ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableIn P h (BoundedFormula.rel R (fun i => substHole (Cs i) s) :: Γ) Δ) :
      DerivableIn P (h + 1) Γ Δ

theorem DerivableIn.toDerivable {P : L.Formula α → Prop} {h : ℕ} {Γ Δ : List (L.Formula α)}
    (d : DerivableIn P h Γ Δ) : Derivable h Γ Δ := by
  induction d with
  | ax_rel R ts hL hR _ _ => exact .ax_rel R ts hL hR
  | ax_eq t₁ t₂ hL hR _ _ => exact .ax_eq t₁ t₂ hL hR
  | botL hL _ _ => exact .botL hL
  | impL hL _ _ _ _ ih₁ ih₂ => exact .impL hL ih₁ ih₂
  | impR hR _ _ _ ih => exact .impR hR ih
  | allL t hL _ _ _ ih => exact .allL t hL ih
  | allR y hR hfresh _ _ _ ih => exact .allR y hR hfresh ih
  | eqRefl t _ _ _ ih => exact .eqRefl t ih
  | eqReplEqL t s u C heq hctx _ _ _ ih => exact .eqReplEqL t s u C heq hctx ih
  | eqReplEqR t s u C heq hctx _ _ _ ih => exact .eqReplEqR t s u C heq hctx ih
  | eqReplRel R t s Cs heq hctx _ _ _ ih => exact .eqReplRel R t s Cs heq hctx ih

private theorem derivable_to_derivableIn {P : L.Formula α → Prop}
    (hsub : ∀ {χ φ}, P φ → ImmediateSubformula χ φ → P χ)
    (hatom : ∀ {χ}, χ.IsAtomic → P χ)
    {h : ℕ} {Γ Δ : List (L.Formula α)}
    (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
    (d : Derivable h Γ Δ) : DerivableIn P h Γ Δ := by
  induction d with
  | ax_rel R ts hL hR => exact .ax_rel R ts hL hR hPΓ hPΔ
  | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ hL hR hPΓ hPΔ
  | botL hL => exact .botL hL hPΓ hPΔ
  | @impL _ Γ Δ φ ψ hL _ _ ih₁ ih₂ =>
    have hPφ : P φ := hsub (hPΓ _ hL) (.imp_left φ ψ)
    have hPψ : P ψ := hsub (hPΓ _ hL) (.imp_right φ ψ)
    exact .impL hL hPΓ hPΔ
      (ih₁ hPΓ fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPφ; exact hPΔ χ h)
      (ih₂ (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPψ; exact hPΓ χ h) hPΔ)
  | @impR _ Γ Δ φ ψ hR _ ih =>
    have hPφ : P φ := hsub (hPΔ _ hR) (.imp_left φ ψ)
    have hPψ : P ψ := hsub (hPΔ _ hR) (.imp_right φ ψ)
    exact .impR hR hPΓ hPΔ
      (ih (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPφ; exact hPΓ χ h)
          (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPψ; exact hPΔ χ h))
  | @allL _ Γ Δ φ t hL _ ih =>
    have hPt : P (instTerm φ t) := hsub (hPΓ _ hL) (.all_inst φ t)
    exact .allL t hL hPΓ hPΔ
      (ih (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPt; exact hPΓ χ h) hPΔ)
  | @allR _ Γ Δ φ y hR hfresh _ ih =>
    have hPy : P (instTerm φ (Term.var y)) := hsub (hPΔ _ hR) (.all_inst φ (Term.var y))
    exact .allR y hR hfresh hPΓ hPΔ
      (ih hPΓ fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPy; exact hPΔ χ h)
  | @eqRefl _ Γ Δ t _ ih =>
    have hPat : P (BoundedFormula.equal t t) := hatom (.equal t t)
    exact .eqRefl t hPΓ hPΔ
      (ih (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPat; exact hPΓ χ h) hPΔ)
  | @eqReplEqL _ Γ Δ t s u C heq hctx _ ih =>
    have hPat : P (BoundedFormula.equal (substHole C s) u) := hatom (.equal _ _)
    exact .eqReplEqL t s u C heq hctx hPΓ hPΔ
      (ih (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPat; exact hPΓ χ h) hPΔ)
  | @eqReplEqR _ Γ Δ t s u C heq hctx _ ih =>
    have hPat : P (BoundedFormula.equal u (substHole C s)) := hatom (.equal _ _)
    exact .eqReplEqR t s u C heq hctx hPΓ hPΔ
      (ih (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPat; exact hPΓ χ h) hPΔ)
  | @eqReplRel _ Γ Δ _ R t s Cs heq hctx _ ih =>
    have hPat : P (BoundedFormula.rel R (fun i => substHole (Cs i) s)) := hatom (.rel R _)
    exact .eqReplRel R t s Cs heq hctx hPΓ hPΔ
      (ih (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPat; exact hPΓ χ h) hPΔ)

/-- **Subformula Property for `G3c=` (Negri & von Plato 2001, Ch. 6 §6.5)**: every formula
occurring anywhere in a cut-free `G3c=` derivation of `Γ ⇒ Δ` is either a subformula instance
of `Γ ∪ Δ` or an atomic formula. In particular, every non-atomic formula in the derivation is
a subformula instance of `Γ ∪ Δ`. -/
theorem subformula_property_G3cEq {h : ℕ} {Γ Δ : List (L.Formula α)}
    (d : Derivable h Γ Δ) :
    DerivableIn (fun χ => SubformulaOfSequent Γ Δ χ ∨ χ.IsAtomic) h Γ Δ :=
  derivable_to_derivableIn
    (fun {χ φ} hφ himm => by
      rcases hφ with ⟨θ, hθ, hsub⟩ | hatom
      · exact Or.inl ⟨θ, hθ, Subformula.trans (Subformula.of_immediate himm) hsub⟩
      · exfalso
        cases himm <;> cases hatom)
    (fun h => Or.inr h)
    (fun χ hχ => Or.inl ⟨χ, Or.inl hχ, Subformula.refl χ⟩)
    (fun χ hχ => Or.inl ⟨χ, Or.inr hχ, Subformula.refl χ⟩)
    d

/-- Combining cut elimination with the `G3c=` subformula property: every sequent provable with
cut admits a derivation in which every non-atomic formula is a subformula instance of `Γ ∪ Δ`. -/
theorem provableWithCut_subformula_property [Infinite α] {Γ Δ : List (L.Formula α)}
    (d : ProvableWithCut Γ Δ) :
    ∃ h : ℕ, DerivableIn (fun χ => SubformulaOfSequent Γ Δ χ ∨ χ.IsAtomic) h Γ Δ :=
  let ⟨h, d'⟩ := cut_elimination d
  ⟨h, subformula_property_G3cEq d'⟩

/-- Equality-free cut-free sequent calculus `G3c` (omitting the 4 equality rules). -/
inductive DerivableNoEq : ℕ → List (L.Formula α) → List (L.Formula α) → Prop
  | ax_rel {h : ℕ} {Γ Δ : List (L.Formula α)} {k : ℕ} (R : L.Relations k)
      (ts : Fin k → L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.rel R ts ∈ Γ) (hR : BoundedFormula.rel R ts ∈ Δ) :
      DerivableNoEq h Γ Δ
  | ax_eq {h : ℕ} {Γ Δ : List (L.Formula α)} (t₁ t₂ : L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.equal t₁ t₂ ∈ Γ) (hR : BoundedFormula.equal t₁ t₂ ∈ Δ) :
      DerivableNoEq h Γ Δ
  | botL {h : ℕ} {Γ Δ : List (L.Formula α)}
      (hL : BoundedFormula.falsum ∈ Γ) :
      DerivableNoEq h Γ Δ
  | impL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hL : BoundedFormula.imp φ ψ ∈ Γ)
      (d₁ : DerivableNoEq h Γ (φ :: Δ))
      (d₂ : DerivableNoEq h (ψ :: Γ) Δ) :
      DerivableNoEq (h + 1) Γ Δ
  | impR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hR : BoundedFormula.imp φ ψ ∈ Δ)
      (d : DerivableNoEq h (φ :: Γ) (ψ :: Δ)) :
      DerivableNoEq (h + 1) Γ Δ
  | allL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (t : L.Term α)
      (hL : BoundedFormula.all φ ∈ Γ)
      (d : DerivableNoEq h (instTerm φ t :: Γ) Δ) :
      DerivableNoEq (h + 1) Γ Δ
  | allR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (y : α)
      (hR : BoundedFormula.all φ ∈ Δ)
      (hfresh : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ)
      (d : DerivableNoEq h Γ (instTerm φ (Term.var y) :: Δ)) :
      DerivableNoEq (h + 1) Γ Δ

theorem DerivableNoEq.toDerivable {h : ℕ} {Γ Δ : List (L.Formula α)}
    (d : DerivableNoEq h Γ Δ) : Derivable h Γ Δ := by
  induction d with
  | ax_rel R ts hL hR => exact .ax_rel R ts hL hR
  | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ hL hR
  | botL hL => exact .botL hL
  | impL hL _ _ ih₁ ih₂ => exact .impL hL ih₁ ih₂
  | impR hR _ ih => exact .impR hR ih
  | allL t hL _ ih => exact .allL t hL ih
  | allR y hR hfresh _ ih => exact .allR y hR hfresh ih

/-- Equality-free cut-free derivation tree where every formula of every sequent satisfies `P`. -/
inductive DerivableNoEqIn (P : L.Formula α → Prop) :
    ℕ → List (L.Formula α) → List (L.Formula α) → Prop
  | ax_rel {h : ℕ} {Γ Δ : List (L.Formula α)} {k : ℕ} (R : L.Relations k)
      (ts : Fin k → L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.rel R ts ∈ Γ) (hR : BoundedFormula.rel R ts ∈ Δ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ) :
      DerivableNoEqIn P h Γ Δ
  | ax_eq {h : ℕ} {Γ Δ : List (L.Formula α)} (t₁ t₂ : L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.equal t₁ t₂ ∈ Γ) (hR : BoundedFormula.equal t₁ t₂ ∈ Δ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ) :
      DerivableNoEqIn P h Γ Δ
  | botL {h : ℕ} {Γ Δ : List (L.Formula α)}
      (hL : BoundedFormula.falsum ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ) :
      DerivableNoEqIn P h Γ Δ
  | impL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hL : BoundedFormula.imp φ ψ ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d₁ : DerivableNoEqIn P h Γ (φ :: Δ))
      (d₂ : DerivableNoEqIn P h (ψ :: Γ) Δ) :
      DerivableNoEqIn P (h + 1) Γ Δ
  | impR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hR : BoundedFormula.imp φ ψ ∈ Δ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableNoEqIn P h (φ :: Γ) (ψ :: Δ)) :
      DerivableNoEqIn P (h + 1) Γ Δ
  | allL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (t : L.Term α)
      (hL : BoundedFormula.all φ ∈ Γ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableNoEqIn P h (instTerm φ t :: Γ) Δ) :
      DerivableNoEqIn P (h + 1) Γ Δ
  | allR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ : L.BoundedFormula α 1} (y : α)
      (hR : BoundedFormula.all φ ∈ Δ)
      (hfresh : y ∉ freeVarSetList Γ ∪ freeVarSetList Δ)
      (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
      (d : DerivableNoEqIn P h Γ (instTerm φ (Term.var y) :: Δ)) :
      DerivableNoEqIn P (h + 1) Γ Δ

theorem DerivableNoEqIn.toDerivableNoEq {P : L.Formula α → Prop} {h : ℕ}
    {Γ Δ : List (L.Formula α)} (d : DerivableNoEqIn P h Γ Δ) :
    DerivableNoEq h Γ Δ := by
  induction d with
  | ax_rel R ts hL hR _ _ => exact .ax_rel R ts hL hR
  | ax_eq t₁ t₂ hL hR _ _ => exact .ax_eq t₁ t₂ hL hR
  | botL hL _ _ => exact .botL hL
  | impL hL _ _ _ _ ih₁ ih₂ => exact .impL hL ih₁ ih₂
  | impR hR _ _ _ ih => exact .impR hR ih
  | allL t hL _ _ _ ih => exact .allL t hL ih
  | allR y hR hfresh _ _ _ ih => exact .allR y hR hfresh ih

private theorem derivableNoEq_to_derivableNoEqIn {P : L.Formula α → Prop}
    (hsub : ∀ {χ φ}, P φ → ImmediateSubformula χ φ → P χ)
    {h : ℕ} {Γ Δ : List (L.Formula α)}
    (hPΓ : ∀ χ ∈ Γ, P χ) (hPΔ : ∀ χ ∈ Δ, P χ)
    (d : DerivableNoEq h Γ Δ) : DerivableNoEqIn P h Γ Δ := by
  induction d with
  | ax_rel R ts hL hR => exact .ax_rel R ts hL hR hPΓ hPΔ
  | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ hL hR hPΓ hPΔ
  | botL hL => exact .botL hL hPΓ hPΔ
  | @impL _ Γ Δ φ ψ hL _ _ ih₁ ih₂ =>
    have hPφ : P φ := hsub (hPΓ _ hL) (.imp_left φ ψ)
    have hPψ : P ψ := hsub (hPΓ _ hL) (.imp_right φ ψ)
    exact .impL hL hPΓ hPΔ
      (ih₁ hPΓ fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPφ; exact hPΔ χ h)
      (ih₂ (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPψ; exact hPΓ χ h) hPΔ)
  | @impR _ Γ Δ φ ψ hR _ ih =>
    have hPφ : P φ := hsub (hPΔ _ hR) (.imp_left φ ψ)
    have hPψ : P ψ := hsub (hPΔ _ hR) (.imp_right φ ψ)
    exact .impR hR hPΓ hPΔ
      (ih (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPφ; exact hPΓ χ h)
          (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPψ; exact hPΔ χ h))
  | @allL _ Γ Δ φ t hL _ ih =>
    have hPt : P (instTerm φ t) := hsub (hPΓ _ hL) (.all_inst φ t)
    exact .allL t hL hPΓ hPΔ
      (ih (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPt; exact hPΓ χ h) hPΔ)
  | @allR _ Γ Δ φ y hR hfresh _ ih =>
    have hPy : P (instTerm φ (Term.var y)) := hsub (hPΔ _ hR) (.all_inst φ (Term.var y))
    exact .allR y hR hfresh hPΓ hPΔ
      (ih hPΓ fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | h; exact hPy; exact hPΔ χ h)

/-- **Gentzen's Classical Subformula Property** for equality-free cut-free derivations
(`DerivableNoEq`): EVERY formula (atomic or compound) occurring anywhere in a cut-free
equality-free derivation of `Γ ⇒ Δ` is a subformula instance of `Γ ∪ Δ`. -/
theorem subformula_property_noEq {h : ℕ} {Γ Δ : List (L.Formula α)}
    (d : DerivableNoEq h Γ Δ) :
    DerivableNoEqIn (SubformulaOfSequent Γ Δ) h Γ Δ :=
  derivableNoEq_to_derivableNoEqIn
    (fun ⟨θ, hθ, hsub⟩ himm => ⟨θ, hθ, Subformula.trans (Subformula.of_immediate himm) hsub⟩)
    (fun χ hχ => ⟨χ, Or.inl hχ, Subformula.refl χ⟩)
    (fun χ hχ => ⟨χ, Or.inr hχ, Subformula.refl χ⟩)
    d

end SubformulaProperty

end TruthMines.Core.Logic.GentzenCutElimination
