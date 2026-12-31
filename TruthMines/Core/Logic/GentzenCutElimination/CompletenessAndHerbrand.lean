/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Zorn
public import TruthMines.Core.Logic.GentzenCutElimination.CutElimination

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.GentzenCutElimination

open FirstOrder FirstOrder.Language

universe u v w m

/-!
# Herbrand's Theorem and Gödel–Gentzen Cut-Free Completeness for First-Order Logic with Equality

This module establishes two classical cornerstone theorems on top of Gentzen's cut-elimination
theorem (`CutElimination.lean`) for full first-order classical logic with equality (`G3c=`):

1. **Herbrand's Theorem (Universal and Existential Prenex Forms, with Equality)**
   (Herbrand 1930; Takeuti 1987, Ch. 1 §4; Buss 1998, Ch. I §2.5):
   * `QFProvable Γ Δ`: quantifier-free derivability in `G3c=` (atomic axioms, `botL`, `impL`,
     `impR`, and equality rules `eqRefl`/`eqRepl*` — zero quantifier rules).
   * `herbrand_theorem_universal_list` & `herbrand_theorem_universal`: if `ProvableWithCut Γ Δ`
     holds for universal prenex formulas `Γ` and quantifier-free `Δ`, then finitely many term
     instantiations of the quantifier-free matrices of `Γ` already derive `Δ` quantifier-free
     (and are semantically valid).
   * `herbrand_theorem_existential`: if `ProvableWithCut [] [ψ.exs]` holds for a quantifier-free
     formula `ψ : L.BoundedFormula α n`, then there exist finitely many `n`-tuples of terms
     `ts : List (Fin n → L.Term α)` whose finite disjunction `(ts.map (instTerms ψ)).foldr (· ⊔ ·) ⊥`
     is quantifier-free provable (and valid in every nonempty `L`-structure).

2. **Gödel–Gentzen Cut-Free Completeness Theorem** (Gödel 1930; Henkin 1949; Takeuti 1987;
   Troelstra & Schwichtenberg 2000):
   * `completeness_cutFree`: for ANY first-order language `L : Language.{u, v}` (arbitrary
     cardinality) and any `[Infinite α]`, every semantically valid sequent `Γ ⇒ Δ` is cut-free
     provable in `G3c=`.
   * `provable_iff_valid`, `provableWithCut_iff_valid`: exact equivalence between cut-free
     provability, cut-allowing provability, and semantic validity.
-/

section QuantifierFreeCalculus

variable {L : Language.{u, v}} {α : Type w}

/-- Height-indexed quantifier-free fragment of `G3c=` (propositional connectives + equality
rules, with zero quantifier rules). -/
inductive DerivableQF : ℕ → List (L.Formula α) → List (L.Formula α) → Prop
  | ax_rel {h : ℕ} {Γ Δ : List (L.Formula α)} {k : ℕ} (R : L.Relations k)
      (ts : Fin k → L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.rel R ts ∈ Γ) (hR : BoundedFormula.rel R ts ∈ Δ) :
      DerivableQF h Γ Δ
  | ax_eq {h : ℕ} {Γ Δ : List (L.Formula α)} (t₁ t₂ : L.Term (α ⊕ Fin 0))
      (hL : BoundedFormula.equal t₁ t₂ ∈ Γ) (hR : BoundedFormula.equal t₁ t₂ ∈ Δ) :
      DerivableQF h Γ Δ
  | botL {h : ℕ} {Γ Δ : List (L.Formula α)}
      (hL : BoundedFormula.falsum ∈ Γ) :
      DerivableQF h Γ Δ
  | impL {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hL : BoundedFormula.imp φ ψ ∈ Γ)
      (d₁ : DerivableQF h Γ (φ :: Δ))
      (d₂ : DerivableQF h (ψ :: Γ) Δ) :
      DerivableQF (h + 1) Γ Δ
  | impR {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
      (hR : BoundedFormula.imp φ ψ ∈ Δ)
      (d : DerivableQF h (φ :: Γ) (ψ :: Δ)) :
      DerivableQF (h + 1) Γ Δ
  | eqRefl {h : ℕ} {Γ Δ : List (L.Formula α)} (t : L.Term (α ⊕ Fin 0))
      (d : DerivableQF h (BoundedFormula.equal t t :: Γ) Δ) :
      DerivableQF (h + 1) Γ Δ
  | eqReplEqL {h : ℕ} {Γ Δ : List (L.Formula α)}
      (t s u : L.Term (α ⊕ Fin 0)) (C : L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.equal (substHole C t) u ∈ Γ)
      (d : DerivableQF h (BoundedFormula.equal (substHole C s) u :: Γ) Δ) :
      DerivableQF (h + 1) Γ Δ
  | eqReplEqR {h : ℕ} {Γ Δ : List (L.Formula α)}
      (t s u : L.Term (α ⊕ Fin 0)) (C : L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.equal u (substHole C t) ∈ Γ)
      (d : DerivableQF h (BoundedFormula.equal u (substHole C s) :: Γ) Δ) :
      DerivableQF (h + 1) Γ Δ
  | eqReplRel {h : ℕ} {Γ Δ : List (L.Formula α)} {k : ℕ}
      (R : L.Relations k) (t s : L.Term (α ⊕ Fin 0))
      (Cs : Fin k → L.Term (Option (α ⊕ Fin 0)))
      (heq : BoundedFormula.equal t s ∈ Γ)
      (hctx : BoundedFormula.rel R (fun i => substHole (Cs i) t) ∈ Γ)
      (d : DerivableQF h (BoundedFormula.rel R (fun i => substHole (Cs i) s) :: Γ) Δ) :
      DerivableQF (h + 1) Γ Δ

/-- Quantifier-free provability (zero quantifier rules). -/
def QFProvable (Γ Δ : List (L.Formula α)) : Prop :=
  ∃ h : ℕ, DerivableQF h Γ Δ

theorem DerivableQF.toDerivable {h : ℕ} {Γ Δ : List (L.Formula α)}
    (d : DerivableQF h Γ Δ) : Derivable h Γ Δ := by
  induction d with
  | ax_rel R ts hL hR => exact .ax_rel R ts hL hR
  | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ hL hR
  | botL hL => exact .botL hL
  | impL hL _ _ ih₁ ih₂ => exact .impL hL ih₁ ih₂
  | impR hR _ ih => exact .impR hR ih
  | eqRefl t _ ih => exact .eqRefl t ih
  | eqReplEqL t s u C heq hctx _ ih => exact .eqReplEqL t s u C heq hctx ih
  | eqReplEqR t s u C heq hctx _ ih => exact .eqReplEqR t s u C heq hctx ih
  | eqReplRel R t s Cs heq hctx _ ih => exact .eqReplRel R t s Cs heq hctx ih

theorem QFProvable.toProvable {Γ Δ : List (L.Formula α)} (h : QFProvable Γ Δ) :
    Provable Γ Δ :=
  let ⟨n, d⟩ := h
  ⟨n, d.toDerivable⟩

theorem QFProvable.soundness {Γ Δ : List (L.Formula α)} (h : QFProvable Γ Δ) :
    SemanticallyValid.{u, v, w, m} Γ Δ :=
  GentzenCutElimination.soundness h.toProvable

private theorem cons_sub_cons {γ : Type*} {a : γ} {l₁ l₂ : List γ} (h : l₁ ⊆ l₂) :
    (a :: l₁) ⊆ (a :: l₂) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h hx')

private theorem swap_sub {γ : Type*} (a b : γ) (l : List γ) :
    (a :: b :: l) ⊆ (b :: a :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp hx' with rfl | hx''
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'')

private theorem dup_sub {γ : Type*} (a : γ) (l : List γ) :
    (a :: a :: l) ⊆ (a :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · exact hx'

theorem derivableQF_mono_height {h₁ h₂ : ℕ} {Γ Δ : List (L.Formula α)}
    (hle : h₁ ≤ h₂) (d : DerivableQF h₁ Γ Δ) : DerivableQF h₂ Γ Δ := by
  induction d generalizing h₂ with
  | ax_rel R ts hL hR => exact .ax_rel R ts hL hR
  | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ hL hR
  | botL hL => exact .botL hL
  | impL hL _ _ ih₁ ih₂ =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .impL hL (ih₁ (Nat.le_of_succ_le_succ hle)) (ih₂ (Nat.le_of_succ_le_succ hle))
  | impR hR _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .impR hR (ih (Nat.le_of_succ_le_succ hle))
  | eqRefl t _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .eqRefl t (ih (Nat.le_of_succ_le_succ hle))
  | eqReplEqL t s u C heq hctx _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .eqReplEqL t s u C heq hctx (ih (Nat.le_of_succ_le_succ hle))
  | eqReplEqR t s u C heq hctx _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .eqReplEqR t s u C heq hctx (ih (Nat.le_of_succ_le_succ hle))
  | eqReplRel R t s Cs heq hctx _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    exact .eqReplRel R t s Cs heq hctx (ih (Nat.le_of_succ_le_succ hle))

theorem derivableQF_weak {h : ℕ} {Γ Δ Γ' Δ' : List (L.Formula α)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (d : DerivableQF h Γ Δ) : DerivableQF h Γ' Δ' := by
  induction d generalizing Γ' Δ' with
  | ax_rel R ts hL hR => exact .ax_rel R ts (hΓ hL) (hΔ hR)
  | ax_eq t₁ t₂ hL hR => exact .ax_eq t₁ t₂ (hΓ hL) (hΔ hR)
  | botL hL => exact .botL (hΓ hL)
  | impL hL _ _ ih₁ ih₂ =>
    exact .impL (hΓ hL) (ih₁ hΓ (cons_sub_cons hΔ)) (ih₂ (cons_sub_cons hΓ) hΔ)
  | impR hR _ ih =>
    exact .impR (hΔ hR) (ih (cons_sub_cons hΓ) (cons_sub_cons hΔ))
  | eqRefl t _ ih =>
    exact .eqRefl t (ih (cons_sub_cons hΓ) hΔ)
  | eqReplEqL t s u C heq hctx _ ih =>
    exact .eqReplEqL t s u C (hΓ heq) (hΓ hctx) (ih (cons_sub_cons hΓ) hΔ)
  | eqReplEqR t s u C heq hctx _ ih =>
    exact .eqReplEqR t s u C (hΓ heq) (hΓ hctx) (ih (cons_sub_cons hΓ) hΔ)
  | eqReplRel R t s Cs heq hctx _ ih =>
    exact .eqReplRel R t s Cs (hΓ heq) (hΓ hctx) (ih (cons_sub_cons hΓ) hΔ)

theorem QFProvable.weak {Γ Δ Γ' Δ' : List (L.Formula α)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (h : QFProvable Γ Δ) : QFProvable Γ' Δ' :=
  let ⟨n, d⟩ := h
  ⟨n, derivableQF_weak hΓ hΔ d⟩

/-- Height-preserving left-implication inversion for the quantifier-free fragment `DerivableQF`. -/
theorem impL_inv_QF {h : ℕ} {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
    (d : DerivableQF h (BoundedFormula.imp φ ψ :: Γ) Δ) :
    DerivableQF h Γ (φ :: Δ) ∧ DerivableQF h (ψ :: Γ) Δ := by
  induction h generalizing Γ Δ with
  | zero =>
    cases d with
    | ax_rel R ts hL hR =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.ax_rel R ts hL' (List.mem_cons_of_mem _ hR),
               .ax_rel R ts (List.mem_cons_of_mem _ hL') hR⟩
    | ax_eq t₁ t₂ hL hR =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.ax_eq t₁ t₂ hL' (List.mem_cons_of_mem _ hR),
               .ax_eq t₁ t₂ (List.mem_cons_of_mem _ hL') hR⟩
    | botL hL =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.botL hL', .botL (List.mem_cons_of_mem _ hL')⟩
  | succ h ih =>
    cases d with
    | ax_rel R ts hL hR =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.ax_rel R ts hL' (List.mem_cons_of_mem _ hR),
               .ax_rel R ts (List.mem_cons_of_mem _ hL') hR⟩
    | ax_eq t₁ t₂ hL hR =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.ax_eq t₁ t₂ hL' (List.mem_cons_of_mem _ hR),
               .ax_eq t₁ t₂ (List.mem_cons_of_mem _ hL') hR⟩
    | botL hL =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
      · exact ⟨.botL hL', .botL (List.mem_cons_of_mem _ hL')⟩
    | @impL _ _ _ χ₁ χ₂ hL d₁ d₂ =>
      rcases List.mem_cons.mp hL with hEq | hL'
      · cases hEq
        have h1 := (ih d₁).1
        have h1' := derivableQF_weak (List.Subset.refl _) (dup_sub φ Δ) h1
        have h2 := (ih (derivableQF_weak (swap_sub ψ (φ.imp ψ) Γ) (List.Subset.refl _) d₂)).2
        have h2' := derivableQF_weak (dup_sub ψ Γ) (List.Subset.refl _) h2
        exact ⟨derivableQF_mono_height (Nat.le_succ h) h1',
               derivableQF_mono_height (Nat.le_succ h) h2'⟩
      · have ⟨ha1, hb1⟩ := ih d₁
        have ⟨ha2, hb2⟩ := ih (derivableQF_weak (swap_sub χ₂ (φ.imp ψ) Γ) (List.Subset.refl _) d₂)
        exact ⟨.impL hL' (derivableQF_weak (List.Subset.refl _) (swap_sub φ χ₁ Δ) ha1) ha2,
               .impL (List.mem_cons_of_mem _ hL') hb1
                 (derivableQF_weak (swap_sub ψ χ₂ Γ) (List.Subset.refl _) hb2)⟩
    | @impR _ _ _ χ₁ χ₂ hR d =>
      have ⟨ha, hb⟩ := ih (derivableQF_weak (swap_sub χ₁ (φ.imp ψ) Γ) (List.Subset.refl _) d)
      exact ⟨.impR (List.mem_cons_of_mem _ hR)
               (derivableQF_weak (List.Subset.refl _) (swap_sub φ χ₂ Δ) ha),
             .impR hR (derivableQF_weak (swap_sub ψ χ₁ Γ) (List.Subset.refl _) hb)⟩
    | eqRefl t d =>
      have ⟨ha, hb⟩ := ih (derivableQF_weak (swap_sub (BoundedFormula.equal t t) (φ.imp ψ) Γ) (List.Subset.refl _) d)
      exact ⟨.eqRefl t ha,
             .eqRefl t (derivableQF_weak (swap_sub ψ (BoundedFormula.equal t t) Γ) (List.Subset.refl _) hb)⟩
    | eqReplEqL t s u C heq hctx d =>
      rcases List.mem_cons.mp heq with hEq1 | heq'
      · cases hEq1
      · rcases List.mem_cons.mp hctx with hEq2 | hctx'
        · cases hEq2
        · have ⟨ha, hb⟩ :=
            ih (derivableQF_weak (swap_sub (BoundedFormula.equal (substHole C s) u) (φ.imp ψ) Γ) (List.Subset.refl _) d)
          exact ⟨.eqReplEqL t s u C heq' hctx' ha,
                 .eqReplEqL t s u C (List.mem_cons_of_mem _ heq') (List.mem_cons_of_mem _ hctx')
                   (derivableQF_weak (swap_sub ψ (BoundedFormula.equal (substHole C s) u) Γ) (List.Subset.refl _) hb)⟩
    | eqReplEqR t s u C heq hctx d =>
      rcases List.mem_cons.mp heq with hEq1 | heq'
      · cases hEq1
      · rcases List.mem_cons.mp hctx with hEq2 | hctx'
        · cases hEq2
        · have ⟨ha, hb⟩ :=
            ih (derivableQF_weak (swap_sub (BoundedFormula.equal u (substHole C s)) (φ.imp ψ) Γ) (List.Subset.refl _) d)
          exact ⟨.eqReplEqR t s u C heq' hctx' ha,
                 .eqReplEqR t s u C (List.mem_cons_of_mem _ heq') (List.mem_cons_of_mem _ hctx')
                   (derivableQF_weak (swap_sub ψ (BoundedFormula.equal u (substHole C s)) Γ) (List.Subset.refl _) hb)⟩
    | eqReplRel R t s Cs heq hctx d =>
      rcases List.mem_cons.mp heq with hEq1 | heq'
      · cases hEq1
      · rcases List.mem_cons.mp hctx with hEq2 | hctx'
        · cases hEq2
        · have ⟨ha, hb⟩ :=
            ih (derivableQF_weak (swap_sub (BoundedFormula.rel R (fun i => substHole (Cs i) s)) (φ.imp ψ) Γ) (List.Subset.refl _) d)
          exact ⟨.eqReplRel R t s Cs heq' hctx' ha,
                 .eqReplRel R t s Cs (List.mem_cons_of_mem _ heq') (List.mem_cons_of_mem _ hctx')
                   (derivableQF_weak (swap_sub ψ (BoundedFormula.rel R (fun i => substHole (Cs i) s)) Γ) (List.Subset.refl _) hb)⟩

theorem qfProvable_not_list_to_right {Γ Δ L' : List (L.Formula α)}
    (h : QFProvable (L'.map BoundedFormula.not ++ Γ) Δ) :
    QFProvable Γ (L' ++ Δ) := by
  induction L' generalizing Δ with
  | nil => exact h
  | cons φ rest ih =>
    rcases h with ⟨k, d⟩
    have d' : DerivableQF k (rest.map BoundedFormula.not ++ Γ) (φ :: Δ) := (impL_inv_QF d).1
    have hrest := ih ⟨k, d'⟩
    exact hrest.weak (List.Subset.refl _) (by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx1)
      · rcases List.mem_cons.mp hx2 with rfl | hx3
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx3))

theorem qfProvable_sup_right {Γ Δ : List (L.Formula α)} {φ ψ : L.Formula α}
    (h : QFProvable Γ (φ :: ψ :: Δ)) :
    QFProvable Γ ((φ ⊔ ψ) :: Δ) := by
  rcases h with ⟨k, d⟩
  refine ⟨k + 2, .impR List.mem_cons_self (.impL List.mem_cons_self ?_ (.botL List.mem_cons_self))⟩
  exact derivableQF_weak
    (List.subset_cons_of_subset _ (List.Subset.refl _))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2)))
    d

theorem qfProvable_foldr_sup_right {Γ Δ L' : List (L.Formula α)}
    (h : QFProvable Γ (L' ++ Δ)) :
    QFProvable Γ (L'.foldr (· ⊔ ·) ⊥ :: Δ) := by
  induction L' generalizing Δ with
  | nil =>
    exact h.weak (List.Subset.refl _) (List.subset_cons_of_subset _ (List.Subset.refl _))
  | cons φ rest ih =>
    have h1 : QFProvable Γ (rest ++ (φ :: Δ)) :=
      h.weak (List.Subset.refl _) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · rcases List.mem_append.mp hx' with hx1 | hx2
          · exact List.mem_append_left _ hx1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx2))
    have h2 : QFProvable Γ (rest.foldr (· ⊔ ·) ⊥ :: φ :: Δ) := ih h1
    exact qfProvable_sup_right (h2.weak (List.Subset.refl _) (swap_sub _ _ _))

end QuantifierFreeCalculus

section HerbrandTheorem

variable {L : Language.{u, v}} {α : Type w}

/-- Instantiate all `n` bound variables of `φ : L.BoundedFormula α n` with an `n`-tuple of
terms `ts : Fin n → L.Term α`. -/
def instTerms : ∀ {n : ℕ}, L.BoundedFormula α n → (Fin n → L.Term α) → L.Formula α
  | 0, φ, _ => φ
  | _ + 1, φ, ts => instTerms (instTermAux (ts 0) φ) (fun i => ts i.succ)

theorem instTermGen_isQF {n : ℕ} (t : L.Term α) {φ : L.BoundedFormula α n}
    (h : φ.IsQF) : (instTermGen t φ).IsQF := by
  induction h with
  | falsum => exact .falsum
  | @of_isAtomic φ ha =>
    cases ha with
    | equal t₁ t₂ =>
      cases n <;> exact .of_isAtomic (.equal _ _)
    | rel R ts =>
      cases n
      · exact .of_isAtomic (.rel R ts)
      · exact .of_isAtomic (.rel R _)
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂

theorem instTerms_isQF {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF)
    (ts : Fin n → L.Term α) : (instTerms φ ts).IsQF := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (instTermGen_isQF (ts 0) h) (fun i => ts i.succ)

theorem instTermGen_isUniversal {n : ℕ} (t : L.Term α) {φ : L.BoundedFormula α n}
    (h : φ.IsUniversal) : (instTermGen t φ).IsUniversal := by
  induction h with
  | of_isQF hqf => exact (instTermGen_isQF t hqf).isUniversal
  | @all k ψ hψ ih =>
    cases k with
    | zero => exact hψ.all
    | succ r => exact ih.all

theorem instTerms_not {n : ℕ} (φ : L.BoundedFormula α n) (ts : Fin n → L.Term α) :
    instTerms φ.not ts = (instTerms φ ts).not := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ih (instTermAux (ts 0) φ) (fun i => ts i.succ)

theorem realize_instTerms {M : Type m} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula α n) (ts : Fin n → L.Term α) (v : α → M) :
    (instTerms φ ts).Realize v ↔ φ.Realize v (fun i => (ts i).realize v) := by
  induction n with
  | zero =>
    have hfun : (fun i : Fin 0 => (ts i).realize v) = default := funext fun i => i.elim0
    rw [instTerms, Formula.Realize, hfun]
  | succ n ih =>
    rw [instTerms, ih, realize_instTermAux]
    have hcons : Fin.cons ((ts 0).realize v) (fun i : Fin n => (ts i.succ).realize v) =
        fun i : Fin (n + 1) => (ts i).realize v := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hcons]

/-- Helper exposing the body of the outermost `∀'` in `ψ.alls` for `ψ : L.BoundedFormula α (n + 1)`. -/
def allsBody : ∀ {n : ℕ}, L.BoundedFormula α (n + 1) → L.BoundedFormula α 1
  | 0, ψ => ψ
  | _ + 1, ψ => allsBody ψ.all

theorem alls_eq_allsBody_all {n : ℕ} (ψ : L.BoundedFormula α (n + 1)) :
    ψ.alls = (allsBody ψ).all := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih ψ.all

theorem instTerm_allsBody {n : ℕ} (ψ : L.BoundedFormula α (n + 1)) (t : L.Term α) :
    instTerm (allsBody ψ) t = (instTermAux t ψ).alls := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [allsBody, BoundedFormula.alls, instTermAux_all] using ih ψ.all

/-- `χ` is obtained from a universal formula `φ` by stripping zero or more leading universal
quantifiers and instantiating them with terms. -/
inductive IsUniversalInstance : L.Formula α → L.Formula α → Prop
  | refl (φ : L.Formula α) : IsUniversalInstance φ φ
  | inst {φ : L.BoundedFormula α 1} {χ : L.Formula α} (t : L.Term α)
      (h : IsUniversalInstance χ (instTerm φ t)) :
      IsUniversalInstance χ φ.all

theorem isUniversalInstance_of_isQF {φ χ : L.Formula α}
    (hqf : φ.IsQF) (h : IsUniversalInstance χ φ) : χ = φ := by
  cases h with
  | refl => rfl
  | inst _ _ => exact False.elim (BoundedFormula.not_all_isQF _ hqf)

theorem isUniversalInstance_alls_iff {n : ℕ} {ψ : L.BoundedFormula α n}
    (hqf : ψ.IsQF) {χ : L.Formula α} (hχ : χ.IsQF) :
    IsUniversalInstance χ ψ.alls ↔ ∃ ts : Fin n → L.Term α, χ = instTerms ψ ts := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0, isUniversalInstance_of_isQF hqf h⟩
    · rintro ⟨_, rfl⟩
      exact .refl _
  | succ n ih =>
    constructor
    · intro h
      rw [alls_eq_allsBody_all] at h
      cases h with
      | refl => exact False.elim (BoundedFormula.not_all_isQF _ hχ)
      | inst t h' =>
        rw [instTerm_allsBody] at h'
        rcases (ih (instTermGen_isQF t hqf)).mp h' with ⟨ts', rfl⟩
        exact ⟨Fin.cons t ts', rfl⟩
    · rintro ⟨ts, rfl⟩
      rw [alls_eq_allsBody_all]
      refine .inst (ts 0) ?_
      rw [instTerm_allsBody]
      exact (ih (instTermGen_isQF (ts 0) hqf)).mpr ⟨fun i => ts i.succ, rfl⟩

/-- **Herbrand Extraction from Cut-Free `G3c=` Derivations**: given any cut-free derivation of
`Γ ⇒ Δ` where every formula in `Γ` is universal (`IsUniversal`) and every formula in `Δ` is
quantifier-free (`IsQF`), there exists a finite list `Γ'` of quantifier-free term instances
of `Γ` such that `QFProvable Γ' Δ`. -/
theorem herbrand_extract {h : ℕ} {Γ Δ : List (L.Formula α)}
    (hΓ : ∀ φ ∈ Γ, φ.IsUniversal) (hΔ : ∀ ψ ∈ Δ, ψ.IsQF)
    (d : Derivable h Γ Δ) :
    ∃ Γ' : List (L.Formula α),
      (∀ χ ∈ Γ', χ.IsQF ∧ ∃ φ ∈ Γ, IsUniversalInstance χ φ) ∧ QFProvable Γ' Δ := by
  classical
  induction d with
  | ax_rel R ts hL hR =>
    refine ⟨[BoundedFormula.rel R ts], ?_, ⟨0, .ax_rel R ts List.mem_cons_self hR⟩⟩
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | h'
    · exact ⟨.of_isAtomic (.rel R ts), BoundedFormula.rel R ts, hL, .refl _⟩
    · cases h'
  | ax_eq t₁ t₂ hL hR =>
    refine ⟨[BoundedFormula.equal t₁ t₂], ?_, ⟨0, .ax_eq t₁ t₂ List.mem_cons_self hR⟩⟩
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | h'
    · exact ⟨.of_isAtomic (.equal t₁ t₂), BoundedFormula.equal t₁ t₂, hL, .refl _⟩
    · cases h'
  | botL hL =>
    refine ⟨[BoundedFormula.falsum], ?_, ⟨0, .botL List.mem_cons_self⟩⟩
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | h'
    · exact ⟨.falsum, BoundedFormula.falsum, hL, .refl _⟩
    · cases h'
  | @impL _ Γ Δ φ ψ hL _ _ ih₁ ih₂ =>
    have hφψ_qf : (φ.imp ψ).IsQF := by
      cases hΓ _ hL with
      | of_isQF hqf => exact hqf
    have hφ_qf : φ.IsQF := by cases hφψ_qf with | of_isAtomic ha => cases ha | imp h1 _ => exact h1
    have hψ_qf : ψ.IsQF := by cases hφψ_qf with | of_isAtomic ha => cases ha | imp _ h2 => exact h2
    rcases ih₁ hΓ (fun θ hθ => by
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact hφ_qf
      · exact hΔ θ hθ') with ⟨Γ₁', hΓ₁', k₁, d₁⟩
    rcases ih₂ (fun θ hθ => by
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact hψ_qf.isUniversal
      · exact hΓ θ hθ') hΔ with ⟨Γ₂', hΓ₂', k₂, d₂⟩
    let Γ₂'' := Γ₂'.filter (· ≠ ψ)
    let Γ' := (φ.imp ψ) :: (Γ₁' ++ Γ₂'')
    refine ⟨Γ', ?_, ⟨max k₁ k₂ + 1, .impL List.mem_cons_self ?_ ?_⟩⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨hφψ_qf, φ.imp ψ, hL, .refl _⟩
      · rcases List.mem_append.mp hχ' with h1 | h2
        · exact hΓ₁' χ h1
        · rcases List.mem_filter.mp h2 with ⟨h2mem, hne⟩
          rcases hΓ₂' χ h2mem with ⟨hχqf, θ, hθ, hinst⟩
          rcases List.mem_cons.mp hθ with rfl | hθ'
          · simp [isUniversalInstance_of_isQF hψ_qf hinst] at hne
          · exact ⟨hχqf, θ, hθ', hinst⟩
    · exact derivableQF_mono_height (Nat.le_max_left _ _)
        (derivableQF_weak (fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx))
          (List.Subset.refl _) d₁)
    · exact derivableQF_mono_height (Nat.le_max_right _ _)
        (derivableQF_weak (fun x hx => by
          by_cases hxp : x = ψ
          · subst hxp; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simpa using hxp⟩))))
          (List.Subset.refl _) d₂)
  | @impR _ Γ Δ φ ψ hR _ ih =>
    have hφψ_qf : (φ.imp ψ).IsQF := hΔ _ hR
    have hφ_qf : φ.IsQF := by cases hφψ_qf with | of_isAtomic ha => cases ha | imp h1 _ => exact h1
    have hψ_qf : ψ.IsQF := by cases hφψ_qf with | of_isAtomic ha => cases ha | imp _ h2 => exact h2
    rcases ih
      (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | hθ'; exact hφ_qf.isUniversal; exact hΓ θ hθ')
      (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | hθ'; exact hψ_qf; exact hΔ θ hθ')
      with ⟨Γ₁', hΓ₁', k, d'⟩
    let Γ' := Γ₁'.filter (· ≠ φ)
    refine ⟨Γ', ?_, ⟨k + 1, .impR hR ?_⟩⟩
    · intro χ hχ
      rcases List.mem_filter.mp hχ with ⟨hmem, hne⟩
      rcases hΓ₁' χ hmem with ⟨hχqf, θ, hθ, hinst⟩
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · simp [isUniversalInstance_of_isQF hφ_qf hinst] at hne
      · exact ⟨hχqf, θ, hθ', hinst⟩
    · exact derivableQF_weak (fun x hx => by
        by_cases hxp : x = φ
        · subst hxp; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simpa using hxp⟩))
        (List.Subset.refl _) d'
  | @allL _ Γ Δ φ t hL _ ih =>
    have hφ_univ : φ.IsUniversal := by
      cases hΓ _ hL with
      | of_isQF hqf => exact False.elim (BoundedFormula.not_all_isQF _ hqf)
      | all hu => exact hu
    rcases ih
      (fun θ hθ => by
        rcases List.mem_cons.mp hθ with rfl | hθ'
        · exact instTermGen_isUniversal t hφ_univ
        · exact hΓ θ hθ')
      hΔ with ⟨Γ', hΓ', hqf⟩
    refine ⟨Γ', ?_, hqf⟩
    intro χ hχ
    rcases hΓ' χ hχ with ⟨hχqf, θ, hθ, hinst⟩
    rcases List.mem_cons.mp hθ with rfl | hθ'
    · exact ⟨hχqf, φ.all, hL, .inst t hinst⟩
    · exact ⟨hχqf, θ, hθ', hinst⟩
  | allR _ hR _ _ _ =>
    exact False.elim (BoundedFormula.not_all_isQF _ (hΔ _ hR))
  | @eqRefl _ Γ Δ t _ ih =>
    have heq_qf : (BoundedFormula.equal t t).IsQF := .of_isAtomic (.equal t t)
    rcases ih
      (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | hθ'; exact heq_qf.isUniversal; exact hΓ θ hθ')
      hΔ with ⟨Γ₁', hΓ₁', k, d'⟩
    let Γ' := Γ₁'.filter (· ≠ BoundedFormula.equal t t)
    refine ⟨Γ', ?_, ⟨k + 1, .eqRefl t ?_⟩⟩
    · intro χ hχ
      rcases List.mem_filter.mp hχ with ⟨hmem, hne⟩
      rcases hΓ₁' χ hmem with ⟨hχqf, θ, hθ, hinst⟩
      rcases List.mem_cons.mp hθ with rfl | hθ'
      · simp [isUniversalInstance_of_isQF heq_qf hinst] at hne
      · exact ⟨hχqf, θ, hθ', hinst⟩
    · exact derivableQF_weak (fun x hx => by
        by_cases hxp : x = BoundedFormula.equal t t
        · subst hxp; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simpa using hxp⟩))
        (List.Subset.refl _) d'
  | @eqReplEqL _ Γ Δ t s u C heq hctx _ ih =>
    have hnew_qf : (BoundedFormula.equal (substHole C s) u).IsQF := .of_isAtomic (.equal _ _)
    rcases ih
      (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | hθ'; exact hnew_qf.isUniversal; exact hΓ θ hθ')
      hΔ with ⟨Γ₁', hΓ₁', k, d'⟩
    let Γ' := BoundedFormula.equal t s :: BoundedFormula.equal (substHole C t) u ::
      Γ₁'.filter (· ≠ BoundedFormula.equal (substHole C s) u)
    refine ⟨Γ', ?_, ⟨k + 1, .eqReplEqL t s u C List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) ?_⟩⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ1
      · exact ⟨.of_isAtomic (.equal t s), _, heq, .refl _⟩
      · rcases List.mem_cons.mp hχ1 with rfl | hχ2
        · exact ⟨.of_isAtomic (.equal _ _), _, hctx, .refl _⟩
        · rcases List.mem_filter.mp hχ2 with ⟨hmem, hne⟩
          rcases hΓ₁' χ hmem with ⟨hχqf, θ, hθ, hinst⟩
          rcases List.mem_cons.mp hθ with rfl | hθ'
          · simp [isUniversalInstance_of_isQF hnew_qf hinst] at hne
          · exact ⟨hχqf, θ, hθ', hinst⟩
    · exact derivableQF_weak (fun x hx => by
        by_cases hxp : x = BoundedFormula.equal (substHole C s) u
        · subst hxp; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_filter.mpr ⟨hx, by simpa using hxp⟩))))
        (List.Subset.refl _) d'
  | @eqReplEqR _ Γ Δ t s u C heq hctx _ ih =>
    have hnew_qf : (BoundedFormula.equal u (substHole C s)).IsQF := .of_isAtomic (.equal _ _)
    rcases ih
      (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | hθ'; exact hnew_qf.isUniversal; exact hΓ θ hθ')
      hΔ with ⟨Γ₁', hΓ₁', k, d'⟩
    let Γ' := BoundedFormula.equal t s :: BoundedFormula.equal u (substHole C t) ::
      Γ₁'.filter (· ≠ BoundedFormula.equal u (substHole C s))
    refine ⟨Γ', ?_, ⟨k + 1, .eqReplEqR t s u C List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) ?_⟩⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ1
      · exact ⟨.of_isAtomic (.equal t s), _, heq, .refl _⟩
      · rcases List.mem_cons.mp hχ1 with rfl | hχ2
        · exact ⟨.of_isAtomic (.equal _ _), _, hctx, .refl _⟩
        · rcases List.mem_filter.mp hχ2 with ⟨hmem, hne⟩
          rcases hΓ₁' χ hmem with ⟨hχqf, θ, hθ, hinst⟩
          rcases List.mem_cons.mp hθ with rfl | hθ'
          · simp [isUniversalInstance_of_isQF hnew_qf hinst] at hne
          · exact ⟨hχqf, θ, hθ', hinst⟩
    · exact derivableQF_weak (fun x hx => by
        by_cases hxp : x = BoundedFormula.equal u (substHole C s)
        · subst hxp; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_filter.mpr ⟨hx, by simpa using hxp⟩))))
        (List.Subset.refl _) d'
  | @eqReplRel _ Γ Δ _ R t s Cs heq hctx _ ih =>
    have hnew_qf : (BoundedFormula.rel R (fun i => substHole (Cs i) s)).IsQF :=
      .of_isAtomic (.rel R _)
    rcases ih
      (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | hθ'; exact hnew_qf.isUniversal; exact hΓ θ hθ')
      hΔ with ⟨Γ₁', hΓ₁', k, d'⟩
    let Γ' := BoundedFormula.equal t s :: BoundedFormula.rel R (fun i => substHole (Cs i) t) ::
      Γ₁'.filter (· ≠ BoundedFormula.rel R (fun i => substHole (Cs i) s))
    refine ⟨Γ', ?_, ⟨k + 1, .eqReplRel R t s Cs List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) ?_⟩⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ1
      · exact ⟨.of_isAtomic (.equal t s), _, heq, .refl _⟩
      · rcases List.mem_cons.mp hχ1 with rfl | hχ2
        · exact ⟨.of_isAtomic (.rel R _), _, hctx, .refl _⟩
        · rcases List.mem_filter.mp hχ2 with ⟨hmem, hne⟩
          rcases hΓ₁' χ hmem with ⟨hχqf, θ, hθ, hinst⟩
          rcases List.mem_cons.mp hθ with rfl | hθ'
          · simp [isUniversalInstance_of_isQF hnew_qf hinst] at hne
          · exact ⟨hχqf, θ, hθ', hinst⟩
    · exact derivableQF_weak (fun x hx => by
        by_cases hxp : x = BoundedFormula.rel R (fun i => substHole (Cs i) s)
        · subst hxp; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_filter.mpr ⟨hx, by simpa using hxp⟩))))
        (List.Subset.refl _) d'

/-- **Herbrand's Theorem (General Universal List Form, with Equality)**: if a sequent `Γ ⇒ Δ`
with universal premises `Γ` and quantifier-free succedents `Δ` is provable (even with cut),
then there exists a finite list `Γ'` of quantifier-free term instantiations of formulas in `Γ`
that derives `Δ` purely quantifier-free (and is semantically valid). -/
theorem herbrand_theorem_universal_list [Infinite α] {Γ Δ : List (L.Formula α)}
    (hΓ : ∀ φ ∈ Γ, φ.IsUniversal) (hΔ : ∀ ψ ∈ Δ, ψ.IsQF)
    (h : ProvableWithCut Γ Δ) :
    ∃ Γ' : List (L.Formula α),
      (∀ χ ∈ Γ', χ.IsQF ∧ ∃ φ ∈ Γ, IsUniversalInstance χ φ) ∧
      QFProvable Γ' Δ ∧ SemanticallyValid.{u, v, w, m} Γ' Δ := by
  rcases cut_elimination h with ⟨k, d⟩
  rcases herbrand_extract hΓ hΔ d with ⟨Γ', hΓ', hqf⟩
  exact ⟨Γ', hΓ', hqf, hqf.soundness⟩

theorem alls_isUniversal {n : ℕ} {φ : L.BoundedFormula α n} (hu : φ.IsUniversal) :
    φ.alls.IsUniversal := by
  induction n with
  | zero => exact hu
  | succ n ih => exact ih hu.all

/-- **Herbrand's Theorem (Prenex Universal Form, with Equality)**: if `[ψ.alls] ⇒ Δ` is provable
(even with cut) for a quantifier-free matrix `ψ : L.BoundedFormula α n` and quantifier-free `Δ`,
then there exist finitely many `n`-tuples of terms `ts : List (Fin n → L.Term α)` whose
instantiations `ts.map (instTerms ψ)` derive `Δ` purely quantifier-free (and are valid). -/
theorem herbrand_theorem_universal [Infinite α] {n : ℕ} {ψ : L.BoundedFormula α n}
    (hqf : ψ.IsQF) {Δ : List (L.Formula α)} (hΔ : ∀ θ ∈ Δ, θ.IsQF)
    (h : ProvableWithCut [ψ.alls] Δ) :
    ∃ ts : List (Fin n → L.Term α),
      QFProvable (ts.map (instTerms ψ)) Δ ∧
      SemanticallyValid.{u, v, w, m} (ts.map (instTerms ψ)) Δ := by
  classical
  have hΓ : ∀ φ ∈ [ψ.alls], φ.IsUniversal := fun φ hφ => by
    rcases List.mem_cons.mp hφ with rfl | h'
    · exact alls_isUniversal hqf.isUniversal
    · cases h'
  rcases herbrand_theorem_universal_list.{u, v, w, m} hΓ hΔ h with ⟨Γ', hΓ', hqf', _⟩
  have hex : ∀ χ ∈ Γ', ∃ t : Fin n → L.Term α, χ = instTerms ψ t := by
    intro χ hχ
    rcases hΓ' χ hχ with ⟨hχqf, φ, hφ, hinst⟩
    rcases List.mem_cons.mp hφ with rfl | h'
    · exact (isUniversalInstance_alls_iff hqf hχqf).mp hinst
    · cases h'
  have hlist : ∀ (l : List (L.Formula α)),
      (∀ χ ∈ l, ∃ t : Fin n → L.Term α, χ = instTerms ψ t) →
      ∃ ts : List (Fin n → L.Term α), ts.map (instTerms ψ) = l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons a rest ih =>
      intro ha
      rcases ha a List.mem_cons_self with ⟨t, rfl⟩
      rcases ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) with ⟨ts, hts⟩
      exact ⟨t :: ts, by simp [hts]⟩
  rcases hlist Γ' hex with ⟨ts, hts⟩
  rw [← hts] at hqf'
  exact ⟨ts, hqf', hqf'.soundness⟩

private theorem provable_alls_mono [Infinite α] :
    ∀ {n : ℕ} (φ₁ φ₂ : L.BoundedFormula α n),
      (∀ ts : Fin n → L.Term α, Provable [instTerms φ₁ ts] [instTerms φ₂ ts]) →
      Provable [φ₁.alls] [φ₂.alls]
  | 0, φ₁, φ₂, h => h Fin.elim0
  | n + 1, φ₁, φ₂, h => by
    rw [alls_eq_allsBody_all φ₁, alls_eq_allsBody_all φ₂]
    obtain ⟨y, hy⟩ := exists_fresh_var_sequent [(allsBody φ₁).all] [(allsBody φ₂).all]
    have hsub : Provable [(instTermAux (Term.var y) φ₁).alls] [(instTermAux (Term.var y) φ₂).alls] :=
      provable_alls_mono (instTermAux (Term.var y) φ₁) (instTermAux (Term.var y) φ₂) fun ts =>
        h (Fin.cons (Term.var y) ts)
    rw [← instTerm_allsBody, ← instTerm_allsBody] at hsub
    rcases hsub with ⟨k, d⟩
    refine ⟨k + 2, .allR y List.mem_cons_self hy (.allL (Term.var y) List.mem_cons_self ?_)⟩
    exact derivable_weak
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_self; cases h')
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_self; cases h')
      d

private theorem provable_double_not_intro [Infinite α] (θ : L.Formula α) :
    Provable [θ] [θ.not.not] := by
  rcases ax_general θ with ⟨k, d⟩
  refine ⟨k + 2, .impR List.mem_cons_self (.impL List.mem_cons_self ?_ (.botL List.mem_cons_self))⟩
  exact derivable_weak
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · cases h')
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h'
      · exact List.mem_cons_self
      · cases h')
    d

private theorem provable_exs_not_alls [Infinite α] :
    ∀ {n : ℕ} (ψ : L.BoundedFormula α n), Provable [ψ.exs, ψ.not.alls] []
  | 0, ψ => by
    rcases ax_general ψ with ⟨k, d⟩
    refine ⟨k + 1, .impL (List.mem_cons_of_mem _ List.mem_cons_self) ?_ (.botL List.mem_cons_self)⟩
    exact derivable_weak
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_self; cases h')
      (List.Subset.refl _) d
  | n + 1, ψ => by
    have ih : Provable [ψ.ex.exs, ψ.ex.not.alls] [] := provable_exs_not_alls ψ.ex
    have hmono : Provable [ψ.not.all.alls] [ψ.ex.not.alls] :=
      provable_alls_mono ψ.not.all ψ.ex.not fun ts => by
        rw [instTerms_not, BoundedFormula.ex, instTerms_not]
        exact provable_double_not_intro (instTerms ψ.not.all ts)
    exact cut_provable
      (hmono.weak (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · cases h') (List.Subset.refl _))
      (ih.weak (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact List.mem_cons_self
          · cases hx2) (List.Subset.refl _))

/-- **Herbrand's Theorem (Prenex Existential Form, with Equality)** (Herbrand 1930; Takeuti
1987, Ch. 1 §4; Buss 1998, Ch. I §2.5): if `⊢ ⇒ ∃ x₁ … xₙ, ψ(x₁, …, xₙ)` is provable (even
with cut) for quantifier-free `ψ : L.BoundedFormula α n`, then there exist finitely many term
tuples `ts : List (Fin n → L.Term α)` whose finite disjunction of instantiations of `ψ` is
quantifier-free provable (and valid in every nonempty `L`-structure). -/
theorem herbrand_theorem_existential [Infinite α] {n : ℕ} {ψ : L.BoundedFormula α n}
    (hqf : ψ.IsQF) (h : ProvableWithCut [] [ψ.exs]) :
    ∃ ts : List (Fin n → L.Term α),
      QFProvable [] [(ts.map (instTerms ψ)).foldr (· ⊔ ·) ⊥] ∧
      SemanticallyValid.{u, v, w, m} [] [(ts.map (instTerms ψ)).foldr (· ⊔ ·) ⊥] := by
  have h1 : Provable [] [ψ.exs] := cut_elimination h
  have h2 : Provable [ψ.exs, ψ.not.alls] [] := provable_exs_not_alls ψ
  have h3 : Provable [ψ.not.alls] [] :=
    cut_provable (h1.weak (List.nil_subset _) (List.Subset.refl _)) h2
  rcases herbrand_theorem_universal.{u, v, w, m} hqf.not (Δ := []) (fun _ h => by cases h)
      h3.toWithCut with ⟨ts, hqf', _⟩
  have hmap : ts.map (instTerms ψ.not) = (ts.map (instTerms ψ)).map BoundedFormula.not := by
    rw [List.map_map]
    refine List.map_congr_left fun t _ => instTerms_not ψ t
  rw [hmap] at hqf'
  have hright : QFProvable [] (ts.map (instTerms ψ)) := by
    have := qfProvable_not_list_to_right (Γ := []) (Δ := []) (L' := ts.map (instTerms ψ))
      (by simpa using hqf')
    simpa using this
  have hdisj : QFProvable [] [(ts.map (instTerms ψ)).foldr (· ⊔ ·) ⊥] := by
    have := qfProvable_foldr_sup_right (Γ := []) (Δ := []) (L' := ts.map (instTerms ψ))
      (by simpa using hright)
    simpa using this
  exact ⟨ts, hdisj, hdisj.soundness⟩

/-- Semantic form of Herbrand's existential theorem: for any provable existential formula
`ψ.exs` (`ψ.IsQF`), there is a finite list of term tuples witnessing `ψ` in every structure. -/
theorem herbrand_theorem_existential_realize [Infinite α] {n : ℕ} {ψ : L.BoundedFormula α n}
    (hqf : ψ.IsQF) (h : ProvableWithCut [] [ψ.exs]) :
    ∃ ts : List (Fin n → L.Term α),
      ∀ (M : Type m) [Nonempty M] [L.Structure M] (v : α → M),
        ∃ t ∈ ts, (instTerms ψ t).Realize v := by
  rcases herbrand_theorem_existential.{u, v, w, m} hqf h with ⟨ts, _, hval⟩
  refine ⟨ts, fun M _ _ v => ?_⟩
  rcases hval M v (fun _ h => by cases h) with ⟨χ, hχ, hχv⟩
  rcases List.mem_cons.mp hχ with rfl | h'
  · have aux : ∀ (l : List (L.Formula α)),
        (l.foldr (· ⊔ ·) ⊥).Realize v → ∃ φ ∈ l, φ.Realize v := by
      intro l
      induction l with
      | nil => intro hf; exact False.elim hf
      | cons a rest ih =>
        intro hsup
        simp only [List.foldr_cons, Formula.realize_sup] at hsup
        rcases hsup with ha | hr
        · exact ⟨a, List.mem_cons_self, ha⟩
        · rcases ih hr with ⟨b, hb, hbv⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hbv⟩
    rcases aux (ts.map (instTerms ψ)) hχv with ⟨φ, hφ, hφv⟩
    rcases List.mem_map.mp hφ with ⟨t, ht, rfl⟩
    exact ⟨t, ht, hφv⟩
  · cases h'

end HerbrandTheorem

section HenkinCompleteness

variable {L : Language.{u, v}} {α : Type w}

/-- Stage `n` of the Henkin witness variable tower over `(L, α)` (universe `max u v w`). -/
def HenkinStage (L : Language.{u, v}) (α : Type w) : ℕ → Type (max u v w)
  | 0 => ULift.{max u v} α
  | n + 1 => HenkinStage L α n ⊕ L.BoundedFormula (HenkinStage L α n) 1

/-- The full Henkin variable type over `(L, α)`: original variables together with one fresh
witness variable for every `1`-ary bounded formula at every stage `n : ℕ`. -/
def HenkinVar (L : Language.{u, v}) (α : Type w) : Type (max u v w) :=
  ULift.{max u v} α ⊕ Σ n : ℕ, L.BoundedFormula (HenkinStage L α n) 1

/-- Canonical injection of original variables `α` into `HenkinVar L α`. -/
def origVar (a : α) : HenkinVar L α :=
  Sum.inl (ULift.up a)

theorem origVar_injective : Function.Injective (origVar (L := L) (α := α)) := by
  intro a₁ a₂ h
  cases h
  rfl

/-- Canonical embedding of stage `n` variables into `HenkinVar L α`. -/
def stageToVar : (n : ℕ) → HenkinStage L α n → HenkinVar L α
  | 0, a => Sum.inl a
  | _ + 1, Sum.inl x => stageToVar _ x
  | n + 1, Sum.inr φ => Sum.inr ⟨n, φ⟩

/-- The stage level of a variable in `HenkinVar L α` (`0` for original variables, `n + 1` for
a stage-`n` Henkin witness). -/
def varLevel : HenkinVar L α → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨n, _⟩ => n + 1

theorem varLevel_stageToVar_le :
    ∀ (n : ℕ) (x : HenkinStage L α n), varLevel (stageToVar n x) ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, Sum.inl x => Nat.le_succ_of_le (varLevel_stageToVar_le n x)
  | n + 1, Sum.inr _ => Nat.le_refl (n + 1)

theorem stageToVar_injective :
    ∀ (n : ℕ), Function.Injective (stageToVar (L := L) (α := α) n)
  | 0 => fun _ _ h => by cases h; rfl
  | n + 1 => fun x y h => by
    cases x with
    | inl x' =>
      cases y with
      | inl y' => exact congrArg Sum.inl (stageToVar_injective n h)
      | inr ψ =>
        have hle := varLevel_stageToVar_le n x'
        have heq : varLevel (stageToVar n x') = n + 1 := by
          simpa [stageToVar, varLevel] using congrArg varLevel h
        omega
    | inr φ =>
      cases y with
      | inl y' =>
        have hle := varLevel_stageToVar_le n y'
        have heq : varLevel (stageToVar n y') = n + 1 := by
          simpa [stageToVar, varLevel] using congrArg varLevel h.symm
        omega
      | inr ψ =>
        cases h
        rfl

theorem exists_stage_lift_of_varLevel_le :
    ∀ (N : ℕ) (x : HenkinVar L α), varLevel x ≤ N →
      ∃ y : HenkinStage L α N, stageToVar N y = x
  | 0, Sum.inl a, _ => ⟨a, rfl⟩
  | 0, Sum.inr ⟨n, _⟩, h => by simp [varLevel] at h
  | N + 1, x, h => by
    cases x with
    | inl a =>
      rcases exists_stage_lift_of_varLevel_le N (Sum.inl a) (Nat.zero_le N) with ⟨y, hy⟩
      exact ⟨Sum.inl y, hy⟩
    | inr p =>
      rcases p with ⟨n, φ⟩
      by_cases hn : n = N
      · subst hn
        exact ⟨Sum.inr φ, rfl⟩
      · have hle : varLevel (Sum.inr ⟨n, φ⟩ : HenkinVar L α) ≤ N := by
          simp [varLevel] at h ⊢; omega
        rcases exists_stage_lift_of_varLevel_le N (Sum.inr ⟨n, φ⟩) hle with ⟨y, hy⟩
        exact ⟨Sum.inl y, hy⟩

/-- Default element of stage `n` induced by `a₀ : α`. -/
def origStage (a₀ : α) : (n : ℕ) → HenkinStage L α n
  | 0 => ULift.up a₀
  | n + 1 => Sum.inl (origStage a₀ n)

/-- Projection of `HenkinVar L α` onto stage `N` (exact left inverse on variables of level `≤ N`). -/
noncomputable def projStage (a₀ : α) (N : ℕ) (x : HenkinVar L α) : HenkinStage L α N :=
  open Classical in
  if h : varLevel x ≤ N then Classical.choose (exists_stage_lift_of_varLevel_le N x h)
  else origStage a₀ N

theorem stageToVar_projStage (a₀ : α) {N : ℕ} {x : HenkinVar L α}
    (hx : varLevel x ≤ N) : stageToVar N (projStage a₀ N x) = x := by
  have hdef : projStage a₀ N x = Classical.choose (exists_stage_lift_of_varLevel_le N x hx) := by
    unfold projStage
    exact dite_eq_left_of_eq_true (eq_true hx)
  rw [hdef]
  exact Classical.choose_spec (exists_stage_lift_of_varLevel_le N x hx)

theorem exists_varLevel_bound (φ : L.BoundedFormula (HenkinVar L α) 1) :
    ∃ N : ℕ, ∀ x ∈ freeVarSet φ, varLevel x ≤ N := by
  have hfin : (varLevel '' freeVarSet φ).Finite := (freeVarSet_finite φ).image varLevel
  rcases hfin.bddAbove with ⟨N, hN⟩
  exact ⟨N, fun x hx => hN ⟨x, hx, rfl⟩⟩

/-- Chosen stage bounding all free variables of `φ : L.BoundedFormula (HenkinVar L α) 1`. -/
noncomputable def henkinLevel (φ : L.BoundedFormula (HenkinVar L α) 1) : ℕ :=
  Classical.choose (exists_varLevel_bound φ)

theorem varLevel_le_henkinLevel (φ : L.BoundedFormula (HenkinVar L α) 1)
    {x : HenkinVar L α} (hx : x ∈ freeVarSet φ) :
    varLevel x ≤ henkinLevel φ :=
  Classical.choose_spec (exists_varLevel_bound φ) x hx

/-- Lift `φ : L.BoundedFormula (HenkinVar L α) 1` into stage `henkinLevel φ`. -/
noncomputable def henkinLift (a₀ : α) (φ : L.BoundedFormula (HenkinVar L α) 1) :
    L.BoundedFormula (HenkinStage L α (henkinLevel φ)) 1 :=
  φ.subst (Term.var ∘ projStage a₀ (henkinLevel φ))

theorem henkinLift_embed (a₀ : α) (φ : L.BoundedFormula (HenkinVar L α) 1) :
    (henkinLift a₀ φ).subst (Term.var ∘ stageToVar (henkinLevel φ)) = φ := by
  rw [henkinLift, formula_subst_comp]
  rw [formula_subst_eq_of_eq_on_freeVarSet φ (σ₂ := Term.var)]
  · exact formula_subst_id φ
  · intro x hx
    simp only [Function.comp_apply, Term.subst]
    rw [stageToVar_projStage a₀ (varLevel_le_henkinLevel φ hx)]

/-- The canonical Henkin witness variable `c_φ : HenkinVar L α` for `φ`. -/
noncomputable def henkinWitness (a₀ : α) (φ : L.BoundedFormula (HenkinVar L α) 1) :
    HenkinVar L α :=
  Sum.inr ⟨henkinLevel φ, henkinLift a₀ φ⟩

theorem varLevel_henkinWitness (a₀ : α) (φ : L.BoundedFormula (HenkinVar L α) 1) :
    varLevel (henkinWitness a₀ φ) = henkinLevel φ + 1 :=
  rfl

theorem henkinWitness_injective (a₀ : α) :
    Function.Injective (henkinWitness (L := L) a₀) := by
  intro φ ψ h
  have hsig : (⟨henkinLevel φ, henkinLift a₀ φ⟩ :
      Σ n, L.BoundedFormula (HenkinStage L α n) 1) =
      ⟨henkinLevel ψ, henkinLift a₀ ψ⟩ := Sum.inr.inj h
  rw [← henkinLift_embed a₀ φ, ← henkinLift_embed a₀ ψ]
  exact congrArg (fun p : Σ n, L.BoundedFormula (HenkinStage L α n) 1 =>
    p.2.subst (Term.var ∘ stageToVar p.1)) hsig

/-- The Henkin witness axiom `(instTerm φ (var c_φ)) ⟹ ∀' φ`. -/
noncomputable def henkinFormula (a₀ : α) (φ : L.BoundedFormula (HenkinVar L α) 1) :
    L.Formula (HenkinVar L α) :=
  (instTerm φ (Term.var (henkinWitness a₀ φ))).imp φ.all

/-- **Henkin Conservativity**: adding a single Henkin axiom `(instTerm φ (var c)) ⟹ ∀' φ`
with fresh variable `c` to the antecedent is conservative over `G3c=`. -/
theorem henkin_conservative {β : Type*} [Infinite β] {Γ Δ : List (L.Formula β)}
    {φ : L.BoundedFormula β 1} {c : β}
    (hfresh : c ∉ freeVarSetList Γ ∪ freeVarSetList Δ ∪ freeVarSet φ)
    (h : Provable (((instTerm φ (Term.var c)).imp φ.all) :: Γ) Δ) :
    Provable Γ Δ := by
  rcases h with ⟨k, d⟩
  have ⟨d₁, d₂⟩ := impL_inv d
  have hfresh' : c ∉ freeVarSetList Γ ∪ freeVarSetList (φ.all :: Δ) := by
    simp only [Set.mem_union, freeVarSetList_cons] at hfresh ⊢
    rintro (h1 | h2 | h3)
    · exact hfresh (Or.inl (Or.inl h1))
    · exact hfresh (Or.inr h2)
    · exact hfresh (Or.inl (Or.inr h3))
  have d₁' : Derivable (k + 1) Γ (φ.all :: Δ) :=
    .allR c List.mem_cons_self hfresh'
      (derivable_weak (List.Subset.refl _)
        (cons_sub_cons (List.subset_cons_of_subset _ (List.Subset.refl _))) d₁)
  exact cut_admissible d₁' d₂

private theorem freeVarSet_relabel_origVar {φ : L.Formula α} {x : HenkinVar L α}
    (hx : x ∈ freeVarSet (φ.relabel (origVar (L := L)))) :
    varLevel x = 0 := by
  have aux : ∀ {k : ℕ} (ψ : L.BoundedFormula α k) {x : HenkinVar L α},
      x ∈ freeVarSet (ψ.subst (Term.var ∘ origVar)) → varLevel x = 0 := by
    intro k ψ
    induction ψ with
    | falsum => intro _ hx; cases hx
    | equal t₁ t₂ =>
      have hterm : ∀ {r : ℕ} (t : L.Term (α ⊕ Fin r)) {x : HenkinVar L α},
          x ∈ varSetLeft (t.subst (Sum.elim (Term.relabel Sum.inl ∘ (Term.var ∘ origVar))
            (Term.var ∘ Sum.inr))) → varLevel x = 0 := by
        intro r t
        induction t with
        | var v =>
          rcases v with a | i
          · intro x hx
            have hx' : x = origVar a := hx
            subst hx'; rfl
          · intro _ hx; cases hx
        | func _ ts ih =>
          intro x hx
          rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
          exact ih i hi
      intro x hx
      rcases hx with h1 | h2
      · exact hterm t₁ h1
      · exact hterm t₂ h2
    | rel _ ts =>
      have hterm : ∀ {r : ℕ} (t : L.Term (α ⊕ Fin r)) {x : HenkinVar L α},
          x ∈ varSetLeft (t.subst (Sum.elim (Term.relabel Sum.inl ∘ (Term.var ∘ origVar))
            (Term.var ∘ Sum.inr))) → varLevel x = 0 := by
        intro r t
        induction t with
        | var v =>
          rcases v with a | i
          · intro x hx
            have hx' : x = origVar a := hx
            subst hx'; rfl
          · intro _ hx; cases hx
        | func _ ts ih =>
          intro x hx
          rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
          exact ih i hi
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact hterm (ts i) hi
    | imp _ _ ih₁ ih₂ =>
      intro x hx
      rcases hx with h1 | h2
      · exact ih₁ h1
      · exact ih₂ h2
    | all _ ih => exact ih
  rw [formula_relabel_eq_subst] at hx
  exact aux φ hx

private theorem henkin_list_conservative [Infinite α] (a₀ : α)
    {Γ Δ : List (L.Formula α)} (H : List (L.BoundedFormula (HenkinVar L α) 1))
    (h : Provable (H.map (henkinFormula a₀) ++ Γ.map (Formula.relabel (origVar (L := L))))
      (Δ.map (Formula.relabel (origVar (L := L))))) :
    Provable (Γ.map (Formula.relabel (origVar (L := L))))
      (Δ.map (Formula.relabel (origVar (L := L)))) := by
  classical
  have : Infinite (HenkinVar L α) := Infinite.of_injective origVar origVar_injective
  suffices main : ∀ (n : ℕ) (H : List (L.BoundedFormula (HenkinVar L α) 1)),
      H.length = n →
      Provable (H.map (henkinFormula a₀) ++ Γ.map (Formula.relabel (origVar (L := L))))
        (Δ.map (Formula.relabel (origVar (L := L)))) →
      Provable (Γ.map (Formula.relabel (origVar (L := L))))
        (Δ.map (Formula.relabel (origVar (L := L)))) from
    main H.length H rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hlen hprov
    cases H with
    | nil => simpa using hprov
    | cons φ₀ rest =>
      have hmax : ∃ φ ∈ φ₀ :: rest, ∀ ψ ∈ φ₀ :: rest, henkinLevel ψ ≤ henkinLevel φ := by
        clear hlen hprov ih
        induction rest generalizing φ₀ with
        | nil => exact ⟨φ₀, List.mem_cons_self, fun _ hψ => by
            rcases List.mem_cons.mp hψ with rfl | h'; exact Nat.le_refl _; cases h'⟩
        | cons ψ₀ rest' ihr =>
          rcases ihr ψ₀ with ⟨φ₁, hφ₁, hφ₁max⟩
          by_cases hcmp : henkinLevel φ₀ ≤ henkinLevel φ₁
          · refine ⟨φ₁, List.mem_cons_of_mem _ hφ₁, fun χ hχ => ?_⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact hcmp
            · exact hφ₁max χ hχ'
          · refine ⟨φ₀, List.mem_cons_self, fun χ hχ => ?_⟩
            rcases List.mem_cons.mp hχ with rfl | hχ'
            · exact Nat.le_refl _
            · exact Nat.le_trans (hφ₁max χ hχ') (Nat.le_of_not_ge hcmp)
      rcases hmax with ⟨φ, hφmem, hφmax⟩
      let H_rest := (φ₀ :: rest).filter (fun x => decide (x ≠ φ))
      have hlt : H_rest.length < n := by
        rw [← hlen]
        have hfilt : ∀ (a : L.BoundedFormula (HenkinVar L α) 1)
            (l : List (L.BoundedFormula (HenkinVar L α) 1)),
            a ∈ l → (l.filter (fun x => decide (x ≠ a))).length < l.length := by
          intro a l
          induction l with
          | nil => intro hm; cases hm
          | cons b tl iht =>
            intro hm
            by_cases hba : b = a
            · subst hba
              simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                Bool.false_eq_true, ↓reduceIte, List.length_cons]
              exact Nat.lt_succ_of_le (List.length_filter_le _ _)
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact False.elim (hba rfl)
              · simp only [List.filter_cons, ne_eq, hba, not_false_eq_true, decide_true,
                  ↓reduceIte, List.length_cons]
                exact Nat.succ_lt_succ (iht hm')
        exact hfilt φ (φ₀ :: rest) hφmem
      have hsub : (φ₀ :: rest).map (henkinFormula a₀) ++ Γ.map (Formula.relabel (origVar (L := L))) ⊆
          henkinFormula a₀ φ :: (H_rest.map (henkinFormula a₀) ++ Γ.map (Formula.relabel (origVar (L := L)))) := by
        intro χ hχ
        rcases List.mem_append.mp hχ with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨ψ, hψ, rfl⟩
          by_cases hψφ : ψ = φ
          · subst hψφ; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map_of_mem (List.mem_filter.mpr ⟨hψ, by simp [hψφ]⟩)))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2)
      have hprov' := hprov.weak hsub (List.Subset.refl _)
      have hfresh : henkinWitness a₀ φ ∉
          freeVarSetList (H_rest.map (henkinFormula a₀) ++ Γ.map (Formula.relabel (origVar (L := L)))) ∪
          freeVarSetList (Δ.map (Formula.relabel (origVar (L := L)))) ∪ freeVarSet φ := by
        rintro ((hL | hR) | hφx)
        · rcases mem_freeVarSetList.mp hL with ⟨χ, hχ, hxc⟩
          rcases List.mem_append.mp hχ with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨ψ, hψ, rfl⟩
            rcases List.mem_filter.mp hψ with ⟨hψmem, hψne⟩
            have hψle : henkinLevel ψ ≤ henkinLevel φ := hφmax ψ hψmem
            rcases hxc with hinst | hall
            · rcases freeVarSet_instTerm_subset ψ (Term.var (henkinWitness a₀ ψ)) hinst with hxψ | hxw
              · have := varLevel_le_henkinLevel ψ hxψ
                rw [varLevel_henkinWitness] at this
                omega
              · have heqw : henkinWitness a₀ φ = henkinWitness a₀ ψ := hxw
                have hψeq : ψ = φ := (henkinWitness_injective a₀ heqw).symm
                simp [hψeq] at hψne
            · have := varLevel_le_henkinLevel ψ hall
              rw [varLevel_henkinWitness] at this
              omega
          · rcases List.mem_map.mp h2 with ⟨ψ, _, rfl⟩
            have h0 := freeVarSet_relabel_origVar hxc
            rw [varLevel_henkinWitness] at h0
            omega
        · rcases mem_freeVarSetList.mp hR with ⟨χ, hχ, hxc⟩
          rcases List.mem_map.mp hχ with ⟨ψ, _, rfl⟩
          have h0 := freeVarSet_relabel_origVar hxc
          rw [varLevel_henkinWitness] at h0
          omega
        · have := varLevel_le_henkinLevel φ hφx
          rw [varLevel_henkinWitness] at this
          omega
      have hpeeled := henkin_conservative hfresh hprov'
      exact ih H_rest.length hlt H_rest rfl hpeeled

/-- Cut-free consistency of a set of formulas `T : Set (L.Formula β)`: no finite subset of `T`
derives the empty succedent `[]`. -/
def IsConsistent {β : Type*} (T : Set (L.Formula β)) : Prop :=
  ∀ Γ₀ : List (L.Formula β), (∀ φ ∈ Γ₀, φ ∈ T) → ¬ Provable Γ₀ []

private theorem provable_not_list_to_right_full {β : Type*} [Infinite β]
    {Γ Δ L' : List (L.Formula β)}
    (h : Provable (L'.map BoundedFormula.not ++ Γ) Δ) :
    Provable Γ (L' ++ Δ) := by
  induction L' generalizing Δ with
  | nil => exact h
  | cons φ rest ih =>
    rcases h with ⟨k, d⟩
    have d' : Derivable k (rest.map BoundedFormula.not ++ Γ) (φ :: Δ) := (impL_inv d).1
    have hrest := ih ⟨k, d'⟩
    exact hrest.weak (List.Subset.refl _) (by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx1)
      · rcases List.mem_cons.mp hx2 with rfl | hx3
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx3))

private theorem exists_maximal_consistent {β : Type*} {T₀ : Set (L.Formula β)}
    (hT₀ : IsConsistent T₀) :
    ∃ M : Set (L.Formula β), T₀ ⊆ M ∧ IsConsistent M ∧
      ∀ T' : Set (L.Formula β), M ⊆ T' → IsConsistent T' → T' = M := by
  let S : Set (Set (L.Formula β)) := { T | T₀ ⊆ T ∧ IsConsistent T }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨s₀, hs₀⟩
      exact Set.Subset.trans (hc hs₀).1 (Set.subset_sUnion_of_mem hs₀)
    · intro Γ₀ hΓ₀ hprov
      have hsingle : ∀ (l : List (L.Formula β)), (∀ φ ∈ l, φ ∈ ⋃₀ c) →
          ∃ s ∈ c, ∀ φ ∈ l, φ ∈ s := by
        intro l
        induction l with
        | nil =>
          intro _
          rcases hne with ⟨s₀, hs₀⟩
          exact ⟨s₀, hs₀, fun _ h => by cases h⟩
        | cons φ rest ih =>
          intro hl
          rcases Set.mem_sUnion.mp (hl φ List.mem_cons_self) with ⟨s₁, hs₁, hφs₁⟩
          rcases ih (fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)) with ⟨s₂, hs₂, hrest⟩
          rcases hch.total hs₁ hs₂ with h12 | h21
          · exact ⟨s₂, hs₂, fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | hψ'
              · exact h12 hφs₁
              · exact hrest ψ hψ'⟩
          · exact ⟨s₁, hs₁, fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | hψ'
              · exact hφs₁
              · exact h21 (hrest ψ hψ')⟩
      rcases hsingle Γ₀ hΓ₀ with ⟨s, hs, hΓ₀s⟩
      exact (hc hs).2 Γ₀ hΓ₀s hprov
  rcases zorn_subset_nonempty S hchain T₀ ⟨Set.Subset.refl _, hT₀⟩ with ⟨M, hMT₀, hMmax⟩
  refine ⟨M, hMmax.prop.1, hMmax.prop.2, fun T' hMT' hT'c => ?_⟩
  exact Set.Subset.antisymm (hMmax.le_of_ge ⟨Set.Subset.trans hMmax.prop.1 hMT', hT'c⟩ hMT') hMT'

private structure MaxConsistent (L : Language.{u, v}) (β : Type*) where
  formulas : Set (L.Formula β)
  consistent : IsConsistent formulas
  maximal : ∀ T' : Set (L.Formula β), formulas ⊆ T' → IsConsistent T' → T' = formulas

private theorem maxConsistent_deductive_closed {β : Type*} [Infinite β]
    (M : MaxConsistent L β) {Γ₀ : List (L.Formula β)} {φ : L.Formula β}
    (hΓ₀ : ∀ ψ ∈ Γ₀, ψ ∈ M.formulas) (hprov : Provable Γ₀ [φ]) :
    φ ∈ M.formulas := by
  by_contra hnot
  have hinc : ¬ IsConsistent (insert φ M.formulas) := by
    intro hc
    have heq := M.maximal (insert φ M.formulas) (Set.subset_insert _ _) hc
    exact hnot (heq ▸ Set.mem_insert φ M.formulas)
  unfold IsConsistent at hinc
  push Not at hinc
  rcases hinc with ⟨Γ₁, hΓ₁, hprov₁⟩
  classical
  let Γ₁' : List (L.Formula β) := Γ₁.filter (fun x => decide (x ≠ φ))
  have hΓ₁' : ∀ ψ ∈ Γ₁', ψ ∈ M.formulas := by
    intro ψ hψ
    rcases List.mem_filter.mp hψ with ⟨hmem, hne⟩
    rcases hΓ₁ ψ hmem with rfl | hM
    · simp at hne
    · exact hM
  have hprov₁' : Provable (φ :: Γ₁') [] :=
    hprov₁.weak (fun x hx => by
      by_cases hxp : x = φ
      · subst hxp; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simp [hxp]⟩))
      (List.Subset.refl _)
  have hcut : Provable (Γ₀ ++ Γ₁') [] :=
    cut_provable
      (hprov.weak (List.subset_append_left _ _) (List.Subset.refl _))
      (hprov₁'.weak (cons_sub_cons (List.subset_append_right _ _)) (List.Subset.refl _))
  exact M.consistent (Γ₀ ++ Γ₁') (fun ψ hψ => by
    rcases List.mem_append.mp hψ with h1 | h2
    · exact hΓ₀ ψ h1
    · exact hΓ₁' ψ h2) hcut

private theorem maxConsistent_not_mem_falsum {β : Type*} (M : MaxConsistent L β) :
    (BoundedFormula.falsum : L.Formula β) ∉ M.formulas := by
  intro h
  exact M.consistent [BoundedFormula.falsum] (fun ψ hψ => by
    rcases List.mem_cons.mp hψ with rfl | h'; exact h; cases h')
    ⟨0, .botL List.mem_cons_self⟩

private theorem maxConsistent_mem_or_not_mem {β : Type*} [Infinite β]
    (M : MaxConsistent L β) (φ : L.Formula β) :
    φ ∈ M.formulas ∨ φ.not ∈ M.formulas := by
  by_cases hφ : φ ∈ M.formulas
  · exact Or.inl hφ
  · right
    have hinc : ¬ IsConsistent (insert φ M.formulas) := by
      intro hc
      have heq := M.maximal (insert φ M.formulas) (Set.subset_insert _ _) hc
      exact hφ (heq ▸ Set.mem_insert φ M.formulas)
    unfold IsConsistent at hinc
    push Not at hinc
    rcases hinc with ⟨Γ₁, hΓ₁, hprov₁⟩
    classical
    let Γ₁' : List (L.Formula β) := Γ₁.filter (fun x => decide (x ≠ φ))
    have hΓ₁' : ∀ ψ ∈ Γ₁', ψ ∈ M.formulas := by
      intro ψ hψ
      rcases List.mem_filter.mp hψ with ⟨hmem, hne⟩
      rcases hΓ₁ ψ hmem with rfl | hM
      · simp at hne
      · exact hM
    have hprov₁' : Provable (φ :: Γ₁') [] :=
      hprov₁.weak (fun x hx => by
        by_cases hxp : x = φ
        · subst hxp; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simp [hxp]⟩))
        (List.Subset.refl _)
    rcases hprov₁' with ⟨k, d⟩
    have hnot : Provable Γ₁' [φ.not] :=
      ⟨k + 1, .impR List.mem_cons_self (derivable_weak (List.Subset.refl _) (List.nil_subset _) d)⟩
    exact maxConsistent_deductive_closed M hΓ₁' hnot

private theorem maxConsistent_imp_iff {β : Type*} [Infinite β]
    (M : MaxConsistent L β) (φ ψ : L.Formula β) :
    (φ.imp ψ) ∈ M.formulas ↔ (φ ∈ M.formulas → ψ ∈ M.formulas) := by
  constructor
  · intro himp hφ
    have hmp : Provable [φ.imp ψ, φ] [ψ] := by
      rcases ax_general φ with ⟨k₁, d₁⟩
      rcases ax_general ψ with ⟨k₂, d₂⟩
      refine ⟨max k₁ k₂ + 1, .impL List.mem_cons_self ?_ ?_⟩
      · exact derivable_mono_height (Nat.le_max_left _ _)
          (derivable_weak (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · cases h')
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h'
              · exact List.mem_cons_self
              · cases h') d₁)
      · exact derivable_mono_height (Nat.le_max_right _ _)
          (derivable_weak (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h'
            · exact List.mem_cons_self
            · cases h') (List.Subset.refl _) d₂)
    exact maxConsistent_deductive_closed M
      (fun θ hθ => by
        rcases List.mem_cons.mp hθ with rfl | hθ1
        · exact himp
        · rcases List.mem_cons.mp hθ1 with rfl | hθ2
          · exact hφ
          · cases hθ2) hmp
  · intro himp
    by_cases hφ : φ ∈ M.formulas
    · have hψ : ψ ∈ M.formulas := himp hφ
      rcases ax_general ψ with ⟨k, d⟩
      have hp : Provable [ψ] [φ.imp ψ] :=
        ⟨k + 1, .impR List.mem_cons_self (derivable_weak
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_of_mem _ List.mem_cons_self; cases h')
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_self; cases h') d)⟩
      exact maxConsistent_deductive_closed M
        (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | h'; exact hψ; cases h') hp
    · have hnotφ : φ.not ∈ M.formulas :=
        (maxConsistent_mem_or_not_mem M φ).resolve_left hφ
      rcases ax_general φ with ⟨k, d⟩
      have hp : Provable [φ.not] [φ.imp ψ] :=
        ⟨k + 2, .impR List.mem_cons_self
          (.impL (List.mem_cons_of_mem _ List.mem_cons_self)
            (derivable_weak
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_self; cases h')
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_self; cases h') d)
            (.botL List.mem_cons_self))⟩
      exact maxConsistent_deductive_closed M
        (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | h'; exact hnotφ; cases h') hp

private theorem maxConsistent_all_iff [Infinite α] (a₀ : α)
    (M : MaxConsistent L (HenkinVar L α))
    (hHenkin : ∀ φ : L.BoundedFormula (HenkinVar L α) 1, henkinFormula a₀ φ ∈ M.formulas)
    (φ : L.BoundedFormula (HenkinVar L α) 1) :
    φ.all ∈ M.formulas ↔ ∀ t : L.Term (HenkinVar L α), instTerm φ t ∈ M.formulas := by
  have : Infinite (HenkinVar L α) := Infinite.of_injective origVar origVar_injective
  constructor
  · intro hall t
    rcases ax_general (instTerm φ t) with ⟨k, d⟩
    have hp : Provable [φ.all] [instTerm φ t] :=
      ⟨k + 1, .allL t List.mem_cons_self
        (derivable_weak
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact List.mem_cons_self; cases h')
          (List.Subset.refl _) d)⟩
    exact maxConsistent_deductive_closed M
      (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | h'; exact hall; cases h') hp
  · intro hall
    have hwit : instTerm φ (Term.var (henkinWitness a₀ φ)) ∈ M.formulas :=
      hall (Term.var (henkinWitness a₀ φ))
    exact (maxConsistent_imp_iff M _ _).mp (hHenkin φ) hwit

private def termSetoid {β : Type*} [Infinite β] (M : MaxConsistent L β) :
    Setoid (L.Term β) where
  r t₁ t₂ := Term.equal t₁ t₂ ∈ M.formulas
  iseqv :=
    { refl := fun t =>
        maxConsistent_deductive_closed M (fun _ h => by cases h) (provable_eq_refl t)
      symm := fun {t s} h =>
        maxConsistent_deductive_closed M
          (fun θ hθ => by rcases List.mem_cons.mp hθ with rfl | h'; exact h; cases h')
          (provable_eq_symm t s)
      trans := fun {t s u} h₁ h₂ =>
        maxConsistent_deductive_closed M
          (fun θ hθ => by
            rcases List.mem_cons.mp hθ with rfl | hθ1
            · exact h₁
            · rcases List.mem_cons.mp hθ1 with rfl | hθ2
              · exact h₂
              · cases hθ2)
          (provable_eq_trans t s u) }

/-- **Gödel–Gentzen Cut-Free Completeness Theorem**: for any first-order language
`L : FirstOrder.Language.{u, v}` (of arbitrary cardinality) and any infinite variable type
`α : Type w`, every semantically valid sequent `Γ ⇒ Δ` is cut-free provable in `G3c=`. -/
theorem completeness_cutFree [Infinite α] {Γ Δ : List (L.Formula α)}
    (hvalid : SemanticallyValid.{u, v, w, max u v w} Γ Δ) :
    Provable Γ Δ := by
  classical
  by_contra hnotprov
  have : Nonempty α := Infinite.nonempty α
  let a₀ : α := Classical.arbitrary α
  let β := HenkinVar L α
  have : Infinite β := Infinite.of_injective origVar origVar_injective
  let Γ' : List (L.Formula β) := Γ.map (Formula.relabel origVar)
  let Δ' : List (L.Formula β) := Δ.map (Formula.relabel origVar)
  let T₀ : Set (L.Formula β) :=
    { φ | φ ∈ Γ' } ∪ { ψ | ∃ θ ∈ Δ', ψ = θ.not } ∪ Set.range (henkinFormula a₀)
  -- Step 1: `T₀` is cut-free consistent.
  have hT₀_cons : IsConsistent T₀ := by
    intro Γ₀ hΓ₀ hprov₀
    have hexH : ∀ (l : List (L.Formula β)), (∀ φ ∈ l, φ ∈ T₀) →
        ∃ H : List (L.BoundedFormula β 1),
          l ⊆ H.map (henkinFormula a₀) ++ (Δ'.map BoundedFormula.not ++ Γ') := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], List.nil_subset _⟩
      | cons φ rest ih =>
        intro hl
        rcases ih (fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)) with ⟨H, hH⟩
        rcases hl φ List.mem_cons_self with (h1 | ⟨θ, hθ, rfl⟩) | ⟨ψ, rfl⟩
        · exact ⟨H, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_append_right _ (List.mem_append_right _ h1)
            · exact hH hx'⟩
        · exact ⟨H, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hθ))
            · exact hH hx'⟩
        · exact ⟨ψ :: H, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hH hx')⟩
    rcases hexH Γ₀ hΓ₀ with ⟨H, hHsub⟩
    have hprov1 : Provable (Δ'.map BoundedFormula.not ++ (H.map (henkinFormula a₀) ++ Γ')) [] :=
      hprov₀.weak (fun x hx => by
        rcases List.mem_append.mp (hHsub hx) with h1 | h2
        · exact List.mem_append_right _ (List.mem_append_left _ h1)
        · rcases List.mem_append.mp h2 with h2a | h2b
          · exact List.mem_append_left _ h2a
          · exact List.mem_append_right _ (List.mem_append_right _ h2b))
        (List.Subset.refl _)
    have hprov2 : Provable (H.map (henkinFormula a₀) ++ Γ') Δ' := by
      simpa using provable_not_list_to_right_full hprov1
    have hprov3 : Provable Γ' Δ' := henkin_list_conservative a₀ H hprov2
    let ρ : β → α := fun x => match x with
      | Sum.inl u => u.down
      | Sum.inr _ => a₀
    have hretract : ∀ φ : L.Formula α, (φ.relabel origVar).subst (Term.var ∘ ρ) = φ := by
      intro φ
      rw [formula_relabel_eq_subst, formula_subst_comp]
      have hfn : (fun x : α => ((Term.var (L := L) ∘ origVar) x).subst (Term.var (L := L) ∘ ρ)) =
          Term.var := by
        funext x; rfl
      rw [hfn, formula_subst_id]
    rcases hprov3 with ⟨k, d3⟩
    have d4 := derivable_subst d3 (Term.var ∘ ρ)
    have hΓback : Γ'.map (·.subst (Term.var ∘ ρ)) = Γ := by
      simp only [Γ', List.map_map]
      have : List.map ((fun φ => φ.subst (Term.var ∘ ρ)) ∘ Formula.relabel origVar) Γ =
          List.map id Γ := List.map_congr_left fun φ _ => hretract φ
      simpa using this
    have hΔback : Δ'.map (·.subst (Term.var ∘ ρ)) = Δ := by
      simp only [Δ', List.map_map]
      have : List.map ((fun φ => φ.subst (Term.var ∘ ρ)) ∘ Formula.relabel origVar) Δ =
          List.map id Δ := List.map_congr_left fun φ _ => hretract φ
      simpa using this
    rw [hΓback, hΔback] at d4
    exact hnotprov ⟨k, d4⟩
  -- Step 2: Extend `T₀` to a maximal consistent set `M_set` via Zorn's Lemma.
  rcases exists_maximal_consistent hT₀_cons with ⟨M_set, hT₀M, hMcons, hMmax⟩
  let M : MaxConsistent L β := ⟨M_set, hMcons, hMmax⟩
  have hHenkin : ∀ φ : L.BoundedFormula β 1, henkinFormula a₀ φ ∈ M.formulas :=
    fun φ => hT₀M (Or.inr ⟨φ, rfl⟩)
  -- Step 3: Build the quotient term model `Q : Type (max u v w)` with local `L.Structure Q`.
  let setoidQ : Setoid (L.Term β) := termSetoid M
  let Q : Type (max u v w) := Quotient setoidQ
  have : Nonempty Q := ⟨Quotient.mk setoidQ (Term.var (origVar a₀))⟩
  let strQ : L.Structure Q :=
    { funMap := fun {n} f qs =>
        Quotient.mk setoidQ (Term.func f fun i => Quotient.out (qs i))
      RelMap := fun {n} R qs =>
        R.formula (fun i => Quotient.out (qs i)) ∈ M.formulas }
  have hfun_eq : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term β),
      Structure.funMap f (fun i => Quotient.mk setoidQ (ts i)) =
        Quotient.mk setoidQ (Term.func f ts) := by
    intro n f ts
    change Quotient.mk setoidQ (Term.func f fun i => Quotient.out (Quotient.mk setoidQ (ts i))) =
      Quotient.mk setoidQ (Term.func f ts)
    apply Quotient.sound
    have heq : ∀ i : Fin n, Term.equal (Quotient.out (Quotient.mk setoidQ (ts i))) (ts i) ∈ M.formulas :=
      fun i => Quotient.exact (Quotient.out_eq (Quotient.mk setoidQ (ts i)))
    exact maxConsistent_deductive_closed M
      (fun θ hθ => by
        rcases List.mem_ofFn.mp hθ with ⟨i, rfl⟩
        exact heq i)
      (provable_eq_func f _ ts)
  have hrel_iff : ∀ {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term β),
      Structure.RelMap R (fun i => Quotient.mk setoidQ (ts i)) ↔
        R.formula ts ∈ M.formulas := by
    intro n R ts
    change R.formula (fun i => Quotient.out (Quotient.mk setoidQ (ts i))) ∈ M.formulas ↔
      R.formula ts ∈ M.formulas
    have heq₁ : ∀ i : Fin n, Term.equal (Quotient.out (Quotient.mk setoidQ (ts i))) (ts i) ∈ M.formulas :=
      fun i => Quotient.exact (Quotient.out_eq (Quotient.mk setoidQ (ts i)))
    have heq₂ : ∀ i : Fin n, Term.equal (ts i) (Quotient.out (Quotient.mk setoidQ (ts i))) ∈ M.formulas :=
      fun i => setoidQ.symm (heq₁ i)
    constructor
    · intro hR
      exact maxConsistent_deductive_closed M
        (fun θ hθ => by
          rcases List.mem_cons.mp hθ with rfl | hθ'
          · exact hR
          · rcases List.mem_ofFn.mp hθ' with ⟨i, rfl⟩
            exact heq₁ i)
        (provable_eq_rel R _ ts)
    · intro hR
      exact maxConsistent_deductive_closed M
        (fun θ hθ => by
          rcases List.mem_cons.mp hθ with rfl | hθ'
          · exact hR
          · rcases List.mem_ofFn.mp hθ' with ⟨i, rfl⟩
            exact heq₂ i)
        (provable_eq_rel R ts _)
  -- Step 4: Canonical valuation `v₀` and Term Evaluation Lemma.
  let v₀ : β → Q := fun x => Quotient.mk setoidQ (Term.var x)
  have hterm_val : ∀ t : L.Term β, t.realize v₀ = Quotient.mk setoidQ t := by
    intro t
    induction t with
    | var x => rfl
    | func f ts ih =>
      simp only [Term.realize]
      have hts : (fun i => (ts i).realize v₀) = (fun i => Quotient.mk setoidQ (ts i)) :=
        funext ih
      rw [hts]
      exact hfun_eq f ts
  -- Step 5: Truth Lemma by strong induction on `formulaSize φ`.
  have htruth : ∀ (sz : ℕ) (φ : L.Formula β), formulaSize φ = sz →
      (φ.Realize v₀ ↔ φ ∈ M.formulas) := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | h sz ih =>
      intro φ hsz
      cases φ with
      | falsum =>
        exact ⟨False.elim, fun h => False.elim (maxConsistent_not_mem_falsum M h)⟩
      | equal t₁ t₂ =>
        change t₁.realize (Sum.elim v₀ default) = t₂.realize (Sum.elim v₀ default) ↔ _
        rw [← realize_termOfFin0, ← realize_termOfFin0, hterm_val, hterm_val]
        constructor
        · intro hq
          have heq : Term.equal (termOfFin0 t₁) (termOfFin0 t₂) ∈ M.formulas := Quotient.exact hq
          simpa only [termEqual_termOfFin0] using heq
        · intro hm
          apply Quotient.sound
          change Term.equal (termOfFin0 t₁) (termOfFin0 t₂) ∈ M.formulas
          simpa only [termEqual_termOfFin0] using hm
      | rel R ts =>
        change Structure.RelMap R (fun i => (ts i).realize (Sum.elim v₀ default)) ↔ _
        have hts : (fun i => (ts i).realize (Sum.elim v₀ default)) =
            (fun i => Quotient.mk setoidQ (termOfFin0 (ts i))) := by
          funext i
          rw [← realize_termOfFin0, hterm_val]
        rw [hts, hrel_iff R (fun i => termOfFin0 (ts i)), relFormula_termOfFin0]
      | imp φ₁ φ₂ =>
        have hlt₁ : formulaSize φ₁ < sz := by simp [← hsz]
        have hlt₂ : formulaSize φ₂ < sz := by simp [← hsz]
        rw [Formula.realize_imp, ih _ hlt₁ φ₁ rfl, ih _ hlt₂ φ₂ rfl, maxConsistent_imp_iff]
      | all φ =>
        rw [maxConsistent_all_iff a₀ M hHenkin φ]
        constructor
        · intro hall t
          have hlt : formulaSize (instTerm φ t) < sz := by
            rw [formulaSize_instTerm, ← hsz]
            exact Nat.lt_succ_self _
          rw [← ih _ hlt (instTerm φ t) rfl, realize_instTerm]
          exact hall (t.realize v₀)
        · intro hall q
          rcases Quotient.exists_rep q with ⟨t, rfl⟩
          have hlt : formulaSize (instTerm φ t) < sz := by
            rw [formulaSize_instTerm, ← hsz]
            exact Nat.lt_succ_self _
          have ht := (ih _ hlt (instTerm φ t) rfl).mpr (hall t)
          rw [realize_instTerm, hterm_val] at ht
          exact ht
  -- Step 6: Evaluate `Γ ⇒ Δ` in `Q` at `v := v₀ ∘ origVar` for the contradiction.
  let v : α → Q := v₀ ∘ origVar
  have hΓ_sat : ∀ φ ∈ Γ, φ.Realize v := by
    intro φ hφ
    have hmem : φ.relabel origVar ∈ M.formulas := hT₀M (Or.inl (Or.inl (List.mem_map_of_mem hφ)))
    have hr := (htruth (formulaSize (φ.relabel origVar)) (φ.relabel origVar) rfl).mpr hmem
    simpa [Formula.realize_relabel, v] using hr
  rcases hvalid Q v hΓ_sat with ⟨ψ, hψ, hψv⟩
  have hψ_relabel : (ψ.relabel origVar).Realize v₀ := by
    simpa [Formula.realize_relabel, v] using hψv
  have hψ_mem : ψ.relabel origVar ∈ M.formulas :=
    (htruth (formulaSize (ψ.relabel origVar)) (ψ.relabel origVar) rfl).mp hψ_relabel
  have hψ_not_mem : (ψ.relabel origVar).not ∈ M.formulas :=
    hT₀M (Or.inl (Or.inr ⟨ψ.relabel origVar, List.mem_map_of_mem hψ, rfl⟩))
  have hbot : (BoundedFormula.falsum : L.Formula β) ∈ M.formulas :=
    (maxConsistent_imp_iff M (ψ.relabel origVar) BoundedFormula.falsum).mp hψ_not_mem hψ_mem
  exact maxConsistent_not_mem_falsum M hbot

/-- **Soundness and Completeness of Cut-Free `G3c=`**: a sequent is cut-free provable in `G3c=`
if and only if it is semantically valid in all nonempty `L`-structures of universe `max u v w`. -/
theorem provable_iff_valid [Infinite α] {Γ Δ : List (L.Formula α)} :
    Provable Γ Δ ↔ SemanticallyValid.{u, v, w, max u v w} Γ Δ :=
  ⟨soundness, completeness_cutFree⟩

/-- **Soundness and Completeness of `G3c=` with Cut**: a sequent is provable with cut if and
only if it is semantically valid. -/
theorem provableWithCut_iff_valid [Infinite α] {Γ Δ : List (L.Formula α)} :
    ProvableWithCut Γ Δ ↔ SemanticallyValid.{u, v, w, max u v w} Γ Δ :=
  ⟨soundness_withCut, fun h => (completeness_cutFree h).toWithCut⟩

end HenkinCompleteness

end TruthMines.Core.Logic.GentzenCutElimination
