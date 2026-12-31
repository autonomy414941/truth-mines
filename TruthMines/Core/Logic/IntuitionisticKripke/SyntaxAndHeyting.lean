/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Order.UpperLowerSetTopology

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.IntuitionisticKripke

universe u v

/-!
# Propositional Intuitionistic Logic: Syntax, Hilbert Calculus, Heyting & Topological Completeness

This module establishes the foundations of propositional intuitionistic logic (`IPC`):
* Propositional intuitionistic formula syntax (`IPCFormula`) with primitive `atom`, `bot`,
  `and`, `or`, `imp` and derived `neg`, `top`, `iff`.
* Standard Hilbert-style axiomatization (`IPCProvable` and `IPCDeduces`), Deduction Theorem
  (`deduction_theorem`), and finitary compactness (`ipcDeduces_exists_list`).
* Algebraic semantics in arbitrary Mathlib `HeytingAlgebra`s (`evalHeyting`), strong soundness,
  the Lindenbaum–Tarski quotient Heyting algebra (`LindenbaumAlg`), and strong/weak Heyting
  completeness (`heyting_strong_completeness`, `ipcProvable_iff_validHeyting`).
* The Prime Filter Representation Theorem for Heyting algebras (`primeFilterEmbedding`,
  `primeFilterEmbedding_injective`) into the Alexandroff / upper-set topology
  `TopologicalSpace.Opens (Topology.WithUpperSet (PrimeFilter H))`.
* Topological semantics (`evalOpens`) and strong/weak Topological Soundness and Completeness
  (`topological_strong_completeness`, `ipcProvable_iff_validTop`).

Standard references:
* A. Chagrov and M. Zakharyaschev, *Modal Logic* (Oxford University Press, 1997), Ch. 2 & Ch. 7.
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, Vol. I (North-Holland, 1988),
  Ch. 2.
* H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics* (PWN, 1963), Ch. IV & Ch. IX.
-/

/-! ## 1. Intuitionistic Formula Syntax -/

/-- Propositional intuitionistic formulas over an arbitrary type `α` of propositional atoms. -/
inductive IPCFormula (α : Type u) : Type u
  | atom : α → IPCFormula α
  | bot : IPCFormula α
  | and : IPCFormula α → IPCFormula α → IPCFormula α
  | or : IPCFormula α → IPCFormula α → IPCFormula α
  | imp : IPCFormula α → IPCFormula α → IPCFormula α
  deriving DecidableEq

namespace IPCFormula

variable {α : Type u} {β : Type v}

/-- Negation `¬φ`, defined as `φ → ⊥`. -/
def neg (φ : IPCFormula α) : IPCFormula α := φ.imp .bot

/-- Truth constant `⊤`, defined as `⊥ → ⊥`. -/
def top : IPCFormula α := IPCFormula.bot.neg

/-- Biconditional `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : IPCFormula α) : IPCFormula α := (φ.imp ψ).and (ψ.imp φ)

/-- Uniform substitution of formulas for propositional atoms. -/
def subst (σ : α → IPCFormula β) : IPCFormula α → IPCFormula β
  | .atom a => σ a
  | .bot => .bot
  | .and φ ψ => (φ.subst σ).and (ψ.subst σ)
  | .or φ ψ => (φ.subst σ).or (ψ.subst σ)
  | .imp φ ψ => (φ.subst σ).imp (ψ.subst σ)

end IPCFormula

/-! ## 2. Hilbert-Style Proof System and Deduction Theorem -/

/-- Hilbert-style provability `⊢_IPC φ` in propositional intuitionistic logic. -/
inductive IPCProvable {α : Type u} : IPCFormula α → Prop
  | k (φ ψ : IPCFormula α) : IPCProvable (φ.imp (ψ.imp φ))
  | s (φ ψ χ : IPCFormula α) :
      IPCProvable ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | and_intro (φ ψ : IPCFormula α) : IPCProvable (φ.imp (ψ.imp (φ.and ψ)))
  | and_left (φ ψ : IPCFormula α) : IPCProvable ((φ.and ψ).imp φ)
  | and_right (φ ψ : IPCFormula α) : IPCProvable ((φ.and ψ).imp ψ)
  | or_left (φ ψ : IPCFormula α) : IPCProvable (φ.imp (φ.or ψ))
  | or_right (φ ψ : IPCFormula α) : IPCProvable (ψ.imp (φ.or ψ))
  | or_elim (φ ψ χ : IPCFormula α) :
      IPCProvable ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  | efq (φ : IPCFormula α) : IPCProvable (IPCFormula.bot.imp φ)
  | mp {φ ψ : IPCFormula α} : IPCProvable (φ.imp ψ) → IPCProvable φ → IPCProvable ψ

/-- Provability from a set of assumptions `Γ ⊢_IPC φ`. -/
inductive IPCDeduces {α : Type u} (Γ : Set (IPCFormula α)) : IPCFormula α → Prop
  | hyp {φ : IPCFormula α} : φ ∈ Γ → IPCDeduces Γ φ
  | thm {φ : IPCFormula α} : IPCProvable φ → IPCDeduces Γ φ
  | mp {φ ψ : IPCFormula α} : IPCDeduces Γ (φ.imp ψ) → IPCDeduces Γ φ → IPCDeduces Γ ψ

section HilbertBasics

variable {α : Type u} {Γ Δ : Set (IPCFormula α)} {φ ψ χ : IPCFormula α}

theorem ipcProvable_self (φ : IPCFormula α) : IPCProvable (φ.imp φ) :=
  .mp (.mp (.s φ (φ.imp φ) φ) (.k φ (φ.imp φ))) (.k φ φ)

theorem ipcProvable_top : IPCProvable (IPCFormula.top (α := α)) :=
  ipcProvable_self .bot

theorem ipcDeduces_mono (hsub : Γ ⊆ Δ) (h : IPCDeduces Γ φ) : IPCDeduces Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | thm hthm => exact .thm hthm
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem ipcDeduces_empty_iff : IPCDeduces (∅ : Set (IPCFormula α)) φ ↔ IPCProvable φ := by
  constructor
  · intro h
    induction h with
    | hyp hmem => exact False.elim hmem
    | thm hthm => exact hthm
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  · exact IPCDeduces.thm

theorem ipcDeduces_cut (h : IPCDeduces Γ φ) (hΓ : ∀ ψ ∈ Γ, IPCDeduces Δ ψ) :
    IPCDeduces Δ φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | thm hthm => exact .thm hthm
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- The Deduction Theorem for propositional intuitionistic logic:
`Γ, φ ⊢_IPC ψ ↔ Γ ⊢_IPC (φ → ψ)`. -/
theorem deduction_theorem :
    IPCDeduces (insert φ Γ) ψ ↔ IPCDeduces Γ (φ.imp ψ) := by
  constructor
  · intro h
    induction h with
    | hyp hmem =>
      rcases hmem with rfl | hΓ
      · exact .thm (ipcProvable_self _)
      · exact .mp (.thm (.k _ _)) (.hyp hΓ)
    | thm hthm =>
      exact .mp (.thm (.k _ _)) (.thm hthm)
    | mp _ _ ih1 ih2 =>
      exact .mp (.mp (.thm (.s _ _ _)) ih1) ih2
  · intro h
    exact .mp (ipcDeduces_mono (Set.subset_insert φ Γ) h) (.hyp (Set.mem_insert φ Γ))

/-- Finitary compactness of `IPCDeduces`: every derivation uses only finitely many premises. -/
theorem ipcDeduces_exists_list (h : IPCDeduces Γ φ) :
    ∃ l : List (IPCFormula α), (∀ ψ ∈ l, ψ ∈ Γ) ∧ IPCDeduces {ψ | ψ ∈ l} φ := by
  induction h with
  | @hyp ψ hmem =>
    refine ⟨[ψ], ?_, .hyp (by simp)⟩
    intro χ hχ
    exact (List.mem_singleton.1 hχ) ▸ hmem
  | @thm ψ hthm =>
    exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), .thm hthm⟩
  | mp _ _ ih1 ih2 =>
    rcases ih1 with ⟨l₁, hl₁, hd₁⟩
    rcases ih2 with ⟨l₂, hl₂, hd₂⟩
    refine ⟨l₁ ++ l₂, ?_,
      .mp (ipcDeduces_mono (fun χ hχ => List.mem_append_left l₂ hχ) hd₁)
          (ipcDeduces_mono (fun χ hχ => List.mem_append_right l₁ hχ) hd₂)⟩
    intro χ hχ
    rcases List.mem_append.1 hχ with h1 | h2
    · exact hl₁ χ h1
    · exact hl₂ χ h2

theorem ipcProvable_imp_trans (h1 : IPCProvable (φ.imp ψ)) (h2 : IPCProvable (ψ.imp χ)) :
    IPCProvable (φ.imp χ) := by
  rw [← ipcDeduces_empty_iff, ← deduction_theorem]
  exact .mp (.thm h2) (.mp (.thm h1) (.hyp (Set.mem_insert φ ∅)))

theorem ipcDeduces_imp_trans (h1 : IPCDeduces Γ (φ.imp ψ)) (h2 : IPCDeduces Γ (ψ.imp χ)) :
    IPCDeduces Γ (φ.imp χ) := by
  rw [← deduction_theorem]
  have h1' := ipcDeduces_mono (Set.subset_insert φ Γ) h1
  have h2' := ipcDeduces_mono (Set.subset_insert φ Γ) h2
  exact .mp h2' (.mp h1' (.hyp (Set.mem_insert φ Γ)))

theorem ipcDeduces_and_intro (h1 : IPCDeduces Γ φ) (h2 : IPCDeduces Γ ψ) :
    IPCDeduces Γ (φ.and ψ) :=
  .mp (.mp (.thm (.and_intro φ ψ)) h1) h2

theorem ipcDeduces_and_left (h : IPCDeduces Γ (φ.and ψ)) : IPCDeduces Γ φ :=
  .mp (.thm (.and_left φ ψ)) h

theorem ipcDeduces_and_right (h : IPCDeduces Γ (φ.and ψ)) : IPCDeduces Γ ψ :=
  .mp (.thm (.and_right φ ψ)) h

theorem ipcDeduces_or_left (h : IPCDeduces Γ φ) : IPCDeduces Γ (φ.or ψ) :=
  .mp (.thm (.or_left φ ψ)) h

theorem ipcDeduces_or_right (h : IPCDeduces Γ ψ) : IPCDeduces Γ (φ.or ψ) :=
  .mp (.thm (.or_right φ ψ)) h

theorem ipcDeduces_or_elim (h1 : IPCDeduces Γ (φ.imp χ)) (h2 : IPCDeduces Γ (ψ.imp χ))
    (h3 : IPCDeduces Γ (φ.or ψ)) : IPCDeduces Γ χ :=
  .mp (.mp (.mp (.thm (.or_elim φ ψ χ)) h1) h2) h3

theorem ipcDeduces_efq (h : IPCDeduces Γ .bot) : IPCDeduces Γ φ :=
  .mp (.thm (.efq φ)) h

/-- Double negation introduction: `⊢_IPC φ → ¬¬φ`. -/
theorem ipcProvable_dni (φ : IPCFormula α) : IPCProvable (φ.imp φ.neg.neg) := by
  rw [← ipcDeduces_empty_iff, ← deduction_theorem]
  change IPCDeduces (insert φ ∅) (φ.neg.imp .bot)
  rw [← deduction_theorem]
  exact .mp (.hyp (φ := φ.imp .bot) (by simp [IPCFormula.neg])) (.hyp (φ := φ) (by simp))

/-- Triple negation elimination: `⊢_IPC ¬¬¬φ → ¬φ`. -/
theorem ipcProvable_tni (φ : IPCFormula α) : IPCProvable (φ.neg.neg.neg.imp φ.neg) := by
  rw [← ipcDeduces_empty_iff, ← deduction_theorem]
  change IPCDeduces (insert φ.neg.neg.neg ∅) (φ.imp .bot)
  rw [← deduction_theorem]
  have h1 : IPCDeduces (insert φ (insert φ.neg.neg.neg ∅)) φ.neg.neg :=
    .mp (.thm (ipcProvable_dni φ)) (.hyp (by simp))
  have h2 : IPCDeduces (insert φ (insert φ.neg.neg.neg ∅)) (φ.neg.neg.imp .bot) :=
    .hyp (by simp [IPCFormula.neg])
  exact .mp h2 h1

/-- Contraposition in IPC: `⊢_IPC (φ → ψ) → (¬ψ → ¬φ)`. -/
theorem ipcProvable_contrapose (φ ψ : IPCFormula α) :
    IPCProvable ((φ.imp ψ).imp (ψ.neg.imp φ.neg)) := by
  rw [← ipcDeduces_empty_iff, ← deduction_theorem, ← deduction_theorem]
  change IPCDeduces (insert ψ.neg (insert (φ.imp ψ) ∅)) (φ.imp .bot)
  rw [← deduction_theorem]
  have hnotψ : IPCDeduces (insert φ (insert ψ.neg (insert (φ.imp ψ) ∅))) (ψ.imp .bot) :=
    .hyp (by simp [IPCFormula.neg])
  exact .mp hnotψ (.mp (.hyp (φ := φ.imp ψ) (by simp)) (.hyp (φ := φ) (by simp)))

/-- Double-negated modus ponens in IPC: `⊢_IPC ¬¬(φ → ψ) → (¬¬φ → ¬¬ψ)`. -/
theorem ipcProvable_dne_mp (φ ψ : IPCFormula α) :
    IPCProvable ((φ.imp ψ).neg.neg.imp (φ.neg.neg.imp ψ.neg.neg)) := by
  rw [← ipcDeduces_empty_iff, ← deduction_theorem, ← deduction_theorem]
  change IPCDeduces (insert φ.neg.neg (insert (φ.imp ψ).neg.neg ∅)) (ψ.neg.imp .bot)
  rw [← deduction_theorem]
  let Γ0 : Set (IPCFormula α) := insert ψ.neg (insert φ.neg.neg (insert (φ.imp ψ).neg.neg ∅))
  have hnotimp : IPCDeduces Γ0 (φ.imp ψ).neg := by
    change IPCDeduces Γ0 ((φ.imp ψ).imp .bot)
    rw [← deduction_theorem]
    have hnotphi : IPCDeduces (insert (φ.imp ψ) Γ0) φ.neg := by
      change IPCDeduces (insert (φ.imp ψ) Γ0) (φ.imp .bot)
      rw [← deduction_theorem]
      have hψneg : IPCDeduces (insert φ (insert (φ.imp ψ) Γ0)) (ψ.imp .bot) :=
        .hyp (by simp [Γ0, IPCFormula.neg])
      exact .mp hψneg (.mp (.hyp (φ := φ.imp ψ) (by simp)) (.hyp (φ := φ) (by simp)))
    have hφnn : IPCDeduces (insert (φ.imp ψ) Γ0) (φ.neg.imp .bot) :=
      .hyp (by simp [Γ0, IPCFormula.neg])
    exact .mp hφnn hnotphi
  have hnnimp : IPCDeduces Γ0 ((φ.imp ψ).neg.imp .bot) :=
    .hyp (by simp [Γ0, IPCFormula.neg])
  exact .mp hnnimp hnotimp

/-- `⊢_IPC ¬¬(¬¬φ → φ)`: double negation of DNE is intuitionistically provable. -/
theorem ipcProvable_dne_dne (φ : IPCFormula α) :
    IPCProvable ((φ.neg.neg.imp φ).neg.neg) := by
  rw [← ipcDeduces_empty_iff]
  change IPCDeduces ∅ ((φ.neg.neg.imp φ).neg.imp .bot)
  rw [← deduction_theorem]
  let Γ0 : Set (IPCFormula α) := insert (φ.neg.neg.imp φ).neg ∅
  have hnotphi : IPCDeduces Γ0 φ.neg := by
    change IPCDeduces Γ0 (φ.imp .bot)
    rw [← deduction_theorem]
    have himp : IPCDeduces (insert φ Γ0) (φ.neg.neg.imp φ) := by
      rw [← deduction_theorem]
      exact .hyp (by simp)
    have hneg : IPCDeduces (insert φ Γ0) ((φ.neg.neg.imp φ).imp .bot) :=
      .hyp (by simp [Γ0, IPCFormula.neg])
    exact .mp hneg himp
  have himp : IPCDeduces Γ0 (φ.neg.neg.imp φ) := by
    rw [← deduction_theorem]
    have hφnn : IPCDeduces (insert φ.neg.neg Γ0) (φ.neg.imp .bot) :=
      .hyp (by simp [IPCFormula.neg])
    have hbot : IPCDeduces (insert φ.neg.neg Γ0) .bot :=
      .mp hφnn (ipcDeduces_mono (Set.subset_insert φ.neg.neg Γ0) hnotphi)
    exact ipcDeduces_efq hbot
  have hneg : IPCDeduces Γ0 ((φ.neg.neg.imp φ).imp .bot) :=
    .hyp (by simp [Γ0, IPCFormula.neg])
  exact .mp hneg himp

end HilbertBasics

/-! ## 3. Heyting Algebra Semantics and Soundness -/

/-- Algebraic evaluation of an intuitionistic formula in a Heyting algebra `H`. -/
def evalHeyting {α : Type u} {H : Type v} [HeytingAlgebra H] (v : α → H) : IPCFormula α → H
  | .atom a => v a
  | .bot => ⊥
  | .and φ ψ => evalHeyting v φ ⊓ evalHeyting v ψ
  | .or φ ψ => evalHeyting v φ ⊔ evalHeyting v ψ
  | .imp φ ψ => evalHeyting v φ ⇨ evalHeyting v ψ

section HeytingSemantics

variable {α : Type u} {H : Type v} [HeytingAlgebra H]

@[simp] theorem evalHeyting_atom (v : α → H) (a : α) : evalHeyting v (.atom a) = v a := rfl
@[simp] theorem evalHeyting_bot (v : α → H) : evalHeyting v .bot = ⊥ := rfl
@[simp] theorem evalHeyting_and (v : α → H) (φ ψ : IPCFormula α) :
    evalHeyting v (φ.and ψ) = evalHeyting v φ ⊓ evalHeyting v ψ := rfl
@[simp] theorem evalHeyting_or (v : α → H) (φ ψ : IPCFormula α) :
    evalHeyting v (φ.or ψ) = evalHeyting v φ ⊔ evalHeyting v ψ := rfl
@[simp] theorem evalHeyting_imp (v : α → H) (φ ψ : IPCFormula α) :
    evalHeyting v (φ.imp ψ) = evalHeyting v φ ⇨ evalHeyting v ψ := rfl

@[simp] theorem evalHeyting_neg (v : α → H) (φ : IPCFormula α) :
    evalHeyting v φ.neg = (evalHeyting v φ)ᶜ :=
  HeytingAlgebra.himp_bot (evalHeyting v φ)

@[simp] theorem evalHeyting_top (v : α → H) :
    evalHeyting v (.top : IPCFormula α) = ⊤ := by
  simp [IPCFormula.top]

theorem map_evalHeyting {H₁ : Type*} {H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (f : HeytingHom H₁ H₂) (v : α → H₁) (φ : IPCFormula α) :
    f (evalHeyting v φ) = evalHeyting (fun a => f (v a)) φ := by
  induction φ with
  | atom a => rfl
  | bot => exact map_bot f
  | and φ ψ ihφ ihψ => simp only [evalHeyting_and, map_inf, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [evalHeyting_or, map_sup, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp only [evalHeyting_imp, map_himp, ihφ, ihψ]

/-- Heyting algebra soundness for `IPCProvable`. -/
theorem heyting_soundness {φ : IPCFormula α} (h : IPCProvable φ) (v : α → H) :
    evalHeyting v φ = ⊤ := by
  induction h with
  | k φ ψ =>
    simp only [evalHeyting_imp, himp_eq_top_iff]
    exact le_himp
  | s φ ψ χ =>
    simp only [evalHeyting_imp, himp_eq_top_iff, le_himp_iff]
    calc
      (evalHeyting v φ ⇨ evalHeyting v ψ ⇨ evalHeyting v χ) ⊓
          (evalHeyting v φ ⇨ evalHeyting v ψ) ⊓ evalHeyting v φ
          ≤ (evalHeyting v φ ⇨ evalHeyting v ψ ⇨ evalHeyting v χ) ⊓ evalHeyting v φ ⊓
              ((evalHeyting v φ ⇨ evalHeyting v ψ) ⊓ evalHeyting v φ) := by
        refine le_inf (inf_le_inf_right _ inf_le_left) (inf_le_inf_right _ inf_le_right)
      _ ≤ (evalHeyting v ψ ⇨ evalHeyting v χ) ⊓ evalHeyting v ψ :=
        inf_le_inf himp_inf_le himp_inf_le
      _ ≤ evalHeyting v χ := himp_inf_le
  | and_intro φ ψ =>
    simp only [evalHeyting_imp, evalHeyting_and, himp_eq_top_iff, le_himp_iff]
    exact le_rfl
  | and_left φ ψ =>
    simp only [evalHeyting_imp, evalHeyting_and, himp_eq_top_iff]
    exact inf_le_left
  | and_right φ ψ =>
    simp only [evalHeyting_imp, evalHeyting_and, himp_eq_top_iff]
    exact inf_le_right
  | or_left φ ψ =>
    simp only [evalHeyting_imp, evalHeyting_or, himp_eq_top_iff]
    exact le_sup_left
  | or_right φ ψ =>
    simp only [evalHeyting_imp, evalHeyting_or, himp_eq_top_iff]
    exact le_sup_right
  | or_elim φ ψ χ =>
    simp only [evalHeyting_imp, evalHeyting_or, himp_eq_top_iff, le_himp_iff, inf_sup_left]
    refine sup_le ?_ ?_
    · exact le_trans (inf_le_inf_right _ inf_le_left) himp_inf_le
    · exact le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
  | efq φ =>
    simp only [evalHeyting_imp, evalHeyting_bot, himp_eq_top_iff]
    exact bot_le
  | mp _ _ ih1 ih2 =>
    rw [evalHeyting_imp, himp_eq_top_iff, ih2, top_le_iff] at ih1
    exact ih1

/-- Strong Heyting algebra soundness for `IPCDeduces`. -/
theorem heyting_strong_soundness {Γ : Set (IPCFormula α)} {φ : IPCFormula α}
    (h : IPCDeduces Γ φ) (v : α → H) {a : H} (hΓ : ∀ ψ ∈ Γ, a ≤ evalHeyting v ψ) :
    a ≤ evalHeyting v φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | thm hthm =>
    rw [heyting_soundness hthm v]
    exact le_top
  | mp _ _ ih1 ih2 =>
    have hle : a ⊓ evalHeyting v _ ≤ evalHeyting v _ := le_himp_iff.1 ih1
    exact le_trans (le_inf le_rfl ih2) hle

theorem heyting_strong_soundness_top {Γ : Set (IPCFormula α)} {φ : IPCFormula α}
    (h : IPCDeduces Γ φ) (v : α → H) (hΓ : ∀ ψ ∈ Γ, evalHeyting v ψ = ⊤) :
    evalHeyting v φ = ⊤ :=
  top_le_iff.1 (heyting_strong_soundness h v fun ψ hψ => by rw [hΓ ψ hψ])

end HeytingSemantics

/-! ## 4. Lindenbaum–Tarski Algebra and Heyting Completeness -/

section LindenbaumTarski

variable {α : Type u} (Γ : Set (IPCFormula α))

/-- Provable equivalence relation modulo `Γ`: `φ ≈_Γ ψ` iff `Γ ⊢ φ → ψ` and `Γ ⊢ ψ → φ`. -/
def lindenbaumSetoid : Setoid (IPCFormula α) where
  r φ ψ := IPCDeduces Γ (φ.imp ψ) ∧ IPCDeduces Γ (ψ.imp φ)
  iseqv :=
    { refl := fun φ => ⟨.thm (ipcProvable_self φ), .thm (ipcProvable_self φ)⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 =>
        ⟨ipcDeduces_imp_trans h1.1 h2.1, ipcDeduces_imp_trans h2.2 h1.2⟩ }

/-- The Lindenbaum–Tarski quotient algebra of `IPC` over a set of assumptions `Γ`. -/
@[ext]
structure LindenbaumAlg : Type u where
  val : Quotient (lindenbaumSetoid Γ)

/-- Canonical projection from formulas into `LindenbaumAlg Γ`. -/
def lindenbaumMk (φ : IPCFormula α) : LindenbaumAlg Γ :=
  ⟨Quotient.mk (lindenbaumSetoid Γ) φ⟩

theorem lindenbaumMk_eq_iff {φ ψ : IPCFormula α} :
    lindenbaumMk Γ φ = lindenbaumMk Γ ψ ↔
      IPCDeduces Γ (φ.imp ψ) ∧ IPCDeduces Γ (ψ.imp φ) := by
  constructor
  · intro h
    exact Quotient.exact (congrArg LindenbaumAlg.val h)
  · intro h
    exact LindenbaumAlg.ext (Quotient.sound h)

/-- Preorder relation lifted to `LindenbaumAlg Γ`: `[φ] ≤ [ψ] ↔ Γ ⊢ φ → ψ`. -/
def lindenbaumLE : LindenbaumAlg Γ → LindenbaumAlg Γ → Prop :=
  fun x y =>
    @Quotient.lift₂ _ _ _ (lindenbaumSetoid Γ) (lindenbaumSetoid Γ)
      (fun φ ψ => IPCDeduces Γ (φ.imp ψ))
      (fun _ _ _ _ h1 h2 => propext
        ⟨fun h => ipcDeduces_imp_trans h1.2 (ipcDeduces_imp_trans h h2.1),
         fun h => ipcDeduces_imp_trans h1.1 (ipcDeduces_imp_trans h h2.2)⟩)
      x.val y.val

def lindenbaumInf : LindenbaumAlg Γ → LindenbaumAlg Γ → LindenbaumAlg Γ :=
  fun x y =>
    ⟨@Quotient.lift₂ _ _ _ (lindenbaumSetoid Γ) (lindenbaumSetoid Γ)
      (fun φ ψ => Quotient.mk (lindenbaumSetoid Γ) (φ.and ψ))
      (fun φ₁ ψ₁ φ₂ ψ₂ h1 h2 => Quotient.sound
        ⟨by
          rw [← deduction_theorem]
          have ha := ipcDeduces_and_left (.hyp (Set.mem_insert (φ₁.and ψ₁) Γ))
          have hb := ipcDeduces_and_right (.hyp (Set.mem_insert (φ₁.and ψ₁) Γ))
          exact ipcDeduces_and_intro
            (.mp (ipcDeduces_mono (Set.subset_insert (φ₁.and ψ₁) Γ) h1.1) ha)
            (.mp (ipcDeduces_mono (Set.subset_insert (φ₁.and ψ₁) Γ) h2.1) hb),
         by
          rw [← deduction_theorem]
          have ha := ipcDeduces_and_left (.hyp (Set.mem_insert (φ₂.and ψ₂) Γ))
          have hb := ipcDeduces_and_right (.hyp (Set.mem_insert (φ₂.and ψ₂) Γ))
          exact ipcDeduces_and_intro
            (.mp (ipcDeduces_mono (Set.subset_insert (φ₂.and ψ₂) Γ) h1.2) ha)
            (.mp (ipcDeduces_mono (Set.subset_insert (φ₂.and ψ₂) Γ) h2.2) hb)⟩)
      x.val y.val⟩

def lindenbaumSup : LindenbaumAlg Γ → LindenbaumAlg Γ → LindenbaumAlg Γ :=
  fun x y =>
    ⟨@Quotient.lift₂ _ _ _ (lindenbaumSetoid Γ) (lindenbaumSetoid Γ)
      (fun φ ψ => Quotient.mk (lindenbaumSetoid Γ) (φ.or ψ))
      (fun φ₁ ψ₁ φ₂ ψ₂ h1 h2 => Quotient.sound
        ⟨by
          rw [← deduction_theorem]
          exact ipcDeduces_or_elim
            (ipcDeduces_imp_trans (ipcDeduces_mono (Set.subset_insert (φ₁.or ψ₁) Γ) h1.1)
              (.thm (.or_left φ₂ ψ₂)))
            (ipcDeduces_imp_trans (ipcDeduces_mono (Set.subset_insert (φ₁.or ψ₁) Γ) h2.1)
              (.thm (.or_right φ₂ ψ₂)))
            (.hyp (Set.mem_insert (φ₁.or ψ₁) Γ)),
         by
          rw [← deduction_theorem]
          exact ipcDeduces_or_elim
            (ipcDeduces_imp_trans (ipcDeduces_mono (Set.subset_insert (φ₂.or ψ₂) Γ) h1.2)
              (.thm (.or_left φ₁ ψ₁)))
            (ipcDeduces_imp_trans (ipcDeduces_mono (Set.subset_insert (φ₂.or ψ₂) Γ) h2.2)
              (.thm (.or_right φ₁ ψ₁)))
            (.hyp (Set.mem_insert (φ₂.or ψ₂) Γ))⟩)
      x.val y.val⟩

def lindenbaumHImp : LindenbaumAlg Γ → LindenbaumAlg Γ → LindenbaumAlg Γ :=
  fun x y =>
    ⟨@Quotient.lift₂ _ _ _ (lindenbaumSetoid Γ) (lindenbaumSetoid Γ)
      (fun φ ψ => Quotient.mk (lindenbaumSetoid Γ) (φ.imp ψ))
      (fun φ₁ ψ₁ φ₂ ψ₂ h1 h2 => Quotient.sound
        ⟨by
          rw [← deduction_theorem, ← deduction_theorem]
          have hsub : Γ ⊆ insert φ₂ (insert (φ₁.imp ψ₁) Γ) :=
            Set.Subset.trans (Set.subset_insert (φ₁.imp ψ₁) Γ) (Set.subset_insert φ₂ _)
          have h1' := ipcDeduces_mono hsub h1.2
          have h2' := ipcDeduces_mono hsub h2.1
          exact .mp h2' (.mp (.hyp (by simp)) (.mp h1' (.hyp (by simp)))),
         by
          rw [← deduction_theorem, ← deduction_theorem]
          have hsub : Γ ⊆ insert φ₁ (insert (φ₂.imp ψ₂) Γ) :=
            Set.Subset.trans (Set.subset_insert (φ₂.imp ψ₂) Γ) (Set.subset_insert φ₁ _)
          have h1' := ipcDeduces_mono hsub h1.1
          have h2' := ipcDeduces_mono hsub h2.2
          exact .mp h2' (.mp (.hyp (by simp)) (.mp h1' (.hyp (by simp))))⟩)
      x.val y.val⟩

instance instHeytingAlgebraLindenbaumAlg : HeytingAlgebra (LindenbaumAlg Γ) where
  le := lindenbaumLE Γ
  le_refl x := by
    rcases x with ⟨q⟩
    induction q using Quotient.ind with
    | _ φ => exact .thm (ipcProvable_self φ)
  le_trans x y z hxy hyz := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩; rcases z with ⟨qz⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ =>
        induction qz using Quotient.ind with
        | _ χ => exact ipcDeduces_imp_trans hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ => exact LindenbaumAlg.ext (Quotient.sound ⟨hxy, hyx⟩)
  inf := lindenbaumInf Γ
  inf_le_left x y := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ => exact .thm (.and_left φ ψ)
  inf_le_right x y := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ => exact .thm (.and_right φ ψ)
  le_inf x y z hxy hxz := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩; rcases z with ⟨qz⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ =>
        induction qz using Quotient.ind with
        | _ χ =>
          change IPCDeduces Γ (φ.imp (ψ.and χ))
          rw [← deduction_theorem]
          exact ipcDeduces_and_intro
            (.mp (ipcDeduces_mono (Set.subset_insert φ Γ) hxy) (.hyp (Set.mem_insert φ Γ)))
            (.mp (ipcDeduces_mono (Set.subset_insert φ Γ) hxz) (.hyp (Set.mem_insert φ Γ)))
  sup := lindenbaumSup Γ
  le_sup_left x y := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ => exact .thm (.or_left φ ψ)
  le_sup_right x y := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ => exact .thm (.or_right φ ψ)
  sup_le x y z hxz hyz := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩; rcases z with ⟨qz⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ =>
        induction qz using Quotient.ind with
        | _ χ =>
          change IPCDeduces Γ ((φ.or ψ).imp χ)
          rw [← deduction_theorem]
          exact ipcDeduces_or_elim
            (ipcDeduces_mono (Set.subset_insert (φ.or ψ) Γ) hxz)
            (ipcDeduces_mono (Set.subset_insert (φ.or ψ) Γ) hyz)
            (.hyp (Set.mem_insert (φ.or ψ) Γ))
  top := lindenbaumMk Γ .top
  le_top x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ φ => exact .mp (.thm (.k .top φ)) (.thm ipcProvable_top)
  bot := lindenbaumMk Γ .bot
  bot_le x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ φ => exact .thm (.efq φ)
  himp := lindenbaumHImp Γ
  le_himp_iff x y z := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩; rcases z with ⟨qz⟩
    induction qx using Quotient.ind with
    | _ φ =>
      induction qy using Quotient.ind with
      | _ ψ =>
        induction qz using Quotient.ind with
        | _ χ =>
          change IPCDeduces Γ (φ.imp (ψ.imp χ)) ↔ IPCDeduces Γ ((φ.and ψ).imp χ)
          constructor
          · intro h
            rw [← deduction_theorem]
            have h' := ipcDeduces_mono (Set.subset_insert (φ.and ψ) Γ) h
            exact .mp (.mp h' (ipcDeduces_and_left (.hyp (Set.mem_insert (φ.and ψ) Γ))))
              (ipcDeduces_and_right (.hyp (Set.mem_insert (φ.and ψ) Γ)))
          · intro h
            rw [← deduction_theorem, ← deduction_theorem]
            have hsub : Γ ⊆ insert ψ (insert φ Γ) :=
              Set.Subset.trans (Set.subset_insert φ Γ) (Set.subset_insert ψ _)
            have h' := ipcDeduces_mono hsub h
            exact .mp h' (ipcDeduces_and_intro (.hyp (by simp)) (.hyp (by simp)))
  compl x := lindenbaumHImp Γ x (lindenbaumMk Γ .bot)
  himp_bot _ := rfl

/-- Canonical valuation of atoms in `LindenbaumAlg Γ`. -/
def lindenbaumVal (a : α) : LindenbaumAlg Γ := lindenbaumMk Γ (.atom a)

theorem evalHeyting_lindenbaumVal (φ : IPCFormula α) :
    evalHeyting (lindenbaumVal Γ) φ = lindenbaumMk Γ φ := by
  induction φ with
  | atom a => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ =>
    simp only [evalHeyting_and, ihφ, ihψ]
    rfl
  | or φ ψ ihφ ihψ =>
    simp only [evalHeyting_or, ihφ, ihψ]
    rfl
  | imp φ ψ ihφ ihψ =>
    simp only [evalHeyting_imp, ihφ, ihψ]
    rfl

theorem lindenbaumMk_eq_top_iff (φ : IPCFormula α) :
    lindenbaumMk Γ φ = ⊤ ↔ IPCDeduces Γ φ := by
  rw [← top_le_iff]
  change IPCDeduces Γ (IPCFormula.top.imp φ) ↔ IPCDeduces Γ φ
  constructor
  · intro h
    exact .mp h (.thm ipcProvable_top)
  · intro h
    exact .mp (.thm (.k φ .top)) h

/-- **Strong Heyting Algebra Completeness**: if `φ` evaluates to `⊤` whenever every formula in
`Γ` evaluates to `⊤` in every Heyting algebra in `Type u`, then `Γ ⊢_IPC φ`. -/
theorem heyting_strong_completeness {Γ : Set (IPCFormula α)} {φ : IPCFormula α}
    (h : ∀ (H : Type u) [HeytingAlgebra H] (v : α → H),
      (∀ ψ ∈ Γ, evalHeyting v ψ = ⊤) → evalHeyting v φ = ⊤) :
    IPCDeduces Γ φ := by
  have hval := h (LindenbaumAlg Γ) (lindenbaumVal Γ) (fun ψ hψ => by
    rw [evalHeyting_lindenbaumVal, lindenbaumMk_eq_top_iff]
    exact .hyp hψ)
  rw [evalHeyting_lindenbaumVal, lindenbaumMk_eq_top_iff] at hval
  exact hval

/-- **Strong Heyting Algebra Soundness and Completeness** (`Γ ⊢_IPC φ`). -/
theorem ipcDeduces_iff_validHeyting {Γ : Set (IPCFormula α)} {φ : IPCFormula α} :
    IPCDeduces Γ φ ↔
      ∀ (H : Type u) [HeytingAlgebra H] (v : α → H),
        (∀ ψ ∈ Γ, evalHeyting v ψ = ⊤) → evalHeyting v φ = ⊤ :=
  ⟨fun h _ _ v hΓ => heyting_strong_soundness_top h v hΓ, heyting_strong_completeness⟩

/-- **Heyting Algebra Soundness and Completeness** (`⊢_IPC φ`). -/
theorem ipcProvable_iff_validHeyting {φ : IPCFormula α} :
    IPCProvable φ ↔ ∀ (H : Type u) [HeytingAlgebra H] (v : α → H), evalHeyting v φ = ⊤ := by
  constructor
  · intro h _ _ v
    exact heyting_soundness h v
  · intro h
    rw [← ipcDeduces_empty_iff]
    exact heyting_strong_completeness fun H _ v _ => h H v

end LindenbaumTarski

/-! ## 5. Prime Filter Representation of Heyting Algebras and Topological Semantics -/

section PrimeFiltersAndTopology

/-- In the upper-set (Alexandroff) topology `Topology.WithUpperSet W` of any preorder `W`,
the Heyting implication `U ⇨ V` of two open sets is characterized pointwise by universal
quantification over `≤`-successors. -/
theorem mem_himp_opens_withUpperSet {W : Type v} [Preorder W]
    (U V : TopologicalSpace.Opens (Topology.WithUpperSet W))
    (x : Topology.WithUpperSet W) :
    x ∈ U ⇨ V ↔ ∀ y : Topology.WithUpperSet W, x ≤ y → y ∈ U → y ∈ V := by
  rw [TopologicalSpace.Opens.mem_himp]
  constructor
  · rintro ⟨O, hOU, hxO⟩ y hxy hyU
    have hyO : y ∈ O := (Topology.IsUpperSet.isOpen_iff_isUpperSet.1 O.isOpen) hxy hxO
    exact hOU ⟨hyO, hyU⟩
  · intro h
    let O : TopologicalSpace.Opens (Topology.WithUpperSet W) :=
      ⟨{z | x ≤ z}, Topology.IsUpperSet.isOpen_iff_isUpperSet.2 fun _ _ hab hx => le_trans hx hab⟩
    refine ⟨O, ?_, le_rfl⟩
    intro z ⟨hxz, hzU⟩
    exact h z hxz hzU

/-- A proper prime filter of a Heyting algebra `H`. -/
@[ext]
structure PrimeFilter (H : Type v) [HeytingAlgebra H] : Type v where
  carrier : Set H
  top_mem' : ⊤ ∈ carrier
  bot_not_mem' : ⊥ ∉ carrier
  inf_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  upward' : ∀ {a b}, a ≤ b → a ∈ carrier → b ∈ carrier
  sup_mem' : ∀ {a b}, a ⊔ b ∈ carrier → a ∈ carrier ∨ b ∈ carrier

namespace PrimeFilter

variable {H : Type v} [HeytingAlgebra H]

instance : SetLike (PrimeFilter H) H where
  coe := PrimeFilter.carrier
  coe_injective p q h := by cases p; cases q; congr

instance : PartialOrder (PrimeFilter H) :=
  PartialOrder.lift (fun P : PrimeFilter H => P.carrier) (fun p q h => by
    cases p; cases q; congr)

theorem le_iff_subset {P Q : PrimeFilter H} : P ≤ Q ↔ P.carrier ⊆ Q.carrier := Iff.rfl

theorem top_mem (P : PrimeFilter H) : ⊤ ∈ P := P.top_mem'
theorem bot_not_mem (P : PrimeFilter H) : ⊥ ∉ P := P.bot_not_mem'
theorem inf_mem (P : PrimeFilter H) {a b : H} (ha : a ∈ P) (hb : b ∈ P) : a ⊓ b ∈ P :=
  P.inf_mem' ha hb
theorem upward (P : PrimeFilter H) {a b : H} (hab : a ≤ b) (ha : a ∈ P) : b ∈ P :=
  P.upward' hab ha
theorem sup_mem (P : PrimeFilter H) {a b : H} (h : a ⊔ b ∈ P) : a ∈ P ∨ b ∈ P :=
  P.sup_mem' h

end PrimeFilter

/-- Prime Filter Extension Lemma (Birkhoff–Stone): in any Heyting algebra `H`, every filter
`F : Set H` avoiding `b` extends to a prime filter `P` with `F ⊆ P` and `b ∉ P`. -/
theorem exists_primeFilter_separating {H : Type v} [HeytingAlgebra H]
    (F : Set H) (htop : ⊤ ∈ F)
    (hinf : ∀ {x y}, x ∈ F → y ∈ F → x ⊓ y ∈ F)
    (hup : ∀ {x y}, x ≤ y → x ∈ F → y ∈ F)
    {b : H} (hb : b ∉ F) :
    ∃ P : PrimeFilter H, F ⊆ P.carrier ∧ b ∉ P := by
  let S : Set (Set H) :=
    {G | ⊤ ∈ G ∧ (∀ x y, x ∈ G → y ∈ G → x ⊓ y ∈ G) ∧
         (∀ x y, x ≤ y → x ∈ G → y ∈ G) ∧ b ∉ G}
  have hFS : F ∈ S := ⟨htop, fun _ _ => hinf, fun _ _ => hup, hb⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch ⟨s₀, hs₀⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact ⟨s₀, hs₀, (hcS hs₀).1⟩
    · rintro x y ⟨s₁, hs₁, hx⟩ ⟨s₂, hs₂, hy⟩
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact ⟨s₂, hs₂, (hcS hs₂).2.1 x y (h12 hx) hy⟩
      · exact ⟨s₁, hs₁, (hcS hs₁).2.1 x y hx (h21 hy)⟩
    · rintro x y hxy ⟨s, hs, hx⟩
      exact ⟨s, hs, (hcS hs).2.2.1 x y hxy hx⟩
    · rintro ⟨s, hs, hbs⟩
      exact (hcS hs).2.2.2 hbs
  rcases zorn_subset_nonempty S hchain F hFS with ⟨M, hFM, hMax⟩
  have hMS : M ∈ S := hMax.prop
  have hbot : ⊥ ∉ M := fun hbot => hMS.2.2.2 (hMS.2.2.1 ⊥ b bot_le hbot)
  have hsup : ∀ {x y : H}, x ⊔ y ∈ M → x ∈ M ∨ y ∈ M := by
    intro x y hxy
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hx, hy⟩
    let gen (z : H) : Set H := {w | ∃ m ∈ M, m ⊓ z ≤ w}
    have hgen_filter : ∀ z : H,
        ⊤ ∈ gen z ∧ (∀ u w, u ∈ gen z → w ∈ gen z → u ⊓ w ∈ gen z) ∧
        (∀ u w, u ≤ w → u ∈ gen z → w ∈ gen z) ∧ M ⊆ gen z ∧ z ∈ gen z := by
      intro z
      refine ⟨⟨⊤, hMS.1, le_top⟩, ?_, ?_, ?_, ⟨⊤, hMS.1, inf_le_right⟩⟩
      · rintro u w ⟨m₁, hm₁, h1⟩ ⟨m₂, hm₂, h2⟩
        refine ⟨m₁ ⊓ m₂, hMS.2.1 m₁ m₂ hm₁ hm₂, le_inf ?_ ?_⟩
        · exact le_trans (inf_le_inf_right z inf_le_left) h1
        · exact le_trans (inf_le_inf_right z inf_le_right) h2
      · rintro u w huw ⟨m, hm, h1⟩
        exact ⟨m, hm, le_trans h1 huw⟩
      · intro m hm
        exact ⟨m, hm, inf_le_left⟩
    have hb_in_gen : ∀ z : H, z ∉ M → b ∈ gen z := by
      intro z hz
      by_contra hbz
      have hgz := hgen_filter z
      have hgzS : gen z ∈ S := ⟨hgz.1, hgz.2.1, hgz.2.2.1, hbz⟩
      have hsub : gen z ⊆ M := hMax.le_of_ge hgzS hgz.2.2.2.1
      exact hz (hsub hgz.2.2.2.2)
    rcases hb_in_gen x hx with ⟨m₁, hm₁, h1⟩
    rcases hb_in_gen y hy with ⟨m₂, hm₂, h2⟩
    have hm12 : m₁ ⊓ m₂ ∈ M := hMS.2.1 m₁ m₂ hm₁ hm₂
    have hle : (m₁ ⊓ m₂) ⊓ (x ⊔ y) ≤ b := by
      rw [inf_sup_left]
      exact sup_le
        (le_trans (inf_le_inf_right x inf_le_left) h1)
        (le_trans (inf_le_inf_right y inf_le_right) h2)
    exact hMS.2.2.2 (hMS.2.2.1 _ _ hle (hMS.2.1 _ _ hm12 hxy))
  exact ⟨⟨M, hMS.1, hbot, fun hx hy => hMS.2.1 _ _ hx hy,
    fun hxy hx => hMS.2.2.1 _ _ hxy hx, hsup⟩, hFM, hMS.2.2.2⟩

/-- **Birkhoff–Stone Representation of Heyting Algebras**: the canonical Heyting algebra
homomorphism from any Heyting algebra `H` into the open-set algebra of the Alexandroff
upper-set topology on `PrimeFilter H`. -/
def primeFilterEmbedding (H : Type v) [HeytingAlgebra H] :
    HeytingHom H (TopologicalSpace.Opens (Topology.WithUpperSet (PrimeFilter H))) where
  toFun a :=
    ⟨{P : Topology.WithUpperSet (PrimeFilter H) | a ∈ Topology.WithUpperSet.ofUpperSet P},
      Topology.IsUpperSet.isOpen_iff_isUpperSet.2 fun _ _ hPQ ha =>
        (PrimeFilter.le_iff_subset.1 (Topology.WithUpperSet.ofUpperSet_le_iff.2 hPQ)) ha⟩
  map_sup' a b := by
    ext P
    change a ⊔ b ∈ Topology.WithUpperSet.ofUpperSet P ↔
      a ∈ Topology.WithUpperSet.ofUpperSet P ∨ b ∈ Topology.WithUpperSet.ofUpperSet P
    exact ⟨fun h => (Topology.WithUpperSet.ofUpperSet P).sup_mem h,
      fun h => h.elim
        (fun ha => (Topology.WithUpperSet.ofUpperSet P).upward le_sup_left ha)
        (fun hb => (Topology.WithUpperSet.ofUpperSet P).upward le_sup_right hb)⟩
  map_inf' a b := by
    ext P
    change a ⊓ b ∈ Topology.WithUpperSet.ofUpperSet P ↔
      a ∈ Topology.WithUpperSet.ofUpperSet P ∧ b ∈ Topology.WithUpperSet.ofUpperSet P
    exact ⟨fun h => ⟨(Topology.WithUpperSet.ofUpperSet P).upward inf_le_left h,
        (Topology.WithUpperSet.ofUpperSet P).upward inf_le_right h⟩,
      fun h => (Topology.WithUpperSet.ofUpperSet P).inf_mem h.1 h.2⟩
  map_bot' := by
    ext P
    change ⊥ ∈ Topology.WithUpperSet.ofUpperSet P ↔ False
    exact ⟨(Topology.WithUpperSet.ofUpperSet P).bot_not_mem, False.elim⟩
  map_himp' a b := by
    ext P
    simp only [SetLike.mem_coe, mem_himp_opens_withUpperSet]
    change (a ⇨ b ∈ Topology.WithUpperSet.ofUpperSet P) ↔
      ∀ Q : Topology.WithUpperSet (PrimeFilter H), P ≤ Q →
        a ∈ Topology.WithUpperSet.ofUpperSet Q → b ∈ Topology.WithUpperSet.ofUpperSet Q
    constructor
    · intro hab Q hPQ haQ
      have habQ : a ⇨ b ∈ Topology.WithUpperSet.ofUpperSet Q :=
        (PrimeFilter.le_iff_subset.1 (Topology.WithUpperSet.ofUpperSet_le_iff.2 hPQ)) hab
      exact (Topology.WithUpperSet.ofUpperSet Q).upward himp_inf_le
        ((Topology.WithUpperSet.ofUpperSet Q).inf_mem habQ haQ)
    · intro hall
      by_contra hnot
      let P0 : PrimeFilter H := Topology.WithUpperSet.ofUpperSet P
      let F : Set H := {w | ∃ p ∈ P0, p ⊓ a ≤ w}
      have hbF : b ∉ F := by
        rintro ⟨p, hp, hpa⟩
        exact hnot (P0.upward (le_himp_iff.2 hpa) hp)
      have htopF : ⊤ ∈ F := ⟨⊤, P0.top_mem, le_top⟩
      have hinfF : ∀ {x y}, x ∈ F → y ∈ F → x ⊓ y ∈ F := by
        rintro x y ⟨p₁, hp₁, h1⟩ ⟨p₂, hp₂, h2⟩
        refine ⟨p₁ ⊓ p₂, P0.inf_mem hp₁ hp₂, le_inf ?_ ?_⟩
        · exact le_trans (inf_le_inf_right a inf_le_left) h1
        · exact le_trans (inf_le_inf_right a inf_le_right) h2
      have hupF : ∀ {x y}, x ≤ y → x ∈ F → y ∈ F := by
        rintro x y hxy ⟨p, hp, h1⟩
        exact ⟨p, hp, le_trans h1 hxy⟩
      rcases exists_primeFilter_separating F htopF hinfF hupF hbF with ⟨Q, hFQ, hbQ⟩
      have hPQ : P ≤ Topology.WithUpperSet.toUpperSet Q :=
        Topology.WithUpperSet.ofUpperSet_le_iff.1
          (PrimeFilter.le_iff_subset.2 fun p hp => hFQ ⟨p, hp, inf_le_left⟩)
      have haQ : a ∈ Q := hFQ ⟨⊤, P0.top_mem, inf_le_right⟩
      exact hbQ (hall (Topology.WithUpperSet.toUpperSet Q) hPQ haQ)

/-- The Birkhoff–Stone embedding `primeFilterEmbedding H` is injective (hence an order
embedding of `H` into the open-set Heyting algebra of an Alexandroff topological space). -/
theorem primeFilterEmbedding_injective (H : Type v) [HeytingAlgebra H] :
    Function.Injective (primeFilterEmbedding H) := by
  intro a b hab
  have hle : ∀ x y : H, primeFilterEmbedding H x ≤ primeFilterEmbedding H y → x ≤ y := by
    intro x y hxy
    by_contra hnot
    let F : Set H := {w | x ≤ w}
    have htopF : ⊤ ∈ F := le_top
    have hinfF : ∀ {u w}, u ∈ F → w ∈ F → u ⊓ w ∈ F := fun hu hw => le_inf hu hw
    have hupF : ∀ {u w}, u ≤ w → u ∈ F → w ∈ F := fun huw hu => le_trans hu huw
    have hyF : y ∉ F := hnot
    rcases exists_primeFilter_separating F htopF hinfF hupF hyF with ⟨P, hFP, hyP⟩
    have hxP : Topology.WithUpperSet.toUpperSet P ∈ primeFilterEmbedding H x := hFP le_rfl
    exact hyP (hxy hxP)
  exact le_antisymm (hle a b (le_of_eq hab)) (hle b a (le_of_eq hab.symm))

/-- Topological semantics of intuitionistic formulas in the open-set Heyting algebra
`TopologicalSpace.Opens X` of a topological space `X`. -/
abbrev evalOpens {α : Type u} {X : Type v} [TopologicalSpace X]
    (v : α → TopologicalSpace.Opens X) (φ : IPCFormula α) : TopologicalSpace.Opens X :=
  evalHeyting v φ

/-- Topological soundness for `IPCProvable`. -/
theorem topological_soundness {α : Type u} {X : Type v} [TopologicalSpace X]
    {φ : IPCFormula α} (h : IPCProvable φ) (v : α → TopologicalSpace.Opens X) :
    evalOpens v φ = ⊤ :=
  heyting_soundness h v

/-- Strong topological soundness for `IPCDeduces`. -/
theorem topological_strong_soundness {α : Type u} {X : Type v} [TopologicalSpace X]
    {Γ : Set (IPCFormula α)} {φ : IPCFormula α} (h : IPCDeduces Γ φ)
    (v : α → TopologicalSpace.Opens X) (hΓ : ∀ ψ ∈ Γ, evalOpens v ψ = ⊤) :
    evalOpens v φ = ⊤ :=
  heyting_strong_soundness_top h v hΓ

/-- **Strong Topological Completeness** (Tarski 1938): if `φ` evaluates to `⊤` whenever
every `ψ ∈ Γ` evaluates to `⊤` in every topological space in `Type u`, then `Γ ⊢_IPC φ`. -/
theorem topological_strong_completeness {α : Type u} {Γ : Set (IPCFormula α)}
    {φ : IPCFormula α}
    (h : ∀ (X : Type u) [TopologicalSpace X] (v : α → TopologicalSpace.Opens X),
      (∀ ψ ∈ Γ, evalOpens v ψ = ⊤) → evalOpens v φ = ⊤) :
    IPCDeduces Γ φ := by
  let H := LindenbaumAlg Γ
  let emb := primeFilterEmbedding H
  let v : α → TopologicalSpace.Opens (Topology.WithUpperSet (PrimeFilter H)) :=
    fun a => emb (lindenbaumVal Γ a)
  have hΓ : ∀ ψ ∈ Γ, evalOpens v ψ = ⊤ := by
    intro ψ hψ
    have heq : evalOpens v ψ = emb (evalHeyting (lindenbaumVal Γ) ψ) :=
      (map_evalHeyting emb (lindenbaumVal Γ) ψ).symm
    rw [heq, evalHeyting_lindenbaumVal, (lindenbaumMk_eq_top_iff Γ ψ).2 (.hyp hψ), map_top]
  have hφ := h (Topology.WithUpperSet (PrimeFilter H)) v hΓ
  have heq : evalOpens v φ = emb (lindenbaumMk Γ φ) := by
    rw [← evalHeyting_lindenbaumVal Γ φ]
    exact (map_evalHeyting emb (lindenbaumVal Γ) φ).symm
  rw [heq, ← map_top emb] at hφ
  exact (lindenbaumMk_eq_top_iff Γ φ).1 (primeFilterEmbedding_injective H hφ)

/-- **Strong Topological Soundness and Completeness** (`Γ ⊢_IPC φ`). -/
theorem ipcDeduces_iff_validTop {α : Type u} {Γ : Set (IPCFormula α)} {φ : IPCFormula α} :
    IPCDeduces Γ φ ↔
      ∀ (X : Type u) [TopologicalSpace X] (v : α → TopologicalSpace.Opens X),
        (∀ ψ ∈ Γ, evalOpens v ψ = ⊤) → evalOpens v φ = ⊤ :=
  ⟨fun h _ _ v hΓ => topological_strong_soundness h v hΓ, topological_strong_completeness⟩

/-- **Topological Soundness and Completeness** (`⊢_IPC φ`). -/
theorem ipcProvable_iff_validTop {α : Type u} {φ : IPCFormula α} :
    IPCProvable φ ↔
      ∀ (X : Type u) [TopologicalSpace X] (v : α → TopologicalSpace.Opens X),
        evalOpens v φ = ⊤ := by
  constructor
  · intro h _ _ v
    exact topological_soundness h v
  · intro h
    rw [← ipcDeduces_empty_iff]
    exact topological_strong_completeness fun X _ v _ => h X v

end PrimeFiltersAndTopology

end TruthMines.Core.Logic.IntuitionisticKripke
