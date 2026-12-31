/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Logic.IntuitionisticKripke.KripkeAndFMP
public import TruthMines.Core.Logic.ModalCompleteness.CanonicalModel
public import Mathlib.Order.BooleanAlgebra.Basic

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.IntuitionisticKripke

universe u v

/-!
# Glivenko's Theorem, Gödel–Gentzen Negative Translation, and the Gödel–McKinsey–Tarski Embedding `IPC ↪ S4`

This module connects propositional intuitionistic logic (`IPC`) with classical propositional
logic (`CPC`) and normal modal logic `S4` (from `TruthMines.Core.Logic.ModalCompleteness`):
* Classical propositional logic (`CPCProvable`, `CPCDeduces`), obtained by adjoining double
  negation elimination `¬¬φ → φ` to `IPC`, together with Boolean algebra soundness and
  completeness (`cpcProvable_iff_validBool`, `cpcProvable_iff_validBooleanAlgebra`).
* **Glivenko's Theorem** (1929), in both weak and strong forms:
  `CPCProvable φ ↔ IPCProvable φ.neg.neg` (`glivenko_theorem`) and
  `CPCDeduces Γ φ ↔ IPCDeduces Γ φ.neg.neg` (`strong_glivenko_theorem`).
* **Gödel–Gentzen Negative Translation** (`gTrans`), double-negation stability in `IPC`
  (`ipcProvable_gTrans_dne`), and weak/strong faithful translation:
  `CPCProvable φ ↔ IPCProvable (gTrans φ)` (`godel_gentzen_translation`) and
  `CPCDeduces Γ φ ↔ IPCDeduces (gTrans '' Γ) (gTrans φ)`
  (`godel_gentzen_strong_translation`).
* **Gödel–McKinsey–Tarski (GMT) Faithful Embedding `IPC ↪ S4`** (`gmtTrans`):
  direct semantic bridge between intuitionistic Kripke preorder models and `S4` preorder Kripke
  models (`TruthMines.Core.Logic.ModalCompleteness.PreorderFrames`), yielding both weak and
  strong faithful embeddings:
  `IPCProvable φ ↔ ModalCompleteness.Provable ModalCompleteness.LogicS4 (gmtTrans φ)`
  (`gmt_faithful_embedding`) and
  `IPCDeduces Γ φ ↔ ModalCompleteness.ProvableFrom ModalCompleteness.LogicS4 (gmtTrans '' Γ) (gmtTrans φ)`
  (`gmt_strong_faithful_embedding`).

Standard references:
* V. Glivenko, "Sur quelques points de la logique de M. Brouwer", *Acad. Roy. Belg. Bull.
  Cl. Sci.* (5) 15 (1929), pp. 183–188.
* K. Gödel, "Eine Interpretation des intuitionistischen Aussagenkalküls", *Ergebnisse eines
  mathematischen Kolloquiums* 4 (1933), pp. 39–40.
* J. C. C. McKinsey and A. Tarski, "Some theorems about the sentential calculi of Lewis and
  Heyting", *J. Symbolic Logic* 13 (1948), pp. 1–15.
* A. Chagrov and M. Zakharyaschev, *Modal Logic* (Oxford University Press, 1997), §2.4 & §3.9.
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, Vol. I (North-Holland, 1988),
  Ch. 2, §3.
-/

/-! ## 1. Classical Propositional Logic (`CPC`) and Glivenko's Theorem -/

/-- Classical propositional provability `⊢_CPC φ`, obtained by adding double negation
elimination `¬¬φ → φ` to `IPC`. -/
inductive CPCProvable {α : Type u} : IPCFormula α → Prop
  | ipc {φ : IPCFormula α} : IPCProvable φ → CPCProvable φ
  | dne (φ : IPCFormula α) : CPCProvable (φ.neg.neg.imp φ)
  | mp {φ ψ : IPCFormula α} : CPCProvable (φ.imp ψ) → CPCProvable φ → CPCProvable ψ

/-- Classical propositional derivability from assumptions `Γ ⊢_CPC φ`. -/
inductive CPCDeduces {α : Type u} (Γ : Set (IPCFormula α)) : IPCFormula α → Prop
  | hyp {φ : IPCFormula α} : φ ∈ Γ → CPCDeduces Γ φ
  | thm {φ : IPCFormula α} : CPCProvable φ → CPCDeduces Γ φ
  | mp {φ ψ : IPCFormula α} : CPCDeduces Γ (φ.imp ψ) → CPCDeduces Γ φ → CPCDeduces Γ ψ

section ClassicalAndGlivenko

variable {α : Type u} {Γ Δ : Set (IPCFormula α)} {φ ψ : IPCFormula α}

theorem cpcDeduces_mono (hsub : Γ ⊆ Δ) (h : CPCDeduces Γ φ) : CPCDeduces Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | thm hthm => exact .thm hthm
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem cpcDeduces_empty_iff : CPCDeduces (∅ : Set (IPCFormula α)) φ ↔ CPCProvable φ := by
  constructor
  · intro h
    induction h with
    | hyp hmem => exact False.elim hmem
    | thm hthm => exact hthm
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  · exact CPCDeduces.thm

theorem cpcDeduces_of_ipcDeduces (h : IPCDeduces Γ φ) : CPCDeduces Γ φ := by
  induction h with
  | hyp hmem => exact .hyp hmem
  | thm hthm => exact .thm (.ipc hthm)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem cpcDeduces_cut (h : CPCDeduces Γ φ) (hΓ : ∀ ψ ∈ Γ, CPCDeduces Δ ψ) :
    CPCDeduces Δ φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | thm hthm => exact .thm hthm
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Deduction Theorem for `CPC`. -/
theorem cpc_deduction_theorem :
    CPCDeduces (insert φ Γ) ψ ↔ CPCDeduces Γ (φ.imp ψ) := by
  constructor
  · intro h
    induction h with
    | hyp hmem =>
      rcases hmem with rfl | hΓ
      · exact .thm (.ipc (ipcProvable_self _))
      · exact .mp (.thm (.ipc (.k _ _))) (.hyp hΓ)
    | thm hthm =>
      exact .mp (.thm (.ipc (.k _ _))) (.thm hthm)
    | mp _ _ ih1 ih2 =>
      exact .mp (.mp (.thm (.ipc (.s _ _ _))) ih1) ih2
  · intro h
    exact .mp (cpcDeduces_mono (Set.subset_insert φ Γ) h) (.hyp (Set.mem_insert φ Γ))

/-- Law of Excluded Middle in `CPC`: `⊢_CPC φ ∨ ¬φ`. -/
theorem cpcProvable_em (φ : IPCFormula α) : CPCProvable (φ.or φ.neg) := by
  have hdn : IPCProvable ((φ.or φ.neg).neg.neg) := by
    rw [← ipcDeduces_empty_iff]
    change IPCDeduces ∅ ((φ.or φ.neg).neg.imp .bot)
    rw [← deduction_theorem]
    let Γ0 : Set (IPCFormula α) := insert (φ.or φ.neg).neg ∅
    have hnotφ : IPCDeduces Γ0 φ.neg := by
      change IPCDeduces Γ0 (φ.imp .bot)
      rw [← deduction_theorem]
      have hneg : IPCDeduces (insert φ Γ0) ((φ.or φ.neg).imp .bot) :=
        .hyp (by simp [Γ0, IPCFormula.neg])
      exact .mp hneg (ipcDeduces_or_left (.hyp (φ := φ) (by simp)))
    have hneg : IPCDeduces Γ0 ((φ.or φ.neg).imp .bot) :=
      .hyp (by simp [Γ0, IPCFormula.neg])
    exact .mp hneg (ipcDeduces_or_right hnotφ)
  exact .mp (.dne _) (.ipc hdn)

/-- **Glivenko's Theorem** (1929): a propositional formula is classically provable if and only
if its double negation is intuitionistically provable (`⊢_CPC φ ↔ ⊢_IPC ¬¬φ`). -/
theorem glivenko_theorem {φ : IPCFormula α} :
    CPCProvable φ ↔ IPCProvable φ.neg.neg := by
  constructor
  · intro h
    induction h with
    | ipc hφ => exact .mp (ipcProvable_dni _) hφ
    | dne ψ => exact ipcProvable_dne_dne ψ
    | mp _ _ ih1 ih2 => exact .mp (.mp (ipcProvable_dne_mp _ _) ih1) ih2
  · intro h
    exact .mp (.dne φ) (.ipc h)

/-- **Strong Glivenko's Theorem**: `Γ ⊢_CPC φ ↔ Γ ⊢_IPC ¬¬φ`. -/
theorem strong_glivenko_theorem {Γ : Set (IPCFormula α)} {φ : IPCFormula α} :
    CPCDeduces Γ φ ↔ IPCDeduces Γ φ.neg.neg := by
  constructor
  · intro h
    induction h with
    | hyp hmem => exact .mp (.thm (ipcProvable_dni _)) (.hyp hmem)
    | thm hthm => exact .thm (glivenko_theorem.1 hthm)
    | mp _ _ ih1 ih2 => exact .mp (.mp (.thm (ipcProvable_dne_mp _ _)) ih1) ih2
  · intro h
    exact .mp (.thm (.dne φ)) (cpcDeduces_of_ipcDeduces h)

/-- Soundness of `CPC` in arbitrary Boolean algebras (reusing `evalHeyting` via Mathlib's
`BooleanAlgebra.toHeytingAlgebra`). -/
theorem boolean_soundness {B : Type v} [BooleanAlgebra B] {φ : IPCFormula α}
    (h : CPCProvable φ) (v : α → B) : evalHeyting v φ = ⊤ := by
  induction h with
  | ipc hφ => exact heyting_soundness hφ v
  | dne ψ =>
    simp only [evalHeyting_imp, evalHeyting_neg, compl_compl, himp_self]
  | mp _ _ ih1 ih2 =>
    rw [evalHeyting_imp, himp_eq_top_iff, ih2, top_le_iff] at ih1
    exact ih1

/-- Strong soundness of `CPC` in arbitrary Boolean algebras. -/
theorem boolean_strong_soundness_top {B : Type v} [BooleanAlgebra B]
    {Γ : Set (IPCFormula α)} {φ : IPCFormula α}
    (h : CPCDeduces Γ φ) (v : α → B) (hΓ : ∀ ψ ∈ Γ, evalHeyting v ψ = ⊤) :
    evalHeyting v φ = ⊤ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | thm hthm => exact boolean_soundness hthm v
  | mp _ _ ih1 ih2 =>
    rw [evalHeyting_imp, himp_eq_top_iff, ih2, top_le_iff] at ih1
    exact ih1

/-- At any maximal element `m` of a poset Kripke model, intuitionistic forcing coincides with
classical two-valued Boolean evaluation. -/
theorem forces_maximal_iff_evalBool {W : Type v} [PartialOrder W] {V : PersistentVal W α}
    {m : W} (hmax : ∀ z : W, m ≤ z → z = m) (φ : IPCFormula α) :
    Forces V m φ ↔
      evalHeyting (fun a => @decide (V.val m a) (Classical.propDecidable _)) φ = true := by
  induction φ with
  | atom a =>
    simp only [forces_atom, evalHeyting_atom]
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
  | bot => simp [forces_bot, evalHeyting_bot]
  | and φ ψ ihφ ihψ =>
    simp only [forces_and, evalHeyting_and, ihφ, ihψ]
    change (_ = true ∧ _ = true) ↔ (_ && _) = true
    rw [Bool.and_eq_true]
  | or φ ψ ihφ ihψ =>
    simp only [forces_or, evalHeyting_or, ihφ, ihψ]
    change (_ = true ∨ _ = true) ↔ (_ || _) = true
    rw [Bool.or_eq_true]
  | imp φ ψ ihφ ihψ =>
    simp only [forces_imp, evalHeyting_imp]
    have hlhs : (∀ u, m ≤ u → Forces V u φ → Forces V u ψ) ↔ (Forces V m φ → Forces V m ψ) := by
      constructor
      · intro h hφ; exact h m le_rfl hφ
      · intro h u hmu hφ
        rw [hmax u hmu] at hφ ⊢
        exact h hφ
    rw [hlhs, ihφ, ihψ]
    change (_ = true → _ = true) ↔ (_ ⇨ _) = true
    cases evalHeyting (fun a => @decide (V.val m a) (Classical.propDecidable _)) φ <;>
      cases evalHeyting (fun a => @decide (V.val m a) (Classical.propDecidable _)) ψ <;>
      decide

/-- Every element in a finite poset lies below a maximal element. -/
private theorem exists_maximal_ge_of_finite {W : Type v} [PartialOrder W] [Finite W] (u : W) :
    ∃ m : W, u ≤ m ∧ ∀ z : W, m ≤ z → z = m := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let s : Finset W := Finset.univ.filter (fun x => u ≤ x)
  have hs : s.Nonempty := ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, le_rfl⟩⟩
  rcases Finset.exists_maximal hs with ⟨m, hm, hmax⟩
  refine ⟨m, (Finset.mem_filter.1 hm).2, fun z hmz => ?_⟩
  have hz : z ∈ s :=
    Finset.mem_filter.2 ⟨Finset.mem_univ z, le_trans (Finset.mem_filter.1 hm).2 hmz⟩
  exact le_antisymm (hmax hz hmz) hmz

/-- **Classical Propositional Completeness (Boolean Truth Tables)**: `⊢_CPC φ` iff `φ` is a
classical tautology (`∀ v : α → Bool, evalHeyting v φ = true`). -/
theorem cpcProvable_iff_validBool {φ : IPCFormula α} :
    CPCProvable φ ↔ ∀ v : α → Bool, evalHeyting v φ = true := by
  constructor
  · intro h v
    exact boolean_soundness h v
  · intro hvalid
    classical
    rw [glivenko_theorem]
    by_contra hnot
    rcases exists_finite_poset_countermodel.{u, 0} hnot with ⟨W, instPO, instFin, V, w₀, _, hnf⟩
    have hex : ∃ u : W, w₀ ≤ u ∧ ∀ v : W, u ≤ v → ¬ Forces V v φ := by
      by_contra hall
      push Not at hall
      apply hnf
      intro u hwu hu
      rcases hall u hwu with ⟨v, huv, hfv⟩
      exact hu v huv hfv
    rcases hex with ⟨u, _, hnu⟩
    rcases exists_maximal_ge_of_finite u with ⟨m, hum, hmax⟩
    have hnm : ¬ Forces V m φ := hnu m hum
    have htrue : evalHeyting (fun a => @decide (V.val m a) (Classical.propDecidable _)) φ = true :=
      hvalid _
    exact hnm ((forces_maximal_iff_evalBool hmax φ).2 htrue)

/-- Embedding `Bool → Set PUnit.{u + 1}` as a two-element Boolean algebra in `Type u`. -/
private def boolToSetPUnit (b : Bool) : Set PUnit.{u + 1} :=
  match b with
  | true => ⊤
  | false => ⊥

private theorem evalHeyting_boolToSetPUnit (v : α → Bool) (φ : IPCFormula α) :
    evalHeyting (fun a => boolToSetPUnit.{u} (v a)) φ =
      boolToSetPUnit.{u} (evalHeyting v φ) := by
  induction φ with
  | atom a => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ =>
    simp only [evalHeyting_and, ihφ, ihψ]
    cases evalHeyting v φ <;> cases evalHeyting v ψ <;> simp [boolToSetPUnit]
  | or φ ψ ihφ ihψ =>
    simp only [evalHeyting_or, ihφ, ihψ]
    cases evalHeyting v φ <;> cases evalHeyting v ψ <;> simp [boolToSetPUnit]
  | imp φ ψ ihφ ihψ =>
    simp only [evalHeyting_imp, ihφ, ihψ]
    cases evalHeyting v φ <;> cases evalHeyting v ψ <;>
      simp [boolToSetPUnit, BooleanAlgebra.himp_eq]

/-- **Classical Propositional Completeness (Boolean Algebras)**: `⊢_CPC φ` iff `φ` evaluates
to `⊤` in every Boolean algebra in `Type u`. -/
theorem cpcProvable_iff_validBooleanAlgebra {φ : IPCFormula α} :
    CPCProvable φ ↔ ∀ (B : Type u) [BooleanAlgebra B] (v : α → B), evalHeyting v φ = ⊤ := by
  constructor
  · intro h B _ v
    exact boolean_soundness h v
  · intro hvalid
    rw [cpcProvable_iff_validBool]
    intro v
    have htop := hvalid (Set PUnit.{u + 1}) (fun a => boolToSetPUnit.{u} (v a))
    rw [evalHeyting_boolToSetPUnit] at htop
    cases h : evalHeyting v φ with
    | true => rfl
    | false =>
      rw [h] at htop
      have hmem : PUnit.unit ∈ (⊥ : Set PUnit.{u + 1}) := by
        change PUnit.unit ∈ boolToSetPUnit.{u} false
        rw [htop]
        trivial
      exact False.elim hmem

/-- Semantic Glivenko corollary: `⊢_IPC ¬¬φ` iff `φ` is a classical Boolean tautology. -/
theorem ipcProvable_dne_iff_validBool {φ : IPCFormula α} :
    IPCProvable φ.neg.neg ↔ ∀ v : α → Bool, evalHeyting v φ = true :=
  glivenko_theorem.symm.trans cpcProvable_iff_validBool

end ClassicalAndGlivenko

/-! ## 2. Gödel–Gentzen Negative Translation -/

/-- The **Gödel–Gentzen negative translation** `gTrans : IPCFormula α → IPCFormula α`, which
double-negates atoms and replaces disjunction `φ ∨ ψ` with `¬(¬g(φ) ∧ ¬g(ψ))`. -/
def gTrans {α : Type u} : IPCFormula α → IPCFormula α
  | .atom a => (IPCFormula.atom a).neg.neg
  | .bot => .bot
  | .and φ ψ => (gTrans φ).and (gTrans ψ)
  | .or φ ψ => ((gTrans φ).neg.and (gTrans ψ).neg).neg
  | .imp φ ψ => (gTrans φ).imp (gTrans ψ)

section GodelGentzen

variable {α : Type u}

/-- Every Gödel–Gentzen translated formula is double-negation stable in `IPC`:
`⊢_IPC ¬¬g(φ) → g(φ)`. -/
theorem ipcProvable_gTrans_dne (φ : IPCFormula α) :
    IPCProvable ((gTrans φ).neg.neg.imp (gTrans φ)) := by
  induction φ with
  | atom a =>
    exact ipcProvable_tni (IPCFormula.atom a).neg
  | bot =>
    rw [← ipcDeduces_empty_iff, ← deduction_theorem]
    exact .mp (.hyp (φ := IPCFormula.bot.neg.imp .bot) (by simp [gTrans, IPCFormula.neg]))
      (.thm (ipcProvable_self .bot))
  | and φ ψ ihφ ihψ =>
    rw [← ipcDeduces_empty_iff, ← deduction_theorem]
    let Γ0 : Set (IPCFormula α) := insert ((gTrans φ).and (gTrans ψ)).neg.neg ∅
    have hnnφ : IPCDeduces Γ0 (gTrans φ).neg.neg := by
      have h1 : IPCProvable (((gTrans φ).and (gTrans ψ)).imp (gTrans φ)) :=
        .and_left (gTrans φ) (gTrans ψ)
      have h2 : IPCProvable (((gTrans φ).and (gTrans ψ)).neg.neg.imp (gTrans φ).neg.neg) :=
        .mp (ipcProvable_contrapose (gTrans φ).neg ((gTrans φ).and (gTrans ψ)).neg)
          (.mp (ipcProvable_contrapose _ _) h1)
      exact .mp (.thm h2) (.hyp (by simp [Γ0]))
    have hnnψ : IPCDeduces Γ0 (gTrans ψ).neg.neg := by
      have h1 : IPCProvable (((gTrans φ).and (gTrans ψ)).imp (gTrans ψ)) :=
        .and_right (gTrans φ) (gTrans ψ)
      have h2 : IPCProvable (((gTrans φ).and (gTrans ψ)).neg.neg.imp (gTrans ψ).neg.neg) :=
        .mp (ipcProvable_contrapose (gTrans ψ).neg ((gTrans φ).and (gTrans ψ)).neg)
          (.mp (ipcProvable_contrapose _ _) h1)
      exact .mp (.thm h2) (.hyp (by simp [Γ0]))
    exact ipcDeduces_and_intro (.mp (.thm ihφ) hnnφ) (.mp (.thm ihψ) hnnψ)
  | or φ ψ _ _ =>
    exact ipcProvable_tni ((gTrans φ).neg.and (gTrans ψ).neg)
  | imp φ ψ _ ihψ =>
    rw [← ipcDeduces_empty_iff, ← deduction_theorem]
    change IPCDeduces (insert ((gTrans φ).imp (gTrans ψ)).neg.neg ∅) ((gTrans φ).imp (gTrans ψ))
    rw [← deduction_theorem]
    let Γ0 : Set (IPCFormula α) := insert (gTrans φ) (insert ((gTrans φ).imp (gTrans ψ)).neg.neg ∅)
    have hnnφ : IPCDeduces Γ0 (gTrans φ).neg.neg :=
      .mp (.thm (ipcProvable_dni _)) (.hyp (by simp [Γ0]))
    have hnnψ : IPCDeduces Γ0 (gTrans ψ).neg.neg :=
      .mp (.mp (.thm (ipcProvable_dne_mp (gTrans φ) (gTrans ψ)))
        (.hyp (by simp [Γ0]))) hnnφ
    exact .mp (.thm ihψ) hnnψ

/-- Helper: in `IPC`, every theorem of `IPC` translates under `gTrans` to a theorem of `IPC`. -/
private theorem ipcProvable_gTrans_of_ipc {φ : IPCFormula α} (h : IPCProvable φ) :
    IPCProvable (gTrans φ) := by
  induction h with
  | k φ ψ => exact .k (gTrans φ) (gTrans ψ)
  | s φ ψ χ => exact .s (gTrans φ) (gTrans ψ) (gTrans χ)
  | and_intro φ ψ => exact .and_intro (gTrans φ) (gTrans ψ)
  | and_left φ ψ => exact .and_left (gTrans φ) (gTrans ψ)
  | and_right φ ψ => exact .and_right (gTrans φ) (gTrans ψ)
  | efq φ => exact .efq (gTrans φ)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | or_left φ ψ =>
    simp only [gTrans]
    rw [← ipcDeduces_empty_iff, ← deduction_theorem]
    change IPCDeduces (insert (gTrans φ) ∅) (((gTrans φ).neg.and (gTrans ψ).neg).imp .bot)
    rw [← deduction_theorem]
    let Γ0 : Set (IPCFormula α) :=
      insert ((gTrans φ).neg.and (gTrans ψ).neg) (insert (gTrans φ) ∅)
    have hneg : IPCDeduces Γ0 ((gTrans φ).imp .bot) :=
      ipcDeduces_and_left (.hyp (φ := (gTrans φ).neg.and (gTrans ψ).neg) (by simp [Γ0]))
    exact .mp hneg (.hyp (φ := gTrans φ) (by simp))
  | or_right φ ψ =>
    simp only [gTrans]
    rw [← ipcDeduces_empty_iff, ← deduction_theorem]
    change IPCDeduces (insert (gTrans ψ) ∅) (((gTrans φ).neg.and (gTrans ψ).neg).imp .bot)
    rw [← deduction_theorem]
    let Γ0 : Set (IPCFormula α) :=
      insert ((gTrans φ).neg.and (gTrans ψ).neg) (insert (gTrans ψ) ∅)
    have hneg : IPCDeduces Γ0 ((gTrans ψ).imp .bot) :=
      ipcDeduces_and_right (.hyp (φ := (gTrans φ).neg.and (gTrans ψ).neg) (by simp [Γ0]))
    exact .mp hneg (.hyp (φ := gTrans ψ) (by simp))
  | or_elim φ ψ χ =>
    simp only [gTrans]
    rw [← ipcDeduces_empty_iff, ← deduction_theorem, ← deduction_theorem, ← deduction_theorem]
    let Γ0 : Set (IPCFormula α) :=
      insert ((gTrans φ).neg.and (gTrans ψ).neg).neg
        (insert ((gTrans ψ).imp (gTrans χ)) (insert ((gTrans φ).imp (gTrans χ)) ∅))
    have hnnχ : IPCDeduces Γ0 (gTrans χ).neg.neg := by
      change IPCDeduces Γ0 ((gTrans χ).neg.imp .bot)
      rw [← deduction_theorem]
      have hnegφ : IPCDeduces (insert (gTrans χ).neg Γ0) (gTrans φ).neg :=
        .mp (.mp (.thm (ipcProvable_contrapose (gTrans φ) (gTrans χ)))
          (.hyp (by simp [Γ0]))) (.hyp (by simp))
      have hnegψ : IPCDeduces (insert (gTrans χ).neg Γ0) (gTrans ψ).neg :=
        .mp (.mp (.thm (ipcProvable_contrapose (gTrans ψ) (gTrans χ)))
          (.hyp (by simp [Γ0]))) (.hyp (by simp))
      have hand : IPCDeduces (insert (gTrans χ).neg Γ0) ((gTrans φ).neg.and (gTrans ψ).neg) :=
        ipcDeduces_and_intro hnegφ hnegψ
      have hnegand : IPCDeduces (insert (gTrans χ).neg Γ0)
          (((gTrans φ).neg.and (gTrans ψ).neg).imp .bot) :=
        .hyp (by simp [Γ0, IPCFormula.neg])
      exact .mp hnegand hand
    exact .mp (.thm (ipcProvable_gTrans_dne χ)) hnnχ

/-- Classical soundness of `gTrans`: `⊢_CPC g(φ) ↔ φ`. -/
theorem cpcProvable_gTrans_iff (φ : IPCFormula α) :
    CPCProvable ((gTrans φ).iff φ) := by
  rw [cpcProvable_iff_validBool]
  intro v
  have hval : evalHeyting v (gTrans φ) = evalHeyting v φ := by
    induction φ with
    | atom a =>
      simp only [gTrans, evalHeyting_neg, evalHeyting_atom, compl_compl]
    | bot => rfl
    | and φ ψ ihφ ihψ => simp only [gTrans, evalHeyting_and, ihφ, ihψ]
    | or φ ψ ihφ ihψ =>
      simp only [gTrans, evalHeyting_neg, evalHeyting_and, evalHeyting_or, ihφ, ihψ]
      cases evalHeyting v φ <;> cases evalHeyting v ψ <;> decide
    | imp φ ψ ihφ ihψ => simp only [gTrans, evalHeyting_imp, ihφ, ihψ]
  simp only [IPCFormula.iff, evalHeyting_and, evalHeyting_imp, hval, himp_self, inf_idem]
  rfl

/-- **Gödel–Gentzen Negative Translation Theorem**: `⊢_CPC φ ↔ ⊢_IPC g(φ)`. -/
theorem godel_gentzen_translation {φ : IPCFormula α} :
    CPCProvable φ ↔ IPCProvable (gTrans φ) := by
  constructor
  · intro h
    induction h with
    | ipc hφ => exact ipcProvable_gTrans_of_ipc hφ
    | dne ψ => exact ipcProvable_gTrans_dne ψ
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  · intro h
    have hiff := cpcProvable_gTrans_iff φ
    exact .mp (.mp (.ipc (.and_left _ _)) hiff) (.ipc h)

/-- **Strong Gödel–Gentzen Negative Translation Theorem**:
`Γ ⊢_CPC φ ↔ g '' Γ ⊢_IPC g(φ)`. -/
theorem godel_gentzen_strong_translation {Γ : Set (IPCFormula α)} {φ : IPCFormula α} :
    CPCDeduces Γ φ ↔ IPCDeduces (gTrans '' Γ) (gTrans φ) := by
  constructor
  · intro h
    induction h with
    | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
    | thm hthm => exact .thm (godel_gentzen_translation.1 hthm)
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  · intro h
    have hcpc : CPCDeduces (gTrans '' Γ) (gTrans φ) := cpcDeduces_of_ipcDeduces h
    have hcut : CPCDeduces Γ (gTrans φ) :=
      cpcDeduces_cut hcpc fun ψ hψ => by
        rcases hψ with ⟨χ, hχ, rfl⟩
        exact .mp (.thm (.mp (.ipc (.and_right _ _)) (cpcProvable_gTrans_iff χ))) (.hyp hχ)
    exact .mp (.thm (.mp (.ipc (.and_left _ _)) (cpcProvable_gTrans_iff φ))) hcut

end GodelGentzen

/-! ## 3. Gödel–McKinsey–Tarski Faithful Embedding `IPC ↪ S4` -/

/-- The **Gödel–McKinsey–Tarski (GMT) translation** `T : IPCFormula α → ModalFormula α`
into modal logic `S4` (Chagrov & Zakharyaschev §3.9):
* `T(a) = □a`
* `T(⊥) = ⊥`
* `T(φ ∧ ψ) = T(φ) ∧ T(ψ)`
* `T(φ ∨ ψ) = T(φ) ∨ T(ψ)`
* `T(φ → ψ) = □(T(φ) → T(ψ))` -/
def gmtTrans {α : Type u} : IPCFormula α → ModalCompleteness.ModalFormula α
  | .atom a => (ModalCompleteness.ModalFormula.atom a).box
  | .bot => .bot
  | .and φ ψ => (gmtTrans φ).and (gmtTrans ψ)
  | .or φ ψ => (gmtTrans φ).or (gmtTrans ψ)
  | .imp φ ψ => ((gmtTrans φ).imp (gmtTrans ψ)).box

section GMTEmbedding

variable {α : Type u}

/-- Wrapper carrying the worlds of a modal `KripkeFrame` so we can equip preorder frames
with a local `Preorder` without orphan instances on arbitrary types. -/
structure ModalFrameWorld (F : ModalCompleteness.KripkeFrame.{v}) : Type v where
  val : F.W

/-- Preorder induced on `ModalFrameWorld F` by a reflexive, transitive modal frame `F`. -/
@[instance_reducible]
def modalFramePreorder (F : ModalCompleteness.KripkeFrame.{v})
    (hF : F ∈ ModalCompleteness.PreorderFrames.{v}) :
    Preorder (ModalFrameWorld F) where
  le x y := F.rel x.val y.val
  le_refl x := hF.1 x.val
  le_trans x y z := hF.2 x.val y.val z.val

/-- Interiorized persistent intuitionistic valuation induced by an arbitrary modal valuation
on a reflexive, transitive frame `F`: `w ⊩ a` iff `w ⊨ □a`. -/
def persistentValOfModal (F : ModalCompleteness.KripkeFrame.{v})
    (hF : F ∈ ModalCompleteness.PreorderFrames.{v})
    (val : F.W → α → Prop) :
    @PersistentVal (ModalFrameWorld F) (modalFramePreorder F hF) α :=
  @PersistentVal.mk (ModalFrameWorld F) (modalFramePreorder F hF) α
    (fun w a => ∀ u, F.rel w.val u → val u a)
    (fun {x y _} hxy hx u hyu => hx u (hF.2 x.val y.val u hxy hyu))

/-- **GMT Semantic Bridge (Modal `S4` → Intuitionistic)**: on any reflexive, transitive modal
frame `F`, modal satisfaction of `gmtTrans φ` under `val` coincides with intuitionistic
forcing of `φ` under the interiorized persistent valuation `persistentValOfModal F hF val`. -/
theorem satisfies_gmtTrans_iff_forces (F : ModalCompleteness.KripkeFrame.{v})
    (hF : F ∈ ModalCompleteness.PreorderFrames.{v})
    (val : F.W → α → Prop) (w : F.W) (φ : IPCFormula α) :
    ModalCompleteness.Satisfies ⟨F, val⟩ w (gmtTrans φ) ↔
      @Forces (ModalFrameWorld F) (modalFramePreorder F hF) α
        (persistentValOfModal F hF val) ⟨w⟩ φ := by
  induction φ generalizing w with
  | atom a =>
    simp only [gmtTrans, ModalCompleteness.satisfies_box, ModalCompleteness.satisfies_atom]
    rfl
  | bot => rfl
  | and φ ψ ihφ ihψ =>
    simp only [gmtTrans, ModalCompleteness.satisfies_and, Forces, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [gmtTrans, ModalCompleteness.satisfies_or, Forces, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [gmtTrans, ModalCompleteness.satisfies_box, ModalCompleteness.satisfies_imp, Forces]
    constructor
    · intro h ⟨u⟩ hwu hφ
      exact (ihψ u).1 (h u hwu ((ihφ u).2 hφ))
    · intro h u hwu hφ
      exact (ihψ u).2 (h ⟨u⟩ hwu ((ihφ u).1 hφ))

/-- Modal Kripke frame associated to a preordered intuitionistic Kripke frame `(W, ≤)`. -/
abbrev modalFrameOfPreorder (W : Type v) [Preorder W] : ModalCompleteness.KripkeFrame.{v} where
  W := W
  rel := (· ≤ ·)

theorem modalFrameOfPreorder_mem (W : Type v) [Preorder W] :
    modalFrameOfPreorder W ∈ ModalCompleteness.PreorderFrames.{v} :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_trans⟩

/-- **GMT Semantic Bridge (Intuitionistic → Modal `S4`)**: on any intuitionistic Kripke model
`(W, ≤, V)`, forcing of `φ` coincides with modal satisfaction of `gmtTrans φ` on
`⟨modalFrameOfPreorder W, V.val⟩`. -/
theorem forces_iff_satisfies_gmtTrans {W : Type v} [Preorder W]
    (V : PersistentVal W α) (w : W) (φ : IPCFormula α) :
    Forces V w φ ↔
      ModalCompleteness.Satisfies ⟨modalFrameOfPreorder W, V.val⟩ w (gmtTrans φ) := by
  induction φ generalizing w with
  | atom a =>
    simp only [gmtTrans, forces_atom, ModalCompleteness.satisfies_box,
      ModalCompleteness.satisfies_atom, modalFrameOfPreorder]
    exact ⟨fun h u hwu => V.mono hwu h, fun h => h w le_rfl⟩
  | bot => rfl
  | and φ ψ ihφ ihψ =>
    rw [gmtTrans, forces_and, ModalCompleteness.satisfies_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    rw [gmtTrans, forces_or, ModalCompleteness.satisfies_or, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [gmtTrans, forces_imp, ModalCompleteness.satisfies_box,
      ModalCompleteness.satisfies_imp, modalFrameOfPreorder]
    constructor
    · intro h u hwu hφ
      exact (ihψ u).1 (h u hwu ((ihφ u).2 hφ))
    · intro h u hwu hφ
      exact (ihψ u).2 (h u hwu ((ihφ u).1 hφ))

/-- Semantic equivalence between `S4` consequence of `gmtTrans` on preorder frames and
intuitionistic Kripke consequence on preorders. -/
theorem semConseq_S4_gmtTrans_iff {Γ : Set (IPCFormula α)} {φ : IPCFormula α} :
    ModalCompleteness.SemConseq ModalCompleteness.PreorderFrames.{v} (gmtTrans '' Γ) (gmtTrans φ) ↔
      IPCSemConseq.{u, v} Γ φ := by
  constructor
  · intro hS4 W _ V w hΓ
    rw [forces_iff_satisfies_gmtTrans]
    apply hS4 (modalFrameOfPreorder W) (modalFrameOfPreorder_mem W) V.val w
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (forces_iff_satisfies_gmtTrans V w ψ).1 (hΓ ψ hψ)
  · intro hIPC F hF val w hΓ
    rw [satisfies_gmtTrans_iff_forces F hF val w φ]
    exact @hIPC (ModalFrameWorld F) (modalFramePreorder F hF)
      (persistentValOfModal F hF val) ⟨w⟩ fun ψ hψ =>
        (satisfies_gmtTrans_iff_forces F hF val w ψ).1 (hΓ (gmtTrans ψ) ⟨ψ, hψ, rfl⟩)

/-- **Strong Gödel–McKinsey–Tarski Faithful Embedding (`IPC ↪ S4`)**:
`Γ ⊢_IPC φ ↔ T '' Γ ⊢_S4 T(φ)`. -/
theorem gmt_strong_faithful_embedding {Γ : Set (IPCFormula α)} {φ : IPCFormula α} :
    IPCDeduces Γ φ ↔
      ModalCompleteness.ProvableFrom ModalCompleteness.LogicS4 (gmtTrans '' Γ) (gmtTrans φ) := by
  rw [ipcDeduces_iff_semConseq_preorders,
      ModalCompleteness.provableFrom_S4_iff_semConseq,
      semConseq_S4_gmtTrans_iff]

/-- **Gödel–McKinsey–Tarski Faithful Embedding Theorem (`IPC ↪ S4`)** (Gödel 1933; McKinsey &
Tarski 1948): a formula `φ` is provable in intuitionistic propositional logic `IPC` if and
only if its box-translation `gmtTrans φ` is provable in modal logic `S4`:
`⊢_IPC φ ↔ ⊢_S4 T(φ)`. -/
theorem gmt_faithful_embedding {φ : IPCFormula α} :
    IPCProvable φ ↔ ModalCompleteness.Provable ModalCompleteness.LogicS4 (gmtTrans φ) := by
  rw [← ipcDeduces_empty_iff, ← ModalCompleteness.provableFrom_empty_iff,
      gmt_strong_faithful_embedding, Set.image_empty]

end GMTEmbedding

end TruthMines.Core.Logic.IntuitionisticKripke
