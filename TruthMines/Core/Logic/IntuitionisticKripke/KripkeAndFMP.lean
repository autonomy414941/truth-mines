/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Logic.IntuitionisticKripke.SyntaxAndHeyting
public import Mathlib.Data.Finset.Basic
import Mathlib.Order.Zorn
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.IntuitionisticKripke

universe u v

/-!
# Intuitionistic Kripke Semantics, Completeness, Filtration, FMP, Decidability, and Disjunction Property

This module develops Kripke semantics for propositional intuitionistic logic (`IPC`) directly
over Mathlib `Preorder` and `PartialOrder` frames:
* Persistent valuations (`PersistentVal`), Kripke forcing (`Forces`), persistence (`forces_mono`),
  order-isomorphism invariance (`forces_of_orderIso`), correspondence with the Alexandroff
  upper-set topology (`forces_iff_mem_evalOpens`), and Kripke soundness (`kripke_soundness`,
  `kripke_strong_soundness`).
* Prime theories (`PrimeTheory`), the Prime Theory Extension Lemma via Zorn's Lemma
  (`exists_primeTheory_separating`), the canonical poset Kripke model (`canonicalVal`),
  the Truth Lemma (`mem_iff_forces_canonical`), and strong/weak Kripke completeness over both
  partial orders and preorders (`ipcDeduces_iff_semConseq_posets`,
  `ipcDeduces_iff_semConseq_preorders`, `ipcProvable_iff_validOnPosets`,
  `ipcProvable_iff_validOnPreorders`).
* Subformula filtration (`FiltrationWorld`, `filtrationVal`, `filtration_lemma`) yielding a
  finite partial-order countermodel of cardinality `≤ 2 ^ (subformulas φ).card` for every
  unprovable formula (`exists_finite_poset_countermodel`), the Finite Model Property
  (`fmp_posets`, `fmp_preorders`), and a computable decision procedure (`decideIPC`,
  `decideIPC_eq_true_iff`, `decidableIPCProvable`).
* Kripke grafting (`GraftedWorld`, `graftedVal`) and the **Disjunction Property** of `IPC`
  (`disjunction_property`, `ipcProvable_or_iff`).

Standard references:
* S. Kripke, "Semantical analysis of intuitionistic logic I", in *Formal Systems and Recursive
  Functions* (North-Holland, 1965), pp. 92–130.
* A. Chagrov and M. Zakharyaschev, *Modal Logic* (Oxford University Press, 1997), Ch. 2 (§2.5;
  §2.8, Thm. 2.64) & Ch. 5 (Thm. 5.23).
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, Vol. I (North-Holland, 1988),
  Ch. 2, §5–§6.
-/

/-! ## 1. Intuitionistic Kripke Semantics, Persistence, and Soundness -/

/-- A persistent (monotone / upward-closed) propositional valuation on a preordered Kripke
frame `(W, ≤)`. -/
structure PersistentVal (W : Type v) [Preorder W] (α : Type u) : Type (max u v) where
  val : W → α → Prop
  mono : ∀ {w w' : W} {a : α}, w ≤ w' → val w a → val w' a

/-- Intuitionistic Kripke forcing `w ⊩ φ` on a preordered frame `(W, ≤)` with persistent
valuation `V`. -/
def Forces {W : Type v} [Preorder W] {α : Type u} (V : PersistentVal W α) :
    W → IPCFormula α → Prop
  | w, .atom a => V.val w a
  | _, .bot => False
  | w, .and φ ψ => Forces V w φ ∧ Forces V w ψ
  | w, .or φ ψ => Forces V w φ ∨ Forces V w ψ
  | w, .imp φ ψ => ∀ w', w ≤ w' → Forces V w' φ → Forces V w' ψ

section KripkeBasics

variable {W : Type v} [Preorder W] {α : Type u} {V : PersistentVal W α}
variable {w w' : W} {φ ψ : IPCFormula α}

@[simp] theorem forces_atom {a : α} : Forces V w (.atom a) ↔ V.val w a := Iff.rfl
@[simp] theorem forces_bot : Forces V w .bot ↔ False := Iff.rfl
@[simp] theorem forces_and : Forces V w (φ.and ψ) ↔ Forces V w φ ∧ Forces V w ψ := Iff.rfl
@[simp] theorem forces_or : Forces V w (φ.or ψ) ↔ Forces V w φ ∨ Forces V w ψ := Iff.rfl
@[simp] theorem forces_imp :
    Forces V w (φ.imp ψ) ↔ ∀ u, w ≤ u → Forces V u φ → Forces V u ψ := Iff.rfl

@[simp] theorem forces_neg : Forces V w φ.neg ↔ ∀ u, w ≤ u → ¬ Forces V u φ := Iff.rfl

@[simp] theorem forces_top : Forces V w .top := fun _ _ h => h

/-- **Persistence Lemma**: intuitionistic forcing is monotone along the preorder `≤`. -/
theorem forces_mono (hle : w ≤ w') (h : Forces V w φ) : Forces V w' φ := by
  induction φ generalizing w w' with
  | atom a => exact V.mono hle h
  | bot => exact h
  | and φ ψ ihφ ihψ => exact ⟨ihφ hle h.1, ihψ hle h.2⟩
  | or φ ψ ihφ ihψ => exact h.elim (fun h1 => Or.inl (ihφ hle h1)) (fun h2 => Or.inr (ihψ hle h2))
  | imp φ ψ _ _ => exact fun u hu hφ => h u (le_trans hle hu) hφ

/-- An intuitionistic persistent valuation induces an open-set valuation in the Alexandroff
upper-set topology `Topology.WithUpperSet W`. -/
def opensValOfPersistent (V : PersistentVal W α) :
    α → TopologicalSpace.Opens (Topology.WithUpperSet W) :=
  fun a =>
    ⟨{w | V.val (Topology.WithUpperSet.ofUpperSet w) a},
      Topology.IsUpperSet.isOpen_iff_isUpperSet.2 fun _ _ hle h =>
        V.mono (Topology.WithUpperSet.ofUpperSet_le_iff.2 hle) h⟩

/-- Exact correspondence between Kripke forcing on `(W, ≤)` and topological evaluation in the
Alexandroff upper-set topology `Topology.WithUpperSet W`. -/
theorem forces_iff_mem_evalOpens (V : PersistentVal W α) (w : W) (φ : IPCFormula α) :
    Forces V w φ ↔ Topology.WithUpperSet.toUpperSet w ∈ evalOpens (opensValOfPersistent V) φ := by
  induction φ generalizing w with
  | atom a => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ =>
    simp only [forces_and, evalOpens, evalHeyting_and, TopologicalSpace.Opens.mem_inf, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [forces_or, evalOpens, evalHeyting_or, TopologicalSpace.Opens.mem_sup, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [forces_imp, evalOpens, evalHeyting_imp, mem_himp_opens_withUpperSet]
    constructor
    · intro h u hwu hφ
      have hwu' : w ≤ Topology.WithUpperSet.ofUpperSet u :=
        Topology.WithUpperSet.ofUpperSet_le_iff.2 hwu
      exact (ihψ (Topology.WithUpperSet.ofUpperSet u)).1
        (h (Topology.WithUpperSet.ofUpperSet u) hwu'
          ((ihφ (Topology.WithUpperSet.ofUpperSet u)).2 hφ))
    · intro h u hwu hφ
      exact (ihψ u).2 (h (Topology.WithUpperSet.toUpperSet u)
        (Topology.WithUpperSet.toUpperSet_le_iff.2 hwu) ((ihφ u).1 hφ))

/-- **Kripke Soundness** for `IPCProvable`: every theorem of `IPC` is forced at every world of
every intuitionistic Kripke model. -/
theorem kripke_soundness {φ : IPCFormula α} (h : IPCProvable φ)
    (V : PersistentVal W α) (w : W) : Forces V w φ := by
  rw [forces_iff_mem_evalOpens, topological_soundness h]
  trivial

/-- **Strong Kripke Soundness** for `IPCDeduces`: if `Γ ⊢_IPC φ` and every `ψ ∈ Γ` is forced
at `w`, then `φ` is forced at `w`. -/
theorem kripke_strong_soundness {Γ : Set (IPCFormula α)} {φ : IPCFormula α}
    (h : IPCDeduces Γ φ) (V : PersistentVal W α) (w : W)
    (hΓ : ∀ ψ ∈ Γ, Forces V w ψ) : Forces V w φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | thm hthm => exact kripke_soundness hthm V w
  | mp _ _ ih1 ih2 => exact ih1 w le_rfl ih2

/-- Kripke forcing is invariant under order isomorphisms between preorders. -/
theorem forces_of_orderIso {W₁ : Type*} {W₂ : Type*} [Preorder W₁] [Preorder W₂]
    (e : W₁ ≃o W₂) (V₂ : PersistentVal W₂ α) (w : W₁) (φ : IPCFormula α) :
    Forces ⟨fun x a => V₂.val (e x) a, fun hle hx => V₂.mono (e.monotone hle) hx⟩ w φ ↔
      Forces V₂ (e w) φ := by
  induction φ generalizing w with
  | atom a => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ => simp only [forces_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [forces_or, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [forces_imp]
    constructor
    · intro h u hwu hφ
      have hwu' : w ≤ e.symm u := by
        rw [← e.le_iff_le]
        simpa using hwu
      have hφ' : Forces ⟨fun x a => V₂.val (e x) a, fun hle hx => V₂.mono (e.monotone hle) hx⟩
          (e.symm u) φ := by
        rw [ihφ]
        simpa using hφ
      have hψ' := (ihψ (e.symm u)).1 (h (e.symm u) hwu' hφ')
      simpa using hψ'
    · intro h u hwu hφ
      exact (ihψ u).2 (h (e u) (e.monotone hwu) ((ihφ u).1 hφ))

end KripkeBasics

section ValidityDefs

variable {α : Type u}

/-- Validity of `φ` on all preordered intuitionistic Kripke frames in universe `v`. -/
def ValidOnPreorders (φ : IPCFormula α) : Prop :=
  ∀ (W : Type v) [Preorder W] (V : PersistentVal W α) (w : W), Forces V w φ

/-- Validity of `φ` on all partially ordered intuitionistic Kripke frames in universe `v`. -/
def ValidOnPosets (φ : IPCFormula α) : Prop :=
  ∀ (W : Type v) [PartialOrder W] (V : PersistentVal W α) (w : W), Forces V w φ

/-- Validity of `φ` on all finite preordered intuitionistic Kripke frames in universe `v`. -/
def ValidOnFinitePreorders (φ : IPCFormula α) : Prop :=
  ∀ (W : Type v) [Preorder W] [Finite W] (V : PersistentVal W α) (w : W), Forces V w φ

/-- Validity of `φ` on all finite partially ordered intuitionistic Kripke frames in universe `v`. -/
def ValidOnFinitePosets (φ : IPCFormula α) : Prop :=
  ∀ (W : Type v) [PartialOrder W] [Finite W] (V : PersistentVal W α) (w : W), Forces V w φ

/-- Local Kripke semantic consequence over all preordered frames in universe `v`. -/
def IPCSemConseq (Γ : Set (IPCFormula α)) (φ : IPCFormula α) : Prop :=
  ∀ (W : Type v) [Preorder W] (V : PersistentVal W α) (w : W),
    (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ

/-- Local Kripke semantic consequence over all partially ordered frames in universe `v`. -/
def IPCSemConseqPosets (Γ : Set (IPCFormula α)) (φ : IPCFormula α) : Prop :=
  ∀ (W : Type v) [PartialOrder W] (V : PersistentVal W α) (w : W),
    (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ

end ValidityDefs

/-! ## 2. Prime Theories, Canonical Kripke Model, and Completeness -/

section CanonicalKripke

/-- A consistent, deductively closed, disjunctive (prime) theory of `IPC` formulas. -/
@[ext]
structure PrimeTheory (α : Type u) : Type u where
  carrier : Set (IPCFormula α)
  deductivelyClosed' : ∀ {φ}, IPCDeduces carrier φ → φ ∈ carrier
  consistent' : IPCFormula.bot ∉ carrier
  disjunctive' : ∀ {φ ψ}, φ.or ψ ∈ carrier → φ ∈ carrier ∨ ψ ∈ carrier

namespace PrimeTheory

variable {α : Type u}

instance : SetLike (PrimeTheory α) (IPCFormula α) where
  coe := PrimeTheory.carrier
  coe_injective p q h := by cases p; cases q; congr

instance : PartialOrder (PrimeTheory α) :=
  PartialOrder.lift (fun P : PrimeTheory α => P.carrier) (fun p q h => by
    cases p; cases q; congr)

theorem le_iff_subset {P Q : PrimeTheory α} : P ≤ Q ↔ P.carrier ⊆ Q.carrier := Iff.rfl

theorem deductivelyClosed (P : PrimeTheory α) {φ : IPCFormula α}
    (h : IPCDeduces P.carrier φ) : φ ∈ P :=
  P.deductivelyClosed' h

theorem consistent (P : PrimeTheory α) : IPCFormula.bot ∉ P := P.consistent'

theorem disjunctive (P : PrimeTheory α) {φ ψ : IPCFormula α}
    (h : φ.or ψ ∈ P) : φ ∈ P ∨ ψ ∈ P :=
  P.disjunctive' h

end PrimeTheory

/-- **Prime Theory Extension Lemma** (via Zorn's Lemma): whenever `Γ ⊬_IPC φ`, there exists
a prime theory `P ⊇ Γ` with `φ ∉ P`. -/
theorem exists_primeTheory_separating {α : Type u} {Γ : Set (IPCFormula α)}
    {φ : IPCFormula α} (hnot : ¬ IPCDeduces Γ φ) :
    ∃ P : PrimeTheory α, Γ ⊆ P.carrier ∧ φ ∉ P := by
  let S : Set (Set (IPCFormula α)) := {Δ | ¬ IPCDeduces Δ φ}
  have hΓS : Γ ∈ S := hnot
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch ⟨s₀, hs₀⟩
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro hded
    rcases ipcDeduces_exists_list hded with ⟨l, hl, hdl⟩
    have hex : ∀ (l' : List (IPCFormula α)),
        (∀ ψ ∈ l', ψ ∈ ⋃₀ c) → ∃ s ∈ c, ∀ ψ ∈ l', ψ ∈ s := by
      intro l'
      induction l' with
      | nil => intro _; exact ⟨s₀, hs₀, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons hd tl ih =>
        intro hl'
        rcases hl' hd (List.mem_cons_self ..) with ⟨s₁, hs₁, hhd⟩
        rcases ih (fun ψ hψ => hl' ψ (List.mem_cons_of_mem hd hψ)) with ⟨s₂, hs₂, htl⟩
        rcases hch.total hs₁ hs₂ with h12 | h21
        · refine ⟨s₂, hs₂, fun ψ hψ => ?_⟩
          rcases List.mem_cons.1 hψ with rfl | hmem
          · exact h12 hhd
          · exact htl ψ hmem
        · refine ⟨s₁, hs₁, fun ψ hψ => ?_⟩
          rcases List.mem_cons.1 hψ with rfl | hmem
          · exact hhd
          · exact h21 (htl ψ hmem)
    rcases hex l hl with ⟨s, hs, hls⟩
    exact hcS hs (ipcDeduces_mono hls hdl)
  rcases zorn_subset_nonempty S hchain Γ hΓS with ⟨M, hΓM, hMax⟩
  have hMS : ¬ IPCDeduces M φ := hMax.prop
  have hclosed : ∀ {ψ}, IPCDeduces M ψ → ψ ∈ M := by
    intro ψ hψ
    by_contra hnotmem
    have hins : IPCDeduces (insert ψ M) φ := by
      by_contra hno
      have hsub : insert ψ M ⊆ M := hMax.le_of_ge hno (Set.subset_insert ψ M)
      exact hnotmem (hsub (Set.mem_insert ψ M))
    have hMφ : IPCDeduces M φ :=
      ipcDeduces_cut hins fun χ hχ => by
        rcases hχ with rfl | hχM
        · exact hψ
        · exact .hyp hχM
    exact hMS hMφ
  have hbot : IPCFormula.bot ∉ M := fun hbot => hMS (ipcDeduces_efq (.hyp hbot))
  have hdisj : ∀ {χ₁ χ₂}, χ₁.or χ₂ ∈ M → χ₁ ∈ M ∨ χ₂ ∈ M := by
    intro χ₁ χ₂ hor
    by_contra hnotor
    push Not at hnotor
    rcases hnotor with ⟨h1, h2⟩
    have hd1 : IPCDeduces (insert χ₁ M) φ := by
      by_contra hno
      exact h1 ((hMax.le_of_ge hno (Set.subset_insert χ₁ M)) (Set.mem_insert χ₁ M))
    have hd2 : IPCDeduces (insert χ₂ M) φ := by
      by_contra hno
      exact h2 ((hMax.le_of_ge hno (Set.subset_insert χ₂ M)) (Set.mem_insert χ₂ M))
    have himp1 : IPCDeduces M (χ₁.imp φ) := deduction_theorem.1 hd1
    have himp2 : IPCDeduces M (χ₂.imp φ) := deduction_theorem.1 hd2
    exact hMS (ipcDeduces_or_elim himp1 himp2 (.hyp hor))
  have hφM : φ ∉ M := fun hφ => hMS (.hyp hφ)
  exact ⟨⟨M, hclosed, hbot, hdisj⟩, hΓM, hφM⟩

/-- The canonical persistent valuation on the poset of prime theories `PrimeTheory α`. -/
def canonicalVal (α : Type u) : PersistentVal (PrimeTheory α) α where
  val P a := IPCFormula.atom a ∈ P
  mono hle ha := hle ha

/-- **Canonical Truth Lemma**: in the canonical Kripke model on `PrimeTheory α`, a world `P`
forces a formula `φ` if and only if `φ ∈ P`. -/
theorem mem_iff_forces_canonical {α : Type u} (P : PrimeTheory α) (φ : IPCFormula α) :
    φ ∈ P ↔ Forces (canonicalVal α) P φ := by
  induction φ generalizing P with
  | atom a => rfl
  | bot => exact ⟨P.consistent, False.elim⟩
  | and φ ψ ihφ ihψ =>
    simp only [forces_and, ← ihφ, ← ihψ]
    constructor
    · intro h
      exact ⟨P.deductivelyClosed (ipcDeduces_and_left (.hyp h)),
             P.deductivelyClosed (ipcDeduces_and_right (.hyp h))⟩
    · rintro ⟨h1, h2⟩
      exact P.deductivelyClosed (ipcDeduces_and_intro (.hyp h1) (.hyp h2))
  | or φ ψ ihφ ihψ =>
    simp only [forces_or, ← ihφ, ← ihψ]
    constructor
    · exact P.disjunctive
    · rintro (h1 | h2)
      · exact P.deductivelyClosed (ipcDeduces_or_left (.hyp h1))
      · exact P.deductivelyClosed (ipcDeduces_or_right (.hyp h2))
  | imp φ ψ ihφ ihψ =>
    simp only [forces_imp]
    constructor
    · intro h Q hPQ hφ
      have himp : φ.imp ψ ∈ Q := hPQ h
      have hφQ : φ ∈ Q := (ihφ Q).2 hφ
      exact (ihψ Q).1 (Q.deductivelyClosed (.mp (.hyp himp) (.hyp hφQ)))
    · intro h
      by_contra hnot
      have hnotded : ¬ IPCDeduces (insert φ P.carrier) ψ := by
        intro hded
        exact hnot (P.deductivelyClosed (deduction_theorem.1 hded))
      rcases exists_primeTheory_separating hnotded with ⟨Q, hsub, hψQ⟩
      have hPQ : P ≤ Q := fun χ hχ => hsub (Set.mem_insert_of_mem φ hχ)
      have hφQ : φ ∈ Q := hsub (Set.mem_insert φ P.carrier)
      exact hψQ ((ihψ Q).2 (h Q hPQ ((ihφ Q).1 hφQ)))

/-- **Strong Kripke Completeness over Partial Orders**: `Γ ⊨_posets φ → Γ ⊢_IPC φ`. -/
theorem ipc_strong_completeness_posets {α : Type u} {Γ : Set (IPCFormula α)}
    {φ : IPCFormula α} (h : IPCSemConseqPosets.{u, u} Γ φ) : IPCDeduces Γ φ := by
  by_contra hnot
  rcases exists_primeTheory_separating hnot with ⟨P, hΓP, hφP⟩
  have hforcesΓ : ∀ ψ ∈ Γ, Forces (canonicalVal α) P ψ :=
    fun ψ hψ => (mem_iff_forces_canonical P ψ).1 (hΓP hψ)
  have hforcesφ : Forces (canonicalVal α) P φ := h (PrimeTheory α) (canonicalVal α) P hforcesΓ
  exact hφP ((mem_iff_forces_canonical P φ).2 hforcesφ)

/-- **Strong Kripke Completeness over Preorders**: `Γ ⊨_preorders φ → Γ ⊢_IPC φ`. -/
theorem ipc_strong_completeness_preorders {α : Type u} {Γ : Set (IPCFormula α)}
    {φ : IPCFormula α} (h : IPCSemConseq.{u, u} Γ φ) : IPCDeduces Γ φ :=
  ipc_strong_completeness_posets fun W _ V w hΓ => h W V w hΓ

/-- **Strong Kripke Soundness and Completeness over Partial Orders**. -/
theorem ipcDeduces_iff_semConseq_posets {α : Type u} {Γ : Set (IPCFormula α)}
    {φ : IPCFormula α} :
    IPCDeduces Γ φ ↔ IPCSemConseqPosets.{u, u} Γ φ :=
  ⟨fun h _ _ V w hΓ => kripke_strong_soundness h V w hΓ, ipc_strong_completeness_posets⟩

/-- **Strong Kripke Soundness and Completeness over Preorders**. -/
theorem ipcDeduces_iff_semConseq_preorders {α : Type u} {Γ : Set (IPCFormula α)}
    {φ : IPCFormula α} :
    IPCDeduces Γ φ ↔ IPCSemConseq.{u, u} Γ φ :=
  ⟨fun h _ _ V w hΓ => kripke_strong_soundness h V w hΓ, ipc_strong_completeness_preorders⟩

/-- **Kripke Completeness Theorem over Partial Orders**: `⊢_IPC φ` iff `φ` is valid on all
partial-order intuitionistic Kripke frames. -/
theorem ipcProvable_iff_validOnPosets {α : Type u} {φ : IPCFormula α} :
    IPCProvable φ ↔ ValidOnPosets.{u, u} φ := by
  constructor
  · intro h W _ V w
    exact kripke_soundness h V w
  · intro h
    rw [← ipcDeduces_empty_iff]
    exact ipc_strong_completeness_posets fun W _ V w _ => h W V w

/-- **Kripke Completeness Theorem over Preorders**: `⊢_IPC φ` iff `φ` is valid on all
preordered intuitionistic Kripke frames. -/
theorem ipcProvable_iff_validOnPreorders {α : Type u} {φ : IPCFormula α} :
    IPCProvable φ ↔ ValidOnPreorders.{u, u} φ := by
  constructor
  · intro h W _ V w
    exact kripke_soundness h V w
  · intro h
    rw [← ipcDeduces_empty_iff]
    exact ipc_strong_completeness_preorders fun W _ V w _ => h W V w

end CanonicalKripke

/-! ## 3. Subformula Filtration, Finite Model Property, and Decidability -/

section SubformulasAndFiltration

/-- Finite set of all subformulas of an intuitionistic formula `φ`. -/
def subformulas {α : Type u} [DecidableEq α] : IPCFormula α → Finset (IPCFormula α)
  | .atom a => {.atom a}
  | .bot => {.bot}
  | .and φ ψ => insert (.and φ ψ) (subformulas φ ∪ subformulas ψ)
  | .or φ ψ => insert (.or φ ψ) (subformulas φ ∪ subformulas ψ)
  | .imp φ ψ => insert (.imp φ ψ) (subformulas φ ∪ subformulas ψ)

/-- Finite set of all propositional atoms occurring in `φ`. -/
def atoms {α : Type u} [DecidableEq α] : IPCFormula α → Finset α
  | .atom a => {a}
  | .bot => ∅
  | .and φ ψ => atoms φ ∪ atoms ψ
  | .or φ ψ => atoms φ ∪ atoms ψ
  | .imp φ ψ => atoms φ ∪ atoms ψ

theorem mem_subformulas_self {α : Type u} [DecidableEq α] (φ : IPCFormula α) :
    φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

/-- Subformula closure predicate for a finite set of intuitionistic formulas. -/
def IsSubformulaClosed {α : Type u} (Φ : Finset (IPCFormula α)) : Prop :=
  (∀ φ ψ, φ.and ψ ∈ Φ → φ ∈ Φ ∧ ψ ∈ Φ) ∧
  (∀ φ ψ, φ.or ψ ∈ Φ → φ ∈ Φ ∧ ψ ∈ Φ) ∧
  (∀ φ ψ, φ.imp ψ ∈ Φ → φ ∈ Φ ∧ ψ ∈ Φ)

theorem isSubformulaClosed_union {α : Type u} [DecidableEq α]
    {Φ₁ Φ₂ : Finset (IPCFormula α)}
    (h1 : IsSubformulaClosed Φ₁) (h2 : IsSubformulaClosed Φ₂) :
    IsSubformulaClosed (Φ₁ ∪ Φ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ h
    rcases Finset.mem_union.1 h with h' | h'
    · exact ⟨Finset.mem_union_left _ (h1.1 φ ψ h').1, Finset.mem_union_left _ (h1.1 φ ψ h').2⟩
    · exact ⟨Finset.mem_union_right _ (h2.1 φ ψ h').1, Finset.mem_union_right _ (h2.1 φ ψ h').2⟩
  · intro φ ψ h
    rcases Finset.mem_union.1 h with h' | h'
    · exact ⟨Finset.mem_union_left _ (h1.2.1 φ ψ h').1,
        Finset.mem_union_left _ (h1.2.1 φ ψ h').2⟩
    · exact ⟨Finset.mem_union_right _ (h2.2.1 φ ψ h').1,
        Finset.mem_union_right _ (h2.2.1 φ ψ h').2⟩
  · intro φ ψ h
    rcases Finset.mem_union.1 h with h' | h'
    · exact ⟨Finset.mem_union_left _ (h1.2.2 φ ψ h').1,
        Finset.mem_union_left _ (h1.2.2 φ ψ h').2⟩
    · exact ⟨Finset.mem_union_right _ (h2.2.2 φ ψ h').1,
        Finset.mem_union_right _ (h2.2.2 φ ψ h').2⟩

theorem isSubformulaClosed_subformulas {α : Type u} [DecidableEq α] (φ : IPCFormula α) :
    IsSubformulaClosed (subformulas φ) := by
  induction φ with
  | atom a =>
    refine ⟨?_, ?_, ?_⟩ <;> intro ψ χ h <;> simp [subformulas] at h
  | bot =>
    refine ⟨?_, ?_, ?_⟩ <;> intro ψ χ h <;> simp [subformulas] at h
  | and φ₁ φ₂ ih1 ih2 =>
    have hu := isSubformulaClosed_union ih1 ih2
    refine ⟨?_, ?_, ?_⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_subformulas_self _)),
               Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_subformulas_self _))⟩
      · exact ⟨Finset.mem_insert_of_mem (hu.1 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.1 ψ χ hmem).2⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
      · exact ⟨Finset.mem_insert_of_mem (hu.2.1 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.2.1 ψ χ hmem).2⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
      · exact ⟨Finset.mem_insert_of_mem (hu.2.2 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.2.2 ψ χ hmem).2⟩
  | or φ₁ φ₂ ih1 ih2 =>
    have hu := isSubformulaClosed_union ih1 ih2
    refine ⟨?_, ?_, ?_⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
      · exact ⟨Finset.mem_insert_of_mem (hu.1 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.1 ψ χ hmem).2⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_subformulas_self _)),
               Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_subformulas_self _))⟩
      · exact ⟨Finset.mem_insert_of_mem (hu.2.1 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.2.1 ψ χ hmem).2⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
      · exact ⟨Finset.mem_insert_of_mem (hu.2.2 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.2.2 ψ χ hmem).2⟩
  | imp φ₁ φ₂ ih1 ih2 =>
    have hu := isSubformulaClosed_union ih1 ih2
    refine ⟨?_, ?_, ?_⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
      · exact ⟨Finset.mem_insert_of_mem (hu.1 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.1 ψ χ hmem).2⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
      · exact ⟨Finset.mem_insert_of_mem (hu.2.1 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.2.1 ψ χ hmem).2⟩
    · intro ψ χ h
      rcases Finset.mem_insert.1 h with heq | hmem
      · cases heq
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_subformulas_self _)),
               Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_subformulas_self _))⟩
      · exact ⟨Finset.mem_insert_of_mem (hu.2.2 ψ χ hmem).1,
               Finset.mem_insert_of_mem (hu.2.2 ψ χ hmem).2⟩

/-- Forcing of `φ` depends only on the valuation of atoms occurring in `φ`. -/
theorem forces_congr_atoms {W : Type v} [Preorder W] {α : Type u} [DecidableEq α]
    {V₁ V₂ : PersistentVal W α} {φ : IPCFormula α}
    (hagree : ∀ w (a : α), a ∈ atoms φ → (V₁.val w a ↔ V₂.val w a)) (w : W) :
    Forces V₁ w φ ↔ Forces V₂ w φ := by
  induction φ generalizing w with
  | atom a => exact hagree w a (Finset.mem_singleton_self a)
  | bot => rfl
  | and φ ψ ihφ ihψ =>
    simp only [forces_and]
    exact and_congr
      (ihφ (fun u a ha => hagree u a (Finset.mem_union_left _ ha)) w)
      (ihψ (fun u a ha => hagree u a (Finset.mem_union_right _ ha)) w)
  | or φ ψ ihφ ihψ =>
    simp only [forces_or]
    exact or_congr
      (ihφ (fun u a ha => hagree u a (Finset.mem_union_left _ ha)) w)
      (ihψ (fun u a ha => hagree u a (Finset.mem_union_right _ ha)) w)
  | imp φ ψ ihφ ihψ =>
    simp only [forces_imp]
    refine forall_congr' fun u => imp_congr_right fun _ => imp_congr ?_ ?_
    · exact ihφ (fun x a ha => hagree x a (Finset.mem_union_left _ ha)) u
    · exact ihψ (fun x a ha => hagree x a (Finset.mem_union_right _ ha)) u

/-- Filtration equivalence relation induced by a finite set `Φ` of formulas. -/
def filtrationSetoid {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) : Setoid W where
  r w u := ∀ χ ∈ Φ, Forces V w χ ↔ Forces V u χ
  iseqv :=
    { refl := fun _ _ _ => Iff.rfl
      symm := fun h χ hχ => (h χ hχ).symm
      trans := fun h1 h2 χ hχ => (h1 χ hχ).trans (h2 χ hχ) }

/-- Quotient world type of an intuitionistic filtration. -/
@[ext]
structure FiltrationWorld {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) : Type v where
  val : Quotient (filtrationSetoid V Φ)

/-- Projection of a world into its filtration equivalence class. -/
def filtrationMk {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) (w : W) :
    FiltrationWorld V Φ :=
  ⟨Quotient.mk (filtrationSetoid V Φ) w⟩

/-- The canonical filtration order `[w] ≤ [u] ↔ ∀ χ ∈ Φ, w ⊩ χ → u ⊩ χ`, which is
automatically a **partial order** (`PartialOrder`) on `FiltrationWorld V Φ`. -/
def filtrationLE {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) :
    FiltrationWorld V Φ → FiltrationWorld V Φ → Prop :=
  fun x y =>
    @Quotient.lift₂ _ _ _ (filtrationSetoid V Φ) (filtrationSetoid V Φ)
      (fun w u => ∀ χ ∈ Φ, Forces V w χ → Forces V u χ)
      (fun _ _ _ _ h1 h2 => propext
        ⟨fun h χ hχ hw => (h2 χ hχ).1 (h χ hχ ((h1 χ hχ).2 hw)),
         fun h χ hχ hw => (h2 χ hχ).2 (h χ hχ ((h1 χ hχ).1 hw))⟩)
      x.val y.val

instance instPartialOrderFiltrationWorld {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) :
    PartialOrder (FiltrationWorld V Φ) where
  le := filtrationLE V Φ
  le_refl x := by
    rcases x with ⟨q⟩
    induction q using Quotient.ind with
    | _ w => exact fun _ _ h => h
  le_trans x y z hxy hyz := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩; rcases z with ⟨qz⟩
    induction qx using Quotient.ind with
    | _ w =>
      induction qy using Quotient.ind with
      | _ u =>
        induction qz using Quotient.ind with
        | _ t => exact fun χ hχ hw => hyz χ hχ (hxy χ hχ hw)
  le_antisymm x y hxy hyx := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ w =>
      induction qy using Quotient.ind with
      | _ u => exact FiltrationWorld.ext (Quotient.sound fun χ hχ => ⟨hxy χ hχ, hyx χ hχ⟩)

/-- Persistent valuation on the filtered poset `FiltrationWorld V Φ`. -/
def filtrationVal {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) :
    PersistentVal (FiltrationWorld V Φ) α where
  val q a :=
    @Quotient.lift _ _ (filtrationSetoid V Φ)
      (fun w => IPCFormula.atom a ∈ Φ ∧ V.val w a)
      (fun _ _ h => propext
        ⟨fun ⟨hm, hv⟩ => ⟨hm, (h (.atom a) hm).1 hv⟩,
         fun ⟨hm, hv⟩ => ⟨hm, (h (.atom a) hm).2 hv⟩⟩)
      q.val
  mono {x y a} hle hx := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ w =>
      induction qy using Quotient.ind with
      | _ u => exact ⟨hx.1, hle (.atom a) hx.1 hx.2⟩

/-- **Intuitionistic Filtration Lemma**: for every formula `χ` in a subformula-closed finite
set `Φ`, forcing of `χ` is preserved between `(W, V)` and its finite partial-order filtration
`(FiltrationWorld V Φ, filtrationVal V Φ)`. -/
theorem filtration_lemma {W : Type v} [Preorder W] {α : Type u}
    {V : PersistentVal W α} {Φ : Finset (IPCFormula α)}
    (hΦ : IsSubformulaClosed Φ) (w : W) {χ : IPCFormula α} (hχ : χ ∈ Φ) :
    Forces (filtrationVal V Φ) (filtrationMk V Φ w) χ ↔ Forces V w χ := by
  induction χ generalizing w with
  | atom a =>
    change (IPCFormula.atom a ∈ Φ ∧ V.val w a) ↔ V.val w a
    exact ⟨And.right, fun h => ⟨hχ, h⟩⟩
  | bot => rfl
  | and ψ₁ ψ₂ ih1 ih2 =>
    have ⟨h1, h2⟩ := hΦ.1 ψ₁ ψ₂ hχ
    simp only [forces_and, ih1 w h1, ih2 w h2]
  | or ψ₁ ψ₂ ih1 ih2 =>
    have ⟨h1, h2⟩ := hΦ.2.1 ψ₁ ψ₂ hχ
    simp only [forces_or, ih1 w h1, ih2 w h2]
  | imp ψ₁ ψ₂ ih1 ih2 =>
    have ⟨h1, h2⟩ := hΦ.2.2 ψ₁ ψ₂ hχ
    simp only [forces_imp]
    constructor
    · intro h u hwu hψ₁
      have hle : filtrationMk V Φ w ≤ filtrationMk V Φ u :=
        fun θ _ hθ => forces_mono hwu hθ
      exact (ih2 u h2).1 (h (filtrationMk V Φ u) hle ((ih1 u h1).2 hψ₁))
    · intro h q hle hψ₁
      rcases q with ⟨qu⟩
      induction qu using Quotient.ind with
      | _ u =>
        have himpu : Forces V u (ψ₁.imp ψ₂) := hle (ψ₁.imp ψ₂) hχ h
        have hψ₁u : Forces V u ψ₁ := (ih1 u h1).1 hψ₁
        exact (ih2 u h2).2 (himpu u le_rfl hψ₁u)

/-- Injection of `FiltrationWorld V Φ` into the finite function space `Φ → Bool`. -/
noncomputable def filtrationCode {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) :
    FiltrationWorld V Φ → (Φ → Bool) :=
  fun q =>
    @Quotient.lift _ _ (filtrationSetoid V Φ)
      (fun w (χ : Φ) => @decide (Forces V w χ.1) (Classical.propDecidable _))
      (fun _ _ h => by
        funext ⟨χ, hχ⟩
        exact decide_eq_decide.2 (h χ hχ))
      q.val

theorem filtrationCode_injective {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) :
    Function.Injective (filtrationCode V Φ) := by
  rintro ⟨qx⟩ ⟨qy⟩ heq
  induction qx using Quotient.ind with
  | _ w =>
    induction qy using Quotient.ind with
    | _ u =>
      apply FiltrationWorld.ext
      apply Quotient.sound
      intro χ hχ
      have hval := congrFun heq ⟨χ, hχ⟩
      exact decide_eq_decide.1 hval

/-- Every filtration quotient has finitely many worlds. -/
theorem finite_filtrationWorld {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) :
    Finite (FiltrationWorld V Φ) :=
  Finite.of_injective (filtrationCode V Φ) (filtrationCode_injective V Φ)

/-- Exponential cardinality bound `Nat.card (FiltrationWorld V Φ) ≤ 2 ^ Φ.card`. -/
theorem card_filtrationWorld_le {W : Type v} [Preorder W] {α : Type u}
    (V : PersistentVal W α) (Φ : Finset (IPCFormula α)) :
    Nat.card (FiltrationWorld V Φ) ≤ 2 ^ Φ.card := by
  classical
  have : Finite (FiltrationWorld V Φ) := finite_filtrationWorld V Φ
  have hle : Nat.card (FiltrationWorld V Φ) ≤ Nat.card (Φ → Bool) :=
    Nat.card_le_card_of_injective (filtrationCode V Φ) (filtrationCode_injective V Φ)
  have hcard : Nat.card (Φ → Bool) = 2 ^ Φ.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  omega

/-- Auxiliary carrier type in universe `v` with no preexisting order instance, used to
transfer finite partial-order frames cleanly across universes. -/
structure FiniteTransferWorld (n : Nat) : Type v where
  idx : ULift.{v} (Fin n)

/-- **Quantitative Finite Countermodel Theorem**: every unprovable formula `φ` of `IPC` is
refuted in a finite partially ordered Kripke frame in any universe `v` with at most
`2 ^ (subformulas φ).card` worlds. -/
theorem exists_finite_poset_countermodel {α : Type u} [DecidableEq α] {φ : IPCFormula α}
    (hnot : ¬ IPCProvable φ) :
    ∃ (W : Type v) (_ : PartialOrder W) (_ : Finite W) (V : PersistentVal W α) (w : W),
      Nat.card W ≤ 2 ^ (subformulas φ).card ∧ ¬ Forces V w φ := by
  have hnotded : ¬ IPCDeduces (∅ : Set (IPCFormula α)) φ := by
    rwa [ipcDeduces_empty_iff]
  rcases exists_primeTheory_separating hnotded with ⟨P, _, hφP⟩
  let Φ := subformulas φ
  let Q := FiltrationWorld (canonicalVal α) Φ
  have : Finite Q := finite_filtrationWorld (canonicalVal α) Φ
  have : Fintype Q := Fintype.ofFinite Q
  let e0 : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let eWrap : FiniteTransferWorld.{v} (Fintype.card Q) ≃ Fin (Fintype.card Q) :=
    { toFun := fun x => x.idx.down
      invFun := fun i => ⟨ULift.up i⟩
      left_inv := fun ⟨⟨_⟩⟩ => rfl
      right_inv := fun _ => rfl }
  let e : FiniteTransferWorld.{v} (Fintype.card Q) ≃ Q := eWrap.trans e0.symm
  let instPO : PartialOrder (FiniteTransferWorld.{v} (Fintype.card Q)) :=
    PartialOrder.lift e e.injective
  let eo : @OrderIso (FiniteTransferWorld.{v} (Fintype.card Q)) Q
      instPO.toPreorder.toLE inferInstance :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  have instFin : Finite (FiniteTransferWorld.{v} (Fintype.card Q)) := Finite.of_equiv Q e.symm
  let V : @PersistentVal (FiniteTransferWorld.{v} (Fintype.card Q)) instPO.toPreorder α :=
    { val := fun x a => (filtrationVal (canonicalVal α) Φ).val (eo x) a
      mono := fun hle hx => (filtrationVal (canonicalVal α) Φ).mono (eo.monotone hle) hx }
  refine ⟨FiniteTransferWorld.{v} (Fintype.card Q), instPO, instFin, V,
    eo.symm (filtrationMk (canonicalVal α) Φ P), ?_, ?_⟩
  · rw [Nat.card_congr e]
    exact card_filtrationWorld_le (canonicalVal α) Φ
  · intro hforces
    have hforcesQ : Forces (filtrationVal (canonicalVal α) Φ)
        (filtrationMk (canonicalVal α) Φ P) φ := by
      have h1 := (@forces_of_orderIso α (FiniteTransferWorld.{v} (Fintype.card Q)) Q
        instPO.toPreorder inferInstance eo (filtrationVal (canonicalVal α) Φ)
        (eo.symm (filtrationMk (canonicalVal α) Φ P)) φ).1 hforces
      simpa using h1
    have hforcesP : Forces (canonicalVal α) P φ :=
      (filtration_lemma (isSubformulaClosed_subformulas φ) P (mem_subformulas_self φ)).1 hforcesQ
    exact hφP ((mem_iff_forces_canonical P φ).2 hforcesP)

/-- **Finite Model Property (Partial Orders)**: `⊢_IPC φ` iff `φ` is valid on all finite
partial-order Kripke frames in any universe `v`. -/
theorem fmp_posets {α : Type u} {φ : IPCFormula α} :
    IPCProvable φ ↔ ValidOnFinitePosets.{u, v} φ := by
  constructor
  · intro h W _ _ V w
    exact kripke_soundness h V w
  · intro hvalid
    classical
    by_contra hnot
    rcases exists_finite_poset_countermodel.{u, v} hnot with ⟨W, _, _, V, w, _, hnf⟩
    exact hnf (hvalid W V w)

/-- **Finite Model Property (Preorders)**: `⊢_IPC φ` iff `φ` is valid on all finite
preordered Kripke frames in any universe `v`. -/
theorem fmp_preorders {α : Type u} {φ : IPCFormula α} :
    IPCProvable φ ↔ ValidOnFinitePreorders.{u, v} φ := by
  constructor
  · intro h W _ _ V w
    exact kripke_soundness h V w
  · intro hvalid
    exact fmp_posets.{u, v}.2 fun W _ _ V w => hvalid W V w

/-! ### Computable Decision Procedure from the Finite Model Property -/

/-- Computable Boolean evaluation of an intuitionistic formula at a world `w : Fin n` of a
finite Kripke model `(Fin n, R, v)`. -/
def evalFinModel {α : Type u} (n : Nat) (R : Fin n → Fin n → Bool) (v : Fin n → α → Bool) :
    Fin n → IPCFormula α → Bool
  | w, .atom a => v w a
  | _, .bot => false
  | w, .and φ ψ => evalFinModel n R v w φ && evalFinModel n R v w ψ
  | w, .or φ ψ => evalFinModel n R v w φ || evalFinModel n R v w ψ
  | w, .imp φ ψ =>
      (List.finRange n).all fun u =>
        !R w u || !evalFinModel n R v u φ || evalFinModel n R v u ψ

/-- Wrapper on `Fin n` carrying an arbitrary Boolean relation `R` as its preorder without
clashing with the standard linear order on `Fin n`. -/
structure BoolRelWorld (n : Nat) where
  idx : Fin n

/-- Preorder on `BoolRelWorld n` induced by a reflexive transitive Boolean relation `R`. -/
@[instance_reducible]
def boolRelPreorder {n : Nat} (R : Fin n → Fin n → Bool)
    (hrefl : ∀ x, R x x = true)
    (htrans : ∀ x y z, R x y = true → R y z = true → R x z = true) :
    Preorder (BoolRelWorld n) where
  le x y := R x.idx y.idx = true
  le_refl x := hrefl x.idx
  le_trans x y z := htrans x.idx y.idx z.idx

/-- Persistent valuation on `BoolRelWorld n` induced by a monotone Boolean valuation `v`. -/
def boolRelVal {α : Type u} {n : Nat} (R : Fin n → Fin n → Bool)
    (hrefl : ∀ x, R x x = true)
    (htrans : ∀ x y z, R x y = true → R y z = true → R x z = true)
    (v : Fin n → α → Bool)
    (hmono : ∀ x y a, R x y = true → v x a = true → v y a = true) :
    @PersistentVal (BoolRelWorld n) (boolRelPreorder R hrefl htrans) α :=
  @PersistentVal.mk (BoolRelWorld n) (boolRelPreorder R hrefl htrans) α
    (fun x a => v x.idx a = true)
    (fun hle hx => hmono _ _ _ hle hx)

/-- Equivalence between computable `evalFinModel` and propositional `Forces` for any reflexive
transitive Boolean relation `R : Fin n → Fin n → Bool` and persistent valuation `v`. -/
theorem evalFinModel_eq_true_iff {α : Type u} {n : Nat}
    (R : Fin n → Fin n → Bool)
    (hrefl : ∀ x, R x x = true)
    (htrans : ∀ x y z, R x y = true → R y z = true → R x z = true)
    (v : Fin n → α → Bool)
    (hmono : ∀ x y a, R x y = true → v x a = true → v y a = true)
    (w : Fin n) (φ : IPCFormula α) :
    evalFinModel n R v w φ = true ↔
      @Forces (BoolRelWorld n) (boolRelPreorder R hrefl htrans) α
        (boolRelVal R hrefl htrans v hmono) ⟨w⟩ φ := by
  induction φ generalizing w with
  | atom a => simp [evalFinModel, Forces, boolRelVal]
  | bot => simp [evalFinModel, Forces]
  | and φ ψ ihφ ihψ =>
    simp only [evalFinModel, Bool.and_eq_true, Forces, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [evalFinModel, Bool.or_eq_true, Forces, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [evalFinModel, List.all_eq_true, List.mem_finRange, forall_true_left,
      Bool.or_eq_true, Bool.not_eq_true', Forces]
    constructor
    · intro h ⟨u⟩ hwu hφ
      rcases h u with (hR | hnf) | hψ
      · exact False.elim (by rw [hwu] at hR; cases hR)
      · exact False.elim (by rw [(ihφ u).2 hφ] at hnf; cases hnf)
      · exact (ihψ u).1 hψ
    · intro h u
      cases hR : R w u with
      | false => exact Or.inl (Or.inl rfl)
      | true =>
        cases hφ : evalFinModel n R v u φ with
        | false => exact Or.inl (Or.inr rfl)
        | true => exact Or.inr ((ihψ u).2 (h ⟨u⟩ hR ((ihφ u).1 hφ)))

/-- Finite semantic validity predicate for `φ` over all partial orders of size at most
`2 ^ (subformulas φ).card` and persistent valuations on `atoms φ`. -/
abbrev FinitePosetValid {α : Type u} [DecidableEq α] (φ : IPCFormula α) : Prop :=
  ∀ n : Fin (2 ^ (subformulas φ).card + 1),
    ∀ R : Fin n.val → Fin n.val → Bool,
      (∀ x, R x x = true) →
      (∀ x y z, R x y = true → R y z = true → R x z = true) →
      (∀ x y, R x y = true → R y x = true → x = y) →
      ∀ v : Fin n.val → (atoms φ) → Bool,
        (∀ x y a, R x y = true → v x a = true → v y a = true) →
        ∀ w : Fin n.val,
          evalFinModel n.val R
            (fun u a => if h : a ∈ atoms φ then v u ⟨a, h⟩ else false) w φ = true

/-- Computable `Decidable` instance for `FinitePosetValid φ`. -/
def decidableFinitePosetValid {α : Type u} [DecidableEq α] (φ : IPCFormula α) :
    Decidable (FinitePosetValid φ) :=
  @Fintype.decidableForallFintype (Fin (2 ^ (subformulas φ).card + 1)) _
    (fun n =>
      @Fintype.decidableForallFintype (Fin n.val → Fin n.val → Bool) _
        (fun R => by
          have : Decidable (∀ x, R x x = true) := Fintype.decidableForallFintype
          have : Decidable (∀ x y z, R x y = true → R y z = true → R x z = true) := inferInstance
          have : Decidable (∀ x y, R x y = true → R y x = true → x = y) := inferInstance
          have : Decidable (∀ v : Fin n.val → (atoms φ) → Bool,
              (∀ x y a, R x y = true → v x a = true → v y a = true) →
              ∀ w : Fin n.val,
                evalFinModel n.val R
                  (fun u a => if h : a ∈ atoms φ then v u ⟨a, h⟩ else false) w φ = true) :=
            @Fintype.decidableForallFintype (Fin n.val → (atoms φ) → Bool) _
              (fun v => by
                have : Decidable (∀ x y a, R x y = true → v x a = true → v y a = true) :=
                  inferInstance
                have : Decidable (∀ w : Fin n.val,
                    evalFinModel n.val R
                      (fun u a => if h : a ∈ atoms φ then v u ⟨a, h⟩ else false) w φ = true) :=
                  inferInstance
                exact inferInstance)
              inferInstance
          exact inferInstance)
        inferInstance)
    inferInstance

/-- Computable decidability witness for `IPCProvable φ` via exhaustive bounded finite poset
search over models of size at most `2 ^ (subformulas φ).card` (serving as a formal proof of
decidability rather than a practical runtime solver). -/
def decideIPC {α : Type u} [DecidableEq α] (φ : IPCFormula α) : Bool :=
  @decide (FinitePosetValid φ) (decidableFinitePosetValid φ)

/-- Exact equivalence between `IPCProvable φ` and `FinitePosetValid φ`. -/
theorem ipcProvable_iff_finitePosetValid {α : Type u} [DecidableEq α] (φ : IPCFormula α) :
    IPCProvable φ ↔ FinitePosetValid φ := by
  constructor
  · intro h n R hrefl htrans _ v hmono w
    let vExt : Fin n.val → α → Bool :=
      fun u a => if ha : a ∈ atoms φ then v u ⟨a, ha⟩ else false
    have hmonoExt : ∀ x y a, R x y = true → vExt x a = true → vExt y a = true := by
      intro x y a hxy hx
      dsimp only [vExt] at hx ⊢
      split at hx
      · next ha =>
        simp only [ha, ↓reduceDIte]
        exact hmono x y ⟨a, ha⟩ hxy hx
      · cases hx
    rw [evalFinModel_eq_true_iff R hrefl htrans vExt hmonoExt w φ]
    exact @kripke_soundness (BoolRelWorld n.val) (boolRelPreorder R hrefl htrans)
      α φ h (boolRelVal R hrefl htrans vExt hmonoExt) ⟨w⟩
  · intro hfin
    classical
    by_contra hnot
    rcases exists_finite_poset_countermodel.{u, 0} hnot with ⟨W, instPO, instFin, V, w₀, hcard, hnf⟩
    have : Fintype W := Fintype.ofFinite W
    let n : Nat := Fintype.card W
    have hn : n < 2 ^ (subformulas φ).card + 1 := by
      have : n ≤ 2 ^ (subformulas φ).card := by
        simpa [n, Nat.card_eq_fintype_card] using hcard
      omega
    let e : Fin n ≃ W := (Fintype.equivFin W).symm
    let R : Fin n → Fin n → Bool := fun x y => decide (e x ≤ e y)
    have hrefl : ∀ x, R x x = true := fun x => decide_eq_true le_rfl
    have htrans : ∀ x y z, R x y = true → R y z = true → R x z = true :=
      fun x y z h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
    have hanti : ∀ x y, R x y = true → R y x = true → x = y :=
      fun x y h1 h2 => e.injective (le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))
    let v : Fin n → (atoms φ) → Bool := fun x a => decide (V.val (e x) a.1)
    have hmono : ∀ x y a, R x y = true → v x a = true → v y a = true :=
      fun x y a hxy hx =>
        decide_eq_true (V.mono (of_decide_eq_true hxy) (of_decide_eq_true hx))
    have htrue := hfin ⟨n, hn⟩ R hrefl htrans hanti v hmono (e.symm w₀)
    let vExt : Fin n → α → Bool :=
      fun u a => if ha : a ∈ atoms φ then v u ⟨a, ha⟩ else false
    have hmonoExt : ∀ x y a, R x y = true → vExt x a = true → vExt y a = true := by
      intro x y a hxy hx
      dsimp only [vExt] at hx ⊢
      split at hx
      · next ha =>
        simp only [ha, ↓reduceDIte]
        exact hmono x y ⟨a, ha⟩ hxy hx
      · cases hx
    rw [evalFinModel_eq_true_iff R hrefl htrans vExt hmonoExt (e.symm w₀) φ] at htrue
    let instPre := boolRelPreorder R hrefl htrans
    let eB : BoolRelWorld n ≃ W :=
      { toFun := fun x => e x.idx
        invFun := fun y => ⟨e.symm y⟩
        left_inv := fun ⟨x⟩ => by simp
        right_inv := fun y => e.apply_symm_apply y }
    let eo : @OrderIso (BoolRelWorld n) W instPre.toLE instPO.toPreorder.toLE :=
      { toEquiv := eB
        map_rel_iff' := fun {x y} => by
          change e x.idx ≤ e y.idx ↔ R x.idx y.idx = true
          exact (decide_eq_true_iff).symm }
    let V1 := boolRelVal R hrefl htrans vExt hmonoExt
    let V2 : @PersistentVal (BoolRelWorld n) instPre α :=
      { val := fun x a => V.val (eo x) a
        mono := fun hle hx => V.mono (eo.monotone hle) hx }
    have hcongr : @Forces (BoolRelWorld n) instPre α V1 ⟨e.symm w₀⟩ φ ↔
        @Forces (BoolRelWorld n) instPre α V2 ⟨e.symm w₀⟩ φ :=
      @forces_congr_atoms (BoolRelWorld n) instPre α _ V1 V2 φ (fun x a ha => by
        change vExt x.idx a = true ↔ V.val (e x.idx) a
        simp only [vExt, ha, ↓reduceDIte, v]
        exact decide_eq_true_iff) ⟨e.symm w₀⟩
    have hV2 : @Forces (BoolRelWorld n) instPre α V2 ⟨e.symm w₀⟩ φ := hcongr.1 htrue
    have hW : Forces V (eo ⟨e.symm w₀⟩) φ :=
      (@forces_of_orderIso α (BoolRelWorld n) W instPre instPO.toPreorder eo V ⟨e.symm w₀⟩ φ).1 hV2
    have heq : eo ⟨e.symm w₀⟩ = w₀ := e.apply_symm_apply w₀
    rw [heq] at hW
    exact hnf hW

/-- Soundness and completeness of the computable decision procedure `decideIPC`. -/
theorem decideIPC_eq_true_iff {α : Type u} [DecidableEq α] (φ : IPCFormula α) :
    decideIPC φ = true ↔ IPCProvable φ := by
  rw [decideIPC, @decide_eq_true_iff _ (decidableFinitePosetValid φ),
    ← ipcProvable_iff_finitePosetValid]

/-- Computable `Decidable` procedure for `IPCProvable φ` backed by `decideIPC`. -/
def decidableIPCProvable {α : Type u} [DecidableEq α] (φ : IPCFormula α) :
    Decidable (IPCProvable φ) :=
  decidable_of_iff (decideIPC φ = true) (decideIPC_eq_true_iff φ)

end SubformulasAndFiltration

/-! ## 4. Kripke Grafting and the Disjunction Property -/

section DisjunctionProperty

/-- Disjoint union of two Kripke frames with a fresh bottom root attached below both. -/
inductive GraftedWorld (W₁ W₂ : Type v) : Type v
  | root : GraftedWorld W₁ W₂
  | left : W₁ → GraftedWorld W₁ W₂
  | right : W₂ → GraftedWorld W₁ W₂

namespace GraftedWorld

/-- Order on `GraftedWorld W₁ W₂`: `root` lies below every world, and `left`/`right`
preserve the orders of `W₁` and `W₂` with no cross-edges. -/
def le {W₁ W₂ : Type v} [Preorder W₁] [Preorder W₂] :
    GraftedWorld W₁ W₂ → GraftedWorld W₁ W₂ → Prop
  | .root, _ => True
  | .left x, .left y => x ≤ y
  | .right x, .right y => x ≤ y
  | _, _ => False

instance instPreorder {W₁ W₂ : Type v} [Preorder W₁] [Preorder W₂] :
    Preorder (GraftedWorld W₁ W₂) where
  le := le
  le_refl x := by cases x <;> simp [le]
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp [le] at h1 h2 ⊢
    · exact le_trans h1 h2
    · exact le_trans h1 h2

/-- Persistent valuation on `GraftedWorld W₁ W₂`: `root` forces no atoms, while `left` and
`right` inherit the valuations `V₁` and `V₂`. -/
def graftedVal {W₁ W₂ : Type v} [Preorder W₁] [Preorder W₂] {α : Type u}
    (V₁ : PersistentVal W₁ α) (V₂ : PersistentVal W₂ α) :
    PersistentVal (GraftedWorld W₁ W₂) α where
  val
    | .root, _ => False
    | .left x, a => V₁.val x a
    | .right x, a => V₂.val x a
  mono {x y _} hle hx :=
    match x, y, hle, hx with
    | .root, _, _, hx => False.elim hx
    | .left _, .left _, hle, hx => V₁.mono hle hx
    | .right _, .right _, hle, hx => V₂.mono hle hx

theorem forces_left {W₁ W₂ : Type v} [Preorder W₁] [Preorder W₂] {α : Type u}
    (V₁ : PersistentVal W₁ α) (V₂ : PersistentVal W₂ α) (w : W₁) (φ : IPCFormula α) :
    Forces (graftedVal V₁ V₂) (.left w) φ ↔ Forces V₁ w φ := by
  induction φ generalizing w with
  | atom a => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ => simp only [forces_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [forces_or, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [forces_imp]
    constructor
    · intro h u hwu hφ
      exact (ihψ u).1 (h (.left u) hwu ((ihφ u).2 hφ))
    · intro h x hwx hφ
      cases x with
      | root => exact False.elim hwx
      | right _ => exact False.elim hwx
      | left u => exact (ihψ u).2 (h u hwx ((ihφ u).1 hφ))

theorem forces_right {W₁ W₂ : Type v} [Preorder W₁] [Preorder W₂] {α : Type u}
    (V₁ : PersistentVal W₁ α) (V₂ : PersistentVal W₂ α) (w : W₂) (φ : IPCFormula α) :
    Forces (graftedVal V₁ V₂) (.right w) φ ↔ Forces V₂ w φ := by
  induction φ generalizing w with
  | atom a => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ => simp only [forces_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [forces_or, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [forces_imp]
    constructor
    · intro h u hwu hφ
      exact (ihψ u).1 (h (.right u) hwu ((ihφ u).2 hφ))
    · intro h x hwx hφ
      cases x with
      | root => exact False.elim hwx
      | left _ => exact False.elim hwx
      | right u => exact (ihψ u).2 (h u hwx ((ihφ u).1 hφ))

end GraftedWorld

/-- **Disjunction Property of Intuitionistic Propositional Logic** (Gödel–Gentzen–Kleene /
Harrop; proved via Kripke grafting, Chagrov & Zakharyaschev §2.8, Thm. 2.64):
if `⊢_IPC (φ ∨ ψ)` then `⊢_IPC φ` or `⊢_IPC ψ`. -/
theorem disjunction_property {α : Type u} {φ ψ : IPCFormula α}
    (h : IPCProvable (φ.or ψ)) : IPCProvable φ ∨ IPCProvable ψ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnφ, hnψ⟩
  have h1 : ¬ ValidOnPreorders.{u, u} φ := fun hv => hnφ (ipcProvable_iff_validOnPreorders.2 hv)
  have h2 : ¬ ValidOnPreorders.{u, u} ψ := fun hv => hnψ (ipcProvable_iff_validOnPreorders.2 hv)
  simp only [ValidOnPreorders, not_forall] at h1 h2
  rcases h1 with ⟨W₁, _, V₁, w₁, hnf₁⟩
  rcases h2 with ⟨W₂, _, V₂, w₂, hnf₂⟩
  have hroot : Forces (GraftedWorld.graftedVal V₁ V₂) .root (φ.or ψ) :=
    kripke_soundness h (GraftedWorld.graftedVal V₁ V₂) .root
  rcases hroot with hφ | hψ
  · have hle : (GraftedWorld.root : GraftedWorld W₁ W₂) ≤ .left w₁ := trivial
    exact hnf₁ ((GraftedWorld.forces_left V₁ V₂ w₁ φ).1 (forces_mono hle hφ))
  · have hle : (GraftedWorld.root : GraftedWorld W₁ W₂) ≤ .right w₂ := trivial
    exact hnf₂ ((GraftedWorld.forces_right V₁ V₂ w₂ ψ).1 (forces_mono hle hψ))

/-- Full characterization of provable disjunctions in `IPC`. -/
theorem ipcProvable_or_iff {α : Type u} {φ ψ : IPCFormula α} :
    IPCProvable (φ.or ψ) ↔ IPCProvable φ ∨ IPCProvable ψ :=
  ⟨disjunction_property,
   fun h => h.elim (fun hφ => .mp (.or_left φ ψ) hφ) (fun hψ => .mp (.or_right φ ψ) hψ)⟩

/-- Law of Excluded Middle fails in `IPC` for every propositional atom `a`. -/
theorem ipc_not_provable_em {α : Type u} (a : α) :
    ¬ IPCProvable ((IPCFormula.atom a).or (IPCFormula.atom a).neg) := by
  intro h
  rcases disjunction_property h with h1 | h2
  · let V : PersistentVal Bool α :=
      { val := fun _ _ => False, mono := fun _ h => h }
    exact kripke_soundness h1 V false
  · let V : PersistentVal Bool α :=
      { val := fun _ _ => True, mono := fun _ h => h }
    exact kripke_soundness h2 V true true le_rfl trivial

end DisjunctionProperty

end TruthMines.Core.Logic.IntuitionisticKripke
