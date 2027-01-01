/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Logic.ModalCompleteness.SyntaxAndKripke
public import Mathlib.Order.Zorn

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.ModalCompleteness

universe u

/-!
# Maximal Consistent Sets, Lindenbaum's Lemma, Canonical Models, and Strong Completeness

This module builds the canonical model machinery for normal modal logics over an arbitrary
type `α : Type u` of propositional atoms:
* Consistency (`Consistent`) and maximal consistent sets (`MCS`), with standard syntactic
  closure properties.
* Lindenbaum's Extension Lemma (`exists_mcs_superset`), proved via Zorn's Lemma.
* The canonical frame and canonical model (`canonicalFrame`, `canonicalModel`), the
  Existence Lemma (`exists_canonical_succ`), and the Truth Lemma
  (`mem_iff_satisfies_canonical`).
* Canonical frame correspondence for axioms `T`, `4`, `B`, `5`, and `S5`.
* Strong and weak Kripke completeness theorems for `K`, `T`, `K4`, `S4`, and `S5`.

Standard references:
* Blackburn, de Rijke, and Venema, *Modal Logic* (Cambridge, 2001), Ch. 4.
* Chagrov and Zakharyaschev, *Modal Logic* (Oxford, 1997), Ch. 5.
-/

/-! ## 1. Consistency, Maximal Consistent Sets, and Lindenbaum's Lemma -/

section ConsistencyAndMCS

variable {α : Type u} {Λ Γ Δ : Set (ModalFormula α)} {φ ψ : ModalFormula α}

/-- A set of formulas `Γ` is `Λ`-consistent if it does not derive `⊥`. -/
def Consistent (Λ : Set (ModalFormula α)) (Γ : Set (ModalFormula α)) : Prop :=
  ¬ ProvableFrom Λ Γ .bot

/-- A set of formulas `Γ` is a `Λ`-maximal consistent set (MCS) if it is `Λ`-consistent
and has no strictly larger `Λ`-consistent superset. -/
def MCS (Λ : Set (ModalFormula α)) (Γ : Set (ModalFormula α)) : Prop :=
  Consistent Λ Γ ∧ ∀ Δ, Γ ⊆ Δ → Consistent Λ Δ → Δ = Γ

theorem consistent_of_subset (hsub : Γ ⊆ Δ) (hΔ : Consistent Λ Δ) : Consistent Λ Γ :=
  fun hbot => hΔ (provableFrom_mono hsub hbot)

theorem consistent_insert_neg_iff :
    Consistent Λ (insert φ.neg Γ) ↔ ¬ ProvableFrom Λ Γ φ := by
  constructor
  · intro hcons hprov
    apply hcons
    exact .mp (φ := φ) (.hyp (Set.mem_insert _ _))
      (provableFrom_mono (Set.subset_insert _ _) hprov)
  · intro hnot hbot
    apply hnot
    have hnn : ProvableFrom Λ Γ φ.neg.neg := deduction_theorem.1 hbot
    exact .mp (.thm (.dne φ)) hnn

theorem consistent_insert_iff :
    Consistent Λ (insert φ Γ) ↔ ¬ ProvableFrom Λ Γ φ.neg := by
  constructor
  · intro hcons hprov
    apply hcons
    exact .mp (φ := φ) (provableFrom_mono (Set.subset_insert _ _) hprov)
      (.hyp (Set.mem_insert _ _))
  · intro hnot hbot
    exact hnot (deduction_theorem.1 hbot)

theorem consistent_sUnion_chain {c : Set (Set (ModalFormula α))}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (hcons : ∀ Δ ∈ c, Consistent Λ Δ) :
    Consistent Λ (⋃₀ c) := by
  intro hbot
  rcases provableFrom_exists_list hbot with ⟨l, hl, hprov⟩
  have hex : ∃ Δ ∈ c, ∀ θ ∈ l, θ ∈ Δ := by
    clear hprov
    induction l with
    | nil =>
      rcases hne with ⟨Δ, hΔ⟩
      exact ⟨Δ, hΔ, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons a as ih =>
      rcases ih (fun θ hθ => hl θ (List.mem_cons_of_mem a hθ)) with ⟨Δ₁, hΔ₁, has⟩
      rcases hl a List.mem_cons_self with ⟨Δ₂, hΔ₂, ha⟩
      rcases hc.total hΔ₁ hΔ₂ with h12 | h21
      · refine ⟨Δ₂, hΔ₂, fun θ hθ => ?_⟩
        rcases List.mem_cons.1 hθ with rfl | hmem
        · exact ha
        · exact h12 (has θ hmem)
      · refine ⟨Δ₁, hΔ₁, fun θ hθ => ?_⟩
        rcases List.mem_cons.1 hθ with rfl | hmem
        · exact h21 ha
        · exact has θ hmem
  rcases hex with ⟨Δ, hΔ, hsub⟩
  apply hcons Δ hΔ
  exact provableFrom_mono (fun θ hθ => hsub θ hθ) ((provableFrom_list_iff l .bot).2 hprov)

/-- Lindenbaum's Extension Lemma: every `Λ`-consistent set of modal formulas extends to a
`Λ`-maximal consistent set (valid for any atom type `α : Type u`). -/
theorem exists_mcs_superset (hΓ : Consistent Λ Γ) :
    ∃ Δ, Γ ⊆ Δ ∧ MCS Λ Δ := by
  let S : Set (Set (ModalFormula α)) := {Δ | Γ ⊆ Δ ∧ Consistent Λ Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨s, hs⟩
      exact (hcS hs).1.trans (Set.subset_sUnion_of_mem hs)
    · exact consistent_sUnion_chain hc hne (fun s hs => (hcS hs).2)
  rcases zorn_subset_nonempty S hchain Γ ⟨Set.Subset.refl Γ, hΓ⟩ with ⟨M, hGM, hmax⟩
  refine ⟨M, hGM, hmax.prop.2, fun Δ hMΔ hΔ => ?_⟩
  exact Set.Subset.antisymm (hmax.le_of_ge ⟨hGM.trans hMΔ, hΔ⟩ hMΔ) hMΔ

theorem mcs_mem_of_provableFrom (h : MCS Λ Γ) (hp : ProvableFrom Λ Γ φ) : φ ∈ Γ := by
  by_contra hnot
  have hcons : Consistent Λ (insert φ Γ) := by
    rw [consistent_insert_iff]
    intro hneg
    exact h.1 (.mp hneg hp)
  have heq := h.2 (insert φ Γ) (Set.subset_insert φ Γ) hcons
  have : φ ∈ Γ := heq ▸ Set.mem_insert φ Γ
  exact hnot this

theorem mcs_mem_of_provable (h : MCS Λ Γ) (hp : Provable Λ φ) : φ ∈ Γ :=
  mcs_mem_of_provableFrom h (.thm hp)

theorem mcs_mp (h : MCS Λ Γ) (himp : φ.imp ψ ∈ Γ) (hφ : φ ∈ Γ) : ψ ∈ Γ :=
  mcs_mem_of_provableFrom h (.mp (.hyp himp) (.hyp hφ))

theorem mcs_not_bot (h : MCS Λ Γ) : ModalFormula.bot ∉ Γ :=
  fun hmem => h.1 (.hyp hmem)

theorem mcs_neg_iff (h : MCS Λ Γ) : φ.neg ∈ Γ ↔ φ ∉ Γ := by
  constructor
  · intro hneg hφ
    exact mcs_not_bot h (mcs_mp h hneg hφ)
  · intro hnot
    by_contra hneg
    have hcons : Consistent Λ (insert φ.neg Γ) := by
      rw [consistent_insert_neg_iff]
      intro hp
      exact hnot (mcs_mem_of_provableFrom h hp)
    have heq := h.2 (insert φ.neg Γ) (Set.subset_insert _ Γ) hcons
    exact hneg (heq ▸ Set.mem_insert _ Γ)

theorem mcs_imp_iff (h : MCS Λ Γ) : φ.imp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  constructor
  · intro himp hφ
    exact mcs_mp h himp hφ
  · intro hfun
    by_cases hφ : φ ∈ Γ
    · exact mcs_mp h (mcs_mem_of_provable h (.k1 ψ φ)) (hfun hφ)
    · have hneg : φ.neg ∈ Γ := (mcs_neg_iff h).2 hφ
      have hp : ProvableFrom Λ Γ (φ.imp ψ) := by
        rw [← deduction_theorem]
        have hbot : ProvableFrom Λ (insert φ Γ) .bot :=
          .mp (φ := φ) (provableFrom_mono (Set.subset_insert _ _) (.hyp hneg))
            (.hyp (Set.mem_insert _ _))
        exact .mp (.thm (provable_efq ψ)) hbot
      exact mcs_mem_of_provableFrom h hp

theorem mcs_top (h : MCS Λ Γ) : ModalFormula.top ∈ Γ :=
  (mcs_imp_iff h).2 id

theorem mcs_or_iff (h : MCS Λ Γ) : φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  rw [ModalFormula.or, mcs_imp_iff h, mcs_neg_iff h]
  tauto

theorem mcs_and_iff (h : MCS Λ Γ) : φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  rw [ModalFormula.and, mcs_neg_iff h, mcs_imp_iff h, mcs_neg_iff h]
  tauto

theorem mcs_iff_iff (h : MCS Λ Γ) : φ.iff ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  rw [ModalFormula.iff, mcs_and_iff h, mcs_imp_iff h, mcs_imp_iff h]
  tauto

/-- If `⊢_Λ θ₁ → ⋯ → θₙ → ψ` and each `θᵢ ∈ Γ` for an MCS `Γ`, then `ψ ∈ Γ`. -/
theorem mcs_mem_of_list_imp (h : MCS Λ Γ) {l : List (ModalFormula α)} {ψ : ModalFormula α}
    (hp : Provable Λ (l.foldr ModalFormula.imp ψ)) (hl : ∀ θ ∈ l, θ ∈ Γ) : ψ ∈ Γ := by
  have hmem : l.foldr ModalFormula.imp ψ ∈ Γ := mcs_mem_of_provable h hp
  clear hp
  induction l with
  | nil => exact hmem
  | cons a as ih =>
    exact ih (fun θ hθ => hl θ (List.mem_cons_of_mem a hθ))
      (mcs_mp h hmem (hl a List.mem_cons_self))

end ConsistencyAndMCS

/-! ## 2. Canonical Frame, Canonical Model, Existence Lemma, and Truth Lemma -/

section CanonicalModelConstruction

variable {α : Type u}

/-- A world in the canonical model for `Λ` is a `Λ`-maximal consistent set. -/
abbrev CanonicalWorld (Λ : Set (ModalFormula α)) := {Γ : Set (ModalFormula α) // MCS Λ Γ}

/-- The unboxed preimage `{φ | □φ ∈ Γ}`. -/
def boxPreimage (Γ : Set (ModalFormula α)) : Set (ModalFormula α) :=
  {φ | φ.box ∈ Γ}

/-- The canonical Kripke frame for a normal modal logic `Λ`:
`w R v ↔ ∀ φ, □φ ∈ w → φ ∈ v`. -/
abbrev canonicalFrame (Λ : Set (ModalFormula α)) : KripkeFrame.{u} where
  W := CanonicalWorld Λ
  rel w v := ∀ φ, φ.box ∈ w.1 → φ ∈ v.1

/-- The canonical Kripke model for a normal modal logic `Λ`. -/
abbrev canonicalModel (Λ : Set (ModalFormula α)) : KripkeModel.{u, u} α where
  frame := canonicalFrame Λ
  val w a := ModalFormula.atom a ∈ w.1

theorem canonicalRel_iff_dia {Λ : Set (ModalFormula α)} (w v : CanonicalWorld Λ) :
    (canonicalFrame Λ).rel w v ↔ ∀ φ, φ ∈ v.1 → φ.dia ∈ w.1 := by
  constructor
  · intro hwv φ hφ
    rw [ModalFormula.dia, mcs_neg_iff w.2]
    intro hbox
    have hneg : φ.neg ∈ v.1 := hwv φ.neg hbox
    exact (mcs_neg_iff v.2).1 hneg hφ
  · intro hdia φ hbox
    by_contra hnot
    have hneg : φ.neg ∈ v.1 := (mcs_neg_iff v.2).2 hnot
    have hndia : φ.neg.dia ∈ w.1 := hdia φ.neg hneg
    rw [ModalFormula.dia, mcs_neg_iff w.2] at hndia
    apply hndia
    exact mcs_mp w.2 (mcs_mem_of_provable w.2 (provable_box_mono (provable_neg_neg_intro φ))) hbox

/-- The Canonical Existence Lemma: if `□φ ∉ w`, then there exists a canonical successor `v`
of `w` with `φ ∉ v`. -/
theorem exists_canonical_succ {Λ : Set (ModalFormula α)} (w : CanonicalWorld Λ)
    {φ : ModalFormula α} (h : φ.box ∉ w.1) :
    ∃ v : CanonicalWorld Λ, (canonicalFrame Λ).rel w v ∧ φ ∉ v.1 := by
  have hcons : Consistent Λ (insert φ.neg (boxPreimage w.1)) := by
    rw [consistent_insert_neg_iff]
    intro hprov
    rcases provableFrom_exists_list hprov with ⟨l, hl, hlist⟩
    have hbox_list := provable_box_conj_imp l φ hlist
    have hmem_map : ∀ θ ∈ l.map ModalFormula.box, θ ∈ w.1 := by
      intro θ hθ
      rcases List.mem_map.1 hθ with ⟨ψ, hψ, rfl⟩
      exact hl ψ hψ
    exact h (mcs_mem_of_list_imp w.2 hbox_list hmem_map)
  rcases exists_mcs_superset hcons with ⟨Δ, hsub, hΔ⟩
  refine ⟨⟨Δ, hΔ⟩, ?_, ?_⟩
  · intro ψ hψ
    exact hsub (Set.mem_insert_of_mem _ hψ)
  · exact (mcs_neg_iff hΔ).1 (hsub (Set.mem_insert _ _))

/-- The Canonical Truth Lemma: for every formula `φ` and canonical world `w`,
`φ ∈ w ↔ canonicalModel Λ, w ⊨ φ`. -/
theorem mem_iff_satisfies_canonical (Λ : Set (ModalFormula α)) (w : CanonicalWorld Λ)
    (φ : ModalFormula α) :
    φ ∈ w.1 ↔ Satisfies (canonicalModel Λ) w φ := by
  induction φ generalizing w with
  | atom a => rfl
  | bot =>
    simp only [satisfies_bot, iff_false]
    exact mcs_not_bot w.2
  | imp φ ψ ihφ ihψ =>
    rw [mcs_imp_iff w.2, satisfies_imp, ihφ w, ihψ w]
  | box φ ih =>
    rw [satisfies_box]
    constructor
    · intro hbox v hwv
      exact (ih v).1 (hwv φ hbox)
    · intro hsat
      by_contra hnot
      rcases exists_canonical_succ w hnot with ⟨v, hwv, hv⟩
      exact hv ((ih v).2 (hsat v hwv))

end CanonicalModelConstruction

/-! ## 3. Canonical Frame Correspondence -/

section CanonicalCorrespondence

variable {α : Type u} {Λ : Set (ModalFormula α)}

theorem canonicalFrame_refl_of_T (hT : AxiomT ⊆ Λ) :
    IsReflexiveFrame (canonicalFrame Λ) := by
  intro w φ hbox
  have hax : Provable Λ (φ.box.imp φ) := .ax (hT ⟨φ, rfl⟩)
  exact mcs_mp w.2 (mcs_mem_of_provable w.2 hax) hbox

theorem canonicalFrame_trans_of_4 (h4 : Axiom4 ⊆ Λ) :
    IsTransitiveFrame (canonicalFrame Λ) := by
  intro w u v hwu huv φ hbox
  have hax : Provable Λ (φ.box.imp φ.box.box) := .ax (h4 ⟨φ, rfl⟩)
  have hbb : φ.box.box ∈ w.1 := mcs_mp w.2 (mcs_mem_of_provable w.2 hax) hbox
  exact huv φ (hwu φ.box hbb)

theorem canonicalFrame_symm_of_B (hB : AxiomB ⊆ Λ) :
    IsSymmetricFrame (canonicalFrame Λ) := by
  intro w v hwv
  rw [canonicalRel_iff_dia]
  intro φ hφ
  have hax : Provable Λ (φ.imp φ.dia.box) := .ax (hB ⟨φ, rfl⟩)
  have hboxdia : φ.dia.box ∈ w.1 := mcs_mp w.2 (mcs_mem_of_provable w.2 hax) hφ
  exact hwv φ.dia hboxdia

theorem canonicalFrame_eucl_of_5 (h5 : Axiom5 ⊆ Λ) :
    IsEuclideanFrame (canonicalFrame Λ) := by
  intro w u v hwu hwv
  rw [canonicalRel_iff_dia]
  intro φ hφ
  have hdia : φ.dia ∈ w.1 := (canonicalRel_iff_dia w v).1 hwv φ hφ
  have hax : Provable Λ (φ.dia.imp φ.dia.box) := .ax (h5 ⟨φ, rfl⟩)
  have hboxdia : φ.dia.box ∈ w.1 := mcs_mp w.2 (mcs_mem_of_provable w.2 hax) hdia
  exact hwu φ.dia hboxdia

theorem canonicalFrame_equiv_of_S5 (hS5 : LogicS5 ⊆ Λ) :
    IsEquivalenceFrame (canonicalFrame Λ) :=
  isEquivalenceFrame_of_refl_eucl
    (canonicalFrame_refl_of_T (Set.subset_union_left.trans hS5))
    (canonicalFrame_eucl_of_5 (Set.subset_union_right.trans hS5))

end CanonicalCorrespondence

/-! ## 4. Strong and Weak Kripke Completeness for `K`, `T`, `K4`, `S4`, and `S5` -/

section Completeness

variable {α : Type u}

/-- Generic strong canonical completeness: if the canonical frame of `Λ` belongs to `𝒞`,
then every semantic consequence over `𝒞` is locally derivable in `Λ`. -/
theorem strong_completeness_of_mem {Λ : Set (ModalFormula α)} {𝒞 : Set KripkeFrame.{u}}
    (hC : canonicalFrame Λ ∈ 𝒞) {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : SemConseq 𝒞 Γ φ) : ProvableFrom Λ Γ φ := by
  by_contra hnot
  have hcons : Consistent Λ (insert φ.neg Γ) := consistent_insert_neg_iff.2 hnot
  rcases exists_mcs_superset hcons with ⟨Δ, hsub, hΔ⟩
  let w : CanonicalWorld Λ := ⟨Δ, hΔ⟩
  have hsatΓ : ∀ ψ ∈ Γ, Satisfies (canonicalModel Λ) w ψ :=
    fun ψ hψ => (mem_iff_satisfies_canonical Λ w ψ).1 (hsub (Set.mem_insert_of_mem _ hψ))
  have hsatφ : Satisfies (canonicalModel Λ) w φ :=
    h (canonicalFrame Λ) hC (canonicalModel Λ).val w hsatΓ
  have hφmem : φ ∈ w.1 := (mem_iff_satisfies_canonical Λ w φ).2 hsatφ
  have hnegmem : φ.neg ∈ w.1 := hsub (Set.mem_insert _ _)
  exact (mcs_neg_iff w.2).1 hnegmem hφmem

theorem strong_completeness_K {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : SemConseq AllFrames.{u} Γ φ) : ProvableFrom LogicK Γ φ :=
  strong_completeness_of_mem (Set.mem_univ _) h

theorem provableFrom_K_iff_semConseq {Γ : Set (ModalFormula α)} {φ : ModalFormula α} :
    ProvableFrom LogicK Γ φ ↔ SemConseq AllFrames.{u} Γ φ :=
  ⟨strong_soundness_K, strong_completeness_K⟩

theorem completeness_K {φ : ModalFormula α} :
    Provable LogicK φ ↔ ValidOnClass AllFrames.{u} φ := by
  rw [← provableFrom_empty_iff, ← semConseq_empty_iff_validOnClass]
  exact provableFrom_K_iff_semConseq

theorem strong_completeness_T {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : SemConseq ReflexiveFrames.{u} Γ φ) : ProvableFrom LogicT Γ φ :=
  strong_completeness_of_mem (canonicalFrame_refl_of_T Set.Subset.rfl) h

theorem provableFrom_T_iff_semConseq {Γ : Set (ModalFormula α)} {φ : ModalFormula α} :
    ProvableFrom LogicT Γ φ ↔ SemConseq ReflexiveFrames.{u} Γ φ :=
  ⟨strong_soundness_T, strong_completeness_T⟩

theorem completeness_T {φ : ModalFormula α} :
    Provable LogicT φ ↔ ValidOnClass ReflexiveFrames.{u} φ := by
  rw [← provableFrom_empty_iff, ← semConseq_empty_iff_validOnClass]
  exact provableFrom_T_iff_semConseq

theorem strong_completeness_K4 {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : SemConseq TransitiveFrames.{u} Γ φ) : ProvableFrom LogicK4 Γ φ :=
  strong_completeness_of_mem (canonicalFrame_trans_of_4 Set.Subset.rfl) h

theorem provableFrom_K4_iff_semConseq {Γ : Set (ModalFormula α)} {φ : ModalFormula α} :
    ProvableFrom LogicK4 Γ φ ↔ SemConseq TransitiveFrames.{u} Γ φ :=
  ⟨strong_soundness_K4, strong_completeness_K4⟩

theorem completeness_K4 {φ : ModalFormula α} :
    Provable LogicK4 φ ↔ ValidOnClass TransitiveFrames.{u} φ := by
  rw [← provableFrom_empty_iff, ← semConseq_empty_iff_validOnClass]
  exact provableFrom_K4_iff_semConseq

theorem strong_completeness_S4 {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : SemConseq PreorderFrames.{u} Γ φ) : ProvableFrom LogicS4 Γ φ :=
  strong_completeness_of_mem (𝒞 := PreorderFrames.{u})
    ⟨canonicalFrame_refl_of_T Set.subset_union_left,
      canonicalFrame_trans_of_4 Set.subset_union_right⟩ h

theorem provableFrom_S4_iff_semConseq {Γ : Set (ModalFormula α)} {φ : ModalFormula α} :
    ProvableFrom LogicS4 Γ φ ↔ SemConseq PreorderFrames.{u} Γ φ :=
  ⟨strong_soundness_S4, strong_completeness_S4⟩

theorem completeness_S4 {φ : ModalFormula α} :
    Provable LogicS4 φ ↔ ValidOnClass PreorderFrames.{u} φ := by
  rw [← provableFrom_empty_iff, ← semConseq_empty_iff_validOnClass]
  exact provableFrom_S4_iff_semConseq

theorem strong_completeness_S5 {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : SemConseq EquivalenceFrames.{u} Γ φ) : ProvableFrom LogicS5 Γ φ :=
  strong_completeness_of_mem (canonicalFrame_equiv_of_S5 Set.Subset.rfl) h

theorem provableFrom_S5_iff_semConseq {Γ : Set (ModalFormula α)} {φ : ModalFormula α} :
    ProvableFrom LogicS5 Γ φ ↔ SemConseq EquivalenceFrames.{u} Γ φ :=
  ⟨strong_soundness_S5, strong_completeness_S5⟩

theorem completeness_S5 {φ : ModalFormula α} :
    Provable LogicS5 φ ↔ ValidOnClass EquivalenceFrames.{u} φ := by
  rw [← provableFrom_empty_iff, ← semConseq_empty_iff_validOnClass]
  exact provableFrom_S5_iff_semConseq

end Completeness

end TruthMines.Core.Logic.ModalCompleteness
