/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Quotients
public import TruthMines.Core.ModelTheory.CraigInterpolation.LanguageSum
import Mathlib.Order.Zorn

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.CraigInterpolation

open FirstOrder FirstOrder.Language

universe u₀ v₀ u₁ v₁ u₂ v₂ u v w

/-!
# Craig's Interpolation Theorem and Robinson's Joint Consistency Theorem

This module proves the master inseparability theorem for first-order theories over arbitrary
languages `L₀, L₁, L₂` (of unrestricted cardinality and universe levels) connected by language
homomorphisms `ι₁ : L₀ →ᴸ L₁` and `ι₂ : L₀ →ᴸ L₂`, via the symmetric Henkin witness
construction (Chang & Keisler, *Model Theory*, §2.2 Thms. 2.2.20 & 2.2.23; Hodges, *Model Theory*,
§6.6 Thms. 6.6.1 & 6.6.3; Marker, *Model Theory: An Introduction*, §4.2 Thms. 4.2.1 & 4.2.4):

1. `isSatisfiable_pushout_of_isInseparable` / `isSatisfiable_pushout_iff_isInseparable`:
   `pushoutInl '' T₁ ∪ pushoutInr '' T₂` is satisfiable iff `(T₁, T₂)` is inseparable over `L₀`.
2. `craig_interpolation_theory` (**Craig's Interpolation Theorem, Theory Form**):
   if `pushoutInl '' T₁ ∪ pushoutInr '' T₂` is unsatisfiable, there exists `θ : L₀.Sentence`
   with `T₁ ⊨ᵇ ι₁.onSentence θ` and `T₂ ⊨ᵇ (ι₂.onSentence θ).not`.
3. `craig_interpolation` (**Craig's Interpolation Theorem, Sentence Form**):
   if `{pushoutInl.onSentence φ} ⊨ᵇ pushoutInr.onSentence ψ`, there exists `θ : L₀.Sentence`
   with `{φ} ⊨ᵇ ι₁.onSentence θ` and `{ι₂.onSentence θ} ⊨ᵇ ψ`.
4. `craig_interpolation_formula` (**Craig's Interpolation Theorem, Formula Form**):
   interpolation for formulas with arbitrary free variables `α`.
5. `robinson_joint_consistency` (**Robinson's Joint Consistency Theorem**):
   if `T₀ : L₀.Theory` is complete and `T₁ : L₁.Theory`, `T₂ : L₂.Theory` are satisfiable
   theories extending `ι₁.onTheory T₀` and `ι₂.onTheory T₀`, then
   `pushoutInl.onTheory T₁ ∪ pushoutInr.onTheory T₂` is satisfiable.
-/

section LHomHelpers

private theorem onTerm_comp {L L' L'' : Language} {α : Type*}
    (g : L' →ᴸ L'') (f : L →ᴸ L') (t : L.Term α) :
    (g.comp f).onTerm t = g.onTerm (f.onTerm t) :=
  congrFun (LHom.comp_onTerm g f) t

private theorem onBoundedFormula_comp {L L' L'' : Language} {α : Type*} {k : ℕ}
    (g : L' →ᴸ L'') (f : L →ᴸ L') (φ : L.BoundedFormula α k) :
    (g.comp f).onBoundedFormula φ = g.onBoundedFormula (f.onBoundedFormula φ) :=
  congrFun (LHom.comp_onBoundedFormula g f) φ

private theorem onSentence_comp {L L' L'' : Language}
    (g : L' →ᴸ L'') (f : L →ᴸ L') (σ : L.Sentence) :
    (g.comp f).onSentence σ = g.onSentence (f.onSentence σ) :=
  congrFun (LHom.comp_onBoundedFormula g f) σ

private theorem onSentence_id {L : Language} (σ : L.Sentence) :
    (LHom.id L).onSentence σ = σ :=
  congrFun LHom.id_onBoundedFormula σ

private theorem onSentence_not {L L' : Language} (f : L →ᴸ L') (σ : L.Sentence) :
    f.onSentence σ.not = (f.onSentence σ).not :=
  rfl

private theorem onSentence_sup {L L' : Language} (f : L →ᴸ L') (σ τ : L.Sentence) :
    f.onSentence (σ ⊔ τ) = f.onSentence σ ⊔ f.onSentence τ :=
  rfl

private theorem onTheory_comp {L L' L'' : Language}
    (g : L' →ᴸ L'') (f : L →ᴸ L') (T : L.Theory) :
    g.onTheory (f.onTheory T) = (g.comp f).onTheory T := by
  ext σ
  simp only [LHom.onTheory, Set.mem_image, exists_exists_and_eq_and, onSentence_comp]

private theorem onTheory_id {L : Language} (T : L.Theory) :
    (LHom.id L).onTheory T = T := by
  ext σ
  simp only [LHom.onTheory, Set.mem_image, onSentence_id, exists_eq_right]

private theorem addConstants_onTerm_relabel_con {L L' : Language} (φ : L →ᴸ L') (C : Type*)
    {α β : Type*} (g : α → β) (c : C) :
    (φ.addConstants C).onTerm (Term.relabel g (L.con c).term) =
      Term.relabel g (L'.con c).term := by
  simp only [Constants.term, Language.con, Term.relabel, LHom.addConstants, LHom.sumMap,
    LHom.onTerm]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem addConstants_isExpansionOn {L L' : Language} (φ : L →ᴸ L') (α : Type*)
    (M : Type*) [L'.Structure M] (v : α → M) :
    @LHom.IsExpansionOn L[[α]] L'[[α]] (φ.addConstants α) M
      (@Language.withConstantsStructure L M (φ.reduct M) α (constantsOn.structure v))
      (@Language.withConstantsStructure L' M _ α (constantsOn.structure v)) := by
  let _ : L.Structure M := φ.reduct M
  let _ : (constantsOn α).Structure M := constantsOn.structure v
  exact LHom.sumMap_isExpansionOn φ (LHom.id _) M

end LHomHelpers

section Separability

variable {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- Two theories `T₁ : L₁.Theory` and `T₂ : L₂.Theory` are *separable* over `L₀` (along `ι₁, ι₂`)
if some `L₀`-sentence `θ` is entailed by `T₁` while its negation is entailed by `T₂`. -/
def IsSeparable (ι₁ : L₀ →ᴸ L₁) (ι₂ : L₀ →ᴸ L₂) (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∃ θ : L₀.Sentence, T₁ ⊨ᵇ ι₁.onSentence θ ∧ T₂ ⊨ᵇ (ι₂.onSentence θ).not

/-- Two theories `T₁ : L₁.Theory` and `T₂ : L₂.Theory` are *inseparable* over `L₀` if no
`L₀`-sentence separates them. -/
def IsInseparable (ι₁ : L₀ →ᴸ L₁) (ι₂ : L₀ →ᴸ L₂) (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ¬ IsSeparable ι₁ ι₂ T₁ T₂

theorem IsSeparable.mono {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ T₁' : L₁.Theory} {T₂ T₂' : L₂.Theory}
    (h : IsSeparable ι₁ ι₂ T₁ T₂) (h₁ : T₁ ⊆ T₁') (h₂ : T₂ ⊆ T₂') :
    IsSeparable ι₁ ι₂ T₁' T₂' := by
  rcases h with ⟨θ, hθ₁, hθ₂⟩
  refine ⟨θ, ?_, ?_⟩
  · rw [Theory.models_sentence_iff]
    intro M
    have : M ⊨ T₁ := M.is_model.mono h₁
    exact hθ₁.realize_sentence M
  · rw [Theory.models_sentence_iff]
    intro M
    have : M ⊨ T₂ := M.is_model.mono h₂
    exact hθ₂.realize_sentence M

theorem IsInseparable.mono {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ T₁' : L₁.Theory} {T₂ T₂' : L₂.Theory}
    (h : IsInseparable ι₁ ι₂ T₁' T₂') (h₁ : T₁ ⊆ T₁') (h₂ : T₂ ⊆ T₂') :
    IsInseparable ι₁ ι₂ T₁ T₂ :=
  fun hs => h (hs.mono h₁ h₂)

theorem IsSeparable.symm {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsSeparable ι₁ ι₂ T₁ T₂) :
    IsSeparable ι₂ ι₁ T₂ T₁ := by
  rcases h with ⟨θ, hθ₁, hθ₂⟩
  refine ⟨θ.not, hθ₂, ?_⟩
  rw [Theory.models_sentence_iff]
  intro M
  rw [onSentence_not, Sentence.realize_not, Sentence.realize_not, Classical.not_not]
  exact hθ₁.realize_sentence M

theorem IsInseparable.symm {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) :
    IsInseparable ι₂ ι₁ T₂ T₁ :=
  fun hs => h hs.symm

theorem IsInseparable.isSatisfiable_left {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) :
    T₁.IsSatisfiable := by
  by_contra hns
  apply h
  refine ⟨⊥, ?_, ?_⟩
  · rw [Theory.models_sentence_iff]
    intro M
    exact absurd ⟨M⟩ hns
  · rw [Theory.models_sentence_iff]
    intro M
    exact Sentence.not_realize_bot (L := L₂) M

theorem IsInseparable.isSatisfiable_right {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) :
    T₂.IsSatisfiable :=
  h.symm.isSatisfiable_left

/-- Compactness for entailment: if `T ⊨ᵇ σ`, some finite subset of `T` entails `σ`. -/
theorem exists_finset_models {L : Language.{u, v}} {T : L.Theory} {σ : L.Sentence}
    (h : T ⊨ᵇ σ) : ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ (S : L.Theory) ⊨ᵇ σ := by
  classical
  rw [Theory.models_iff_not_satisfiable, Theory.isSatisfiable_iff_isFinitelySatisfiable,
    Theory.IsFinitelySatisfiable] at h
  push Not at h
  rcases h with ⟨F, hFsub, hFns⟩
  refine ⟨F.erase σ.not, ?_, ?_⟩
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_erase] at hψ
    rcases hFsub hψ.2 with hT | hEq
    · exact hT
    · exact absurd hEq hψ.1
  · rw [Theory.models_iff_not_satisfiable]
    intro hsat
    apply hFns
    refine hsat.mono ?_
    intro ψ hψ
    by_cases hEq : ψ = σ.not
    · exact Or.inr hEq
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hEq, hψ⟩))

theorem isInseparable_iff_finset {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} :
    IsInseparable ι₁ ι₂ T₁ T₂ ↔
      ∀ (S₁ : Finset L₁.Sentence) (S₂ : Finset L₂.Sentence),
        (S₁ : L₁.Theory) ⊆ T₁ → (S₂ : L₂.Theory) ⊆ T₂ →
        IsInseparable ι₁ ι₂ (S₁ : L₁.Theory) (S₂ : L₂.Theory) := by
  refine ⟨fun h S₁ S₂ h₁ h₂ => h.mono h₁ h₂, fun h ⟨θ, hθ₁, hθ₂⟩ => ?_⟩
  rcases exists_finset_models hθ₁ with ⟨S₁, hS₁sub, hS₁mod⟩
  rcases exists_finset_models hθ₂ with ⟨S₂, hS₂sub, hS₂mod⟩
  exact h S₁ S₂ hS₁sub hS₂sub ⟨θ, hS₁mod, hS₂mod⟩

theorem IsInseparable.insert_left_or_not {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) (φ : L₁.Sentence) :
    IsInseparable ι₁ ι₂ (insert φ T₁) T₂ ∨ IsInseparable ι₁ ι₂ (insert φ.not T₁) T₂ := by
  by_contra hboth
  rw [not_or, IsInseparable, IsInseparable, Classical.not_not, Classical.not_not] at hboth
  rcases hboth with ⟨⟨θ₁, h₁, h₂⟩, ⟨θ₂, h₃, h₄⟩⟩
  apply h
  refine ⟨θ₁ ⊔ θ₂, ?_, ?_⟩
  · rw [Theory.models_sentence_iff]
    intro M
    rw [onSentence_sup, Sentence.realize_sup]
    by_cases hφ : M ⊨ φ
    · left
      have : M ⊨ insert φ T₁ := Theory.model_insert_iff.2 ⟨hφ, M.is_model⟩
      exact h₁.realize_sentence M
    · right
      have : M ⊨ insert φ.not T₁ :=
        Theory.model_insert_iff.2 ⟨(Sentence.realize_not M).2 hφ, M.is_model⟩
      exact h₃.realize_sentence M
  · rw [Theory.models_sentence_iff]
    intro M
    rw [onSentence_sup, Sentence.realize_not, Sentence.realize_sup, not_or]
    exact ⟨(Sentence.realize_not M).1 (h₂.realize_sentence M),
           (Sentence.realize_not M).1 (h₄.realize_sentence M)⟩

theorem IsInseparable.insert_right_or_not {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) (ψ : L₂.Sentence) :
    IsInseparable ι₁ ι₂ T₁ (insert ψ T₂) ∨ IsInseparable ι₁ ι₂ T₁ (insert ψ.not T₂) :=
  (h.symm.insert_left_or_not ψ).imp IsInseparable.symm IsInseparable.symm

theorem IsInseparable.of_isSatisfiable_pushout {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (hsat : ((pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂).IsSatisfiable) :
    IsInseparable ι₁ ι₂ T₁ T₂ := by
  rintro ⟨θ, hθ₁, hθ₂⟩
  rcases hsat with ⟨M⟩
  have hM₁ : M ⊨ (pushoutInl ι₁ ι₂).onTheory T₁ := M.is_model.mono Set.subset_union_left
  have hM₂ : M ⊨ (pushoutInr ι₁ ι₂).onTheory T₂ := M.is_model.mono Set.subset_union_right
  have h1 : M ⊨ (pushoutInl ι₁ ι₂).onSentence (ι₁.onSentence θ) := by
    let _ : L₁.Structure M := (pushoutInl ι₁ ι₂).reduct M
    have : M ⊨ T₁ := (LHom.onTheory_model (pushoutInl ι₁ ι₂) T₁).1 hM₁
    exact (LHom.realize_onSentence (M := M) (pushoutInl ι₁ ι₂) (ι₁.onSentence θ)).2
      (hθ₁.realize_sentence M)
  have h2 : M ⊨ ((pushoutInr ι₁ ι₂).onSentence (ι₂.onSentence θ)).not := by
    let _ : L₂.Structure M := (pushoutInr ι₁ ι₂).reduct M
    have : M ⊨ T₂ := (LHom.onTheory_model (pushoutInr ι₁ ι₂) T₂).1 hM₂
    exact (LHom.realize_onSentence (M := M) (pushoutInr ι₁ ι₂) (ι₂.onSentence θ).not).2
      (hθ₂.realize_sentence M)
  have heq : (pushoutInl ι₁ ι₂).onSentence (ι₁.onSentence θ) =
      (pushoutInr ι₁ ι₂).onSentence (ι₂.onSentence θ) := by
    rw [← onSentence_comp, ← onSentence_comp, pushoutInl_comp_eq_pushoutInr_comp]
  rw [heq] at h1
  exact (Sentence.realize_not M).1 h2 h1

end Separability

section ConstantAndWitnessExtension

variable {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- Adding fresh constant symbols `α` preserves inseparability. -/
theorem isInseparable_withConstants {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) (α : Type w) :
    IsInseparable (ι₁.addConstants α) (ι₂.addConstants α)
      ((L₁.lhomWithConstants α).onTheory T₁) ((L₂.lhomWithConstants α).onTheory T₂) := by
  classical
  rintro ⟨θ, hθ₁, hθ₂⟩
  let φ : L₀.Formula α := Formula.equivSentence.symm θ
  apply h
  refine ⟨allClosure φ, ?_, ?_⟩
  · rw [Theory.models_sentence_iff]
    intro M
    let _ : L₀.Structure M := ι₁.reduct M
    rw [LHom.realize_onSentence (M := M) ι₁ (allClosure φ), realize_allClosure_iff]
    intro v
    let _ : (constantsOn α).Structure M := constantsOn.structure v
    have hM₁ : M ⊨ (L₁.lhomWithConstants α).onTheory T₁ :=
      (LHom.onTheory_model (L₁.lhomWithConstants α) T₁).2 M.is_model
    have hsat : M ⊨ (ι₁.addConstants α).onSentence θ := hθ₁.realize_sentence M
    have hexp := addConstants_isExpansionOn ι₁ α M v
    have hreduct : @Sentence.Realize L₀[[α]] M
        (@Language.withConstantsStructure L₀ M (ι₁.reduct M) α (constantsOn.structure v)) θ :=
      (@LHom.realize_onSentence L₀[[α]] L₁[[α]] M
        (@Language.withConstantsStructure L₀ M (ι₁.reduct M) α (constantsOn.structure v))
        (@Language.withConstantsStructure L₁ M _ α (constantsOn.structure v))
        (ι₁.addConstants α) hexp θ).1 hsat
    exact (Formula.realize_equivSentence_symm (M := M) θ v).2 hreduct
  · rw [Theory.models_sentence_iff]
    intro M
    let _ : L₀.Structure M := ι₂.reduct M
    rw [Sentence.realize_not, LHom.realize_onSentence (M := M) ι₂ (allClosure φ),
      realize_allClosure_iff]
    intro hall
    let v : α → M := fun _ => Classical.arbitrary M
    let _ : (constantsOn α).Structure M := constantsOn.structure v
    have hM₂ : M ⊨ (L₂.lhomWithConstants α).onTheory T₂ :=
      (LHom.onTheory_model (L₂.lhomWithConstants α) T₂).2 M.is_model
    have hnsat : ¬ M ⊨ (ι₂.addConstants α).onSentence θ :=
      (Sentence.realize_not M).1 (hθ₂.realize_sentence M)
    have hreduct : @Sentence.Realize L₀[[α]] M
        (@Language.withConstantsStructure L₀ M (ι₂.reduct M) α (constantsOn.structure v)) θ :=
      (Formula.realize_equivSentence_symm (M := M) θ v).1 (hall v)
    have hexp := addConstants_isExpansionOn ι₂ α M v
    exact hnsat ((@LHom.realize_onSentence L₀[[α]] L₂[[α]] M
      (@Language.withConstantsStructure L₀ M (ι₂.reduct M) α (constantsOn.structure v))
      (@Language.withConstantsStructure L₂ M _ α (constantsOn.structure v))
      (ι₂.addConstants α) hexp θ).2 hreduct)

/-- The Henkin witness sentence `(∃ x, φ(x)) → φ(c_φ)` in `L[[W]]` for a 1-variable formula `φ`. -/
def henkinWitness (L : Language.{u, v}) (φ : L.BoundedFormula Empty 1) :
    L[[L.BoundedFormula Empty 1]].Sentence :=
  ((L.lhomWithConstants _).onBoundedFormula φ).ex.imp
    (instConstants ((L.lhomWithConstants _).onBoundedFormula φ) ![φ])

/-- Simultaneously adding Henkin witness constants and witness sentences for all 1-variable
formulas on the left preserves inseparability. -/
theorem isInseparable_addLeftWitnesses {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) :
    IsInseparable (ι₁.addConstants (L₁.BoundedFormula Empty 1))
      (ι₂.addConstants (L₁.BoundedFormula Empty 1))
      ((L₁.lhomWithConstants _).onTheory T₁ ∪ Set.range (henkinWitness L₁))
      ((L₂.lhomWithConstants _).onTheory T₂) := by
  classical
  set W := L₁.BoundedFormula Empty 1
  rintro ⟨θ, hθ₁, hθ₂⟩
  let ψ : L₀.Formula W := Formula.equivSentence.symm θ
  apply h
  refine ⟨ψ.exClosure, ?_, ?_⟩
  · rw [Theory.models_sentence_iff]
    intro M
    let _ : L₀.Structure M := ι₁.reduct M
    rw [LHom.realize_onSentence (M := M) ι₁ ψ.exClosure, realize_exClosure_iff]
    let v : W → M := fun φ =>
      if hex : ∃ a : M, φ.Realize Empty.elim ![a] then hex.choose else Classical.arbitrary M
    refine ⟨v, ?_⟩
    let _ : (constantsOn W).Structure M := constantsOn.structure v
    have hM₁ : M ⊨ (L₁.lhomWithConstants W).onTheory T₁ :=
      (LHom.onTheory_model (L₁.lhomWithConstants W) T₁).2 M.is_model
    have hMwit : M ⊨ Set.range (henkinWitness L₁) := by
      rw [Theory.model_iff]
      rintro _ ⟨φ, rfl⟩
      rw [henkinWitness, Sentence.realize_imp, Sentence.Realize, Formula.Realize,
        BoundedFormula.realize_ex, realize_instConstants]
      rintro ⟨a, ha⟩
      have hsnoc : ∀ x : M, Fin.snoc (default : Fin 0 → M) x = ![x] := fun x => by
        funext i; rw [Fin.eq_zero i]; rfl
      have hdef : (default : Empty → M) = Empty.elim := funext fun e => e.elim
      rw [hdef, hsnoc, LHom.realize_onBoundedFormula] at ha
      have hex : ∃ b : M, φ.Realize Empty.elim ![b] := ⟨a, ha⟩
      have hspec : φ.Realize Empty.elim ![v φ] := by
        simp only [v, hex, ↓reduceDIte]
        exact hex.choose_spec
      have hcon : (fun i : Fin 1 => (L₁.con (![φ] i) : M)) = ![v φ] := by
        funext i; rw [Fin.eq_zero i]; rfl
      rw [hcon, LHom.realize_onBoundedFormula]
      exact hspec
    have hMunion : M ⊨ (L₁.lhomWithConstants W).onTheory T₁ ∪ Set.range (henkinWitness L₁) :=
      hM₁.union hMwit
    have hsat : M ⊨ (ι₁.addConstants W).onSentence θ := hθ₁.realize_sentence M
    have hexp := addConstants_isExpansionOn ι₁ W M v
    have hreduct : @Sentence.Realize L₀[[W]] M
        (@Language.withConstantsStructure L₀ M (ι₁.reduct M) W (constantsOn.structure v)) θ :=
      (@LHom.realize_onSentence L₀[[W]] L₁[[W]] M
        (@Language.withConstantsStructure L₀ M (ι₁.reduct M) W (constantsOn.structure v))
        (@Language.withConstantsStructure L₁ M _ W (constantsOn.structure v))
        (ι₁.addConstants W) hexp θ).1 hsat
    exact (Formula.realize_equivSentence_symm (M := M) θ v).2 hreduct
  · rw [Theory.models_sentence_iff]
    intro M
    let _ : L₀.Structure M := ι₂.reduct M
    rw [Sentence.realize_not, LHom.realize_onSentence (M := M) ι₂ ψ.exClosure,
      realize_exClosure_iff, not_exists]
    intro v hv
    let _ : (constantsOn W).Structure M := constantsOn.structure v
    have hM₂ : M ⊨ (L₂.lhomWithConstants W).onTheory T₂ :=
      (LHom.onTheory_model (L₂.lhomWithConstants W) T₂).2 M.is_model
    have hnsat : ¬ M ⊨ (ι₂.addConstants W).onSentence θ :=
      (Sentence.realize_not M).1 (hθ₂.realize_sentence M)
    have hreduct : @Sentence.Realize L₀[[W]] M
        (@Language.withConstantsStructure L₀ M (ι₂.reduct M) W (constantsOn.structure v)) θ :=
      (Formula.realize_equivSentence_symm (M := M) θ v).1 hv
    have hexp := addConstants_isExpansionOn ι₂ W M v
    exact hnsat ((@LHom.realize_onSentence L₀[[W]] L₂[[W]] M
      (@Language.withConstantsStructure L₀ M (ι₂.reduct M) W (constantsOn.structure v))
      (@Language.withConstantsStructure L₂ M _ W (constantsOn.structure v))
      (ι₂.addConstants W) hexp θ).2 hreduct)

/-- Simultaneously adding Henkin witness constants and witness sentences on the right preserves
inseparability. -/
theorem isInseparable_addRightWitnesses {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) :
    IsInseparable (ι₁.addConstants (L₂.BoundedFormula Empty 1))
      (ι₂.addConstants (L₂.BoundedFormula Empty 1))
      ((L₁.lhomWithConstants _).onTheory T₁)
      ((L₂.lhomWithConstants _).onTheory T₂ ∪ Set.range (henkinWitness L₂)) :=
  (isInseparable_addLeftWitnesses h.symm).symm

/-- Transporting inseparability along language equivalences `e₀, e₁, e₂` forming commuting
squares with `ι₁, ι₂`. -/
theorem isInseparable_of_lequiv {L₀' L₁' L₂' : Language}
    {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂} {ι₁' : L₀' →ᴸ L₁'} {ι₂' : L₀' →ᴸ L₂'}
    (e₀ : L₀ ≃ᴸ L₀') (e₁ : L₁ ≃ᴸ L₁') (e₂ : L₂ ≃ᴸ L₂')
    (hcomm₁ : e₁.toLHom.comp ι₁ = ι₁'.comp e₀.toLHom)
    (hcomm₂ : e₂.toLHom.comp ι₂ = ι₂'.comp e₀.toLHom)
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : IsInseparable ι₁' ι₂' (e₁.toLHom.onTheory T₁) (e₂.toLHom.onTheory T₂)) :
    IsInseparable ι₁ ι₂ T₁ T₂ := by
  rintro ⟨θ, hθ₁, hθ₂⟩
  apply h
  refine ⟨e₀.toLHom.onSentence θ, ?_, ?_⟩
  · have h1 := onTheory_models_onSentence_of_models e₁.toLHom hθ₁
    have heq : e₁.toLHom.onSentence (ι₁.onSentence θ) = ι₁'.onSentence (e₀.toLHom.onSentence θ) := by
      rw [← onSentence_comp, ← onSentence_comp, hcomm₁]
    rwa [heq] at h1
  · have h2 := onTheory_models_onSentence_of_models e₂.toLHom hθ₂
    have heq : e₂.toLHom.onSentence (ι₂.onSentence θ).not =
        (ι₂'.onSentence (e₀.toLHom.onSentence θ)).not := by
      rw [← onSentence_not, ← onSentence_comp, hcomm₂, onSentence_comp, onSentence_not]
      rfl
    rwa [heq] at h2

end ConstantAndWitnessExtension

section HenkinTower

variable (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})

/-- Stage-`n` type of Henkin constants for the pair `(L₁, L₂)`, all living in the common universe
`Type (max u₁ v₁ u₂ v₂)`. -/
def HenkinStage : ℕ → Type max u₁ v₁ u₂ v₂
  | 0 => PUnit.{max u₁ v₁ u₂ v₂ + 1}
  | n + 1 =>
      (HenkinStage n ⊕ L₁[[HenkinStage n]].BoundedFormula Empty 1) ⊕
        L₂[[HenkinStage n ⊕ L₁[[HenkinStage n]].BoundedFormula Empty 1]].BoundedFormula Empty 1

/-- Intermediate constant type between stage `n` and stage `n + 1`. -/
abbrev HenkinMid (n : ℕ) : Type max u₁ v₁ u₂ v₂ :=
  HenkinStage L₁ L₂ n ⊕ L₁[[HenkinStage L₁ L₂ n]].BoundedFormula Empty 1

/-- Direct-limit constant type `C_ω = PUnit ⊕ Σ n, (W₁ n ⊕ W₂ n)` containing all stages. -/
abbrev HenkinLimit : Type max u₁ v₁ u₂ v₂ :=
  PUnit.{max u₁ v₁ u₂ v₂ + 1} ⊕
    Σ n : ℕ, L₁[[HenkinStage L₁ L₂ n]].BoundedFormula Empty 1 ⊕
      L₂[[HenkinMid L₁ L₂ n]].BoundedFormula Empty 1

instance : Nonempty (HenkinLimit L₁ L₂) :=
  ⟨Sum.inl PUnit.unit⟩

/-- Canonical one-step embedding `HenkinStage n → HenkinStage (n + 1)`. -/
def henkinStepIncl (n : ℕ) : HenkinStage L₁ L₂ n → HenkinStage L₁ L₂ (n + 1) :=
  fun c => Sum.inl (Sum.inl c)

/-- Canonical inclusion `HenkinStage m → HenkinStage n` for `m ≤ n`. -/
def henkinStageInclLe {m : ℕ} : ∀ {n : ℕ}, m ≤ n → HenkinStage L₁ L₂ m → HenkinStage L₁ L₂ n
  | 0, h, c => (Nat.le_zero.mp h) ▸ c
  | k + 1, h, c =>
      if heq : m = k + 1 then heq ▸ c
      else henkinStepIncl L₁ L₂ k (henkinStageInclLe (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) c)

/-- Canonical inclusion `HenkinStage n → HenkinLimit`. -/
def henkinStageIncl : ∀ n : ℕ, HenkinStage L₁ L₂ n → HenkinLimit L₁ L₂
  | 0, u => Sum.inl u
  | n + 1, Sum.inl (Sum.inl c) => henkinStageIncl n c
  | n + 1, Sum.inl (Sum.inr w₁) => Sum.inr ⟨n, Sum.inl w₁⟩
  | n + 1, Sum.inr w₂ => Sum.inr ⟨n, Sum.inr w₂⟩

theorem henkinStageIncl_comp_le {m n : ℕ} (h : m ≤ n) (c : HenkinStage L₁ L₂ m) :
    henkinStageIncl L₁ L₂ n (henkinStageInclLe L₁ L₂ h c) = henkinStageIncl L₁ L₂ m c := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.le_zero.mp h
      subst hm
      rfl
  | succ k ih =>
      by_cases heq : m = k + 1
      · subst heq
        simp [henkinStageInclLe]
      · simp only [henkinStageInclLe, heq, ↓reduceDIte, henkinStepIncl, henkinStageIncl]
        exact ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq))

theorem henkinStageIncl_injective (n : ℕ) : Function.Injective (henkinStageIncl L₁ L₂ n) := by
  induction n with
  | zero =>
      intro a b h
      exact Sum.inl.inj h
  | succ n ih =>
      have hne_lt : ∀ {k : ℕ} (c : HenkinStage L₁ L₂ k) (x : _),
          henkinStageIncl L₁ L₂ k c = Sum.inr ⟨n, x⟩ → k ≤ n → False := by
        intro k
        induction k with
        | zero =>
            intro _ _ h _
            exact Sum.inl_ne_inr h
        | succ k ihk =>
            intro c x hc hle
            rcases c with (c | w₁) | w₂
            · exact ihk c x hc (Nat.le_of_succ_le hle)
            · have hk : k = n := congrArg Sigma.fst (Sum.inr.inj hc)
              omega
            · have hk : k = n := congrArg Sigma.fst (Sum.inr.inj hc)
              omega
      intro a b hab
      rcases a with (a | a) | a <;> rcases b with (b | b) | b
      · exact congrArg (Sum.inl ∘ Sum.inl) (ih hab)
      · exact False.elim (hne_lt a _ hab le_rfl)
      · exact False.elim (hne_lt a _ hab le_rfl)
      · exact False.elim (hne_lt b _ hab.symm le_rfl)
      · have hpair := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hab)).2
        exact congrArg (Sum.inl ∘ Sum.inr) (Sum.inl.inj hpair)
      · have hpair := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hab)).2
        exact absurd hpair Sum.inl_ne_inr
      · exact False.elim (hne_lt b _ hab.symm le_rfl)
      · have hpair := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hab)).2
        exact absurd hpair Sum.inr_ne_inl
      · have hpair := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hab)).2
        exact congrArg Sum.inr (Sum.inr.inj hpair)

theorem exists_henkinStage_const (c : HenkinLimit L₁ L₂) :
    ∃ n : ℕ, ∃ c₀ : HenkinStage L₁ L₂ n, henkinStageIncl L₁ L₂ n c₀ = c := by
  rcases c with u | ⟨n, w₁ | w₂⟩
  · exact ⟨0, u, rfl⟩
  · exact ⟨n + 1, Sum.inl (Sum.inr w₁), rfl⟩
  · exact ⟨n + 1, Sum.inr w₂, rfl⟩

private theorem lhomWithConstantsMap_henkinIncl_comp (L : Language.{u, v}) {m n : ℕ} (h : m ≤ n) :
    (L.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).comp
      (L.lhomWithConstantsMap (henkinStageInclLe L₁ L₂ h)) =
    L.lhomWithConstantsMap (henkinStageIncl L₁ L₂ m) := by
  ext l x
  · cases l with
    | zero =>
        rcases x with x | x
        · rfl
        · exact congrArg Sum.inr (henkinStageIncl_comp_le L₁ L₂ h x)
    | succ l =>
        rcases x with x | e
        · rfl
        · exact PEmpty.elim e
  · rcases x with x | e
    · rfl
    · exact Empty.elim e

/-- Every term in `L[[HenkinLimit L₁ L₂]]` descends to some finite stage `n`. -/
theorem exists_henkinStage_term (L : Language.{u, v}) {α : Type*}
    (t : L[[HenkinLimit L₁ L₂]].Term α) :
    ∃ n : ℕ, ∃ t₀ : L[[HenkinStage L₁ L₂ n]].Term α,
      (L.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onTerm t₀ = t := by
  induction t with
  | var a =>
      exact ⟨0, Term.var a, rfl⟩
  | @func k f ts ih =>
      choose ns ts₀ hts using ih
      let Nsub : ℕ := Finset.univ.sup ns
      cases k with
      | zero =>
          rcases f with f₀ | c
          · refine ⟨Nsub, Term.func (Sum.inl f₀ : L[[HenkinStage L₁ L₂ Nsub]].Functions 0)
              (fun i => Fin.elim0 i), ?_⟩
            simp only [LHom.onTerm]
            congr 1
            funext i; exact Fin.elim0 i
          · rcases exists_henkinStage_const L₁ L₂ c with ⟨nc, c₀, rfl⟩
            refine ⟨nc, Term.func (Sum.inr c₀ : L[[HenkinStage L₁ L₂ nc]].Functions 0)
              (fun i => Fin.elim0 i), ?_⟩
            simp only [LHom.onTerm]
            congr 1
            funext i; exact Fin.elim0 i
      | succ k =>
          rcases f with f₀ | e
          · refine ⟨Nsub, Term.func (Sum.inl f₀) (fun i =>
              (L.lhomWithConstantsMap (henkinStageInclLe L₁ L₂
                (Finset.le_sup (Finset.mem_univ i)))).onTerm (ts₀ i)), ?_⟩
            simp only [LHom.onTerm]
            congr 1
            funext i
            rw [← onTerm_comp, lhomWithConstantsMap_henkinIncl_comp, hts i]
          · exact PEmpty.elim e

/-- Every bounded formula in `L[[HenkinLimit L₁ L₂]]` descends to some finite stage `n`. -/
theorem exists_henkinStage_boundedFormula (L : Language.{u, v}) {k : ℕ}
    (φ : L[[HenkinLimit L₁ L₂]].BoundedFormula Empty k) :
    ∃ n : ℕ, ∃ φ₀ : L[[HenkinStage L₁ L₂ n]].BoundedFormula Empty k,
      (L.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onBoundedFormula φ₀ = φ := by
  induction φ with
  | falsum =>
      exact ⟨0, BoundedFormula.falsum, rfl⟩
  | equal t₁ t₂ =>
      rcases exists_henkinStage_term L₁ L₂ L t₁ with ⟨n₁, t₁', ht₁⟩
      rcases exists_henkinStage_term L₁ L₂ L t₂ with ⟨n₂, t₂', ht₂⟩
      let N := max n₁ n₂
      refine ⟨N, BoundedFormula.equal
        ((L.lhomWithConstantsMap (henkinStageInclLe L₁ L₂ (le_max_left n₁ n₂))).onTerm t₁')
        ((L.lhomWithConstantsMap (henkinStageInclLe L₁ L₂ (le_max_right n₁ n₂))).onTerm t₂'), ?_⟩
      simp only [LHom.onBoundedFormula, Term.bdEqual, ← onTerm_comp,
        lhomWithConstantsMap_henkinIncl_comp, ht₁, ht₂]
  | @rel l m R ts =>
      rcases R with R₀ | e
      · have hts : ∀ i : Fin m, ∃ ni : ℕ, ∃ ti : L[[HenkinStage L₁ L₂ ni]].Term (Empty ⊕ Fin l),
            (L.lhomWithConstantsMap (henkinStageIncl L₁ L₂ ni)).onTerm ti = ts i :=
          fun i => exists_henkinStage_term L₁ L₂ L (ts i)
        choose ns ts₀ hts₀ using hts
        let N : ℕ := Finset.univ.sup ns
        refine ⟨N, BoundedFormula.rel (Sum.inl R₀) (fun i =>
          (L.lhomWithConstantsMap (henkinStageInclLe L₁ L₂
            (Finset.le_sup (Finset.mem_univ i)))).onTerm (ts₀ i)), ?_⟩
        simp only [LHom.onBoundedFormula, Relations.boundedFormula]
        congr 1
        funext i
        simp only [Function.comp_apply, ← onTerm_comp, lhomWithConstantsMap_henkinIncl_comp, hts₀ i]
      · exact Empty.elim e
  | imp φ₁ φ₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, φ₁', h₁⟩
      rcases ih₂ with ⟨n₂, φ₂', h₂⟩
      let N := max n₁ n₂
      refine ⟨N, BoundedFormula.imp
        ((L.lhomWithConstantsMap (henkinStageInclLe L₁ L₂ (le_max_left n₁ n₂))).onBoundedFormula φ₁')
        ((L.lhomWithConstantsMap (henkinStageInclLe L₁ L₂ (le_max_right n₁ n₂))).onBoundedFormula φ₂'), ?_⟩
      simp only [LHom.onBoundedFormula, ← onBoundedFormula_comp,
        lhomWithConstantsMap_henkinIncl_comp, h₁, h₂]
  | all φ ih =>
      rcases ih with ⟨n, φ', h⟩
      exact ⟨n, φ'.all, by simp [LHom.onBoundedFormula, h]⟩

/-- Stage-`n` pair of theories `(Γ₁ n, Γ₂ n)` in the Henkin tower starting from `(T₁, T₂)`. -/
def henkinTower (T₁ : L₁.Theory) (T₂ : L₂.Theory) :
    ∀ n : ℕ, L₁[[HenkinStage L₁ L₂ n]].Theory × L₂[[HenkinStage L₁ L₂ n]].Theory
  | 0 =>
      ((L₁.lhomWithConstants _).onTheory T₁, (L₂.lhomWithConstants _).onTheory T₂)
  | n + 1 =>
      let prev := henkinTower T₁ T₂ n
      let mid₁ : L₁[[HenkinMid L₁ L₂ n]].Theory :=
        (withConstantsSumEquiv L₁ _ _).invLHom.onTheory
          (((L₁[[HenkinStage L₁ L₂ n]]).lhomWithConstants _).onTheory prev.1 ∪
            Set.range (henkinWitness L₁[[HenkinStage L₁ L₂ n]]))
      let mid₂ : L₂[[HenkinMid L₁ L₂ n]].Theory :=
        (L₂.lhomWithConstantsMap Sum.inl).onTheory prev.2
      let next₁ : L₁[[HenkinStage L₁ L₂ (n + 1)]].Theory :=
        (L₁.lhomWithConstantsMap Sum.inl).onTheory mid₁
      let next₂ : L₂[[HenkinStage L₁ L₂ (n + 1)]].Theory :=
        (withConstantsSumEquiv L₂ _ _).invLHom.onTheory
          (((L₂[[HenkinMid L₁ L₂ n]]).lhomWithConstants _).onTheory mid₂ ∪
            Set.range (henkinWitness L₂[[HenkinMid L₁ L₂ n]]))
      (next₁, next₂)

/-- Every stage of `henkinTower` is inseparable when `(T₁, T₂)` is inseparable. -/
theorem henkinTower_isInseparable {L₀ : Language.{u₀, v₀}}
    {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) (n : ℕ) :
    IsInseparable (ι₁.addConstants (HenkinStage L₁ L₂ n))
      (ι₂.addConstants (HenkinStage L₁ L₂ n))
      (henkinTower L₁ L₂ T₁ T₂ n).1 (henkinTower L₁ L₂ T₁ T₂ n).2 := by
  induction n with
  | zero =>
      exact isInseparable_withConstants h _
  | succ n ih =>
      have hmid_eq := isInseparable_addLeftWitnesses ih
      have hmid : IsInseparable
          (ι₁.addConstants (HenkinMid L₁ L₂ n))
          (ι₂.addConstants (HenkinMid L₁ L₂ n))
          ((withConstantsSumEquiv L₁ _ _).invLHom.onTheory
            (((L₁[[HenkinStage L₁ L₂ n]]).lhomWithConstants _).onTheory (henkinTower L₁ L₂ T₁ T₂ n).1 ∪
              Set.range (henkinWitness L₁[[HenkinStage L₁ L₂ n]])))
          ((L₂.lhomWithConstantsMap Sum.inl).onTheory (henkinTower L₁ L₂ T₁ T₂ n).2) := by
        apply isInseparable_of_lequiv
          (withConstantsSumEquiv L₀ _ _) (withConstantsSumEquiv L₁ _ _) (withConstantsSumEquiv L₂ _ _)
          (withConstantsSumEquiv_natural ι₁ _ _) (withConstantsSumEquiv_natural ι₂ _ _)
        rw [onTheory_comp, (withConstantsSumEquiv L₁ _ _).right_inv, onTheory_id,
            onTheory_comp, withConstantsSumEquiv_comp_map_inl]
        exact hmid_eq
      have hnext_eq := isInseparable_addRightWitnesses hmid
      apply isInseparable_of_lequiv
        (withConstantsSumEquiv L₀ _ _) (withConstantsSumEquiv L₁ _ _) (withConstantsSumEquiv L₂ _ _)
        (withConstantsSumEquiv_natural ι₁ _ _) (withConstantsSumEquiv_natural ι₂ _ _)
      dsimp only [henkinTower]
      let W₂ := L₂[[HenkinMid L₁ L₂ n]].BoundedFormula Empty 1
      have hL : (withConstantsSumEquiv L₁ (HenkinMid L₁ L₂ n) W₂).toLHom.onTheory
          ((L₁.lhomWithConstantsMap (Sum.inl : HenkinMid L₁ L₂ n → HenkinMid L₁ L₂ n ⊕ W₂)).onTheory
            ((withConstantsSumEquiv L₁ _ _).invLHom.onTheory
              (((L₁[[HenkinStage L₁ L₂ n]]).lhomWithConstants _).onTheory (henkinTower L₁ L₂ T₁ T₂ n).1 ∪
                Set.range (henkinWitness L₁[[HenkinStage L₁ L₂ n]])))) =
          ((L₁[[HenkinMid L₁ L₂ n]]).lhomWithConstants W₂).onTheory
            ((withConstantsSumEquiv L₁ _ _).invLHom.onTheory
              (((L₁[[HenkinStage L₁ L₂ n]]).lhomWithConstants _).onTheory (henkinTower L₁ L₂ T₁ T₂ n).1 ∪
                Set.range (henkinWitness L₁[[HenkinStage L₁ L₂ n]]))) := by
        rw [onTheory_comp, withConstantsSumEquiv_comp_map_inl]
      have hR : (withConstantsSumEquiv L₂ (HenkinMid L₁ L₂ n) W₂).toLHom.onTheory
          ((withConstantsSumEquiv L₂ (HenkinMid L₁ L₂ n) W₂).invLHom.onTheory
            (((L₂[[HenkinMid L₁ L₂ n]]).lhomWithConstants W₂).onTheory
                ((L₂.lhomWithConstantsMap Sum.inl).onTheory (henkinTower L₁ L₂ T₁ T₂ n).2) ∪
              Set.range (henkinWitness L₂[[HenkinMid L₁ L₂ n]]))) =
          (((L₂[[HenkinMid L₁ L₂ n]]).lhomWithConstants W₂).onTheory
              ((L₂.lhomWithConstantsMap Sum.inl).onTheory (henkinTower L₁ L₂ T₁ T₂ n).2) ∪
            Set.range (henkinWitness L₂[[HenkinMid L₁ L₂ n]])) := by
        rw [onTheory_comp, (withConstantsSumEquiv L₂ (HenkinMid L₁ L₂ n) W₂).right_inv, onTheory_id]
      rw [hL, hR]
      exact hnext_eq

/-- Monotonicity of lifted tower theories in `L₁[[HenkinLimit L₁ L₂]]`. -/
theorem henkinTower_left_mono (T₁ : L₁.Theory) (T₂ : L₂.Theory) {m n : ℕ} (h : m ≤ n) :
    (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ m)).onTheory (henkinTower L₁ L₂ T₁ T₂ m).1 ⊆
    (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onTheory (henkinTower L₁ L₂ T₁ T₂ n).1 := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
      refine ih.trans ?_
      rintro _ ⟨σ, hσ, rfl⟩
      have hmem_mid : (L₁.lhomWithConstantsMap Sum.inl).onSentence σ ∈
          (withConstantsSumEquiv L₁ _ _).invLHom.onTheory
            (((L₁[[HenkinStage L₁ L₂ k]]).lhomWithConstants _).onTheory (henkinTower L₁ L₂ T₁ T₂ k).1 ∪
              Set.range (henkinWitness L₁[[HenkinStage L₁ L₂ k]])) := by
        refine ⟨((L₁[[HenkinStage L₁ L₂ k]]).lhomWithConstants _).onSentence σ,
          Or.inl ⟨σ, hσ, rfl⟩, ?_⟩
        rw [← withConstantsSumEquiv_comp_map_inl, ← onSentence_comp, ← LHom.comp_assoc,
          (withConstantsSumEquiv L₁ _ _).left_inv, LHom.id_comp]
      have hstep : (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (k + 1))).onSentence
          ((L₁.lhomWithConstantsMap (Sum.inl : HenkinMid L₁ L₂ k → HenkinStage L₁ L₂ (k + 1))).onSentence
            ((L₁.lhomWithConstantsMap (Sum.inl : HenkinStage L₁ L₂ k → HenkinMid L₁ L₂ k)).onSentence σ)) =
          (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ k)).onSentence σ := by
        let f₁ : L₁[[HenkinStage L₁ L₂ k]] →ᴸ L₁[[HenkinMid L₁ L₂ k]] :=
          L₁.lhomWithConstantsMap Sum.inl
        let f₂ : L₁[[HenkinMid L₁ L₂ k]] →ᴸ L₁[[HenkinStage L₁ L₂ (k + 1)]] :=
          L₁.lhomWithConstantsMap Sum.inl
        let f₃ : L₁[[HenkinStage L₁ L₂ (k + 1)]] →ᴸ L₁[[HenkinLimit L₁ L₂]] :=
          L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (k + 1))
        calc f₃.onSentence (f₂.onSentence (f₁.onSentence σ))
            = (f₃.comp f₂).onSentence (f₁.onSentence σ) := (onSentence_comp f₃ f₂ _).symm
          _ = ((f₃.comp f₂).comp f₁).onSentence σ := (onSentence_comp (f₃.comp f₂) f₁ σ).symm
          _ = (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ k)).onSentence σ := by
              congr 1
              ext l x
              · cases l with
                | zero => rcases x with x | x <;> rfl
                | succ l =>
                    rcases x with x | e
                    · rfl
                    · exact PEmpty.elim e
              · rcases x with x | e
                · rfl
                · exact Empty.elim e
      exact ⟨_, ⟨_, hmem_mid, rfl⟩, hstep⟩

/-- Monotonicity of lifted tower theories in `L₂[[HenkinLimit L₁ L₂]]`. -/
theorem henkinTower_right_mono (T₁ : L₁.Theory) (T₂ : L₂.Theory) {m n : ℕ} (h : m ≤ n) :
    (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ m)).onTheory (henkinTower L₁ L₂ T₁ T₂ m).2 ⊆
    (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onTheory (henkinTower L₁ L₂ T₁ T₂ n).2 := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
      refine ih.trans ?_
      rintro _ ⟨σ, hσ, rfl⟩
      have hmem : (L₂.lhomWithConstantsMap (Sum.inl : HenkinMid L₁ L₂ k → HenkinStage L₁ L₂ (k + 1))).onSentence
          ((L₂.lhomWithConstantsMap Sum.inl).onSentence σ) ∈ (henkinTower L₁ L₂ T₁ T₂ (k + 1)).2 := by
        refine ⟨((L₂[[HenkinMid L₁ L₂ k]]).lhomWithConstants _).onSentence
          ((L₂.lhomWithConstantsMap Sum.inl).onSentence σ),
          Or.inl ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩, ?_⟩
        rw [← withConstantsSumEquiv_comp_map_inl, ← onSentence_comp, ← LHom.comp_assoc,
          (withConstantsSumEquiv L₂ _ _).left_inv, LHom.id_comp]
      have hstep : (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (k + 1))).onSentence
          ((L₂.lhomWithConstantsMap (Sum.inl : HenkinMid L₁ L₂ k → HenkinStage L₁ L₂ (k + 1))).onSentence
            ((L₂.lhomWithConstantsMap (Sum.inl : HenkinStage L₁ L₂ k → HenkinMid L₁ L₂ k)).onSentence σ)) =
          (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ k)).onSentence σ := by
        let f₁ : L₂[[HenkinStage L₁ L₂ k]] →ᴸ L₂[[HenkinMid L₁ L₂ k]] :=
          L₂.lhomWithConstantsMap Sum.inl
        let f₂ : L₂[[HenkinMid L₁ L₂ k]] →ᴸ L₂[[HenkinStage L₁ L₂ (k + 1)]] :=
          L₂.lhomWithConstantsMap Sum.inl
        let f₃ : L₂[[HenkinStage L₁ L₂ (k + 1)]] →ᴸ L₂[[HenkinLimit L₁ L₂]] :=
          L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (k + 1))
        calc f₃.onSentence (f₂.onSentence (f₁.onSentence σ))
            = (f₃.comp f₂).onSentence (f₁.onSentence σ) := (onSentence_comp f₃ f₂ _).symm
          _ = ((f₃.comp f₂).comp f₁).onSentence σ := (onSentence_comp (f₃.comp f₂) f₁ σ).symm
          _ = (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ k)).onSentence σ := by
              congr 1
              ext l x
              · cases l with
                | zero => rcases x with x | x <;> rfl
                | succ l =>
                    rcases x with x | e
                    · rfl
                    · exact PEmpty.elim e
              · rcases x with x | e
                · rfl
                · exact Empty.elim e
      exact ⟨_, hmem, hstep⟩

/-- Union of the left tower theories in `L₁[[HenkinLimit L₁ L₂]]`. -/
def henkinUnionLeft (T₁ : L₁.Theory) (T₂ : L₂.Theory) : L₁[[HenkinLimit L₁ L₂]].Theory :=
  ⋃ n : ℕ, (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onTheory (henkinTower L₁ L₂ T₁ T₂ n).1

/-- Union of the right tower theories in `L₂[[HenkinLimit L₁ L₂]]`. -/
def henkinUnionRight (T₁ : L₁.Theory) (T₂ : L₂.Theory) : L₂[[HenkinLimit L₁ L₂]].Theory :=
  ⋃ n : ℕ, (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onTheory (henkinTower L₁ L₂ T₁ T₂ n).2

/-- The direct-limit pair `(henkinUnionLeft, henkinUnionRight)` is inseparable. -/
theorem henkinUnion_isInseparable {L₀ : Language.{u₀, v₀}}
    {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) :
    IsInseparable (ι₁.addConstants (HenkinLimit L₁ L₂))
      (ι₂.addConstants (HenkinLimit L₁ L₂))
      (henkinUnionLeft L₁ L₂ T₁ T₂) (henkinUnionRight L₁ L₂ T₁ T₂) := by
  rintro ⟨θ, hθ₁, hθ₂⟩
  rcases exists_finset_models hθ₁ with ⟨S₁, hS₁sub, hS₁mod⟩
  rcases exists_finset_models hθ₂ with ⟨S₂, hS₂sub, hS₂mod⟩
  rcases exists_henkinStage_boundedFormula L₁ L₂ L₀ θ with ⟨nθ, θ₀, rfl⟩
  have hS₁ : ∃ n₁, (S₁ : L₁[[HenkinLimit L₁ L₂]].Theory) ⊆
      (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n₁)).onTheory (henkinTower L₁ L₂ T₁ T₂ n₁).1 := by
    have : ∀ φ ∈ S₁, ∃ n, φ ∈ (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onTheory
        (henkinTower L₁ L₂ T₁ T₂ n).1 := fun φ hφ => Set.mem_iUnion.mp (hS₁sub hφ)
    classical
    choose ns hns using this
    refine ⟨S₁.attach.sup (fun x => ns x.1 x.2), fun φ hφ => ?_⟩
    exact henkinTower_left_mono L₁ L₂ T₁ T₂
      (Finset.le_sup (f := fun x : {x // x ∈ S₁} => ns x.1 x.2) (Finset.mem_attach S₁ ⟨φ, hφ⟩))
      (hns φ hφ)
  have hS₂ : ∃ n₂, (S₂ : L₂[[HenkinLimit L₁ L₂]].Theory) ⊆
      (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n₂)).onTheory (henkinTower L₁ L₂ T₁ T₂ n₂).2 := by
    have : ∀ φ ∈ S₂, ∃ n, φ ∈ (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onTheory
        (henkinTower L₁ L₂ T₁ T₂ n).2 := fun φ hφ => Set.mem_iUnion.mp (hS₂sub hφ)
    classical
    choose ns hns using this
    refine ⟨S₂.attach.sup (fun x => ns x.1 x.2), fun φ hφ => ?_⟩
    exact henkinTower_right_mono L₁ L₂ T₁ T₂
      (Finset.le_sup (f := fun x : {x // x ∈ S₂} => ns x.1 x.2) (Finset.mem_attach S₂ ⟨φ, hφ⟩))
      (hns φ hφ)
  rcases hS₁ with ⟨n₁, hn₁⟩
  rcases hS₂ with ⟨n₂, hn₂⟩
  let N := max (max n₁ n₂) nθ
  let θN : L₀[[HenkinStage L₁ L₂ N]].Sentence :=
    (L₀.lhomWithConstantsMap (henkinStageInclLe L₁ L₂ (le_max_right _ _))).onSentence θ₀
  have hθN : (L₀.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onSentence θN =
      (L₀.lhomWithConstantsMap (henkinStageIncl L₁ L₂ nθ)).onSentence θ₀ := by
    dsimp only [θN]
    rw [← onSentence_comp, lhomWithConstantsMap_henkinIncl_comp]
  have hS₁N : (S₁ : L₁[[HenkinLimit L₁ L₂]].Theory) ⊆
      (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onTheory (henkinTower L₁ L₂ T₁ T₂ N).1 :=
    hn₁.trans (henkinTower_left_mono L₁ L₂ T₁ T₂ (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hS₂N : (S₂ : L₂[[HenkinLimit L₁ L₂]].Theory) ⊆
      (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onTheory (henkinTower L₁ L₂ T₁ T₂ N).2 :=
    hn₂.trans (henkinTower_right_mono L₁ L₂ T₁ T₂ (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hmod₁ : (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onTheory
      (henkinTower L₁ L₂ T₁ T₂ N).1 ⊨ᵇ
      (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onSentence
        ((ι₁.addConstants (HenkinStage L₁ L₂ N)).onSentence θN) := by
    rw [Theory.models_sentence_iff]
    intro M
    have : M ⊨ (S₁ : L₁[[HenkinLimit L₁ L₂]].Theory) := M.is_model.mono hS₁N
    have hsat := hS₁mod.realize_sentence M
    have heq : (ι₁.addConstants (HenkinLimit L₁ L₂)).onSentence
        ((L₀.lhomWithConstantsMap (henkinStageIncl L₁ L₂ nθ)).onSentence θ₀) =
        (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onSentence
          ((ι₁.addConstants (HenkinStage L₁ L₂ N)).onSentence θN) := by
      rw [← hθN, ← onSentence_comp, addConstants_comp_lhomWithConstantsMap, onSentence_comp]
    rwa [← heq]
  have hmod₂ : (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onTheory
      (henkinTower L₁ L₂ T₁ T₂ N).2 ⊨ᵇ
      (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onSentence
        ((ι₂.addConstants (HenkinStage L₁ L₂ N)).onSentence θN).not := by
    rw [Theory.models_sentence_iff]
    intro M
    have : M ⊨ (S₂ : L₂[[HenkinLimit L₁ L₂]].Theory) := M.is_model.mono hS₂N
    have hsat := hS₂mod.realize_sentence M
    have heq : ((ι₂.addConstants (HenkinLimit L₁ L₂)).onSentence
        ((L₀.lhomWithConstantsMap (henkinStageIncl L₁ L₂ nθ)).onSentence θ₀)).not =
        (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ N)).onSentence
          ((ι₂.addConstants (HenkinStage L₁ L₂ N)).onSentence θN).not := by
      rw [← hθN, ← onSentence_not, ← onSentence_not, ← onSentence_comp,
        addConstants_comp_lhomWithConstantsMap, onSentence_comp]
      rfl
    rwa [← heq]
  exact henkinTower_isInseparable L₁ L₂ h N
    ⟨θN,
     models_of_onTheory_models_onSentence
       (lhomWithConstantsMap_injective (henkinStageIncl_injective L₁ L₂ N)) hmod₁,
     models_of_onTheory_models_onSentence
       (lhomWithConstantsMap_injective (henkinStageIncl_injective L₁ L₂ N)) hmod₂⟩

end HenkinTower

section MaximalInseparable

variable {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- By Zorn's lemma, every inseparable pair `(U₁, U₂)` extends to a maximal inseparable pair
`(M₁, M₂)` where both `M₁` and `M₂` are maximal (satisfiable and complete) and agree on all
`L₀`-sentences. -/
theorem exists_maximal_isInseparable {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {U₁ : L₁.Theory} {U₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ U₁ U₂) :
    ∃ (M₁ : L₁.Theory) (M₂ : L₂.Theory),
      U₁ ⊆ M₁ ∧ U₂ ⊆ M₂ ∧
      M₁.IsMaximal ∧ M₂.IsMaximal ∧
      ∀ θ : L₀.Sentence, ι₁.onSentence θ ∈ M₁ ↔ ι₂.onSentence θ ∈ M₂ := by
  let S : Set (L₁.Theory × L₂.Theory) := { p | IsInseparable ι₁ ι₂ p.1 p.2 }
  have hzorn : ∃ m : L₁.Theory × L₂.Theory,
      (U₁, U₂) ≤ m ∧ Maximal (· ∈ S) m := by
    apply zorn_le_nonempty₀ S _ (U₁, U₂) h
    intro c hc hchain y hy
    refine ⟨(⋃ p ∈ c, p.1, ⋃ p ∈ c, p.2), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, isInseparable_iff_finset]
      intro F₁ F₂ hF₁ hF₂
      have hfin₁ : ∀ φ ∈ F₁, ∃ p ∈ c, φ ∈ p.1 := fun φ hφ => by
        simpa [Set.mem_iUnion] using hF₁ hφ
      have hfin₂ : ∀ ψ ∈ F₂, ∃ p ∈ c, ψ ∈ p.2 := fun ψ hψ => by
        simpa [Set.mem_iUnion] using hF₂ hψ
      have hchain_fin : ∀ (A : Finset (L₁.Theory × L₂.Theory)), (↑A : Set _) ⊆ c → A.Nonempty →
          ∃ p ∈ c, ∀ q ∈ A, q ≤ p := by
        intro A
        induction A using Finset.induction_on with
        | empty => intro _ hne; exact (Finset.not_nonempty_empty hne).elim
        | @insert a s ha ih =>
            intro hsub _
            rcases s.eq_empty_or_nonempty with rfl | hsne
            · exact ⟨a, hsub (Finset.mem_singleton_self a), fun q hq => by
                rw [Finset.mem_singleton.mp hq]⟩
            · rcases ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)) hsne with ⟨p, hpc, hp⟩
              have hac : a ∈ c := hsub (Finset.mem_insert_self a s)
              rcases hchain.total hac hpc with hap | hpa
              · refine ⟨p, hpc, fun q hq => ?_⟩
                rcases Finset.mem_insert.mp hq with rfl | hqs
                · exact hap
                · exact hp q hqs
              · refine ⟨a, hac, fun q hq => ?_⟩
                rcases Finset.mem_insert.mp hq with rfl | hqs
                · exact le_rfl
                · exact (hp q hqs).trans hpa
      classical
      choose p₁ hp₁c hp₁m using hfin₁
      choose p₂ hp₂c hp₂m using hfin₂
      let A : Finset (L₁.Theory × L₂.Theory) :=
        insert y (F₁.attach.image (fun x => p₁ x.1 x.2) ∪ F₂.attach.image (fun x => p₂ x.1 x.2))
      have hAsub : (↑A : Set _) ⊆ c := by
        intro q hq
        simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists] at hq
        rcases hq with rfl | ⟨φ, hφ, rfl⟩ | ⟨ψ, hψ, rfl⟩
        · exact hy
        · exact hp₁c φ hφ
        · exact hp₂c ψ hψ
      rcases hchain_fin A hAsub (Finset.insert_nonempty _ _) with ⟨q, hqc, hq⟩
      have hF₁q : (F₁ : L₁.Theory) ⊆ q.1 := fun φ hφ => by
        have hmem : p₁ φ hφ ∈ A := by
          simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists]
          exact Or.inr (Or.inl ⟨φ, hφ, rfl⟩)
        exact (hq _ hmem).1 (hp₁m φ hφ)
      have hF₂q : (F₂ : L₂.Theory) ⊆ q.2 := fun ψ hψ => by
        have hmem : p₂ ψ hψ ∈ A := by
          simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists]
          exact Or.inr (Or.inr ⟨ψ, hψ, rfl⟩)
        exact (hq _ hmem).2 (hp₂m ψ hψ)
      exact (hc hqc).mono hF₁q hF₂q
    · intro z hz
      exact ⟨Set.subset_biUnion_of_mem hz, Set.subset_biUnion_of_mem hz⟩
  rcases hzorn with ⟨⟨M₁, M₂⟩, ⟨hU₁, hU₂⟩, hMinsep, hMax⟩
  have hM₁_comp : ∀ φ : L₁.Sentence, φ ∈ M₁ ∨ φ.not ∈ M₁ := by
    intro φ
    rcases hMinsep.insert_left_or_not φ with h1 | h2
    · left
      have hle : (M₁, M₂) ≤ (insert φ M₁, M₂) := ⟨Set.subset_insert φ M₁, Set.Subset.rfl⟩
      exact (hMax h1 hle).1 (Set.mem_insert φ M₁)
    · right
      have hle : (M₁, M₂) ≤ (insert φ.not M₁, M₂) := ⟨Set.subset_insert φ.not M₁, Set.Subset.rfl⟩
      exact (hMax h2 hle).1 (Set.mem_insert φ.not M₁)
  have hM₂_comp : ∀ ψ : L₂.Sentence, ψ ∈ M₂ ∨ ψ.not ∈ M₂ := by
    intro ψ
    rcases hMinsep.insert_right_or_not ψ with h1 | h2
    · left
      have hle : (M₁, M₂) ≤ (M₁, insert ψ M₂) := ⟨Set.Subset.rfl, Set.subset_insert ψ M₂⟩
      exact (hMax h1 hle).2 (Set.mem_insert ψ M₂)
    · right
      have hle : (M₁, M₂) ≤ (M₁, insert ψ.not M₂) := ⟨Set.Subset.rfl, Set.subset_insert ψ.not M₂⟩
      exact (hMax h2 hle).2 (Set.mem_insert ψ.not M₂)
  refine ⟨M₁, M₂, hU₁, hU₂, ⟨hMinsep.isSatisfiable_left, hM₁_comp⟩,
    ⟨hMinsep.isSatisfiable_right, hM₂_comp⟩, fun θ => ?_⟩
  constructor
  · intro h1
    rcases hM₂_comp (ι₂.onSentence θ) with h2 | h2
    · exact h2
    · exact False.elim (hMinsep ⟨θ, Theory.models_sentence_of_mem h1,
        Theory.models_sentence_of_mem h2⟩)
  · intro h2
    rcases hM₁_comp (ι₁.onSentence θ) with h1 | h1
    · exact h1
    · refine False.elim (hMinsep ⟨θ.not, Theory.models_sentence_of_mem h1, ?_⟩)
      rw [Theory.models_sentence_iff]
      intro N
      rw [onSentence_not, Sentence.realize_not, Sentence.realize_not, Classical.not_not]
      exact Theory.realize_sentence_of_mem M₂ h2

end MaximalInseparable

section HenkinModel

variable {L : Language.{u, v}} {C : Type w}

/-- Instantiate the first `k` bound variables of `φ : L[[C]].BoundedFormula Empty (k + 1)` with
constants `cs : Fin k → C`, leaving the last bound variable free as `&0`. -/
def instInitConstants {k : ℕ} (φ : L[[C]].BoundedFormula Empty (k + 1)) (cs : Fin k → C) :
    L[[C]].BoundedFormula Empty 1 :=
  let φ' : L[[C]].BoundedFormula (Empty ⊕ Fin k) 1 :=
    BoundedFormula.relabel (n := 1) (β := Empty ⊕ Fin k)
      (Sum.elim (Sum.inl ∘ Sum.inl)
        (Fin.lastCases (motive := fun _ => (Empty ⊕ Fin k) ⊕ Fin 1)
          (Sum.inr (0 : Fin 1)) (fun i => Sum.inl (Sum.inr i))))
      φ.toFormula
  φ'.subst (Sum.elim Empty.elim fun i : Fin k => (L.con (cs i)).term)

theorem realize_instInitConstants {M : Type*} [L[[C]].Structure M]
    {k : ℕ} (φ : L[[C]].BoundedFormula Empty (k + 1)) (cs : Fin k → C) (a : M) :
    (instInitConstants φ cs).Realize Empty.elim ![a] ↔
      φ.Realize Empty.elim (Fin.snoc (fun i => (L.con (cs i) : M)) a) := by
  rw [instInitConstants, BoundedFormula.realize_subst, BoundedFormula.realize_relabel]
  have h0 : (![a] ∘ Fin.natAdd 1 : Fin 0 → M) = default := funext fun i => Fin.elim0 i
  rw [h0]
  change @Formula.Realize L[[C]] M _ _ φ.toFormula _ ↔ _
  rw [BoundedFormula.realize_toFormula]
  have hL : ((Sum.elim
      (fun x => (Sum.elim Empty.elim (fun i : Fin k => (L.con (cs i)).term) x).realize Empty.elim)
      (![a] ∘ Fin.castAdd 0) ∘
      Sum.elim (Sum.inl ∘ Sum.inl)
        (Fin.lastCases (motive := fun _ => (Empty ⊕ Fin k) ⊕ Fin 1)
          (Sum.inr (0 : Fin 1)) fun i => Sum.inl (Sum.inr i))) ∘ Sum.inl) = Empty.elim := by
    funext x; exact x.elim
  have hR : ((Sum.elim
      (fun x => (Sum.elim Empty.elim (fun i : Fin k => (L.con (cs i)).term) x).realize Empty.elim)
      (![a] ∘ Fin.castAdd 0) ∘
      Sum.elim (Sum.inl ∘ Sum.inl)
        (Fin.lastCases (motive := fun _ => (Empty ⊕ Fin k) ⊕ Fin 1)
          (Sum.inr (0 : Fin 1)) fun i => Sum.inl (Sum.inr i))) ∘ Sum.inr) =
      Fin.snoc (fun i => (L.con (cs i) : M)) a := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc]
    · intro j
      simp [Fin.snoc, Term.realize_constants]
  rw [hL, hR]

/-- A maximal, Henkin-witnessed theory `M : L[[C]].Theory` provides witnesses for all function
applications on constants. -/
theorem henkin_witness_func {M : L[[C]].Theory} (hmax : M.IsMaximal)
    (hwit : ∀ φ : L[[C]].BoundedFormula Empty 1, φ.ex ∈ M → ∃ c : C, instConstants φ ![c] ∈ M)
    {n : ℕ} (f : L[[C]].Functions n) (cs : Fin n → C) :
    ∃ d : C, (Term.func f (fun i => (L.con (cs i)).term)).equal (L.con d).term ∈ M := by
  let t : L[[C]].Term (Empty ⊕ Fin 1) := Term.func f (fun i => (L.con (cs i)).term)
  let φ : L[[C]].BoundedFormula Empty 1 := Term.bdEqual t (&0)
  have hex : φ.ex ∈ M := by
    apply hmax.mem_of_models
    rw [Theory.models_sentence_iff]
    intro N
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    refine ⟨Structure.funMap f (fun i => (L.con (cs i) : N)), ?_⟩
    simp [φ, t, Term.realize_constants, Fin.snoc]
  rcases hwit φ hex with ⟨d, hd⟩
  refine ⟨d, hmax.mem_of_models ?_⟩
  rw [Theory.models_sentence_iff]
  intro N
  have hNd : N ⊨ instConstants φ ![d] := Theory.realize_sentence_of_mem M hd
  rw [realize_instConstants] at hNd
  simpa [φ, t, Sentence.Realize, Formula.realize_equal, Term.realize_constants] using hNd

/-- The Henkin prestructure on `C` relative to a setoid `s` agreeing with equality in `M`. -/
@[instance_reducible]
noncomputable def henkinPrestructure {M : L[[C]].Theory} (hmax : M.IsMaximal)
    (hwit : ∀ φ : L[[C]].BoundedFormula Empty 1, φ.ex ∈ M → ∃ c : C, instConstants φ ![c] ∈ M)
    (s : Setoid C)
    (hs : ∀ c₁ c₂ : C, s.r c₁ c₂ ↔ ((L.con c₁).term.equal (L.con c₂).term) ∈ M) :
    L[[C]].Prestructure s where
  toStructure :=
    { funMap := fun {n} f cs => (henkin_witness_func hmax hwit f cs).choose
      RelMap := fun {n} r cs => r.formula (fun i => (L.con (cs i)).term) ∈ M }
  fun_equiv := by
    intro n f xs ys hxy
    change s.r (henkin_witness_func hmax hwit f xs).choose (henkin_witness_func hmax hwit f ys).choose
    rw [hs]
    apply hmax.mem_of_models
    rw [Theory.models_sentence_iff]
    intro N
    have hxs : N ⊨ (Term.func f (fun i => (L.con (xs i)).term)).equal
        (L.con (henkin_witness_func hmax hwit f xs).choose).term :=
      Theory.realize_sentence_of_mem M (henkin_witness_func hmax hwit f xs).choose_spec
    have hys : N ⊨ (Term.func f (fun i => (L.con (ys i)).term)).equal
        (L.con (henkin_witness_func hmax hwit f ys).choose).term :=
      Theory.realize_sentence_of_mem M (henkin_witness_func hmax hwit f ys).choose_spec
    have harg : (fun i => (L.con (xs i) : N)) = (fun i => (L.con (ys i) : N)) := by
      funext i
      have hi : N ⊨ (L.con (xs i)).term.equal (L.con (ys i)).term :=
        Theory.realize_sentence_of_mem M ((hs (xs i) (ys i)).1 (hxy i))
      simpa [Sentence.Realize, Formula.realize_equal, Term.realize_constants] using hi
    simp only [Sentence.Realize, Formula.realize_equal, Term.realize_func,
      Term.realize_constants] at hxs hys ⊢
    rw [← hxs, ← hys, harg]
  rel_equiv := by
    intro n r xs ys hxy
    apply propext
    change r.formula (fun i => (L.con (xs i)).term) ∈ M ↔
      r.formula (fun i => (L.con (ys i)).term) ∈ M
    have hiff : ∀ N : Theory.ModelType M,
        N ⊨ r.formula (fun i => (L.con (xs i)).term) ↔
          N ⊨ r.formula (fun i => (L.con (ys i)).term) := fun N => by
      have harg : (fun i => (L.con (xs i) : N)) = (fun i => (L.con (ys i) : N)) := by
        funext i
        have hi : N ⊨ (L.con (xs i)).term.equal (L.con (ys i)).term :=
          Theory.realize_sentence_of_mem M ((hs (xs i) (ys i)).1 (hxy i))
        simpa [Sentence.Realize, Formula.realize_equal, Term.realize_constants] using hi
      simp only [Sentence.Realize, Formula.realize_rel, Term.realize_constants, harg]
    rw [hmax.mem_iff_models, hmax.mem_iff_models, Theory.models_sentence_iff,
      Theory.models_sentence_iff]
    exact forall_congr' hiff

section HenkinTruth

variable {M : L[[C]].Theory} (hmax : M.IsMaximal)
variable (hwit : ∀ φ : L[[C]].BoundedFormula Empty 1, φ.ex ∈ M → ∃ c : C, instConstants φ ![c] ∈ M)
variable (s : Setoid C)
variable (hs : ∀ c₁ c₂ : C, s.r c₁ c₂ ↔ ((L.con c₁).term.equal (L.con c₂).term) ∈ M)
variable [ps : L[[C]].Prestructure s]
variable (hfun_ps : ∀ {n : ℕ} (f : L[[C]].Functions n) (cs : Fin n → C),
    (Term.func f (fun i => (L.con (cs i)).term)).equal
      (L.con (@Structure.funMap L[[C]] C ps.toStructure n f cs)).term ∈ M)
variable (hrel_ps : ∀ {n : ℕ} (r : L[[C]].Relations n) (cs : Fin n → C),
    @Structure.RelMap L[[C]] C ps.toStructure n r cs ↔
      r.formula (fun i => (L.con (cs i)).term) ∈ M)

include hmax hfun_ps in
/-- Fundamental evaluation lemma for closed terms in a Henkin quotient structure. -/
theorem henkin_term_realize (t : L[[C]].Term Empty) :
    ∃ c : C, t.realize Empty.elim = (⟦c⟧ : Quotient s) ∧ t.equal (L.con c).term ∈ M := by
  induction t with
  | var e => exact e.elim
  | @func n f ts ih =>
      choose cs hcs_eq hcs_mem using ih
      let d : C := @Structure.funMap L[[C]] C ps.toStructure n f cs
      refine ⟨d, ?_, ?_⟩
      · simp only [Term.realize, hcs_eq]
        exact funMap_quotient_mk' s f cs
      · apply hmax.mem_of_models
        rw [Theory.models_sentence_iff]
        intro N
        have hd : N ⊨ (Term.func f (fun i => (L.con (cs i)).term)).equal (L.con d).term :=
          Theory.realize_sentence_of_mem M (hfun_ps f cs)
        have hts : (fun i => (ts i).realize (default : Empty → N)) =
            (fun i => (L.con (cs i) : N)) := by
          funext i
          have hi : N ⊨ (ts i).equal (L.con (cs i)).term :=
            Theory.realize_sentence_of_mem M (hcs_mem i)
          simpa [Sentence.Realize, Formula.realize_equal, Term.realize_constants] using hi
        simp only [Sentence.Realize, Formula.realize_equal, Term.realize_func,
          Term.realize_constants] at hd ⊢
        rw [hts, hd]

include hmax hs hfun_ps in
theorem henkin_term_realize_iff (t : L[[C]].Term Empty) (c : C) :
    t.realize Empty.elim = (⟦c⟧ : Quotient s) ↔ t.equal (L.con c).term ∈ M := by
  rcases henkin_term_realize hmax s hfun_ps t with ⟨d, hd_eq, hd_mem⟩
  rw [hd_eq, Quotient.eq, hs,
    hmax.mem_iff_models, hmax.mem_iff_models, Theory.models_sentence_iff,
    Theory.models_sentence_iff]
  refine forall_congr' fun N => ?_
  have hNd : N ⊨ t.equal (L.con d).term := Theory.realize_sentence_of_mem M hd_mem
  simp only [Sentence.Realize, Formula.realize_equal, Term.realize_constants] at hNd ⊢
  rw [hNd]

include hmax hs hfun_ps in
theorem henkin_con_eq_mk (c : C) : (L.con c : Quotient s) = ⟦c⟧ := by
  rw [← Term.realize_constants (α := Empty) (v := Empty.elim),
    henkin_term_realize_iff hmax s hs hfun_ps]
  exact (hs c c).1 (s.iseqv.1 c)

include hmax hwit hs hfun_ps hrel_ps in
/-- Fundamental Truth Lemma for a Henkin quotient structure: a bounded formula holds at
equivalence classes `⟦cs⟧` iff its constant instantiation belongs to `M`. -/
theorem henkin_truth {k : ℕ} (φ : L[[C]].BoundedFormula Empty k) (cs : Fin k → C) :
    φ.Realize Empty.elim (fun i => (⟦cs i⟧ : Quotient s)) ↔ instConstants φ cs ∈ M := by
  induction φ with
  | falsum =>
      simp only [BoundedFormula.Realize, false_iff]
      intro hbot
      rcases hmax.1 with ⟨N⟩
      exact @Theory.realize_sentence_of_mem L[[C]] N _ M N.is_model _ hbot
  | @equal k t₁ t₂ =>
      let t₁' : L[[C]].Term Empty := t₁.subst (Sum.elim Empty.elim fun i => (L.con (cs i)).term)
      let t₂' : L[[C]].Term Empty := t₂.subst (Sum.elim Empty.elim fun i => (L.con (cs i)).term)
      have ht_eval : ∀ (t : L[[C]].Term (Empty ⊕ Fin k)),
          t.realize (Sum.elim Empty.elim fun i => (⟦cs i⟧ : Quotient s)) =
            (t.subst (Sum.elim Empty.elim fun i => (L.con (cs i)).term)).realize Empty.elim := fun t => by
        rw [Term.realize_subst]
        congr 1
        funext x
        rcases x with e | i
        · exact e.elim
        · simp [Term.realize_constants, henkin_con_eq_mk hmax s hs hfun_ps]
      rcases henkin_term_realize hmax s hfun_ps t₁' with ⟨d₁, hd₁_eq, hd₁_mem⟩
      rcases henkin_term_realize hmax s hfun_ps t₂' with ⟨d₂, hd₂_eq, hd₂_mem⟩
      simp only [BoundedFormula.Realize]
      rw [ht_eval t₁, ht_eval t₂, hd₁_eq, hd₂_eq, Quotient.eq, hs,
        hmax.mem_iff_models, hmax.mem_iff_models, Theory.models_sentence_iff,
        Theory.models_sentence_iff]
      refine forall_congr' fun N => ?_
      rw [realize_instConstants]
      have h1 : N ⊨ t₁'.equal (L.con d₁).term := Theory.realize_sentence_of_mem M hd₁_mem
      have h2 : N ⊨ t₂'.equal (L.con d₂).term := Theory.realize_sentence_of_mem M hd₂_mem
      have htN : ∀ (t : L[[C]].Term (Empty ⊕ Fin k)),
          (t.subst (Sum.elim Empty.elim fun i => (L.con (cs i)).term)).realize (default : Empty → N) =
            t.realize (Sum.elim Empty.elim fun i => (L.con (cs i) : N)) := fun t => by
        rw [Term.realize_subst]
        congr 1
        funext x
        rcases x with e | i
        · exact e.elim
        · simp [Term.realize_constants]
      simp only [Sentence.Realize, Formula.realize_equal, Term.realize_constants,
        BoundedFormula.Realize] at h1 h2 ⊢
      rw [← h1, ← h2, htN t₁, htN t₂]
  | @rel k n R ts =>
      have ht_eval : ∀ i : Fin n,
          (ts i).realize (Sum.elim Empty.elim fun j => (⟦cs j⟧ : Quotient s)) =
            ((ts i).subst (Sum.elim Empty.elim fun j => (L.con (cs j)).term)).realize Empty.elim := fun i => by
        rw [Term.realize_subst]
        congr 1
        funext x
        rcases x with e | j
        · exact e.elim
        · simp [Term.realize_constants, henkin_con_eq_mk hmax s hs hfun_ps]
      have hwit_ts : ∀ i : Fin n, ∃ d : C,
          ((ts i).subst (Sum.elim Empty.elim fun j => (L.con (cs j)).term)).realize Empty.elim =
            (⟦d⟧ : Quotient s) ∧
          ((ts i).subst (Sum.elim Empty.elim fun j => (L.con (cs j)).term)).equal
            (L.con d).term ∈ M :=
        fun i => henkin_term_realize hmax s hfun_ps _
      choose ds hds_eq hds_mem using hwit_ts
      simp only [BoundedFormula.Realize, ht_eval, hds_eq]
      rw [relMap_quotient_mk' s R ds, hrel_ps R ds]
      rw [hmax.mem_iff_models, hmax.mem_iff_models, Theory.models_sentence_iff,
        Theory.models_sentence_iff]
      refine forall_congr' fun N => ?_
      rw [realize_instConstants]
      have harg : (fun i => (L.con (ds i) : N)) =
          fun i => (ts i).realize (Sum.elim Empty.elim fun j => (L.con (cs j) : N)) := by
        funext i
        have hi : N ⊨ ((ts i).subst (Sum.elim Empty.elim fun j => (L.con (cs j)).term)).equal
            (L.con (ds i)).term := Theory.realize_sentence_of_mem M (hds_mem i)
        simp only [Sentence.Realize, Formula.realize_equal, Term.realize_constants] at hi
        rw [← hi, Term.realize_subst]
        congr 1
        funext x
        rcases x with e | j
        · exact e.elim
        · simp [Term.realize_constants]
      simp only [Sentence.Realize, Formula.realize_rel, Term.realize_constants,
        BoundedFormula.Realize, harg]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [BoundedFormula.Realize, ih₁ cs, ih₂ cs]
      constructor
      · intro himp
        rcases hmax.mem_or_not_mem (instConstants φ₁ cs) with h1 | h1
        · apply hmax.mem_of_models
          rw [Theory.models_sentence_iff]
          intro N
          rw [realize_instConstants, BoundedFormula.realize_imp]
          intro _
          exact (realize_instConstants φ₂ cs).1 (Theory.realize_sentence_of_mem M (himp h1))
        · apply hmax.mem_of_models
          rw [Theory.models_sentence_iff]
          intro N
          rw [realize_instConstants, BoundedFormula.realize_imp]
          intro hN1
          exact absurd ((realize_instConstants φ₁ cs).2 hN1)
            ((Sentence.realize_not N).1 (Theory.realize_sentence_of_mem M h1))
      · intro himp h1
        apply hmax.mem_of_models
        rw [Theory.models_sentence_iff]
        intro N
        have hNimp : N ⊨ instConstants (φ₁.imp φ₂) cs := Theory.realize_sentence_of_mem M himp
        have hN1 : N ⊨ instConstants φ₁ cs := Theory.realize_sentence_of_mem M h1
        rw [realize_instConstants, BoundedFormula.realize_imp] at hNimp
        rw [realize_instConstants] at hN1 ⊢
        exact hNimp hN1
  | @all k φ ih =>
      simp only [BoundedFormula.realize_all]
      constructor
      · intro hall
        by_contra hnotmem
        have hneg : (instConstants φ.all cs).not ∈ M :=
          (hmax.mem_or_not_mem _).resolve_left hnotmem
        have hex : (instInitConstants φ.not cs).ex ∈ M := by
          apply hmax.mem_of_models
          rw [Theory.models_sentence_iff]
          intro N
          have hN := (Sentence.realize_not N).1 (Theory.realize_sentence_of_mem M hneg)
          rw [realize_instConstants, BoundedFormula.realize_all, not_forall] at hN
          rcases hN with ⟨a, ha⟩
          rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
          refine ⟨a, ?_⟩
          have hdef : (default : Empty → N) = Empty.elim := funext fun e => e.elim
          have hsnoc : Fin.snoc (default : Fin 0 → N) a = ![a] := by
            funext i; rw [Fin.eq_zero i]; rfl
          rw [hdef, hsnoc, realize_instInitConstants]
          exact ha
        rcases hwit (instInitConstants φ.not cs) hex with ⟨c, hc⟩
        have hnsnoc : (instConstants φ (Fin.snoc cs c)).not ∈ M := by
          apply hmax.mem_of_models
          rw [Theory.models_sentence_iff]
          intro N
          have hNc : N ⊨ instConstants (instInitConstants φ.not cs) ![c] :=
            Theory.realize_sentence_of_mem M hc
          rw [realize_instConstants] at hNc
          have harg : (fun i : Fin 1 => (L.con (![c] i) : N)) = ![(L.con c : N)] := by
            funext i; rw [Fin.eq_zero i]; rfl
          rw [harg, realize_instInitConstants] at hNc
          rw [Sentence.realize_not, realize_instConstants]
          have hsnoc : (fun i => (L.con (Fin.snoc (α := fun _ => C) cs c i) : N)) =
              Fin.snoc (α := fun _ => N) (fun i => (L.con (cs i) : N)) (L.con c : N) := by
            funext i
            refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
          rw [hsnoc]
          exact hNc
        have hsnoc_mem : instConstants φ (Fin.snoc (α := fun _ => C) cs c) ∈ M := by
          rw [← ih (Fin.snoc (α := fun _ => C) cs c)]
          have hsnoc_q : (fun i => (⟦Fin.snoc (α := fun _ => C) cs c i⟧ : Quotient s)) =
              Fin.snoc (α := fun _ => Quotient s) (fun i => (⟦cs i⟧ : Quotient s)) ⟦c⟧ := by
            funext i
            refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
          rw [hsnoc_q]
          exact hall ⟦c⟧
        rcases hmax.1 with ⟨N⟩
        exact (Sentence.realize_not N).1 (Theory.realize_sentence_of_mem M hnsnoc)
          (Theory.realize_sentence_of_mem M hsnoc_mem)
      · intro hall x
        induction x using Quotient.ind with
        | _ c =>
            have hsnoc_q : Fin.snoc (fun i => (⟦cs i⟧ : Quotient s)) (⟦c⟧ : Quotient s) =
                fun i => (⟦Fin.snoc (α := fun _ => C) cs c i⟧ : Quotient s) := by
              funext i
              refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
            rw [hsnoc_q, ih (Fin.snoc cs c)]
            apply hmax.mem_of_models
            rw [Theory.models_sentence_iff]
            intro N
            have hNall : N ⊨ instConstants φ.all cs := Theory.realize_sentence_of_mem M hall
            rw [realize_instConstants, BoundedFormula.realize_all] at hNall
            rw [realize_instConstants]
            have hsnocN : (fun i => (L.con (Fin.snoc (α := fun _ => C) cs c i) : N)) =
                Fin.snoc (fun i => (L.con (cs i) : N)) (L.con c : N) := by
              funext i
              refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
            rw [hsnocN]
            exact hNall (L.con c : N)

include hmax hwit hs hfun_ps hrel_ps in
/-- The Henkin quotient structure models `M`. -/
theorem henkin_model : (Quotient s) ⊨ M := by
  rw [Theory.model_iff]
  intro σ hσ
  have hinst : instConstants σ (![] : Fin 0 → C) ∈ M := by
    apply hmax.mem_of_models
    rw [Theory.models_sentence_iff]
    intro N
    rw [realize_instConstants]
    have hdef : (fun i : Fin 0 => (L.con ((![] : Fin 0 → C) i) : N)) = default :=
      Subsingleton.elim _ _
    have hdefE : (Empty.elim : Empty → N) = default := funext fun e => e.elim
    rw [hdef, hdefE]
    exact Theory.realize_sentence_of_mem M hσ
  have hreal := (henkin_truth hmax hwit s hs hfun_ps hrel_ps σ (![] : Fin 0 → C)).2 hinst
  have hdef : (fun i : Fin 0 => (⟦(![] : Fin 0 → C) i⟧ : Quotient s)) = default :=
    Subsingleton.elim _ _
  have hdefE : (Empty.elim : Empty → Quotient s) = default := funext fun e => e.elim
  rw [hdef, hdefE] at hreal
  exact hreal

end HenkinTruth

end HenkinModel

section MainTheorems

variable {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- **Master Inseparability Theorem**: If `(T₁, T₂)` is inseparable over `L₀`, then
`(pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂` is satisfiable. -/
theorem isSatisfiable_pushout_of_isInseparable {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : IsInseparable ι₁ ι₂ T₁ T₂) :
    ((pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂).IsSatisfiable := by
  let C := HenkinLimit L₁ L₂
  have hunion : IsInseparable (ι₁.addConstants C) (ι₂.addConstants C)
      (henkinUnionLeft L₁ L₂ T₁ T₂) (henkinUnionRight L₁ L₂ T₁ T₂) :=
    henkinUnion_isInseparable L₁ L₂ h
  rcases exists_maximal_isInseparable hunion with
    ⟨M₁, M₂, hU₁M₁, hU₂M₂, hM₁max, hM₂max, hAgree⟩
  -- Henkin witness property for M₁
  have hwit₁ : ∀ φ : L₁[[C]].BoundedFormula Empty 1,
      φ.ex ∈ M₁ → ∃ c : C, instConstants φ ![c] ∈ M₁ := by
    intro φ hφex
    rcases exists_henkinStage_boundedFormula L₁ L₂ L₁ φ with ⟨n, φ₀, rfl⟩
    let W₁ := L₁[[HenkinStage L₁ L₂ n]].BoundedFormula Empty 1
    let c : C := henkinStageIncl L₁ L₂ (n + 1) (Sum.inl (Sum.inr φ₀))
    refine ⟨c, ?_⟩
    let w_mid : L₁[[HenkinMid L₁ L₂ n]].Sentence :=
      (withConstantsSumEquiv L₁ (HenkinStage L₁ L₂ n) W₁).invLHom.onSentence
        (henkinWitness L₁[[HenkinStage L₁ L₂ n]] φ₀)
    have hw_in_M₁ : (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (n + 1))).onSentence
        ((L₁.lhomWithConstantsMap (Sum.inl : HenkinMid L₁ L₂ n → HenkinStage L₁ L₂ (n + 1))).onSentence
          w_mid) ∈ M₁ := by
      apply hU₁M₁
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      refine ⟨(L₁.lhomWithConstantsMap Sum.inl).onSentence w_mid,
        ⟨w_mid, ⟨henkinWitness L₁[[HenkinStage L₁ L₂ n]] φ₀, Or.inr ⟨φ₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    apply hM₁max.mem_of_models
    rw [Theory.models_sentence_iff]
    intro N
    have hNw : N ⊨ (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (n + 1))).onSentence
        ((L₁.lhomWithConstantsMap (Sum.inl : HenkinMid L₁ L₂ n → HenkinStage L₁ L₂ (n + 1))).onSentence
          w_mid) :=
      Theory.realize_sentence_of_mem M₁ hw_in_M₁
    have hNex : N ⊨ ((L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onBoundedFormula φ₀).ex :=
      Theory.realize_sentence_of_mem M₁ hφex
    let ψ : (L₁[[HenkinStage L₁ L₂ n]])[[W₁]] →ᴸ L₁[[C]] :=
      ((L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (n + 1))).comp
        (L₁.lhomWithConstantsMap (Sum.inl : HenkinMid L₁ L₂ n → HenkinStage L₁ L₂ (n + 1)))).comp
        (withConstantsSumEquiv L₁ (HenkinStage L₁ L₂ n) W₁).invLHom
    have hψ_comp : ψ.comp ((L₁[[HenkinStage L₁ L₂ n]]).lhomWithConstants W₁) =
        L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n) := by
      ext l x
      · cases l with
        | zero => rcases x with x | x <;> rfl
        | succ l =>
            rcases x with x | e
            · rfl
            · exact PEmpty.elim e
      · rcases x with x | e
        · rfl
        · exact Empty.elim e
    have hψ_con : ψ.onFunction (L₁[[HenkinStage L₁ L₂ n]].con φ₀) = L₁.con c := rfl
    have hNw_ψ : N ⊨ ψ.onSentence (henkinWitness L₁[[HenkinStage L₁ L₂ n]] φ₀) := by
      dsimp only [ψ]
      rw [onSentence_comp, onSentence_comp]
      exact hNw
    let _ : (L₁[[HenkinStage L₁ L₂ n]])[[W₁]].Structure N := ψ.reduct N
    have hNw' : N ⊨ henkinWitness L₁[[HenkinStage L₁ L₂ n]] φ₀ :=
      (LHom.realize_onSentence (M := N) ψ _).1 hNw_ψ
    rw [henkinWitness, Sentence.realize_imp, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex, realize_instConstants] at hNw'
    have heq : ψ.onBoundedFormula (((L₁[[HenkinStage L₁ L₂ n]]).lhomWithConstants W₁).onBoundedFormula φ₀) =
        (L₁.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onBoundedFormula φ₀ := by
      rw [← onBoundedFormula_comp, hψ_comp]
    have hNex' : ∃ a : N,
        (((L₁[[HenkinStage L₁ L₂ n]]).lhomWithConstants W₁).onBoundedFormula φ₀).Realize
          default (Fin.snoc default a) := by
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at hNex
      rcases hNex with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← LHom.realize_onBoundedFormula (M := N) ψ, heq]
      exact ha
    have hNres := hNw' hNex'
    rw [realize_instConstants, ← heq, LHom.realize_onBoundedFormula (M := N) ψ]
    have harg : (fun i : Fin 1 => (L₁.con (![c] i) : N)) =
        fun i : Fin 1 => @Structure.funMap _ N (ψ.reduct N) 0
          (L₁[[HenkinStage L₁ L₂ n]].con (![φ₀] i)) ![] := by
      funext i; rw [Fin.eq_zero i]
      change Structure.funMap (L₁.con c) ![] =
        Structure.funMap (ψ.onFunction (L₁[[HenkinStage L₁ L₂ n]].con φ₀)) ![]
      rw [hψ_con]
    convert hNres using 1
    exact harg
  -- Henkin witness property for M₂
  have hwit₂ : ∀ φ : L₂[[C]].BoundedFormula Empty 1,
      φ.ex ∈ M₂ → ∃ c : C, instConstants φ ![c] ∈ M₂ := by
    intro φ hφex
    rcases exists_henkinStage_boundedFormula L₁ L₂ L₂ φ with ⟨n, φ₀, rfl⟩
    let W₂ := L₂[[HenkinMid L₁ L₂ n]].BoundedFormula Empty 1
    let φ_mid : W₂ := (L₂.lhomWithConstantsMap Sum.inl).onBoundedFormula φ₀
    let c : C := henkinStageIncl L₁ L₂ (n + 1) (Sum.inr φ_mid)
    refine ⟨c, ?_⟩
    have hw_in_M₂ : (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (n + 1))).onSentence
        ((withConstantsSumEquiv L₂ (HenkinMid L₁ L₂ n) W₂).invLHom.onSentence
          (henkinWitness L₂[[HenkinMid L₁ L₂ n]] φ_mid)) ∈ M₂ := by
      apply hU₂M₂
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      refine ⟨_, ⟨henkinWitness L₂[[HenkinMid L₁ L₂ n]] φ_mid, Or.inr ⟨φ_mid, rfl⟩, rfl⟩, rfl⟩
    apply hM₂max.mem_of_models
    rw [Theory.models_sentence_iff]
    intro N
    have hNw : N ⊨ (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (n + 1))).onSentence
        ((withConstantsSumEquiv L₂ (HenkinMid L₁ L₂ n) W₂).invLHom.onSentence
          (henkinWitness L₂[[HenkinMid L₁ L₂ n]] φ_mid)) :=
      Theory.realize_sentence_of_mem M₂ hw_in_M₂
    have hNex : N ⊨ ((L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onBoundedFormula φ₀).ex :=
      Theory.realize_sentence_of_mem M₂ hφex
    let ψ : (L₂[[HenkinMid L₁ L₂ n]])[[W₂]] →ᴸ L₂[[C]] :=
      (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (n + 1))).comp
        (withConstantsSumEquiv L₂ (HenkinMid L₁ L₂ n) W₂).invLHom
    have hψ_comp : (ψ.comp ((L₂[[HenkinMid L₁ L₂ n]]).lhomWithConstants W₂)).comp
        (L₂.lhomWithConstantsMap Sum.inl) =
        L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n) := by
      ext l x
      · cases l with
        | zero => rcases x with x | x <;> rfl
        | succ l =>
            rcases x with x | e
            · rfl
            · exact PEmpty.elim e
      · rcases x with x | e
        · rfl
        · exact Empty.elim e
    have hψ_con : ψ.onFunction (L₂[[HenkinMid L₁ L₂ n]].con φ_mid) = L₂.con c := rfl
    have hNw_ψ : N ⊨ ψ.onSentence (henkinWitness L₂[[HenkinMid L₁ L₂ n]] φ_mid) := by
      have hcomp : ψ.onSentence (henkinWitness L₂[[HenkinMid L₁ L₂ n]] φ_mid) =
          (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (n + 1))).onSentence
            ((withConstantsSumEquiv L₂ (HenkinMid L₁ L₂ n) W₂).invLHom.onSentence
              (henkinWitness L₂[[HenkinMid L₁ L₂ n]] φ_mid)) :=
        onSentence_comp (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ (n + 1)))
          (withConstantsSumEquiv L₂ (HenkinMid L₁ L₂ n) W₂).invLHom
          (henkinWitness L₂[[HenkinMid L₁ L₂ n]] φ_mid)
      rw [hcomp]
      exact hNw
    let _ : (L₂[[HenkinMid L₁ L₂ n]])[[W₂]].Structure N := ψ.reduct N
    have hNw' : N ⊨ henkinWitness L₂[[HenkinMid L₁ L₂ n]] φ_mid :=
      (LHom.realize_onSentence (M := N) ψ _).1 hNw_ψ
    rw [henkinWitness, Sentence.realize_imp, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex, realize_instConstants] at hNw'
    have heq : ψ.onBoundedFormula (((L₂[[HenkinMid L₁ L₂ n]]).lhomWithConstants W₂).onBoundedFormula φ_mid) =
        (L₂.lhomWithConstantsMap (henkinStageIncl L₁ L₂ n)).onBoundedFormula φ₀ := by
      dsimp only [φ_mid]
      rw [← onBoundedFormula_comp, ← onBoundedFormula_comp, hψ_comp]
    have hNex' : ∃ a : N,
        (((L₂[[HenkinMid L₁ L₂ n]]).lhomWithConstants W₂).onBoundedFormula φ_mid).Realize
          default (Fin.snoc default a) := by
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at hNex
      rcases hNex with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← LHom.realize_onBoundedFormula (M := N) ψ, heq]
      exact ha
    have hNres := hNw' hNex'
    rw [realize_instConstants, ← heq, LHom.realize_onBoundedFormula (M := N) ψ]
    have harg : (fun i : Fin 1 => (L₂.con (![c] i) : N)) =
        fun i : Fin 1 => @Structure.funMap _ N (ψ.reduct N) 0
          (L₂[[HenkinMid L₁ L₂ n]].con (![φ_mid] i)) ![] := by
      funext i; rw [Fin.eq_zero i]
      change Structure.funMap (L₂.con c) ![] =
        Structure.funMap (ψ.onFunction (L₂[[HenkinMid L₁ L₂ n]].con φ_mid)) ![]
      rw [hψ_con]
    convert hNres using 1
    exact harg
  -- Shared equivalence relation on C
  let s : Setoid C :=
    { r := fun c₁ c₂ => ((L₁.con c₁).term.equal (L₁.con c₂).term) ∈ M₁
      iseqv :=
        { refl := fun c => hM₁max.mem_of_models (Theory.models_sentence_iff.2 fun N => by
            simp [Sentence.Realize, Formula.realize_equal])
          symm := fun {c₁ c₂} h12 => hM₁max.mem_of_models (Theory.models_sentence_iff.2 fun N => by
            have hN : N ⊨ (L₁.con c₁).term.equal (L₁.con c₂).term :=
              Theory.realize_sentence_of_mem M₁ h12
            rw [Sentence.Realize, Formula.realize_equal, Term.realize_constants,
              Term.realize_constants] at hN ⊢
            exact hN.symm)
          trans := fun {c₁ c₂ c₃} h12 h23 =>
            hM₁max.mem_of_models (Theory.models_sentence_iff.2 fun N => by
              have hN12 : N ⊨ (L₁.con c₁).term.equal (L₁.con c₂).term :=
                Theory.realize_sentence_of_mem M₁ h12
              have hN23 : N ⊨ (L₁.con c₂).term.equal (L₁.con c₃).term :=
                Theory.realize_sentence_of_mem M₁ h23
              rw [Sentence.Realize, Formula.realize_equal, Term.realize_constants,
                Term.realize_constants] at hN12 hN23 ⊢
              exact hN12.trans hN23) } }
  have hs₁ : ∀ c₁ c₂ : C, s.r c₁ c₂ ↔ ((L₁.con c₁).term.equal (L₁.con c₂).term) ∈ M₁ :=
    fun _ _ => Iff.rfl
  have hs₂ : ∀ c₁ c₂ : C, s.r c₁ c₂ ↔ ((L₂.con c₁).term.equal (L₂.con c₂).term) ∈ M₂ := fun c₁ c₂ => by
    have heq₁ : ((L₁.con c₁).term.equal (L₁.con c₂).term) =
        (ι₁.addConstants C).onSentence ((L₀.con c₁).term.equal (L₀.con c₂).term) := by
      simp only [LHom.onSentence, LHom.onFormula, Term.equal, Term.bdEqual, LHom.onBoundedFormula,
        addConstants_onTerm_relabel_con]
    have heq₂ : ((L₂.con c₁).term.equal (L₂.con c₂).term) =
        (ι₂.addConstants C).onSentence ((L₀.con c₁).term.equal (L₀.con c₂).term) := by
      simp only [LHom.onSentence, LHom.onFormula, Term.equal, Term.bdEqual, LHom.onBoundedFormula,
        addConstants_onTerm_relabel_con]
    rw [hs₁, heq₁, heq₂]
    exact hAgree ((L₀.con c₁).term.equal (L₀.con c₂).term)
  -- Build the two Henkin structures on Q = Quotient s
  let ps₁ : L₁[[C]].Prestructure s := henkinPrestructure hM₁max hwit₁ s hs₁
  let ps₂ : L₂[[C]].Prestructure s := henkinPrestructure hM₂max hwit₂ s hs₂
  let st₁C : L₁[[C]].Structure (Quotient s) := @Language.quotientStructure L₁[[C]] C s ps₁
  let st₂C : L₂[[C]].Structure (Quotient s) := @Language.quotientStructure L₂[[C]] C s ps₂
  let st₁ : L₁.Structure (Quotient s) :=
    @LHom.reduct L₁ L₁[[C]] (L₁.lhomWithConstants C) (Quotient s) st₁C
  let st₂ : L₂.Structure (Quotient s) :=
    @LHom.reduct L₂ L₂[[C]] (L₂.lhomWithConstants C) (Quotient s) st₂C
  -- Check that the L₀-reducts of st₁ and st₂ coincide
  have hfun : ∀ {n} (f : L₀.Functions n) (xs : Fin n → Quotient s),
      @Structure.funMap L₁ (Quotient s) st₁ n (ι₁.onFunction f) xs =
        @Structure.funMap L₂ (Quotient s) st₂ n (ι₂.onFunction f) xs := by
    intro n f xs
    choose cs hcs using fun i => Quotient.exists_rep (xs i)
    have hxs : xs = fun i => (⟦cs i⟧ : Quotient s) := funext fun i => (hcs i).symm
    rw [hxs]
    change @Structure.funMap L₁[[C]] (Quotient s) st₁C n (Sum.inl (ι₁.onFunction f))
        (fun i => (⟦cs i⟧ : Quotient s)) =
      @Structure.funMap L₂[[C]] (Quotient s) st₂C n (Sum.inl (ι₂.onFunction f))
        (fun i => (⟦cs i⟧ : Quotient s))
    rw [@funMap_quotient_mk' L₁[[C]] C s ps₁ n (Sum.inl (ι₁.onFunction f)) cs,
        @funMap_quotient_mk' L₂[[C]] C s ps₂ n (Sum.inl (ι₂.onFunction f)) cs]
    let d₁ : C := (henkin_witness_func hM₁max hwit₁ (Sum.inl (ι₁.onFunction f)) cs).choose
    let d₂ : C := (henkin_witness_func hM₂max hwit₂ (Sum.inl (ι₂.onFunction f)) cs).choose
    change (⟦d₁⟧ : Quotient s) = (⟦d₂⟧ : Quotient s)
    rw [Quotient.eq, hs₂]
    have hd₁_in_M₁ : (Term.func (Sum.inl (ι₁.onFunction f))
        (fun i => (L₁.con (cs i)).term)).equal (L₁.con d₁).term ∈ M₁ :=
      (henkin_witness_func hM₁max hwit₁ (Sum.inl (ι₁.onFunction f)) cs).choose_spec
    have hd₂_in_M₂ : (Term.func (Sum.inl (ι₂.onFunction f))
        (fun i => (L₂.con (cs i)).term)).equal (L₂.con d₂).term ∈ M₂ :=
      (henkin_witness_func hM₂max hwit₂ (Sum.inl (ι₂.onFunction f)) cs).choose_spec
    let σ₀ : L₀[[C]].Sentence :=
      (Term.func (Sum.inl f) (fun i => (L₀.con (cs i)).term)).equal (L₀.con d₁).term
    have hd₁_in_M₂ : (Term.func (Sum.inl (ι₂.onFunction f))
        (fun i => (L₂.con (cs i)).term)).equal (L₂.con d₁).term ∈ M₂ := by
      have h1 : (ι₁.addConstants C).onSentence σ₀ =
          (Term.func (Sum.inl (ι₁.onFunction f))
            (fun i => (L₁.con (cs i)).term)).equal (L₁.con d₁).term := by
        simp only [σ₀, LHom.onSentence, LHom.onFormula, Term.equal, Term.bdEqual,
          LHom.onBoundedFormula, addConstants_onTerm_relabel_con]
        congr 1
        simp only [Term.relabel, LHom.onTerm]
        congr 1
        funext i
        exact addConstants_onTerm_relabel_con ι₁ C Sum.inl (cs i)
      have h2 : (ι₂.addConstants C).onSentence σ₀ =
          (Term.func (Sum.inl (ι₂.onFunction f))
            (fun i => (L₂.con (cs i)).term)).equal (L₂.con d₁).term := by
        simp only [σ₀, LHom.onSentence, LHom.onFormula, Term.equal, Term.bdEqual,
          LHom.onBoundedFormula, addConstants_onTerm_relabel_con]
        congr 1
        simp only [Term.relabel, LHom.onTerm]
        congr 1
        funext i
        exact addConstants_onTerm_relabel_con ι₂ C Sum.inl (cs i)
      rw [← h2, ← hAgree σ₀, h1]
      exact hd₁_in_M₁
    apply hM₂max.mem_of_models
    rw [Theory.models_sentence_iff]
    intro N
    have hN1 : N ⊨ (Term.func (Sum.inl (ι₂.onFunction f))
        (fun i => (L₂.con (cs i)).term)).equal (L₂.con d₁).term :=
      Theory.realize_sentence_of_mem M₂ hd₁_in_M₂
    have hN2 : N ⊨ (Term.func (Sum.inl (ι₂.onFunction f))
        (fun i => (L₂.con (cs i)).term)).equal (L₂.con d₂).term :=
      Theory.realize_sentence_of_mem M₂ hd₂_in_M₂
    simp only [Sentence.Realize, Formula.realize_equal, Term.realize_constants] at hN1 hN2 ⊢
    exact hN1.symm.trans hN2
  have hrel : ∀ {n} (r : L₀.Relations n) (xs : Fin n → Quotient s),
      @Structure.RelMap L₁ (Quotient s) st₁ n (ι₁.onRelation r) xs ↔
        @Structure.RelMap L₂ (Quotient s) st₂ n (ι₂.onRelation r) xs := by
    intro n r xs
    choose cs hcs using fun i => Quotient.exists_rep (xs i)
    have hxs : xs = fun i => (⟦cs i⟧ : Quotient s) := funext fun i => (hcs i).symm
    rw [hxs]
    change @Structure.RelMap L₁[[C]] (Quotient s) st₁C n (Sum.inl (ι₁.onRelation r))
        (fun i => (⟦cs i⟧ : Quotient s)) ↔
      @Structure.RelMap L₂[[C]] (Quotient s) st₂C n (Sum.inl (ι₂.onRelation r))
        (fun i => (⟦cs i⟧ : Quotient s))
    rw [@relMap_quotient_mk' L₁[[C]] C s ps₁ n (Sum.inl (ι₁.onRelation r)) cs,
        @relMap_quotient_mk' L₂[[C]] C s ps₂ n (Sum.inl (ι₂.onRelation r)) cs]
    let r₀ : L₀[[C]].Relations n := Sum.inl r
    let r₁ : L₁[[C]].Relations n := Sum.inl (ι₁.onRelation r)
    let r₂ : L₂[[C]].Relations n := Sum.inl (ι₂.onRelation r)
    let σ₀ : L₀[[C]].Sentence := r₀.formula (fun i => (L₀.con (cs i)).term)
    have h1 : (ι₁.addConstants C).onSentence σ₀ = r₁.formula (fun i => (L₁.con (cs i)).term) := by
      simp only [σ₀, r₀, r₁, LHom.onSentence, LHom.onFormula, Relations.formula,
        Relations.boundedFormula, LHom.onBoundedFormula]
      congr 1
      funext i
      exact addConstants_onTerm_relabel_con ι₁ C Sum.inl (cs i)
    have h2 : (ι₂.addConstants C).onSentence σ₀ = r₂.formula (fun i => (L₂.con (cs i)).term) := by
      simp only [σ₀, r₀, r₂, LHom.onSentence, LHom.onFormula, Relations.formula,
        Relations.boundedFormula, LHom.onBoundedFormula]
      congr 1
      funext i
      exact addConstants_onTerm_relabel_con ι₂ C Sum.inl (cs i)
    change r₁.formula (fun i => (L₁.con (cs i)).term) ∈ M₁ ↔
      r₂.formula (fun i => (L₂.con (cs i)).term) ∈ M₂
    rw [← h1, ← h2]
    exact hAgree σ₀
  -- Amalgamate st₁ and st₂ into a (PushoutLang ι₁ ι₂)-structure on Quotient s
  let stP : (PushoutLang ι₁ ι₂).Structure (Quotient s) :=
    amalgamateStructure st₁ st₂ hfun hrel
  have hexp₁ : @LHom.IsExpansionOn L₁ (PushoutLang ι₁ ι₂) (pushoutInl ι₁ ι₂) (Quotient s) st₁ stP :=
    amalgamateStructure_isExpansionOn_inl st₁ st₂ hfun hrel
  have hexp₂ : @LHom.IsExpansionOn L₂ (PushoutLang ι₁ ι₂) (pushoutInr ι₁ ι₂) (Quotient s) st₂ stP :=
    amalgamateStructure_isExpansionOn_inr st₁ st₂ hfun hrel
  have hQM₁ : @Theory.Model L₁[[C]] (Quotient s) st₁C M₁ :=
    @henkin_model L₁ C M₁ hM₁max hwit₁ s hs₁ ps₁
      (fun f cs => (henkin_witness_func hM₁max hwit₁ f cs).choose_spec)
      (fun _ _ => Iff.rfl)
  have hQM₂ : @Theory.Model L₂[[C]] (Quotient s) st₂C M₂ :=
    @henkin_model L₂ C M₂ hM₂max hwit₂ s hs₂ ps₂
      (fun f cs => (henkin_witness_func hM₂max hwit₂ f cs).choose_spec)
      (fun _ _ => Iff.rfl)
  have hQT₁ : @Theory.Model L₁ (Quotient s) st₁ T₁ := by
    refine ⟨fun σ hσ => ?_⟩
    have hσM₁ : (L₁.lhomWithConstants C).onSentence σ ∈ M₁ := by
      apply hU₁M₁
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      refine ⟨(L₁.lhomWithConstants _).onSentence σ, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [← onSentence_comp, lhomWithConstants, LHom.map_constants_comp_sumInl]
    exact (@LHom.realize_onSentence L₁ L₁[[C]] (Quotient s) st₁ st₁C
      (L₁.lhomWithConstants C) (LHom.isExpansionOn_reduct _ _) σ).1
      (@Theory.realize_sentence_of_mem L₁[[C]] (Quotient s) st₁C M₁ hQM₁ _ hσM₁)
  have hQT₂ : @Theory.Model L₂ (Quotient s) st₂ T₂ := by
    refine ⟨fun σ hσ => ?_⟩
    have hσM₂ : (L₂.lhomWithConstants C).onSentence σ ∈ M₂ := by
      apply hU₂M₂
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      refine ⟨(L₂.lhomWithConstants _).onSentence σ, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [← onSentence_comp, lhomWithConstants, LHom.map_constants_comp_sumInl]
    exact (@LHom.realize_onSentence L₂ L₂[[C]] (Quotient s) st₂ st₂C
      (L₂.lhomWithConstants C) (LHom.isExpansionOn_reduct _ _) σ).1
      (@Theory.realize_sentence_of_mem L₂[[C]] (Quotient s) st₂C M₂ hQM₂ _ hσM₂)
  have hQP : @Theory.Model (PushoutLang ι₁ ι₂) (Quotient s) stP
      ((pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂) := by
    have h1 : @Theory.Model (PushoutLang ι₁ ι₂) (Quotient s) stP
        ((pushoutInl ι₁ ι₂).onTheory T₁) :=
      (@LHom.onTheory_model L₁ (PushoutLang ι₁ ι₂) (Quotient s) st₁ stP
        (pushoutInl ι₁ ι₂) hexp₁ T₁).2 hQT₁
    have h2 : @Theory.Model (PushoutLang ι₁ ι₂) (Quotient s) stP
        ((pushoutInr ι₁ ι₂).onTheory T₂) :=
      (@LHom.onTheory_model L₂ (PushoutLang ι₁ ι₂) (Quotient s) st₂ stP
        (pushoutInr ι₁ ι₂) hexp₂ T₂).2 hQT₂
    exact @Theory.Model.union _ (Quotient s) stP _ _ h1 h2
  have : Nonempty (Quotient s) := ⟨⟦Sum.inl PUnit.unit⟧⟩
  exact @Theory.Model.isSatisfiable (PushoutLang ι₁ ι₂) _ (Quotient s) _ stP hQP

/-- Exact characterization: `pushoutInl '' T₁ ∪ pushoutInr '' T₂` is satisfiable iff `(T₁, T₂)`
is inseparable over `L₀`. -/
theorem isSatisfiable_pushout_iff_isInseparable {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} :
    ((pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂).IsSatisfiable ↔
      IsInseparable ι₁ ι₂ T₁ T₂ :=
  ⟨IsInseparable.of_isSatisfiable_pushout, isSatisfiable_pushout_of_isInseparable⟩

/-- **Craig's Interpolation Theorem (Theory Form)** (Chang & Keisler Thm. 2.2.20; Hodges Thm. 6.6.3):
If `(pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂` is unsatisfiable, then there
exists a sentence `θ : L₀.Sentence` such that `T₁ ⊨ᵇ ι₁.onSentence θ` and
`T₂ ⊨ᵇ (ι₂.onSentence θ).not`. -/
theorem craig_interpolation_theory {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (hunsat : ¬ ((pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂).IsSatisfiable) :
    ∃ θ : L₀.Sentence, T₁ ⊨ᵇ ι₁.onSentence θ ∧ T₂ ⊨ᵇ (ι₂.onSentence θ).not := by
  by_contra hsep
  exact hunsat (isSatisfiable_pushout_of_isInseparable hsep)

/-- **Craig's Interpolation Theorem (Sentence Form)** (Chang & Keisler Thm. 2.2.20; Marker Thm. 4.2.4):
If `{(pushoutInl ι₁ ι₂).onSentence φ} ⊨ᵇ (pushoutInr ι₁ ι₂).onSentence ψ`, then there exists an
interpolant `θ : L₀.Sentence` such that `{φ} ⊨ᵇ ι₁.onSentence θ` and `{ι₂.onSentence θ} ⊨ᵇ ψ`. -/
theorem craig_interpolation {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {φ : L₁.Sentence} {ψ : L₂.Sentence}
    (h : ({(pushoutInl ι₁ ι₂).onSentence φ} : (PushoutLang ι₁ ι₂).Theory) ⊨ᵇ
      (pushoutInr ι₁ ι₂).onSentence ψ) :
    ∃ θ : L₀.Sentence,
      ({φ} : L₁.Theory) ⊨ᵇ ι₁.onSentence θ ∧
      ({ι₂.onSentence θ} : L₂.Theory) ⊨ᵇ ψ := by
  have hunsat : ¬ ((pushoutInl ι₁ ι₂).onTheory {φ} ∪
      (pushoutInr ι₁ ι₂).onTheory {ψ.not}).IsSatisfiable := by
    rw [Theory.models_iff_not_satisfiable] at h
    intro hsat
    apply h
    refine hsat.mono ?_
    intro σ hσ
    rcases hσ with h1 | h2
    · rw [Set.mem_singleton_iff] at h1; subst h1
      exact Or.inl ⟨φ, Set.mem_singleton φ, rfl⟩
    · rw [Set.mem_singleton_iff] at h2; subst h2
      exact Or.inr ⟨ψ.not, Set.mem_singleton ψ.not, rfl⟩
  rcases craig_interpolation_theory hunsat with ⟨θ, hθ₁, hθ₂⟩
  refine ⟨θ, hθ₁, ?_⟩
  rw [Theory.models_sentence_iff]
  intro M
  by_contra hMψ
  have hMnot : M ⊨ ({ψ.not} : L₂.Theory) := Theory.model_singleton_iff.2 hMψ
  have hMθ : M ⊨ ι₂.onSentence θ := Theory.model_singleton_iff.1 M.is_model
  exact (Sentence.realize_not M).1 (hθ₂.realize_sentence M) hMθ

/-- **Craig's Interpolation Theorem (Formula Form)**:
If `(pushoutInl ι₁ ι₂).onFormula φ` entails `(pushoutInr ι₁ ι₂).onFormula ψ` over all nonempty
`(PushoutLang ι₁ ι₂)`-structures and variable assignments `α → M`, then there exists an
interpolating formula `θ : L₀.Formula α` such that `φ` entails `ι₁.onFormula θ` and
`ι₂.onFormula θ` entails `ψ`. -/
theorem craig_interpolation_formula {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {α : Type w} {φ : L₁.Formula α} {ψ : L₂.Formula α}
    (h : ∀ (M : Type max u₁ u₂ v₁ v₂ w) [Nonempty M] [(PushoutLang ι₁ ι₂).Structure M]
      (v : α → M),
      ((pushoutInl ι₁ ι₂).onFormula φ).Realize v → ((pushoutInr ι₁ ι₂).onFormula ψ).Realize v) :
    ∃ θ : L₀.Formula α,
      (∀ (M : Type*) [Nonempty M] [L₁.Structure M] (v : α → M),
        φ.Realize v → (ι₁.onFormula θ).Realize v) ∧
      (∀ (M : Type*) [Nonempty M] [L₂.Structure M] (v : α → M),
        (ι₂.onFormula θ).Realize v → ψ.Realize v) := by
  have hunsat : ¬ ((pushoutInl (ι₁.addConstants α) (ι₂.addConstants α)).onTheory
        {Formula.equivSentence φ} ∪
      (pushoutInr (ι₁.addConstants α) (ι₂.addConstants α)).onTheory
        {(Formula.equivSentence ψ).not}).IsSatisfiable := by
    rintro ⟨M⟩
    have hM₁ : M ⊨ (pushoutInl (ι₁.addConstants α) (ι₂.addConstants α)).onSentence
        (Formula.equivSentence φ) :=
      M.is_model.realize_of_mem _ (Or.inl ⟨_, Set.mem_singleton _, rfl⟩)
    have hM₂ : M ⊨ (pushoutInr (ι₁.addConstants α) (ι₂.addConstants α)).onSentence
        (Formula.equivSentence ψ).not :=
      M.is_model.realize_of_mem _ (Or.inr ⟨_, Set.mem_singleton _, rfl⟩)
    let s₁C : L₁[[α]].Structure M := (pushoutInl (ι₁.addConstants α) (ι₂.addConstants α)).reduct M
    let s₂C : L₂[[α]].Structure M := (pushoutInr (ι₁.addConstants α) (ι₂.addConstants α)).reduct M
    let s₁ : L₁.Structure M := @LHom.reduct L₁ L₁[[α]] (L₁.lhomWithConstants α) M s₁C
    let s₂ : L₂.Structure M := @LHom.reduct L₂ L₂[[α]] (L₂.lhomWithConstants α) M s₂C
    have hfun : ∀ {n} (f : L₀.Functions n) (xs : Fin n → M),
        @Structure.funMap L₁ M s₁ n (ι₁.onFunction f) xs =
          @Structure.funMap L₂ M s₂ n (ι₂.onFunction f) xs := fun f xs => by
      have heq := congrArg (fun τ : L₀[[α]] →ᴸ _ => τ.onFunction (Sum.inl f))
        (pushoutInl_comp_eq_pushoutInr_comp (ι₁.addConstants α) (ι₂.addConstants α))
      exact congrArg (fun g => Structure.funMap g xs) heq
    have hrel : ∀ {n} (r : L₀.Relations n) (xs : Fin n → M),
        @Structure.RelMap L₁ M s₁ n (ι₁.onRelation r) xs ↔
          @Structure.RelMap L₂ M s₂ n (ι₂.onRelation r) xs := fun r xs => by
      have heq := congrArg (fun τ : L₀[[α]] →ᴸ _ => τ.onRelation (Sum.inl r))
        (pushoutInl_comp_eq_pushoutInr_comp (ι₁.addConstants α) (ι₂.addConstants α))
      exact iff_of_eq (congrArg (fun g => Structure.RelMap g xs) heq)
    let sP : (PushoutLang ι₁ ι₂).Structure M := amalgamateStructure s₁ s₂ hfun hrel
    have hexp₁ : @LHom.IsExpansionOn L₁ (PushoutLang ι₁ ι₂) (pushoutInl ι₁ ι₂) M s₁ sP :=
      amalgamateStructure_isExpansionOn_inl s₁ s₂ hfun hrel
    have hexp₂ : @LHom.IsExpansionOn L₂ (PushoutLang ι₁ ι₂) (pushoutInr ι₁ ι₂) M s₂ sP :=
      amalgamateStructure_isExpansionOn_inr s₁ s₂ hfun hrel
    let v : α → M := fun a => @Structure.funMap L₁[[α]] M s₁C 0 (L₁.con a) ![]
    have hv₂ : ∀ a : α, @Structure.funMap L₂[[α]] M s₂C 0 (L₂.con a) ![] = v a := fun a => by
      have heq := congrArg (fun τ : L₀[[α]] →ᴸ _ => τ.onFunction (L₀.con a))
        (pushoutInl_comp_eq_pushoutInr_comp (ι₁.addConstants α) (ι₂.addConstants α))
      exact (congrArg (fun g => Structure.funMap g ![]) heq).symm
    have hφ : @Formula.Realize L₁ M s₁ α φ v := by
      have h1 : @Sentence.Realize L₁[[α]] M s₁C (Formula.equivSentence φ) :=
        (@LHom.realize_onSentence L₁[[α]] _ M s₁C _ (pushoutInl _ _)
          (LHom.isExpansionOn_reduct _ _) _).1 hM₁
      exact (@Formula.realize_equivSentence L₁ M s₁ α s₁C (LHom.isExpansionOn_reduct _ _) φ).1 h1
    have hψ : ¬ @Formula.Realize L₂ M s₂ α ψ v := by
      have h2 : ¬ @Sentence.Realize L₂[[α]] M s₂C (Formula.equivSentence ψ) :=
        (@LHom.realize_onSentence L₂[[α]] _ M s₂C _ (pushoutInr _ _)
          (LHom.isExpansionOn_reduct _ _) (Formula.equivSentence ψ).not).1 hM₂
      intro hreal
      apply h2
      rw [@Formula.realize_equivSentence L₂ M s₂ α s₂C (LHom.isExpansionOn_reduct _ _) ψ]
      have hveq : (fun a => @Structure.funMap L₂[[α]] M s₂C 0 (L₂.con a) ![]) = v :=
        funext hv₂
      change @Formula.Realize L₂ M s₂ α ψ (fun a => @Structure.funMap L₂[[α]] M s₂C 0 (L₂.con a) ![])
      rw [hveq]
      exact hreal
    have hPφ : @Formula.Realize (PushoutLang ι₁ ι₂) M sP α ((pushoutInl ι₁ ι₂).onFormula φ) v :=
      (@LHom.realize_onFormula L₁ (PushoutLang ι₁ ι₂) M s₁ α sP (pushoutInl ι₁ ι₂) hexp₁ φ v).2 hφ
    have hPψ : @Formula.Realize (PushoutLang ι₁ ι₂) M sP α ((pushoutInr ι₁ ι₂).onFormula ψ) v :=
      @h M inferInstance sP v hPφ
    exact hψ ((@LHom.realize_onFormula L₂ (PushoutLang ι₁ ι₂) M s₂ α sP
      (pushoutInr ι₁ ι₂) hexp₂ ψ v).1 hPψ)
  rcases craig_interpolation_theory hunsat with ⟨θ, hθ₁, hθ₂⟩
  refine ⟨Formula.equivSentence.symm θ, ?_, ?_⟩
  · intro M _ _ v hφ
    let _ : (constantsOn α).Structure M := constantsOn.structure v
    have hMφ : M ⊨ ({Formula.equivSentence φ} : L₁[[α]].Theory) :=
      Theory.model_singleton_iff.2 ((Formula.realize_equivSentence M φ).2 hφ)
    have hMθ : M ⊨ (ι₁.addConstants α).onSentence θ := hθ₁.realize_sentence M
    let _ : L₀.Structure M := ι₁.reduct M
    have hexp := addConstants_isExpansionOn ι₁ α M v
    have hreduct : @Sentence.Realize L₀[[α]] M
        (@Language.withConstantsStructure L₀ M (ι₁.reduct M) α (constantsOn.structure v)) θ :=
      (@LHom.realize_onSentence L₀[[α]] L₁[[α]] M
        (@Language.withConstantsStructure L₀ M (ι₁.reduct M) α (constantsOn.structure v))
        (@Language.withConstantsStructure L₁ M _ α (constantsOn.structure v))
        (ι₁.addConstants α) hexp θ).1 hMθ
    have hθv : (Formula.equivSentence.symm θ).Realize v :=
      (Formula.realize_equivSentence_symm (M := M) θ v).2 hreduct
    exact (LHom.realize_onFormula ι₁ (Formula.equivSentence.symm θ)).2 hθv
  · intro M _ _ v hθ
    by_contra hψ
    let _ : (constantsOn α).Structure M := constantsOn.structure v
    have hMψ : M ⊨ ({(Formula.equivSentence ψ).not} : L₂[[α]].Theory) :=
      Theory.model_singleton_iff.2 ((Sentence.realize_not M).2 fun hsat =>
        hψ ((Formula.realize_equivSentence M ψ).1 hsat))
    have hMnθ : ¬ M ⊨ (ι₂.addConstants α).onSentence θ :=
      (Sentence.realize_not M).1 (hθ₂.realize_sentence M)
    let _ : L₀.Structure M := ι₂.reduct M
    have hθv : (Formula.equivSentence.symm θ).Realize v :=
      (LHom.realize_onFormula ι₂ (Formula.equivSentence.symm θ)).1 hθ
    have hreduct : @Sentence.Realize L₀[[α]] M
        (@Language.withConstantsStructure L₀ M (ι₂.reduct M) α (constantsOn.structure v)) θ :=
      (Formula.realize_equivSentence_symm (M := M) θ v).1 hθv
    have hexp := addConstants_isExpansionOn ι₂ α M v
    exact hMnθ ((@LHom.realize_onSentence L₀[[α]] L₂[[α]] M
      (@Language.withConstantsStructure L₀ M (ι₂.reduct M) α (constantsOn.structure v))
      (@Language.withConstantsStructure L₂ M _ α (constantsOn.structure v))
      (ι₂.addConstants α) hexp θ).2 hreduct)

/-- **Robinson's Joint Consistency Theorem** (Chang & Keisler Thm. 2.2.23; Hodges Thm. 6.6.1;
Marker Thm. 4.2.1):
If `T₀ : L₀.Theory` is complete, `T₁ : L₁.Theory` and `T₂ : L₂.Theory` are satisfiable,
`ι₁.onTheory T₀ ⊆ T₁`, and `ι₂.onTheory T₀ ⊆ T₂`, then
`(pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂` is satisfiable. -/
theorem robinson_joint_consistency {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    {T₀ : L₀.Theory} {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h₀ : T₀.IsComplete) (h₁ : T₁.IsSatisfiable) (h₂ : T₂.IsSatisfiable)
    (hsub₁ : ι₁.onTheory T₀ ⊆ T₁) (hsub₂ : ι₂.onTheory T₀ ⊆ T₂) :
    ((pushoutInl ι₁ ι₂).onTheory T₁ ∪ (pushoutInr ι₁ ι₂).onTheory T₂).IsSatisfiable := by
  apply isSatisfiable_pushout_of_isInseparable
  rintro ⟨θ, hθ₁, hθ₂⟩
  rcases h₀.2 θ with hθ | hθnot
  · rcases h₂ with ⟨M₂⟩
    have hM₂₀ : M₂ ⊨ ι₂.onTheory T₀ := M₂.is_model.mono hsub₂
    have hM₂θ : M₂ ⊨ ι₂.onSentence θ := (onTheory_models_onSentence_of_models ι₂ hθ).realize_sentence M₂
    exact (Sentence.realize_not M₂).1 (hθ₂.realize_sentence M₂) hM₂θ
  · rcases h₁ with ⟨M₁⟩
    have hM₁₀ : M₁ ⊨ ι₁.onTheory T₀ := M₁.is_model.mono hsub₁
    have hM₁not : M₁ ⊨ (ι₁.onSentence θ).not :=
      (onTheory_models_onSentence_of_models ι₁ hθnot).realize_sentence M₁
    exact (Sentence.realize_not M₁).1 hM₁not (hθ₁.realize_sentence M₁)

end MainTheorems

end TruthMines.Core.ModelTheory.CraigInterpolation
