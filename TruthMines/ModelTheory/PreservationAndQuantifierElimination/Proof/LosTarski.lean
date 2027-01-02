module

public import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Statement
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.FormulaComplexity

/-!
# Łoś–Tarski Preservation Theorem

Proves the Łoś–Tarski preservation theorem for first-order theories, universal sentences, and
existential sentences (Hodges 1993, Theorem 6.5.4).
-/

set_option autoImplicit false

public section

namespace TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof

open FirstOrder FirstOrder.Language

universe u v

lemma theoryEquivalent_models_all_univ {L : Language.{u, v}} {T₁ T₂ : L.Theory}
    (h : TheoryEquivalent T₁ T₂) (M : Type*) [L.Structure M] [Nonempty M] :
    M ⊨ T₁ ↔ M ⊨ T₂ := by
  have h12 : ∀ φ ∈ T₂, T₁ ⊨ᵇ φ := fun φ hφ =>
    Theory.models_sentence_iff.2 fun A =>
      (Theory.model_iff T₂).1 ((h A).1 A.is_model) φ hφ
  have h21 : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ := fun φ hφ =>
    Theory.models_sentence_iff.2 fun A =>
      (Theory.model_iff T₁).1 ((h A).2 A.is_model) φ hφ
  constructor
  · intro hM
    rw [Theory.model_iff]
    exact fun φ hφ => (h12 φ hφ).realize_sentence M
  · intro hM
    rw [Theory.model_iff]
    exact fun φ hφ => (h21 φ hφ).realize_sentence M

/-- **Łoś–Tarski Preservation Theorem (Theories)**. -/
theorem los_tarski_theory_proof (L : Language.{u, v}) (T : L.Theory) :
    PreservedUnderSubstructures T ↔
      ∃ T' : L.Theory, T'.IsUniversal ∧ TheoryEquivalent T T' := by
  constructor
  · intro hPres
    let T_univ : L.Theory := { φ : L.Sentence | φ.IsUniversal ∧ T ⊨ᵇ φ }
    have hU : T_univ.IsUniversal := ⟨fun _ h => h.1⟩
    refine ⟨T_univ, hU, fun M _ _ => ⟨?_, ?_⟩⟩
    · intro hM
      rw [Theory.model_iff]
      intro φ hφ
      exact hφ.2.realize_sentence M
    · intro hM
      -- Show `(L.lhomWithConstants M).onTheory T ∪ qfDiagram L M` is satisfiable
      let TM : L[[M]].Theory := (L.lhomWithConstants M).onTheory T ∪ qfDiagram L M
      have hsat : TM.IsSatisfiable := by
        rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
        intro S hS
        classical
        let S_qf : Finset L[[M]].Sentence := S.filter (fun σ => σ ∈ qfDiagram L M)
        have hSqf_sub : ∀ σ ∈ S_qf, σ ∈ qfDiagram L M := fun σ hσ => (Finset.mem_filter.1 hσ).2
        obtain ⟨θ, hθQF, hθiff⟩ := exists_isQF_finset_inf S_qf (fun σ hσ => (hSqf_sub σ hσ).1)
        have hθM : M ⊨ θ := (hθiff M default default).2 (fun σ hσ => (hSqf_sub σ hσ).2)
        obtain ⟨r, c, ψ, hc_inj, hψQF, _, _, hψiff⟩ := sentence_to_fin_formula θ
        have hψM : ψ.Realize c := by
          have := (hψiff M).1 hθM
          exact this
        by_contra hunsat
        have hT_not : T ⊨ᵇ (formulaToBounded ψ.not).alls := by
          rw [Theory.models_sentence_iff]
          intro N
          rw [realize_formulaToBounded_alls]
          intro d hψd
          obtain ⟨g, hg⟩ := exists_fun_comp_eq hc_inj d
          let _ : L[[M]].Structure N := withConstantsStructureOfFun L g
          have _ : (L.lhomWithConstants M).IsExpansionOn N :=
            isExpansionOn_withConstantsStructureOfFun L g
          have hN_S : N ⊨ (S : L[[M]].Theory) := by
            rw [Theory.model_iff]
            intro σ hσ
            rcases hS hσ with hTσ | hQσ
            · obtain ⟨τ, hτ, rfl⟩ := hTσ
              rw [LHom.realize_onSentence]
              exact Theory.realize_sentence_of_mem T hτ
            · have hθN : N ⊨ θ := by
                rw [hψiff N]
                have hfun : (fun i => (L.con (c i) : N)) = d := hg
                rw [hfun]
                exact hψd
              exact (hθiff N default default).1 hθN σ (Finset.mem_filter.2 ⟨hσ, hQσ⟩)
          exact hunsat (Theory.Model.isSatisfiable N)
        have hmem : (formulaToBounded ψ.not).alls ∈ T_univ :=
          ⟨isUniversal_alls (isUniversal_formulaToBounded (hψQF hθQF).not.isUniversal), hT_not⟩
        have hM_all := Theory.realize_sentence_of_mem T_univ hmem (M := M)
        rw [realize_formulaToBounded_alls] at hM_all
        exact hM_all c hψM
      let N0 := hsat.some
      let _ : L.Structure N0 := (L.lhomWithConstants M).reduct N0
      have _ : (L.lhomWithConstants M).IsExpansionOn N0 := LHom.isExpansionOn_reduct _ _
      have _ : N0 ⊨ (L.lhomWithConstants M).onTheory T :=
        N0.is_model.mono Set.subset_union_left
      have _ : N0 ⊨ qfDiagram L M :=
        N0.is_model.mono Set.subset_union_right
      have hN0_T : N0 ⊨ T :=
        (LHom.onTheory_model (L.lhomWithConstants M) T).1 inferInstance
      let f : M ↪[L] N0 := embeddingOfModelsQfDiagram L M N0
      exact hPres M N0 f hN0_T
  · rintro ⟨T', hU, hEq⟩ M N _ _ _ _ f hN
    have hNT' : N ⊨ T' := (hEq N).1 hN
    have hMT' : M ⊨ T' := Theory.IsUniversal.models_of_embedding f
    exact (hEq M).2 hMT'

/-- **Łoś–Tarski Preservation Theorem (Universal Sentences)**. -/
theorem los_tarski_sentence_proof (L : Language.{u, v}) (φ : L.Sentence) :
    SentencePreservedUnderSubstructures φ ↔
      ∃ ψ : L.Sentence, ψ.IsUniversal ∧
        ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ φ ↔ M ⊨ ψ := by
  constructor
  · intro hPres
    obtain ⟨T', hU, hEq⟩ := (los_tarski_theory_proof L {φ}).1 hPres
    have hT'_φ : T' ⊨ᵇ φ := by
      rw [Theory.models_sentence_iff]
      intro M
      have hM : M ⊨ ({φ} : L.Theory) := (hEq M).2 M.is_model
      exact (Theory.model_singleton_iff).1 hM
    obtain ⟨S, hST', hSφ⟩ := Theory.models_iff_finset_models.1 hT'_φ
    obtain ⟨ψ, hψU, hψiff⟩ := exists_isUniversal_finset_inf S (fun σ hσ => hU.isUniversal_of_mem (hST' hσ))
    refine ⟨ψ, hψU, fun M _ _ => ⟨?_, ?_⟩⟩
    · intro hMφ
      have hMT' : M ⊨ T' := (hEq M).1 (Theory.model_singleton_iff.2 hMφ)
      exact (hψiff M default default).2 fun σ hσ =>
        Theory.realize_sentence_of_mem T' (hST' hσ)
    · intro hMψ
      have hMS : M ⊨ (S : L.Theory) := by
        rw [Theory.model_iff]
        intro σ hσ
        exact (hψiff M default default).1 hMψ σ hσ
      exact hSφ.realize_sentence M
  · rintro ⟨ψ, hψU, hiff⟩ M N _ _ _ _ f hN
    rw [Theory.model_singleton_iff] at hN ⊢
    rw [hiff M]
    have hNψ : N ⊨ ψ := (hiff N).1 hN
    have h := hψU.realize_embedding f (v := default) (xs := default)
    rw [Subsingleton.elim (f ∘ default) default, Subsingleton.elim (f ∘ default) default] at h
    exact h hNψ

/-- **Łoś–Tarski Preservation Theorem (Existential Sentences)**. -/
theorem los_tarski_existential_sentence_proof (L : Language.{u, v}) (φ : L.Sentence) :
    SentencePreservedUnderExtensions φ ↔
      ∃ ψ : L.Sentence, ψ.IsExistential ∧
        ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ φ ↔ M ⊨ ψ := by
  have hdual : SentencePreservedUnderExtensions φ ↔ SentencePreservedUnderSubstructures φ.not := by
    constructor
    · intro h M N _ _ _ _ f hN
      rw [Theory.model_singleton_iff, Sentence.realize_not] at hN ⊢
      intro hM
      exact hN (h M N f hM)
    · intro h M N _ _ _ _ f hM
      by_contra hN
      have hN' : N ⊨ ({φ.not} : L.Theory) := by
        rw [Theory.model_singleton_iff, Sentence.realize_not]
        exact hN
      have hM' := h M N f hN'
      rw [Theory.model_singleton_iff, Sentence.realize_not] at hM'
      exact hM' hM
  rw [hdual, los_tarski_sentence_proof]
  constructor
  · rintro ⟨ψ, hψU, hiff⟩
    obtain ⟨θ, hθE, hθiff⟩ := exists_isExistential_not_of_isUniversal hψU
    refine ⟨θ, hθE, fun M _ _ => ?_⟩
    have h1 := hiff M
    rw [Sentence.realize_not] at h1
    have h2 : M ⊨ θ ↔ ¬ (M ⊨ ψ) := hθiff M default default
    tauto
  · rintro ⟨ψ, hψE, hiff⟩
    obtain ⟨θ, hθU, hθiff⟩ := exists_isUniversal_not_of_isExistential hψE
    refine ⟨θ, hθU, fun M _ _ => ?_⟩
    have h1 := hiff M
    rw [Sentence.realize_not]
    have h2 : M ⊨ θ ↔ ¬ (M ⊨ ψ) := hθiff M default default
    tauto

end TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof
