module

public import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Statement
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.FormulaComplexity

/-!
# Substructure-Completeness Characterizes Quantifier Elimination

Proves that a first-order theory admits quantifier elimination if and only if it is
substructure-complete (Marker 2002, Theorem 3.1.4; Hodges 1993, Theorem 8.4.1).
-/

set_option autoImplicit false

public section

namespace TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof

open FirstOrder FirstOrder.Language

universe u v

/-- **Substructure-Completeness ↔ Quantifier Elimination**
(Marker 2002, Theorem 3.1.4; Hodges 1993, Theorem 8.4.1). -/
theorem quantifier_elimination_iff_substructure_complete_proof (L : Language.{u, v})
    (T : L.Theory) :
    HasQuantifierElimination T ↔ IsSubstructureComplete T := by
  constructor
  · intro hQE M A
    let TA : L[[A]].Theory := (L.lhomWithConstants A).onTheory T ∪ qfDiagram L A
    have hsat : TA.IsSatisfiable := by
      let _ : L[[A]].Structure M := withConstantsStructureOfFun L A.subtype
      have _ : (L.lhomWithConstants A).IsExpansionOn M :=
        isExpansionOn_withConstantsStructureOfFun L A.subtype
      have hM_T : M ⊨ (L.lhomWithConstants A).onTheory T :=
        (LHom.onTheory_model (L.lhomWithConstants A) T).2 M.is_model
      have hM_qf : M ⊨ qfDiagram L A := models_qfDiagram_of_embedding A.subtype
      have _ : M ⊨ TA := Theory.Model.union hM_T hM_qf
      exact Theory.Model.isSatisfiable M
    refine ⟨hsat, fun σ => ?_⟩
    obtain ⟨r, c, ψ, _, _, _, _, hψiff⟩ := sentence_to_fin_formula σ
    obtain ⟨θ, hθQF, hTiff⟩ := hQE r ψ
    let θA : L.Formula A := Formula.relabel c θ
    have hθA_QF : θA.IsQF := isQF_relabel hθQF (Sum.inl ∘ c)
    let τ : L[[A]].Sentence := Formula.equivSentence θA
    have hτQF : τ.IsQF := isQF_equivSentence hθA_QF
    have hTA_iff : ∀ (N : TA.ModelType.{max u v, v, max u v}), (N ⊨ σ) ↔ (N ⊨ τ) := by
      intro N
      let _ : L.Structure N := (L.lhomWithConstants A).reduct N
      have _ : (L.lhomWithConstants A).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
      have _ : N ⊨ (L.lhomWithConstants A).onTheory T :=
        N.is_model.mono Set.subset_union_left
      have hNT : N ⊨ T := (LHom.onTheory_model (L.lhomWithConstants A) T).1 inferInstance
      rw [hψiff N]
      have h1 : (N ⊨ τ) ↔ θ.Realize (fun i => (L.con (c i) : N)) := by
        rw [Formula.realize_equivSentence]
        simp only [θA, Formula.realize_relabel]
        rfl
      rw [h1]
      have h2 := hTiff.realize_formula N (v := fun i => (L.con (c i) : N))
      exact BoundedFormula.realize_iff.1 h2
    by_cases hAτ : A ⊨ τ
    · left
      rw [Theory.models_sentence_iff]
      intro N
      have hmem : τ ∈ TA := Set.mem_union_right _ ⟨hτQF, hAτ⟩
      exact (hTA_iff N).2 (Theory.realize_sentence_of_mem TA hmem)
    · right
      rw [Theory.models_sentence_iff]
      intro N
      rw [Sentence.realize_not, hTA_iff N]
      have hmem : τ.not ∈ TA := Set.mem_union_right _ ⟨hτQF.not, (Sentence.realize_not A).2 hAτ⟩
      exact (Sentence.realize_not N).1 (Theory.realize_sentence_of_mem TA hmem)
  · intro hSC n φ
    let Γ : Set (L.Formula (Fin n)) := { ψ : L.Formula (Fin n) | ψ.IsQF ∧ T ⊨ᵇ (φ ⟹ ψ) }
    let Tn : L[[Fin n]].Theory := (L.lhomWithConstants (Fin n)).onTheory T
    let Γc : L[[Fin n]].Theory := Formula.equivSentence '' Γ
    -- Show `Tn ∪ Γc ⊨ᵇ Formula.equivSentence φ`
    have hEnt : (Tn ∪ Γc) ⊨ᵇ Formula.equivSentence φ := by
      rw [Theory.models_iff_not_satisfiable]
      intro hsatN
      let N0 := hsatN.some
      let _ : L.Structure N0 := (L.lhomWithConstants (Fin n)).reduct N0
      have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn N0 := LHom.isExpansionOn_reduct _ _
      have _ : N0 ⊨ Tn := N0.is_model.mono (Set.subset_union_left.trans Set.subset_union_left)
      have hN0_T : N0 ⊨ T := (LHom.onTheory_model (L.lhomWithConstants (Fin n)) T).1 inferInstance
      have hN0_Γ : N0 ⊨ Γc := N0.is_model.mono (Set.subset_union_right.trans Set.subset_union_left)
      have hN0_notφ : ¬ (N0 ⊨ Formula.equivSentence φ) := by
        have h := Theory.realize_sentence_of_mem (Tn ∪ Γc ∪ {(Formula.equivSentence φ).not}) (Set.mem_union_right _ (Set.mem_singleton _)) (M := N0)
        exact (Sentence.realize_not N0).1 h
      let b : Fin n → N0 := fun i => (L.con i : N0)
      have hN0_notφb : ¬ φ.Realize b := by
        rwa [Formula.realize_equivSentence] at hN0_notφ
      -- Build a model `M0` of `Tn ∪ {φ_c} ∪ {ψ_c | ψ QF ∧ ψ.Realize b}`
      let Δ : Set (L.Formula (Fin n)) := { ψ : L.Formula (Fin n) | ψ.IsQF ∧ ψ.Realize b }
      let T' : L[[Fin n]].Theory := Tn ∪ {Formula.equivSentence φ} ∪ (Formula.equivSentence '' Δ)
      have hsatM : T'.IsSatisfiable := by
        rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
        intro S hS
        classical
        let S_Δ : Finset L[[Fin n]].Sentence := S.filter (fun σ => σ ∈ Formula.equivSentence '' Δ)
        let S_f : Finset (L.Formula (Fin n)) := S_Δ.image Formula.equivSentence.symm
        have hSf_sub : ∀ ψ ∈ S_f, ψ ∈ Δ := by
          intro ψ hψ
          rcases Finset.mem_image.1 hψ with ⟨σ, hσ, rfl⟩
          rcases (Finset.mem_filter.1 hσ).2 with ⟨ψ', hψ', rfl⟩
          simpa using hψ'
        obtain ⟨χ, hχQF, hχiff⟩ := exists_isQF_finset_inf S_f (fun ψ hψ => (hSf_sub ψ hψ).1)
        by_contra hunsat
        have hT_imp : T ⊨ᵇ (φ ⟹ χ.not) := by
          rw [Theory.models_formula_iff]
          intro M a
          change BoundedFormula.Realize (φ ⟹ χ.not) a default
          rw [BoundedFormula.realize_imp, BoundedFormula.realize_not]
          intro hφa hχa
          let _ : L[[Fin n]].Structure M := withConstantsStructureOfFun L a
          have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn M :=
            isExpansionOn_withConstantsStructureOfFun L a
          have hM_S : M ⊨ (S : L[[Fin n]].Theory) := by
            rw [Theory.model_iff]
            intro σ hσ
            rcases hS hσ with (hTσ | hφσ) | hΔσ
            · obtain ⟨τ, hτ, rfl⟩ := hTσ
              rw [LHom.realize_onSentence]
              exact Theory.realize_sentence_of_mem T hτ
            · rw [Set.mem_singleton_iff.1 hφσ, Formula.realize_equivSentence]
              exact hφa
            · have hσ' : σ ∈ S_Δ := Finset.mem_filter.2 ⟨hσ, hΔσ⟩
              have hmem : Formula.equivSentence.symm σ ∈ S_f := Finset.mem_image_of_mem _ hσ'
              have hreal := (hχiff M a default).1 hχa _ hmem
              have := (Formula.realize_equivSentence_symm_con M σ).1 hreal
              exact this
          exact hunsat (Theory.Model.isSatisfiable M)
        have hχnot_Γ : χ.not ∈ Γ := ⟨hχQF.not, hT_imp⟩
        have hN_χnot := Theory.realize_sentence_of_mem Γc
          (Set.mem_image_of_mem _ hχnot_Γ) (M := N0)
        rw [Formula.realize_equivSentence] at hN_χnot
        have hN_χ : BoundedFormula.Realize χ b default := (hχiff N0 b default).2 fun ψ hψ => (hSf_sub ψ hψ).2
        exact (BoundedFormula.realize_not.1 hN_χnot) hN_χ
      let M0 := hsatM.some
      let _ : L.Structure M0 := (L.lhomWithConstants (Fin n)).reduct M0
      have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn M0 := LHom.isExpansionOn_reduct _ _
      have _ : M0 ⊨ Tn := M0.is_model.mono (Set.subset_union_left.trans Set.subset_union_left)
      have hM0_T : M0 ⊨ T := (LHom.onTheory_model (L.lhomWithConstants (Fin n)) T).1 inferInstance
      let a : Fin n → M0 := fun i => (L.con i : M0)
      have hM0_φa : φ.Realize a := by
        have h := Theory.realize_sentence_of_mem T'
          (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_singleton _))) (M := M0)
        rwa [Formula.realize_equivSentence] at h
      have hM0_Δ : M0 ⊨ (Formula.equivSentence '' Δ) := M0.is_model.mono Set.subset_union_right
      have hagree : ∀ ψ : L.Formula (Fin n), ψ.IsQF → (ψ.Realize b ↔ ψ.Realize a) := by
        intro ψ hψQF
        constructor
        · intro hψb
          have h := Theory.realize_sentence_of_mem (Formula.equivSentence '' Δ)
            (Set.mem_image_of_mem _ (show ψ ∈ Δ from ⟨hψQF, hψb⟩)) (M := M0)
          rwa [Formula.realize_equivSentence] at h
        · intro hψa
          by_contra hψb
          have hnot : ψ.not ∈ Δ := ⟨hψQF.not, BoundedFormula.realize_not.2 hψb⟩
          have h := Theory.realize_sentence_of_mem (Formula.equivSentence '' Δ) (Set.mem_image_of_mem _ hnot) (M := M0)
          rw [Formula.realize_equivSentence] at h
          exact (BoundedFormula.realize_not.1 h) hψa
      -- Construct embedding `e : closure L (range b) ↪[L] M0`
      let A : L.Substructure N0 := Substructure.closure L (Set.range b)
      obtain ⟨e, he⟩ := exists_embedding_closure_of_qf_agree b a hagree
      -- Apply substructure-completeness of `T` to `N0` and `A`
      let N0_mod : T.ModelType.{u, v, max u v} := ⟨N0⟩
      have hComp : ((L.lhomWithConstants A).onTheory T ∪ qfDiagram L A).IsComplete :=
        hSC N0_mod A
      let bA : Fin n → A := fun i => ⟨b i, Substructure.subset_closure ⟨i, rfl⟩⟩
      let σ : L[[A]].Sentence := Formula.equivSentence (Formula.relabel bA φ)
      have hN0_σ : @Sentence.Realize _ N0 (withConstantsStructureOfFun L A.subtype) σ ↔
          φ.Realize b := by
        let _ : L[[A]].Structure N0 := withConstantsStructureOfFun L A.subtype
        have _ : (L.lhomWithConstants A).IsExpansionOn N0 :=
          isExpansionOn_withConstantsStructureOfFun L A.subtype
        rw [Formula.realize_equivSentence, Formula.realize_relabel]
        rfl
      have hM0_σ : @Sentence.Realize _ M0 (withConstantsStructureOfFun L e) σ ↔
          φ.Realize a := by
        let _ : L[[A]].Structure M0 := withConstantsStructureOfFun L e
        have _ : (L.lhomWithConstants A).IsExpansionOn M0 :=
          isExpansionOn_withConstantsStructureOfFun L e
        rw [Formula.realize_equivSentence, Formula.realize_relabel]
        have hcomp : (fun i => e (bA i)) = a := funext he
        change φ.Realize (fun i => e (bA i)) ↔ φ.Realize a
        rw [hcomp]
      have hN0_mod : @Theory.Model _ N0 (withConstantsStructureOfFun L A.subtype)
          ((L.lhomWithConstants A).onTheory T ∪ qfDiagram L A) := by
        let _ : L[[A]].Structure N0 := withConstantsStructureOfFun L A.subtype
        have _ : (L.lhomWithConstants A).IsExpansionOn N0 :=
          isExpansionOn_withConstantsStructureOfFun L A.subtype
        exact Theory.Model.union ((LHom.onTheory_model _ T).2 hN0_T)
          (models_qfDiagram_of_embedding A.subtype)
      have hM0_mod : @Theory.Model _ M0 (withConstantsStructureOfFun L e)
          ((L.lhomWithConstants A).onTheory T ∪ qfDiagram L A) := by
        let _ : L[[A]].Structure M0 := withConstantsStructureOfFun L e
        have _ : (L.lhomWithConstants A).IsExpansionOn M0 :=
          isExpansionOn_withConstantsStructureOfFun L e
        exact Theory.Model.union ((LHom.onTheory_model _ T).2 hM0_T)
          (models_qfDiagram_of_embedding e)
      rcases hComp.2 σ with hEntσ | hEntNotσ
      · have h1 : @Sentence.Realize _ N0 (withConstantsStructureOfFun L A.subtype) σ := by
          let _ : L[[A]].Structure N0 := withConstantsStructureOfFun L A.subtype
          have _ : N0 ⊨ ((L.lhomWithConstants A).onTheory T ∪ qfDiagram L A) := hN0_mod
          exact hEntσ.realize_sentence N0
        exact hN0_notφb (hN0_σ.1 h1)
      · have h2 : @Sentence.Realize _ M0 (withConstantsStructureOfFun L e) σ.not := by
          let _ : L[[A]].Structure M0 := withConstantsStructureOfFun L e
          have _ : M0 ⊨ ((L.lhomWithConstants A).onTheory T ∪ qfDiagram L A) := hM0_mod
          exact hEntNotσ.realize_sentence M0
        have h2' : ¬ @Sentence.Realize _ M0 (withConstantsStructureOfFun L e) σ :=
          (@Sentence.realize_not _ M0 (withConstantsStructureOfFun L e) σ).1 h2
        exact h2' (hM0_σ.2 hM0_φa)
    -- Extract finite subset of `Γ` by compactness
    obtain ⟨S, hSsub, hSφ⟩ := Theory.models_iff_finset_models.1 hEnt
    classical
    let S_Γ : Finset L[[Fin n]].Sentence := S.filter (fun σ => σ ∈ Γc)
    let S_f : Finset (L.Formula (Fin n)) := S_Γ.image Formula.equivSentence.symm
    have hSf_sub : ∀ ψ ∈ S_f, ψ ∈ Γ := by
      intro ψ hψ
      rcases Finset.mem_image.1 hψ with ⟨σ, hσ, rfl⟩
      rcases (Finset.mem_filter.1 hσ).2 with ⟨ψ', hψ', rfl⟩
      simpa using hψ'
    obtain ⟨ψ, hψQF, hψiff⟩ := exists_isQF_finset_inf S_f (fun θ hθ => (hSf_sub θ hθ).1)
    refine ⟨ψ, hψQF, ?_⟩
    rw [Theory.models_formula_iff]
    intro M a
    change BoundedFormula.Realize (φ ⇔ ψ) a default
    rw [BoundedFormula.realize_iff]
    constructor
    · intro hφa
      rw [hψiff M a default]
      intro θ hθ
      have hTθ := (hSf_sub θ hθ).2.realize_formula M (v := a)
      exact BoundedFormula.realize_imp.1 hTθ hφa
    · intro hψa
      let _ : L[[Fin n]].Structure M := withConstantsStructureOfFun L a
      have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn M :=
        isExpansionOn_withConstantsStructureOfFun L a
      have _ : M ⊨ (S : L[[Fin n]].Theory) := by
        rw [Theory.model_iff]
        intro σ hσ
        rcases hSsub hσ with hTσ | hΓσ
        · obtain ⟨τ, hτ, rfl⟩ := hTσ
          rw [LHom.realize_onSentence]
          exact Theory.realize_sentence_of_mem T hτ
        · have hmem : Formula.equivSentence.symm σ ∈ S_f :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hσ, hΓσ⟩)
          have hreal := (hψiff M a default).1 hψa _ hmem
          exact (Formula.realize_equivSentence_symm_con M σ).1 hreal
      have hMφ := hSφ.realize_sentence M
      rwa [Formula.realize_equivSentence] at hMφ

end TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof
