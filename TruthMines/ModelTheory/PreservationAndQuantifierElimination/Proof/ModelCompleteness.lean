module

public import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Statement
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.FormulaComplexity
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.ChangLosSuszko
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Order

/-!
# Robinson's and Lindström's Model-Completeness Tests

This module proves:
1. **Robinson's Model-Completeness Test** (Hodges 1993, Theorem 8.3.1).
2. **Lindström's Model-Completeness Test** (Hodges 1993, Theorem 8.3.4).
-/

set_option autoImplicit false

public section

namespace TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof

open FirstOrder FirstOrder.Language Cardinal

universe u v w

/-! ## Part 1: Robinson's Model-Completeness Test -/

private lemma boundedFormula_realize_of_isExistentiallyClosedModels {L : Language.{u, v}}
    {T : L.Theory} (hEC : IsExistentiallyClosedModels T) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n)
      (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N) (xs : Fin n → M),
      φ.Realize default (f ∘ xs) ↔ φ.Realize default xs := by
  intro n φ
  induction φ with
  | falsum =>
    intro _ _ _ _
    simp [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro M N f xs
    simp only [BoundedFormula.Realize]
    have hcomp :
        Sum.elim (default : Empty → N) (f ∘ xs) = f ∘ Sum.elim (default : Empty → M) xs := by
      ext y
      cases y with
      | inl e => exact e.elim
      | inr i => rfl
    rw [hcomp, HomClass.realize_term f, HomClass.realize_term f]
    exact f.injective.eq_iff
  | rel R ts =>
    intro M N f xs
    simp only [BoundedFormula.Realize]
    have hcomp :
        Sum.elim (default : Empty → N) (f ∘ xs) = f ∘ Sum.elim (default : Empty → M) xs := by
      ext y
      cases y with
      | inl e => exact e.elim
      | inr i => rfl
    have hts :
        (fun i => (ts i).realize (Sum.elim (default : Empty → N) (f ∘ xs))) =
        f ∘ (fun i => (ts i).realize (Sum.elim (default : Empty → M) xs)) := by
      ext i
      rw [hcomp, Function.comp_apply, HomClass.realize_term f]
    rw [hts]
    exact f.map_rel R _
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro M N f xs
    simp only [BoundedFormula.Realize, ih₁ M N f xs, ih₂ M N f xs]
  | all φ ih =>
    intro M N f xs
    simp only [BoundedFormula.Realize]
    constructor
    · intro hN a
      have hNa := hN (f a)
      have hsnoc : Fin.snoc (f ∘ xs) (f a) = f ∘ Fin.snoc xs a := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc] at hNa
      exact (ih M N f (Fin.snoc xs a)).1 hNa
    · intro hM b
      obtain ⟨M', _, _, j, e, hje⟩ :=
        exists_elementary_extension_of_existential_embedding f (hEC M N f)
      have _ : M' ⊨ T := (e.theory_model_iff T).1 M.is_model
      let M'mod : T.ModelType.{u, v, max u v} := Theory.ModelType.of T M'
      have hjb : φ.Realize default (j ∘ Fin.snoc (f ∘ xs) b) := by
        have hsnoc : j ∘ Fin.snoc (f ∘ xs) b = Fin.snoc (e ∘ xs) (j b) := by
          ext i
          refine Fin.lastCases ?_ (fun k => ?_) i
          · simp
          · simp [hje]
        rw [hsnoc]
        have hMall : φ.all.Realize default xs := hM
        have heall : φ.all.Realize default (e ∘ xs) := by
          have := e.map_boundedFormula φ.all default xs
          have hdef : (e ∘ (default : Empty → M)) = (default : Empty → M') :=
            funext (fun z => z.elim)
          rw [hdef] at this
          exact this.2 hMall
        exact heall (j b)
      exact (ih N M'mod j (Fin.snoc (f ∘ xs) b)).1 hjb

private lemma isModelComplete_of_isExistentiallyClosedModels {L : Language.{u, v}}
    {T : L.Theory} (hEC : IsExistentiallyClosedModels T) :
    IsModelComplete T := by
  intro M N f n φ x
  rw [← realize_formulaToBounded φ (f ∘ x), ← realize_formulaToBounded φ x]
  exact boundedFormula_realize_of_isExistentiallyClosedModels hEC (formulaToBounded φ) M N f x

private lemma exists_universal_equiv_of_isModelComplete {L : Language.{u, v}}
    {T : L.Theory} (hMC : IsModelComplete T) (n : ℕ) (φ : L.Formula (Fin n)) :
    ∃ ψ : L.Formula (Fin n), ψ.IsUniversal ∧ T ⊨ᵇ (φ ⇔ ψ) := by
  classical
  let L_n := L[[Fin n]]
  let T_n : L_n.Theory := (L.lhomWithConstants (Fin n)).onTheory T
  let φ_c : L_n.Sentence := Formula.equivSentence φ
  let Γ : Set (L.Formula (Fin n)) := { ψ | ψ.IsUniversal ∧ T ⊨ᵇ (φ ⟹ ψ) }
  let Γ_c : L_n.Theory := Formula.equivSentence '' Γ
  have hMod : T_n ∪ Γ_c ⊨ᵇ φ_c := by
    rw [Theory.models_iff_not_satisfiable]
    rintro ⟨Nmod⟩
    let _ : L.Structure Nmod := (L.lhomWithConstants (Fin n)).reduct Nmod
    have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn Nmod :=
      LHom.isExpansionOn_reduct (L.lhomWithConstants (Fin n)) Nmod
    have _ : Nmod ⊨ T :=
      (LHom.onTheory_model _ _).1
        (Nmod.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
    let N_T : T.ModelType.{u, v, max u v} := Theory.ModelType.of T Nmod
    let a : Fin n → Nmod := fun i => (L.con i : Nmod)
    have hN_not_φ : ¬ φ.Realize a := by
      have hnot : Nmod ⊨ φ_c.not :=
        Theory.realize_sentence_of_mem (T_n ∪ Γ_c ∪ {φ_c.not}) (Set.subset_union_right rfl)
      rw [Sentence.realize_not] at hnot
      intro hreal
      apply hnot
      have h1 := (Formula.realize_equivSentence_symm_con (L := L) (M := Nmod) φ_c).1
      simp only [φ_c, Equiv.symm_apply_apply] at h1
      exact h1 hreal
    have hN_Γ : ∀ ψ ∈ Γ, ψ.Realize a := by
      intro ψ hψ
      have hmem : Formula.equivSentence ψ ∈ T_n ∪ Γ_c ∪ {φ_c.not} :=
        Set.subset_union_left (Set.subset_union_right ⟨ψ, hψ, rfl⟩)
      have hsat : Nmod ⊨ Formula.equivSentence ψ :=
        Theory.realize_sentence_of_mem (T_n ∪ Γ_c ∪ {φ_c.not}) hmem
      have h1 := (Formula.realize_equivSentence_symm_con (L := L) (M := Nmod)
        (Formula.equivSentence ψ)).2 hsat
      simpa [a] using h1
    let φ_a : L[[Nmod]].Sentence := Formula.equivSentence (φ.relabel a)
    let U : L[[Nmod]].Theory := (L.lhomWithConstants Nmod).onTheory T ∪ {φ_a} ∪ qfDiagram L Nmod
    have hU_unsat : ¬ U.IsSatisfiable := by
      rintro ⟨Mmod⟩
      let _ : L.Structure Mmod := (L.lhomWithConstants Nmod).reduct Mmod
      have _ : (L.lhomWithConstants Nmod).IsExpansionOn Mmod :=
        LHom.isExpansionOn_reduct (L.lhomWithConstants Nmod) Mmod
      have _ : Mmod ⊨ T :=
        (LHom.onTheory_model _ _).1
          (Mmod.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
      have _ : Mmod ⊨ qfDiagram L Nmod := Mmod.is_model.mono Set.subset_union_right
      let f : Nmod ↪[L] Mmod := embeddingOfModelsQfDiagram L Nmod Mmod
      have hM_φa : Mmod ⊨ φ_a :=
        Theory.realize_sentence_of_mem U (Set.subset_union_left (Set.subset_union_right rfl))
      have hM_real : φ.Realize (f ∘ a) := by
        have h1 := (Formula.realize_equivSentence_symm_con (L := L) (M := Mmod) φ_a).2 hM_φa
        simp only [φ_a, Equiv.symm_apply_apply] at h1
        rw [Formula.realize_relabel] at h1
        exact h1
      let M_T : T.ModelType.{u, v, max u v} := Theory.ModelType.of T Mmod
      exact hN_not_φ ((hMC N_T M_T f n φ a).1 hM_real)
    have hfin : ∃ F : Finset L[[Nmod]].Sentence, (F : Set L[[Nmod]].Sentence) ⊆ qfDiagram L Nmod ∧
        ¬ ((L.lhomWithConstants Nmod).onTheory T ∪ {φ_a} ∪ (F : Set L[[Nmod]].Sentence)).IsSatisfiable := by
      by_contra h
      push Not at h
      apply hU_unsat
      rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
      intro S hSU
      let F : Finset L[[Nmod]].Sentence := S.filter (fun σ => σ ∈ qfDiagram L Nmod)
      have hFsub : (F : Set L[[Nmod]].Sentence) ⊆ qfDiagram L Nmod := by
        intro σ hσ
        exact (Finset.mem_filter.1 hσ).2
      have hSsub : (S : Set L[[Nmod]].Sentence) ⊆
          (L.lhomWithConstants Nmod).onTheory T ∪ {φ_a} ∪ (F : Set L[[Nmod]].Sentence) := by
        intro σ hσ
        rcases hSU hσ with hL | hR
        · exact Or.inl hL
        · exact Or.inr (Finset.mem_filter.2 ⟨hσ, hR⟩)
      exact (h F hFsub).mono hSsub
    obtain ⟨F, hFsub, hFunsat⟩ := hfin
    obtain ⟨θ₀, hθ₀_qf, hθ₀_real⟩ :=
      exists_isQF_finset_inf F (fun σ hσ => (hFsub hσ).1)
    have hN_θ₀ : Nmod ⊨ θ₀ := by
      change BoundedFormula.Realize θ₀ default default
      rw [hθ₀_real Nmod default default]
      intro σ hσ
      exact (hFsub hσ).2
    obtain ⟨r, c, θ, hc_inj, hθ_qf_imp, _, _, hθ_real⟩ := sentence_to_fin_formula θ₀
    have hθ_qf : θ.IsQF := hθ_qf_imp hθ₀_qf
    let eqAA : Finset (L.Formula (Fin n ⊕ Fin r)) :=
      (Finset.univ.filter (fun p : Fin n × Fin n => a p.1 = a p.2)).image
        (fun p => Term.var (Sum.inl (Sum.inl p.1)) =' Term.var (Sum.inl (Sum.inl p.2)))
    let eqCA : Finset (L.Formula (Fin n ⊕ Fin r)) :=
      (Finset.univ.filter (fun p : Fin r × Fin n => c p.1 = a p.2)).image
        (fun p => Term.var (Sum.inl (Sum.inr p.1)) =' Term.var (Sum.inl (Sum.inl p.2)))
    have heq_qf : ∀ χ ∈ eqAA ∪ eqCA, χ.IsQF := by
      intro χ hχ
      rcases Finset.mem_union.1 hχ with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨p, _, rfl⟩
        exact (BoundedFormula.IsAtomic.equal _ _).isQF
      · rcases Finset.mem_image.1 h2 with ⟨p, _, rfl⟩
        exact (BoundedFormula.IsAtomic.equal _ _).isQF
    obtain ⟨eqAll, heqAll_qf, heqAll_real⟩ := exists_isQF_finset_inf (eqAA ∪ eqCA) heq_qf
    let θ_inr : L.Formula (Fin n ⊕ Fin r) := θ.relabel Sum.inr
    have hθ_inr_qf : θ_inr.IsQF := isQF_relabel hθ_qf (Sum.inl ∘ Sum.inr)
    let body : L.Formula (Fin n ⊕ Fin r) := (eqAll ⊓ θ_inr).not
    have hbody_qf : body.IsQF := (heqAll_qf.inf hθ_inr_qf).not
    let bodyB : L.BoundedFormula (Fin n) r :=
      BoundedFormula.relabel (id : Fin n ⊕ Fin r → Fin n ⊕ Fin r) body
    have hbodyB_qf : bodyB.IsQF := isQF_relabel hbody_qf id
    let ψ : L.Formula (Fin n) := bodyB.alls
    have hψ_univ : ψ.IsUniversal := isUniversal_alls hbodyB_qf.isUniversal
    have hψ_real : ∀ (M : Type (max u v)) [L.Structure M] (x : Fin n → M),
        ψ.Realize x ↔ ∀ y : Fin r → M, ¬ (eqAll.Realize (Sum.elim x y) default ∧ θ.Realize y) := by
      intro M _ x
      change Formula.Realize bodyB.alls x ↔ _
      rw [BoundedFormula.realize_alls]
      refine forall_congr' fun y => ?_
      simp only [bodyB, BoundedFormula.realize_relabel, Function.comp_id]
      have hcast : y ∘ Fin.castAdd 0 = y := by ext i; rfl
      have hnat : y ∘ Fin.natAdd r = (default : Fin 0 → M) := funext fun i => Fin.elim0 i
      rw [hcast, hnat]
      change body.Realize (Sum.elim x y) ↔ _
      simp only [body, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_inf]
      have hsub : θ_inr.Realize (Sum.elim x y) ↔ θ.Realize y := by
        rw [Formula.realize_relabel]
        rfl
      exact not_congr (and_congr_right fun _ => hsub)
    have hψ_imp : T ⊨ᵇ (φ ⟹ ψ) := by
      intro M x xs
      have hxs : xs = default := funext (fun i => Fin.elim0 i)
      subst hxs
      change φ.Realize x → ψ.Realize x
      intro hxφ
      rw [hψ_real M x]
      rintro y ⟨heqxy, hθy⟩
      have hxy_aa : ∀ j₁ j₂ : Fin n, a j₁ = a j₂ → x j₁ = x j₂ := by
        intro j₁ j₂ hja
        have hmem :
            (Term.var (Sum.inl (Sum.inl j₁)) =' Term.var (Sum.inl (Sum.inl j₂)) :
              L.Formula (Fin n ⊕ Fin r)) ∈ eqAA ∪ eqCA :=
          Finset.mem_union_left _
            (Finset.mem_image.2 ⟨(j₁, j₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hja⟩, rfl⟩)
        have h1 := (heqAll_real M (Sum.elim x y) default).1 heqxy _ hmem
        simpa [Formula.Realize, BoundedFormula.Realize] using h1
      have hxy_ca : ∀ (i : Fin r) (j : Fin n), c i = a j → y i = x j := by
        intro i j hca
        have hmem :
            (Term.var (Sum.inl (Sum.inr i)) =' Term.var (Sum.inl (Sum.inl j)) :
              L.Formula (Fin n ⊕ Fin r)) ∈ eqAA ∪ eqCA :=
          Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hca⟩, rfl⟩)
        have h1 := (heqAll_real M (Sum.elim x y) default).1 heqxy _ hmem
        simpa [Formula.Realize, BoundedFormula.Realize] using h1
      let g : Nmod → M := fun z =>
        if h1 : ∃ j : Fin n, a j = z then x (Classical.choose h1)
        else if h2 : ∃ i : Fin r, c i = z then y (Classical.choose h2)
        else Classical.arbitrary M
      have hga : ∀ j : Fin n, g (a j) = x j := by
        intro j
        have hex : ∃ k : Fin n, a k = a j := ⟨j, rfl⟩
        simp only [g, dite_eq_left hex]
        exact hxy_aa _ _ (Classical.choose_spec hex)
      have hgc : ∀ i : Fin r, g (c i) = y i := by
        intro i
        by_cases h1 : ∃ j : Fin n, a j = c i
        · simp only [g, dite_eq_left h1]
          exact (hxy_ca i (Classical.choose h1) (Classical.choose_spec h1).symm).symm
        · have hex : ∃ k : Fin r, c k = c i := ⟨i, rfl⟩
          simp only [g, dite_eq_right h1, dite_eq_left hex]
          have hki : Classical.choose hex = i := hc_inj (Classical.choose_spec hex)
          rw [hki]
      let _ : L[[Nmod]].Structure M := withConstantsStructureOfFun L g
      have _ : (L.lhomWithConstants Nmod).IsExpansionOn M :=
        isExpansionOn_withConstantsStructureOfFun L g
      have hMT' : M ⊨ (L.lhomWithConstants Nmod).onTheory T :=
        (LHom.onTheory_model _ _).2 M.is_model
      have hMφa : M ⊨ φ_a := by
        apply (Formula.realize_equivSentence_symm_con (L := L) (M := M) φ_a).1
        simp only [φ_a, Equiv.symm_apply_apply]
        rw [Formula.realize_relabel]
        have hcomp : (fun z => (L.con z : M)) ∘ a = x := funext hga
        rw [hcomp]
        exact hxφ
      have hMF : M ⊨ (F : Set L[[Nmod]].Sentence) := by
        rw [Theory.model_iff]
        intro σ hσ
        have hθ₀M : M ⊨ θ₀ := by
          rw [hθ_real M]
          have hcomp : (fun i : Fin r => (L.con (c i) : M)) = y := funext hgc
          simpa [hcomp] using hθy
        exact (hθ₀_real M default default).1 hθ₀M σ hσ
      have _ : M ⊨ (L.lhomWithConstants Nmod).onTheory T ∪ {φ_a} ∪ (F : Set L[[Nmod]].Sentence) := by
        refine (hMT'.union ?_).union hMF
        rw [Theory.model_singleton_iff]
        exact hMφa
      exact hFunsat (Theory.Model.isSatisfiable M)
    have hψ_mem : ψ ∈ Γ := ⟨hψ_univ, hψ_imp⟩
    have hN_ψ : ψ.Realize a := hN_Γ ψ hψ_mem
    have hcontra := (hψ_real Nmod a).1 hN_ψ c
    apply hcontra
    refine ⟨?_, ?_⟩
    · rw [heqAll_real Nmod (Sum.elim a c) default]
      intro χ hχ
      rcases Finset.mem_union.1 hχ with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨p, hp, rfl⟩
        simpa [Formula.Realize, BoundedFormula.Realize] using (Finset.mem_filter.1 hp).2
      · rcases Finset.mem_image.1 h2 with ⟨p, hp, rfl⟩
        simpa [Formula.Realize, BoundedFormula.Realize] using (Finset.mem_filter.1 hp).2
    · exact (hθ_real Nmod).1 hN_θ₀
  rw [Theory.models_iff_finset_models] at hMod
  obtain ⟨S, hSsub, hSmod⟩ := hMod
  let F_c : Finset L_n.Sentence := S.filter (fun σ => σ ∈ Γ_c)
  have hSsub' : (S : Set L_n.Sentence) ⊆ T_n ∪ (F_c : Set L_n.Sentence) := by
    intro σ hσ
    rcases hSsub hσ with hT | hG
    · exact Or.inl hT
    · exact Or.inr (Finset.mem_filter.2 ⟨hσ, hG⟩)
  have hF_mod : T_n ∪ (F_c : Set L_n.Sentence) ⊨ᵇ φ_c := by
    intro M v xs
    have _ : M ⊨ (S : Set L_n.Sentence) := M.is_model.mono hSsub'
    exact hSmod (Theory.ModelType.of (S : Set L_n.Sentence) M) v xs
  have hF_sub : ∀ σ ∈ F_c, ∃ ψ ∈ Γ, Formula.equivSentence ψ = σ := by
    intro σ hσ
    exact (Finset.mem_filter.1 hσ).2
  let F : Finset (L.Formula (Fin n)) :=
    F_c.attach.image (fun σ => Classical.choose (hF_sub σ.1 σ.2))
  have hF_Γ : ∀ χ ∈ F, χ ∈ Γ := by
    intro χ hχ
    rcases Finset.mem_image.1 hχ with ⟨σ, _, rfl⟩
    exact (Classical.choose_spec (hF_sub σ.1 σ.2)).1
  obtain ⟨ψ, hψ_univ, hψ_real⟩ := exists_isUniversal_finset_inf F (fun χ hχ => (hF_Γ χ hχ).1)
  refine ⟨ψ, hψ_univ, ?_⟩
  intro M x xs
  have hxs : xs = default := funext (fun i => Fin.elim0 i)
  subst hxs
  rw [BoundedFormula.realize_iff]
  constructor
  · intro hxφ
    rw [hψ_real M x default]
    intro χ hχ
    exact (hF_Γ χ hχ).2 M x default hxφ
  · intro hxψ
    let _ : L_n.Structure M := withConstantsStructureOfFun L x
    have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn M :=
      isExpansionOn_withConstantsStructureOfFun L x
    have hMTn : M ⊨ T_n := (LHom.onTheory_model _ _).2 M.is_model
    have hMFc : M ⊨ (F_c : Set L_n.Sentence) := by
      rw [Theory.model_iff]
      intro σ hσ
      have hχmem : Classical.choose (hF_sub σ hσ) ∈ F :=
        Finset.mem_image.2 ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩
      have hχreal : (Classical.choose (hF_sub σ hσ)).Realize x :=
        (hψ_real M x default).1 hxψ _ hχmem
      have hσeq : Formula.equivSentence (Classical.choose (hF_sub σ hσ)) = σ :=
        (Classical.choose_spec (hF_sub σ hσ)).2
      rw [← hσeq]
      have h1 := (Formula.realize_equivSentence_symm_con (L := L) (M := M)
        (Formula.equivSentence (Classical.choose (hF_sub σ hσ)))).1
      simp only [Equiv.symm_apply_apply] at h1
      exact h1 hχreal
    have hMφc : M ⊨ φ_c :=
      @Theory.ModelsBoundedFormula.realize_sentence L_n (T_n ∪ (F_c : Set L_n.Sentence)) φ_c
        hF_mod M _ (hMTn.union hMFc) _
    have h2 := (Formula.realize_equivSentence_symm_con (L := L) (M := M) φ_c).2 hMφc
    simp only [φ_c, Equiv.symm_apply_apply] at h2
    exact h2

private lemma exists_existential_equiv_iff_exists_universal_equiv {L : Language.{u, v}}
    (T : L.Theory) :
    (∀ (n : ℕ) (φ : L.Formula (Fin n)),
      ∃ ψ : L.Formula (Fin n), ψ.IsExistential ∧ T ⊨ᵇ (φ ⇔ ψ)) ↔
    (∀ (n : ℕ) (φ : L.Formula (Fin n)),
      ∃ ψ : L.Formula (Fin n), ψ.IsUniversal ∧ T ⊨ᵇ (φ ⇔ ψ)) := by
  constructor
  · intro hE n φ
    obtain ⟨ψ, hψE, hψeq⟩ := hE n φ.not
    obtain ⟨θ, hθU, hθreal⟩ := exists_isUniversal_not_of_isExistential hψE
    refine ⟨θ, hθU, ?_⟩
    intro M x xs
    have hxs : xs = default := funext (fun i => Fin.elim0 i)
    subst hxs
    have h1 := hψeq M x default
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_not] at h1
    rw [BoundedFormula.realize_iff, hθreal M x default]
    tauto
  · intro hU n φ
    obtain ⟨ψ, hψU, hψeq⟩ := hU n φ.not
    obtain ⟨θ, hθE, hθreal⟩ := exists_isExistential_not_of_isUniversal hψU
    refine ⟨θ, hθE, ?_⟩
    intro M x xs
    have hxs : xs = default := funext (fun i => Fin.elim0 i)
    subst hxs
    have h1 := hψeq M x default
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_not] at h1
    rw [BoundedFormula.realize_iff, hθreal M x default]
    tauto

private lemma isModelComplete_of_exists_universal_equiv {L : Language.{u, v}}
    {T : L.Theory}
    (hU : ∀ (n : ℕ) (φ : L.Formula (Fin n)),
      ∃ ψ : L.Formula (Fin n), ψ.IsUniversal ∧ T ⊨ᵇ (φ ⇔ ψ)) :
    IsModelComplete T := by
  have hE := (exists_existential_equiv_iff_exists_universal_equiv T).2 hU
  intro M N f n φ x
  obtain ⟨ψU, hψU, hEqU⟩ := hU n φ
  obtain ⟨ψE, hψE, hEqE⟩ := hE n φ
  have hU_M := hEqU M x default
  have hU_N := hEqU N (f ∘ x) default
  have hE_M := hEqE M x default
  have hE_N := hEqE N (f ∘ x) default
  rw [BoundedFormula.realize_iff] at hU_M hU_N hE_M hE_N
  have h0 : f ∘ (default : Fin 0 → M) = default := funext (fun i => Fin.elim0 i)
  constructor
  · intro hN
    have hN' : BoundedFormula.Realize ψU (f ∘ x) (f ∘ (default : Fin 0 → M)) := by
      rw [h0]
      exact hU_N.1 hN
    have hM' : ψU.Realize x := hψU.realize_embedding f hN'
    exact hU_M.2 hM'
  · intro hM
    have hM' : ψE.Realize x := hE_M.1 hM
    have hN' : BoundedFormula.Realize ψE (f ∘ x) (f ∘ (default : Fin 0 → M)) :=
      hψE.realize_embedding f hM'
    rw [h0] at hN'
    exact hE_N.2 hN'

theorem robinson_model_completeness_test_proof (L : Language.{u, v}) (T : L.Theory) :
    (IsModelComplete T ↔ IsExistentiallyClosedModels T) ∧
    (IsModelComplete T ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin n)),
        ∃ ψ : L.Formula (Fin n), ψ.IsExistential ∧ T ⊨ᵇ (φ ⇔ ψ)) ∧
    (IsModelComplete T ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin n)),
        ∃ ψ : L.Formula (Fin n), ψ.IsUniversal ∧ T ⊨ᵇ (φ ⇔ ψ)) := by
  have h12 : IsModelComplete T ↔ IsExistentiallyClosedModels T :=
    ⟨fun hMC M N f n φ _ x hN => (hMC M N f n φ x).1 hN,
      isModelComplete_of_isExistentiallyClosedModels⟩
  have h14 : IsModelComplete T ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin n)),
        ∃ ψ : L.Formula (Fin n), ψ.IsUniversal ∧ T ⊨ᵇ (φ ⇔ ψ) :=
    ⟨exists_universal_equiv_of_isModelComplete, isModelComplete_of_exists_universal_equiv⟩
  have h34 := exists_existential_equiv_iff_exists_universal_equiv T
  exact ⟨h12, h14.trans h34.symm, h14⟩

/-! ## Part 2: Lindström's Model-Completeness Test -/

/-! ### Step 2A: Submodels inside an ambient type and directed unions -/

private structure SubModel (L : Language.{u, v}) (T : L.Theory) (Ω : Type w) where
  carrier : Set Ω
  str : L.Structure carrier
  nonempty : Nonempty carrier
  models : @Theory.Model L carrier str T

private def IsSubEmbedding {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    (P Q : SubModel L T Ω) (h : P.carrier ⊆ Q.carrier) : Prop :=
  (∀ {n : ℕ} (f : L.Functions n) (x : Fin n → P.carrier),
    (@Structure.funMap L Q.carrier Q.str n f (Set.inclusion h ∘ x) : Ω) =
      (@Structure.funMap L P.carrier P.str n f x : Ω)) ∧
  (∀ {n : ℕ} (r : L.Relations n) (x : Fin n → P.carrier),
    @Structure.RelMap L Q.carrier Q.str n r (Set.inclusion h ∘ x) ↔
      @Structure.RelMap L P.carrier P.str n r x)

private def SubModel.LE {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    (P Q : SubModel L T Ω) : Prop :=
  ∃ h : P.carrier ⊆ Q.carrier, IsSubEmbedding P Q h

private lemma SubModel.le_refl {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    (P : SubModel L T Ω) : P.LE P :=
  ⟨Set.Subset.rfl, ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩⟩

private lemma SubModel.le_trans {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    {P Q R : SubModel L T Ω} (hPQ : P.LE Q) (hQR : Q.LE R) : P.LE R := by
  rcases hPQ with ⟨h1, hf1, hr1⟩
  rcases hQR with ⟨h2, hf2, hr2⟩
  refine ⟨h1.trans h2, ?_, ?_⟩
  · intro n f x
    have hcomp : Set.inclusion (h1.trans h2) ∘ x = Set.inclusion h2 ∘ (Set.inclusion h1 ∘ x) := rfl
    rw [hcomp, hf2 f (Set.inclusion h1 ∘ x), hf1 f x]
  · intro n r x
    have hcomp : Set.inclusion (h1.trans h2) ∘ x = Set.inclusion h2 ∘ (Set.inclusion h1 ∘ x) := rfl
    rw [hcomp, hr2 r (Set.inclusion h1 ∘ x), hr1 r x]

private def SubModel.emb {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    {P Q : SubModel L T Ω} (h : P.LE Q) :
    @Embedding L P.carrier Q.carrier P.str Q.str :=
  letI := P.str
  letI := Q.str
  { toFun := Set.inclusion h.1
    inj' := Set.inclusion_injective h.1
    map_fun' := fun f x => Subtype.ext (h.2.1 f x).symm
    map_rel' := fun r x => h.2.2 r x }

private lemma realize_of_subModel_eq {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    {P Q : SubModel L T Ω} (hPQ : P = Q) {n : ℕ} (φ : L.Formula (Fin n))
    {x : Fin n → P.carrier} {y : Fin n → Q.carrier}
    (hxy : ∀ i, (x i : Ω) = (y i : Ω))
    (hQ : @Formula.Realize L Q.carrier Q.str (Fin n) φ y) :
    @Formula.Realize L P.carrier P.str (Fin n) φ x := by
  subst hPQ
  have hEq : x = y := funext fun i => Subtype.ext (hxy i)
  rwa [hEq]

/-- Directed union of a monotone family of `SubModel`s inside `Ω`, equipped with its induced
`L`-structure via the canonical bijection with `Language.DirectLimit`. -/
private noncomputable def SubModel.iSup {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    (hChain : PreservedUnderChains T)
    {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (F : ι → SubModel L T Ω) (hmono : ∀ i j, i ≤ j → (F i).LE (F j)) :
    SubModel L T Ω := by
  let G : ι → Type w := fun i => (F i).carrier
  letI : ∀ i, L.Structure (G i) := fun i => (F i).str
  letI : ∀ i, Nonempty (G i) := fun i => (F i).nonempty
  letI : ∀ i, G i ⊨ T := fun i => (F i).models
  let f : ∀ i j, i ≤ j → G i ↪[L] G j := fun i j hij => SubModel.emb (hmono i j hij)
  haveI : DirectedSystem G fun i j h => f i j h :=
    { map_self := fun _ _ => rfl
      map_map := fun _ _ _ _ _ _ => rfl }
  let U : Set Ω := ⋃ i, (F i).carrier
  let DL := Language.DirectLimit G f
  let toU : DL → U :=
    Quot.lift (fun p : Σ i, G i => (⟨p.2.1, Set.mem_iUnion.2 ⟨p.1, p.2.2⟩⟩ : U)) (by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hik, hjk, hEq⟩
      exact Subtype.ext (show x.1 = y.1 from congr_arg Subtype.val hEq))
  have htoU_bij : Function.Bijective toU := by
    constructor
    · intro a b hab
      obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of a
      obtain ⟨j, y, rfl⟩ := Language.DirectLimit.exists_of b
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      rw [← Language.DirectLimit.of_f (G := G) (f := f) (i := i) (j := k) (hij := hik) (x := x),
        ← Language.DirectLimit.of_f (G := G) (f := f) (i := j) (j := k) (hij := hjk) (x := y)]
      congr 1
      apply Subtype.ext
      exact congr_arg (Subtype.val : U → Ω) hab
    · rintro ⟨z, hz⟩
      rcases Set.mem_iUnion.1 hz with ⟨i, hi⟩
      exact ⟨Language.DirectLimit.of L ι G f i ⟨z, hi⟩, rfl⟩
  let e : DL ≃ U := Equiv.ofBijective toU htoU_bij
  letI : L.Structure U := e.inducedStructure
  let eIso : DL ≃[L] U := e.inducedStructureEquiv
  have hDLT : DL ⊨ T := models_directLimit_of_preservedUnderChains hChain f
  have hUT : U ⊨ T := (eIso.toElementaryEmbedding.theory_model_iff T).1 hDLT
  have hUne : Nonempty U :=
    let i0 : ι := Classical.arbitrary ι
    let x0 : (F i0).carrier := Classical.arbitrary _
    ⟨⟨x0.1, Set.mem_iUnion.2 ⟨i0, x0.2⟩⟩⟩
  exact ⟨U, inferInstance, hUne, hUT⟩

private lemma SubModel.le_iSup {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    (hChain : PreservedUnderChains T)
    {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (F : ι → SubModel L T Ω) (hmono : ∀ i j, i ≤ j → (F i).LE (F j)) (i : ι) :
    (F i).LE (SubModel.iSup hChain F hmono) := by
  let G : ι → Type w := fun j => (F j).carrier
  let _ : ∀ j, L.Structure (G j) := fun j => (F j).str
  let _ : ∀ j, Nonempty (G j) := fun j => (F j).nonempty
  let _ : ∀ j, G j ⊨ T := fun j => (F j).models
  let f : ∀ a b, a ≤ b → G a ↪[L] G b := fun a b hab => SubModel.emb (hmono a b hab)
  have _ : DirectedSystem G fun a b h => f a b h :=
    { map_self := fun _ _ => rfl
      map_map := fun _ _ _ _ _ _ => rfl }
  let U : Set Ω := ⋃ j, (F j).carrier
  let e : Language.DirectLimit G f ≃ U :=
    Equiv.ofBijective
      (Quot.lift (fun p : Σ j, G j => (⟨p.2.1, Set.mem_iUnion.2 ⟨p.1, p.2.2⟩⟩ : U)) (by
        rintro ⟨a, xa⟩ ⟨b, xb⟩ ⟨k, hak, hbk, hEq⟩
        exact Subtype.ext (show xa.1 = xb.1 from congr_arg Subtype.val hEq)))
      (by
        constructor
        · intro a b hab
          obtain ⟨ia, xa, rfl⟩ := Language.DirectLimit.exists_of a
          obtain ⟨ib, xb, rfl⟩ := Language.DirectLimit.exists_of b
          obtain ⟨k, hik, hjk⟩ := exists_ge_ge ia ib
          rw [← Language.DirectLimit.of_f (G := G) (f := f) (i := ia) (j := k) (hij := hik) (x := xa),
            ← Language.DirectLimit.of_f (G := G) (f := f) (i := ib) (j := k) (hij := hjk) (x := xb)]
          congr 1
          apply Subtype.ext
          exact congr_arg (Subtype.val : U → Ω) hab
        · rintro ⟨z, hz⟩
          rcases Set.mem_iUnion.1 hz with ⟨j, hj⟩
          exact ⟨Language.DirectLimit.of L ι G f j ⟨z, hj⟩, rfl⟩)
  let _ : L.Structure U := e.inducedStructure
  let eIso : Language.DirectLimit G f ≃[L] U := e.inducedStructureEquiv
  let comp : G i ↪[L] U := eIso.toEmbedding.comp (Language.DirectLimit.of L ι G f i)
  refine ⟨Set.subset_iUnion (fun j => (F j).carrier) i, ?_, ?_⟩
  · intro n g x
    exact (congr_arg Subtype.val (comp.map_fun g x)).symm
  · intro n r x
    exact comp.map_rel r x

/-- Extend a `SubModel` `D` inside `Ω` along an embedding `g : D.carrier ↪[L] B` by placing
`B \ range g` into a fresh disjoint slice via an injection `j : ↑(Set.range g)ᶜ ↪ Ω`. -/
private noncomputable def SubModel.extendByEquiv {L : Language.{u, v}} {T : L.Theory} {Ω : Type w}
    (D : SubModel L T Ω) (B : T.ModelType.{u, v, w})
    (g : @Embedding L D.carrier B D.str B.struc)
    (j : ↑(Set.range g)ᶜ ↪ Ω)
    (hdisj : ∀ b : ↑(Set.range g)ᶜ, j b ∉ D.carrier) :
    { S : SubModel L T Ω //
      D.LE S ∧
      S.carrier = D.carrier ∪ Set.range j ∧
      ∃ e : @Equiv L B S.carrier B.struc S.str,
        ∀ d : D.carrier, (e (g d) : Ω) = d.1 } := by
  classical
  letI : L.Structure D.carrier := D.str
  let Sset : Set Ω := D.carrier ∪ Set.range j
  let toS : B → Sset := fun b =>
    if hb : b ∈ Set.range g then
      ⟨(Classical.choose hb).1, Or.inl (Classical.choose hb).2⟩
    else
      ⟨j ⟨b, hb⟩, Or.inr ⟨⟨b, hb⟩, rfl⟩⟩
  have htoS_g : ∀ d : D.carrier, toS (g d) = ⟨d.1, Or.inl d.2⟩ := by
    intro d
    have hb : g d ∈ Set.range g := ⟨d, rfl⟩
    simp only [toS, dite_eq_left hb]
    have hch : Classical.choose hb = d := g.injective (Classical.choose_spec hb)
    exact Subtype.ext (show (Classical.choose hb).1 = d.1 from congr_arg Subtype.val hch)
  have htoS_bij : Function.Bijective toS := by
    constructor
    · intro b₁ b₂ hEq
      have hval := congr_arg Subtype.val hEq
      by_cases h1 : b₁ ∈ Set.range g <;> by_cases h2 : b₂ ∈ Set.range g
      · simp only [toS, dite_eq_left h1, dite_eq_left h2] at hval
        have hch : Classical.choose h1 = Classical.choose h2 := Subtype.ext hval
        rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, hch]
      · exfalso
        simp only [toS, dite_eq_left h1, dite_eq_right h2] at hval
        exact hdisj ⟨b₂, h2⟩ (hval ▸ (Classical.choose h1).2)
      · exfalso
        simp only [toS, dite_eq_right h1, dite_eq_left h2] at hval
        exact hdisj ⟨b₁, h1⟩ (hval.symm ▸ (Classical.choose h2).2)
      · simp only [toS, dite_eq_right h1, dite_eq_right h2] at hval
        exact congr_arg Subtype.val (j.injective hval)
    · rintro ⟨z, hz | hz⟩
      · exact ⟨g ⟨z, hz⟩, htoS_g ⟨z, hz⟩⟩
      · rcases hz with ⟨⟨b, hb⟩, rfl⟩
        refine ⟨b, ?_⟩
        simp only [toS, dite_eq_right hb]
  let eEquiv : B ≃ Sset := Equiv.ofBijective toS htoS_bij
  letI : L.Structure Sset := eEquiv.inducedStructure
  let eIso : B ≃[L] Sset := eEquiv.inducedStructureEquiv
  have hST : Sset ⊨ T := (eIso.toElementaryEmbedding.theory_model_iff T).1 B.is_model
  have hSne : Nonempty Sset := ⟨eEquiv (Classical.arbitrary B)⟩
  let S : SubModel L T Ω := ⟨Sset, inferInstance, hSne, hST⟩
  have hDS : D.LE S := by
    refine ⟨Set.subset_union_left, ?_, ?_⟩
    · intro n f x
      have hcomp : Set.inclusion (Set.subset_union_left : D.carrier ⊆ Sset) ∘ x =
          eIso ∘ (g ∘ x) := by
        ext i
        exact congr_arg Subtype.val (htoS_g (x i)).symm
      rw [hcomp]
      have hfun : Structure.funMap (M := Sset) f (eIso ∘ (g ∘ x)) =
          eIso (Structure.funMap (M := B) f (g ∘ x)) := (eIso.map_fun f (g ∘ x)).symm
      have hval := congr_arg Subtype.val hfun
      rw [hval, ← g.map_fun f x]
      exact congr_arg Subtype.val (htoS_g (Structure.funMap f x))
    · intro n r x
      have hcomp : Set.inclusion (Set.subset_union_left : D.carrier ⊆ Sset) ∘ x =
          eIso ∘ (g ∘ x) := by
        ext i
        exact congr_arg Subtype.val (htoS_g (x i)).symm
      rw [hcomp]
      exact (eIso.map_rel r (g ∘ x)).trans (g.map_rel r x)
  exact ⟨S, hDS, rfl, eIso, fun d => congr_arg Subtype.val (htoS_g d)⟩

/-! ### Step 2B: Cardinality bound on existential formulas over a model of size `κ` -/

private lemma card_formula_fin_le {L : Language.{u, v}} (n : ℕ) :
    #(L.Formula (Fin n)) ≤ max ℵ₀ L.card := by
  let emb : L.Formula (Fin n) ↪ Σ k, L.BoundedFormula (Fin n) k :=
    ⟨fun φ => ⟨0, φ⟩, fun _ _ h => by simpa using h⟩
  refine (Cardinal.mk_le_of_injective emb.injective).trans ?_
  refine (BoundedFormula.card_le (L := L) (α := Fin n)).trans ?_
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
  rw [max_le_iff]
  refine ⟨le_max_left _ _, ?_⟩
  have hn : (n : Cardinal.{max u v}) ≤ ℵ₀ := (Cardinal.natCast_lt_aleph0 (n := n)).le
  have hsum : (n : Cardinal.{max u v}) + L.card ≤ max ℵ₀ L.card + max ℵ₀ L.card :=
    add_le_add (hn.trans (le_max_left _ _)) (le_max_right _ _)
  exact hsum.trans (le_of_eq (Cardinal.add_eq_left (le_max_left _ _) le_rfl))

private lemma card_fin_fun_le {κ : Cardinal.{w}} (hκ₀ : ℵ₀ ≤ κ) {A : Type w} (hA : #A = κ) :
    ∀ n : ℕ, #(Fin n → A) ≤ κ
  | 0 => by
    have e0 : (Fin 0 → A) ≃ PUnit.{w + 1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => Fin.elim0
        left_inv := fun f => funext (fun i => Fin.elim0 i)
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr e0, Cardinal.mk_punit]
    exact one_le_aleph0.trans hκ₀
  | n + 1 => by
    let eS : (Fin (n + 1) → A) ≃ A × (Fin n → A) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr eS, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hA]
    exact (mul_le_mul_right (card_fin_fun_le hκ₀ hA n) κ).trans (le_of_eq (Cardinal.mul_eq_self hκ₀))

private lemma exists_surjection_existential_tuples {L : Language.{u, v}} {κ : Cardinal.{w}}
    (hκ₀ : ℵ₀ ≤ κ) (hLκ : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    {A : Type w} (hA : #A = κ) :
    ∃ enum : κ.out → Σ n : ℕ, { φ : L.Formula (Fin n) // φ.IsExistential } × (Fin n → A),
      Function.Surjective enum := by
  let I := Σ n : ℕ, { φ : L.Formula (Fin n) // φ.IsExistential } × (Fin n → A)
  have hI_le : #I ≤ Cardinal.lift.{max u v} κ := by
    rw [Cardinal.mk_sigma]
    have hinf : ℵ₀ ≤ Cardinal.lift.{max u v} κ := Cardinal.aleph0_le_lift.2 hκ₀
    have hterm : ∀ n : ℕ,
        #({ φ : L.Formula (Fin n) // φ.IsExistential } × (Fin n → A)) ≤
          Cardinal.lift.{max u v} κ := by
      intro n
      rw [Cardinal.mk_prod]
      have h1 : Cardinal.lift.{w} #({ φ : L.Formula (Fin n) // φ.IsExistential }) ≤
          Cardinal.lift.{max u v} κ := by
        refine (Cardinal.lift_le.2 ((Cardinal.mk_subtype_le _).trans (card_formula_fin_le n))).trans ?_
        rw [Cardinal.lift_max, Cardinal.lift_aleph0]
        exact max_le hinf hLκ
      have h2 : Cardinal.lift.{max u v} #(Fin n → A) ≤ Cardinal.lift.{max u v} κ :=
        Cardinal.lift_le.2 (card_fin_fun_le hκ₀ hA n)
      exact (mul_le_mul' h1 h2).trans (le_of_eq (Cardinal.mul_eq_self hinf))
    calc Cardinal.sum (fun n : ℕ => #({ φ : L.Formula (Fin n) // φ.IsExistential } × (Fin n → A)))
        ≤ Cardinal.sum (fun _ : ℕ => Cardinal.lift.{max u v} κ) := Cardinal.sum_le_sum _ _ hterm
      _ = ℵ₀ * Cardinal.lift.{max u v} κ := by
          rw [Cardinal.sum_const, Cardinal.mk_denumerable, Cardinal.lift_aleph0, Cardinal.lift_uzero]
      _ ≤ Cardinal.lift.{max u v} κ * Cardinal.lift.{max u v} κ :=
          mul_le_mul_left hinf _
      _ = Cardinal.lift.{max u v} κ := Cardinal.mul_eq_self hinf
  have hmk : Cardinal.lift.{w} #I ≤ Cardinal.lift.{max u v w} #(κ.out) := by
    rw [Cardinal.mk_out]
    simpa [Cardinal.lift_lift] using Cardinal.lift_le.{w}.2 hI_le
  obtain ⟨inj⟩ := Cardinal.lift_mk_le'.1 hmk
  have _ : Nonempty I := ⟨⟨0, ⟨⊥, BoundedFormula.IsQF.falsum.isExistential⟩, Fin.elim0⟩⟩
  exact ⟨Function.invFun inj, Function.invFun_surjective inj.injective⟩

/-! ### Step 2C: Constructing an existentially closed model of size `κ` -/

private def OptionLt {α : Type w} : Option α → Option α → Prop
  | none, some _ => True
  | some a, some b => WellOrderingRel a b
  | _, none => False

private lemma wellFounded_optionLt {α : Type w} : WellFounded (OptionLt (α := α)) := by
  constructor
  intro x
  cases x with
  | none =>
    constructor
    intro y hy
    cases y <;> exact hy.elim
  | some a =>
    induction a using (WellOrderingRel.isWellOrder.wf).induction with
    | h a ih =>
      constructor
      intro y hy
      cases y with
      | none =>
        constructor
        intro z hz
        cases z <;> exact hz.elim
      | some b =>
        exact ih b hy

private def OptionLE {α : Type w} (x y : Option α) : Prop :=
  OptionLt x y ∨ x = y

private lemma optionLE_refl {α : Type w} (x : Option α) : OptionLE x x := Or.inr rfl

private lemma optionLt_trans {α : Type w} {x y z : Option α}
    (h1 : OptionLt x y) (h2 : OptionLt y z) : OptionLt x z := by
  cases x with
  | none =>
    cases y with
    | none => exact h1.elim
    | some b =>
      cases z with
      | none => exact h2.elim
      | some c => trivial
  | some a =>
    cases y with
    | none => exact h1.elim
    | some b =>
      cases z with
      | none => exact h2.elim
      | some c => exact IsTrans.trans (r := WellOrderingRel) a b c h1 h2

private lemma optionLE_trans {α : Type w} {x y z : Option α}
    (h1 : OptionLE x y) (h2 : OptionLE y z) : OptionLE x z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (optionLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

private lemma optionLt_total {α : Type w} (x y : Option α) :
    OptionLE x y ∨ OptionLE y x := by
  cases x with
  | none =>
    cases y with
    | none => exact Or.inl (Or.inr rfl)
    | some _ => exact Or.inl (Or.inl trivial)
  | some a =>
    cases y with
    | none => exact Or.inr (Or.inl trivial)
    | some b =>
      rcases trichotomous_of WellOrderingRel a b with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl h)

@[instance_reducible]
private def optionPreorder (α : Type w) : Preorder (Option α) where
  le := OptionLE
  le_refl := optionLE_refl
  le_trans := fun _ _ _ => optionLE_trans

private lemma optionIsDirected (α : Type w) :
    @IsDirectedOrder (Option α) (optionPreorder α).toLE :=
  letI := optionPreorder α
  ⟨fun x y => by
    rcases optionLt_total x y with h | h
    · exact ⟨y, h, optionLE_refl y⟩
    · exact ⟨x, optionLE_refl x, h⟩⟩

@[instance_reducible]
private def subIdxPreorder {α : Type w} (a : α) :
    Preorder { γ : Option α // OptionLt γ (some a) } where
  le x y := OptionLE x.1 y.1
  le_refl x := optionLE_refl x.1
  le_trans _ _ _ := optionLE_trans

private lemma subIdxIsDirected {α : Type w} (a : α) :
    @IsDirectedOrder { γ : Option α // OptionLt γ (some a) } (subIdxPreorder a).toLE :=
  letI := subIdxPreorder a
  ⟨fun x y => by
    rcases optionLt_total x.1 y.1 with h | h
    · exact ⟨y, h, optionLE_refl y.1⟩
    · exact ⟨x, optionLE_refl x.1, h⟩⟩

private noncomputable def ecStep {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}}
    {A : T.ModelType.{u, v, w}} (eA : A ↪ Option κ.out × κ.out)
    (α : κ.out) (D : SubModel L T (Option κ.out × κ.out))
    (hDbound : ∀ x ∈ D.carrier, OptionLt x.1 (some α))
    (hAsub : ∀ a : A, eA a ∈ D.carrier)
    (p : Σ n : ℕ, { φ : L.Formula (Fin n) // φ.IsExistential } × (Fin n → A)) :
    SubModel L T (Option κ.out × κ.out) := by
  classical
  let aD : Fin p.1 → D.carrier := fun k => ⟨eA (p.2.2 k), hAsub (p.2.2 k)⟩
  letI : L.Structure D.carrier := D.str
  exact
    if hex : ∃ (B : T.ModelType.{u, v, w}) (g : D.carrier ↪[L] B),
        #B = κ ∧ p.2.1.1.Realize (g ∘ aD) then
      let B := Classical.choose hex
      let hB := Classical.choose_spec hex
      let g := Classical.choose hB
      let hBg := Classical.choose_spec hB
      have hcomp_le : #(↑(Set.range g)ᶜ : Type w) ≤ #κ.out :=
        (Cardinal.mk_subtype_le _).trans (le_of_eq (hBg.1.trans (Cardinal.mk_out κ).symm))
      let j0 : ↑(Set.range g)ᶜ ↪ κ.out := ((Cardinal.le_def _ _).1 hcomp_le).some
      let j : ↑(Set.range g)ᶜ ↪ Option κ.out × κ.out :=
        ⟨fun b => (some α, j0 b), fun b₁ b₂ h => j0.injective (Prod.mk.inj h).2⟩
      have hdisj : ∀ b : ↑(Set.range g)ᶜ, j b ∉ D.carrier := fun b hmem =>
        irrefl_of WellOrderingRel α (hDbound (j b) hmem)
      (SubModel.extendByEquiv D B g j hdisj).1
    else D

private lemma ecStep_le {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}}
    {A : T.ModelType.{u, v, w}} (eA : A ↪ Option κ.out × κ.out)
    (α : κ.out) (D : SubModel L T (Option κ.out × κ.out))
    (hDbound : ∀ x ∈ D.carrier, OptionLt x.1 (some α))
    (hAsub : ∀ a : A, eA a ∈ D.carrier)
    (p : Σ n : ℕ, { φ : L.Formula (Fin n) // φ.IsExistential } × (Fin n → A)) :
    D.LE (ecStep eA α D hDbound hAsub p) := by
  classical
  unfold ecStep
  dsimp only
  split_ifs
  · exact (SubModel.extendByEquiv D _ _ _ _).2.1
  · exact SubModel.le_refl D

private lemma ecStep_bound {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}}
    {A : T.ModelType.{u, v, w}} (eA : A ↪ Option κ.out × κ.out)
    (α : κ.out) (D : SubModel L T (Option κ.out × κ.out))
    (hDbound : ∀ x ∈ D.carrier, OptionLt x.1 (some α))
    (hAsub : ∀ a : A, eA a ∈ D.carrier)
    (p : Σ n : ℕ, { φ : L.Formula (Fin n) // φ.IsExistential } × (Fin n → A)) :
    ∀ x ∈ (ecStep eA α D hDbound hAsub p).carrier, OptionLE x.1 (some α) := by
  classical
  intro x hx
  unfold ecStep at hx
  dsimp only at hx
  split_ifs at hx
  · set res := SubModel.extendByEquiv D _ _ _ _
    rw [res.2.2.1] at hx
    rcases hx with hxD | ⟨b, rfl⟩
    · exact Or.inl (hDbound x hxD)
    · exact Or.inr rfl
  · exact Or.inl (hDbound x hx)

private lemma ecStep_realize {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}}
    {A : T.ModelType.{u, v, w}} (eA : A ↪ Option κ.out × κ.out)
    (α : κ.out) (D : SubModel L T (Option κ.out × κ.out))
    (hDbound : ∀ x ∈ D.carrier, OptionLt x.1 (some α))
    (hAsub : ∀ a : A, eA a ∈ D.carrier)
    (n : ℕ) (φ : L.Formula (Fin n)) (hφ : φ.IsExistential) (a : Fin n → A)
    (hex : letI : L.Structure D.carrier := D.str
      ∃ (B : T.ModelType.{u, v, w}) (g : D.carrier ↪[L] B),
        #B = κ ∧ φ.Realize (g ∘ fun k => (⟨eA (a k), hAsub (a k)⟩ : D.carrier))) :
    @Formula.Realize L (ecStep eA α D hDbound hAsub ⟨n, ⟨φ, hφ⟩, a⟩).carrier
      (ecStep eA α D hDbound hAsub ⟨n, ⟨φ, hφ⟩, a⟩).str (Fin n) φ
      (SubModel.emb (ecStep_le eA α D hDbound hAsub ⟨n, ⟨φ, hφ⟩, a⟩) ∘
        fun k => (⟨eA (a k), hAsub (a k)⟩ : D.carrier)) := by
  classical
  let aD : Fin n → D.carrier := fun k => ⟨eA (a k), hAsub (a k)⟩
  let S := ecStep eA α D hDbound hAsub ⟨n, ⟨φ, hφ⟩, a⟩
  let B1 := Classical.choose hex
  let hB1 := Classical.choose_spec hex
  let g1 := Classical.choose hB1
  let hB1g1 := Classical.choose_spec hB1
  have hcomp_le : #(↑(Set.range g1)ᶜ : Type w) ≤ #κ.out :=
    (Cardinal.mk_subtype_le _).trans (le_of_eq (hB1g1.1.trans (Cardinal.mk_out κ).symm))
  let j0 : ↑(Set.range g1)ᶜ ↪ κ.out := ((Cardinal.le_def _ _).1 hcomp_le).some
  let j : ↑(Set.range g1)ᶜ ↪ Option κ.out × κ.out :=
    ⟨fun b => (some α, j0 b), fun b₁ b₂ h => j0.injective (Prod.mk.inj h).2⟩
  have hdisj : ∀ b : ↑(Set.range g1)ᶜ, j b ∉ D.carrier := fun b hmem =>
    irrefl_of WellOrderingRel α (hDbound (j b) hmem)
  let res := SubModel.extendByEquiv D B1 g1 j hdisj
  have hS : S = res.1 := by
    simp only [S, ecStep, dite_eq_left hex, res, B1, g1, j, j0]
  obtain ⟨e1, he1⟩ := res.2.2.2
  have hres_real :
      @Formula.Realize L res.1.carrier res.1.str (Fin n) φ (SubModel.emb res.2.1 ∘ aD) := by
    let _ := res.1.str
    have hcomp : SubModel.emb res.2.1 ∘ aD = e1 ∘ (g1 ∘ aD) :=
      funext fun k => Subtype.ext (he1 (aD k)).symm
    rw [hcomp]
    exact (e1.toElementaryEmbedding.map_formula φ (g1 ∘ aD)).2 hB1g1.2
  exact realize_of_subModel_eq hS φ (fun _ => rfl) hres_real

private lemma exists_next_ec_stage {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}}
    (hChain : PreservedUnderChains T) (hκ₀ : ℵ₀ ≤ κ)
    (hLκ : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (A : T.ModelType.{u, v, w}) (hA : #A = κ) :
    ∃ (A' : T.ModelType.{u, v, w}) (e : A ↪[L] A'),
      #A' = κ ∧
      ∀ (n : ℕ) (φ : L.Formula (Fin n)), φ.IsExistential → ∀ (a : Fin n → A),
        (∃ (B : T.ModelType.{u, v, w}) (g : A' ↪[L] B), #B = κ ∧ φ.Realize (g ∘ e ∘ a)) →
        φ.Realize (e ∘ a) := by
  classical
  let ι : Type w := κ.out
  let Ω : Type w := Option ι × κ.out
  have hΩ_card : #Ω = κ := by
    have hopt : #(Option ι) = κ := by
      rw [Cardinal.mk_option, Cardinal.mk_out,
        Cardinal.add_eq_left hκ₀ (one_le_aleph0.trans hκ₀)]
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hopt, Cardinal.mk_out,
      Cardinal.mul_eq_self hκ₀]
  obtain ⟨enum, henum⟩ := exists_surjection_existential_tuples (L := L) hκ₀ hLκ hA
  have heA : Nonempty (A ≃ κ.out) := Cardinal.eq.1 (hA.trans (Cardinal.mk_out κ).symm)
  let eA0 : A ≃ ({ x : Ω | x.1 = none } : Set Ω) :=
    heA.some.trans
      { toFun := fun c => ⟨(none, c), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨o, c⟩, ho⟩ => by
          simp only [Set.mem_ofPred_eq] at ho
          subst ho
          rfl }
  let eA : A ↪ Ω := ⟨fun a => (eA0 a).1, fun a₁ a₂ h => eA0.injective (Subtype.ext h)⟩
  let _ : L.Structure ({ x : Ω | x.1 = none } : Set Ω) := eA0.inducedStructure
  let eAIso : A ≃[L] ({ x : Ω | x.1 = none } : Set Ω) := eA0.inducedStructureEquiv
  have hP0T : ({ x : Ω | x.1 = none } : Set Ω) ⊨ T :=
    (eAIso.toElementaryEmbedding.theory_model_iff T).1 A.is_model
  let P0 : SubModel L T Ω :=
    ⟨{ x : Ω | x.1 = none }, inferInstance, ⟨eA0 (Classical.arbitrary A)⟩, hP0T⟩
  let recBody : ∀ (β : Option ι), (∀ γ, OptionLt γ β → SubModel L T Ω) → SubModel L T Ω :=
    fun β prev =>
      match β with
      | none => P0
      | some α =>
        let subIdx := { γ : Option ι // OptionLt γ (some α) }
        if hmono : ∀ (i j : subIdx), OptionLE i.1 j.1 → (prev i.1 i.2).LE (prev j.1 j.2) then
          if hbound : ∀ (i : subIdx) (x : Ω), x ∈ (prev i.1 i.2).carrier → OptionLt x.1 (some α) then
            if h0 : prev none trivial = P0 then
              let D : SubModel L T Ω :=
                @SubModel.iSup L T Ω hChain subIdx (subIdxPreorder α) (subIdxIsDirected α)
                  ⟨⟨none, trivial⟩⟩ (fun i : subIdx => prev i.1 i.2) hmono
              have hDbound : ∀ x ∈ D.carrier, OptionLt x.1 (some α) := by
                intro x hx
                rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
                exact hbound i x hi
              have hAsub : ∀ a : A, eA a ∈ D.carrier := fun a =>
                Set.mem_iUnion.2 ⟨⟨none, trivial⟩, by dsimp only; rw [h0]; exact (eA0 a).2⟩
              ecStep eA α D hDbound hAsub (enum α)
            else P0
          else P0
        else P0
  let chain : Option ι → SubModel L T Ω := wellFounded_optionLt.fix recBody
  have hchain_eq : ∀ β, chain β = recBody β (fun γ _ => chain γ) :=
    fun β => wellFounded_optionLt.fix_eq recBody β
  have hchain_none : chain none = P0 := by rw [hchain_eq]
  have hinv : ∀ β : Option ι,
      (∀ x ∈ (chain β).carrier, OptionLE x.1 β) ∧
      (∀ γ : Option ι, OptionLE γ β → (chain γ).LE (chain β)) := by
    intro β
    induction β using wellFounded_optionLt.induction with
    | h β ih =>
      cases β with
      | none =>
        rw [hchain_none]
        refine ⟨fun x hx => Or.inr hx, fun γ hγ => ?_⟩
        cases γ with
        | none => rw [hchain_none]; exact SubModel.le_refl P0
        | some a =>
          rcases hγ with h | h
          · exact h.elim
          · cases h
      | some α =>
        let subIdx := { γ : Option ι // OptionLt γ (some α) }
        have hmono : ∀ (i j : subIdx), OptionLE i.1 j.1 → (chain i.1).LE (chain j.1) :=
          fun i j hij => (ih j.1 j.2).2 i.1 hij
        have hbound : ∀ (i : subIdx) (x : Ω), x ∈ (chain i.1).carrier → OptionLt x.1 (some α) := by
          intro i x hx
          rcases (ih i.1 i.2).1 x hx with hlt | heq
          · exact optionLt_trans hlt i.2
          · rw [heq]; exact i.2
        let D : SubModel L T Ω :=
          @SubModel.iSup L T Ω hChain subIdx (subIdxPreorder α) (subIdxIsDirected α)
            ⟨⟨none, trivial⟩⟩ (fun i : subIdx => chain i.1) hmono
        have hDbound : ∀ x ∈ D.carrier, OptionLt x.1 (some α) := by
          intro x hx
          rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
          exact hbound i x hi
        have hAsub : ∀ a : A, eA a ∈ D.carrier := fun a =>
          Set.mem_iUnion.2 ⟨⟨none, trivial⟩, by dsimp only; rw [hchain_none]; exact (eA0 a).2⟩
        have hrec_α : chain (some α) = ecStep eA α D hDbound hAsub (enum α) := by
          rw [hchain_eq (some α)]
          dsimp only [recBody]
          rw [dite_eq_left hmono, dite_eq_left hbound, dite_eq_left hchain_none]
        have hD_le : D.LE (chain (some α)) := hrec_α ▸ ecStep_le eA α D hDbound hAsub (enum α)
        have hα_bound : ∀ x ∈ (chain (some α)).carrier, OptionLE x.1 (some α) :=
          hrec_α ▸ ecStep_bound eA α D hDbound hAsub (enum α)
        refine ⟨hα_bound, fun γ hγ => ?_⟩
        rcases hγ with hlt | rfl
        · have hγ_le_D : (chain γ).LE D :=
            @SubModel.le_iSup L T Ω hChain subIdx (subIdxPreorder α) (subIdxIsDirected α)
              ⟨⟨none, trivial⟩⟩ (fun i : subIdx => chain i.1) hmono ⟨γ, hlt⟩
          exact SubModel.le_trans hγ_le_D hD_le
        · exact SubModel.le_refl _
  have hchain_mono : ∀ β₁ β₂ : Option ι, OptionLE β₁ β₂ → (chain β₁).LE (chain β₂) :=
    fun β₁ β₂ h => (hinv β₂).2 β₁ h
  let A'sub : SubModel L T Ω :=
    @SubModel.iSup L T Ω hChain (Option ι) (optionPreorder ι) (optionIsDirected ι)
      ⟨none⟩ chain hchain_mono
  let _ : L.Structure A'sub.carrier := A'sub.str
  have _ : Nonempty A'sub.carrier := A'sub.nonempty
  have _ : A'sub.carrier ⊨ T := A'sub.models
  let A' : T.ModelType.{u, v, w} := Theory.ModelType.of T A'sub.carrier
  have hP0_le_A' : P0.LE A'sub := by
    rw [← hchain_none]
    exact @SubModel.le_iSup L T Ω hChain (Option ι) (optionPreorder ι) (optionIsDirected ι)
      ⟨none⟩ chain hchain_mono none
  let e : A ↪[L] A' := (SubModel.emb hP0_le_A').comp eAIso.toEmbedding
  have hA'_card : #A' = κ := by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_le _).trans (le_of_eq hΩ_card)
    · rw [← hA]
      exact Cardinal.mk_le_of_injective e.injective
  refine ⟨A', e, hA'_card, ?_⟩
  intro n φ hφ a ⟨B, g, hBκ, hBreal⟩
  obtain ⟨α, hα⟩ := henum ⟨n, ⟨φ, hφ⟩, a⟩
  let subIdx := { γ : Option ι // OptionLt γ (some α) }
  have hmono : ∀ (i j : subIdx), OptionLE i.1 j.1 → (chain i.1).LE (chain j.1) :=
    fun i j hij => hchain_mono i.1 j.1 hij
  have hbound : ∀ (i : subIdx) (x : Ω), x ∈ (chain i.1).carrier → OptionLt x.1 (some α) := by
    intro i x hx
    rcases (hinv i.1).1 x hx with hlt | heq
    · exact optionLt_trans hlt i.2
    · rw [heq]; exact i.2
  let D : SubModel L T Ω :=
    @SubModel.iSup L T Ω hChain subIdx (subIdxPreorder α) (subIdxIsDirected α)
      ⟨⟨none, trivial⟩⟩ (fun i : subIdx => chain i.1) hmono
  have hDbound : ∀ x ∈ D.carrier, OptionLt x.1 (some α) := by
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
    exact hbound i x hi
  have hAsub : ∀ b : A, eA b ∈ D.carrier := fun b =>
    Set.mem_iUnion.2 ⟨⟨none, trivial⟩, by dsimp only; rw [hchain_none]; exact (eA0 b).2⟩
  let _ : L.Structure D.carrier := D.str
  have hrec_α : chain (some α) = ecStep eA α D hDbound hAsub ⟨n, ⟨φ, hφ⟩, a⟩ := by
    rw [hchain_eq (some α)]
    dsimp only [recBody]
    rw [dite_eq_left hmono, dite_eq_left hbound, dite_eq_left hchain_none, hα]
  have hD_le_α : D.LE (chain (some α)) :=
    hrec_α ▸ ecStep_le eA α D hDbound hAsub ⟨n, ⟨φ, hφ⟩, a⟩
  have hα_le_A' : (chain (some α)).LE A'sub :=
    @SubModel.le_iSup L T Ω hChain (Option ι) (optionPreorder ι) (optionIsDirected ι)
      ⟨none⟩ chain hchain_mono (some α)
  let gDB : D.carrier ↪[L] B := g.comp (SubModel.emb (SubModel.le_trans hD_le_α hα_le_A'))
  let aD : Fin n → D.carrier := fun k => ⟨eA (a k), hAsub (a k)⟩
  have hgDB_aD : gDB ∘ aD = g ∘ e ∘ a :=
    funext fun k => congr_arg g (Subtype.ext rfl)
  have hex_witness : ∃ (B' : T.ModelType.{u, v, w}) (g' : D.carrier ↪[L] B'),
      #B' = κ ∧ φ.Realize (g' ∘ aD) :=
    ⟨B, gDB, hBκ, hgDB_aD ▸ hBreal⟩
  have hα_real :
      @Formula.Realize L (chain (some α)).carrier (chain (some α)).str (Fin n) φ
        (SubModel.emb hD_le_α ∘ aD) :=
    realize_of_subModel_eq hrec_α φ (fun _ => rfl)
      (ecStep_realize eA α D hDbound hAsub n φ hφ a hex_witness)
  let _ := (chain (some α)).str
  have hcompA' : SubModel.emb hα_le_A' ∘ (SubModel.emb hD_le_α ∘ aD) = e ∘ a :=
    funext fun k => Subtype.ext rfl
  rw [← hcompA']
  have hdef0 : SubModel.emb hα_le_A' ∘ (default : Fin 0 → (chain (some α)).carrier) = default :=
    funext fun i => Fin.elim0 i
  have hres := hφ.realize_embedding (SubModel.emb hα_le_A') hα_real
  rwa [hdef0] at hres

private structure ECNext {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}}
    (A : T.ModelType.{u, v, w}) where
  model : T.ModelType.{u, v, w}
  emb : A ↪[L] model
  card_eq : #model = κ
  ec : ∀ (n : ℕ) (φ : L.Formula (Fin n)), φ.IsExistential → ∀ (a : Fin n → A),
    (∃ (B : T.ModelType.{u, v, w}) (g : model ↪[L] B), #B = κ ∧ φ.Realize (g ∘ emb ∘ a)) →
    φ.Realize (emb ∘ a)

private lemma exists_ec_model_card_eq {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}}
    (hChain : PreservedUnderChains T) (hSat : T.IsSatisfiable)
    (hInf : ∀ M : T.ModelType.{u, v, max u v}, Infinite M)
    (hκ₀ : ℵ₀ ≤ κ) (hLκ : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    ∃ E : T.ModelType.{u, v, w},
      #E = κ ∧
      ∀ (B : T.ModelType.{u, v, w}) (g : E ↪[L] B) (n : ℕ) (φ : L.Formula (Fin n)),
        φ.IsExistential → ∀ x : Fin n → E, φ.Realize (g ∘ x) → φ.Realize x := by
  classical
  obtain ⟨A0, hA0⟩ := Theory.exists_model_card_eq ⟨hSat.some, hInf hSat.some⟩ κ hκ₀ hLκ
  let Stage := { M : T.ModelType.{u, v, w} // #M = κ }
  let nextOf : ∀ S : Stage, ECNext (κ := κ) S.1 := fun S =>
    let hex := exists_next_ec_stage hChain hκ₀ hLκ S.1 S.2
    let A' := Classical.choose hex
    let h1 := Classical.choose_spec hex
    let e := Classical.choose h1
    let h2 := Classical.choose_spec h1
    ⟨A', e, h2.1, h2.2⟩
  let seq : ℕ → Stage := fun k =>
    Nat.rec ⟨A0, hA0⟩ (fun _ S => ⟨(nextOf S).model, (nextOf S).card_eq⟩) k
  let stepEmb : ∀ k : ℕ, (seq k).1 ↪[L] (seq (k + 1)).1 := fun k => (nextOf (seq k)).emb
  let G : ℕ → Type w := fun k => (seq k).1
  let _ : ∀ k, L.Structure (G k) := fun k => (seq k).1.struc
  have _ : ∀ k, Nonempty (G k) := fun _ => inferInstance
  have _ : ∀ k, G k ⊨ T := fun k => (seq k).1.is_model
  let f : ∀ i j, i ≤ j → G i ↪[L] G j := FirstOrder.Language.DirectedSystem.natLERec stepEmb
  have _ : DirectedSystem G fun i j h => f i j h :=
    FirstOrder.Language.DirectedSystem.natLERec.directedSystem stepEmb
  let E_type : Type w := Language.DirectLimit G f
  have _ : E_type ⊨ T := models_directLimit_of_preservedUnderChains hChain f
  have _ : Nonempty E_type :=
    ⟨Language.DirectLimit.of L ℕ G f 0 (Classical.arbitrary (G 0))⟩
  let E : T.ModelType.{u, v, w} := Theory.ModelType.of T E_type
  have hEcard : #E = κ := by
    apply le_antisymm
    · have hsurj : Function.Surjective (fun p : Σ k : ℕ, G k =>
          Language.DirectLimit.of L ℕ G f p.1 p.2) := by
        intro x
        obtain ⟨k, y, rfl⟩ := Language.DirectLimit.exists_of x
        exact ⟨⟨k, y⟩, rfl⟩
      refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
      rw [Cardinal.mk_sigma]
      calc Cardinal.sum (fun k : ℕ => #(G k))
          = Cardinal.sum (fun _ : ℕ => κ) := by
              congr 1; ext k; exact (seq k).2
        _ = ℵ₀ * κ := by
            rw [Cardinal.sum_const, Cardinal.mk_denumerable, Cardinal.lift_aleph0, Cardinal.lift_uzero]
        _ ≤ κ * κ := mul_le_mul_left hκ₀ κ
        _ = κ := Cardinal.mul_eq_self hκ₀
    · rw [← hA0]
      exact Cardinal.mk_le_of_injective (Language.DirectLimit.of L ℕ G f 0).injective
  refine ⟨E, hEcard, ?_⟩
  intro B g n φ hφ x hBreal
  have hpull : ∃ (k : ℕ) (a : Fin n → G k), x = (Language.DirectLimit.of L ℕ G f k) ∘ a := by
    have hex : ∀ i : Fin n, ∃ k : ℕ, ∃ y : G k, Language.DirectLimit.of L ℕ G f k y = x i :=
      fun i => Language.DirectLimit.exists_of (x i)
    let ks : Fin n → ℕ := fun i => Classical.choose (hex i)
    let k : ℕ := Finset.univ.sup ks
    refine ⟨k, fun i => f (ks i) k (Finset.le_sup (Finset.mem_univ i))
        (Classical.choose (Classical.choose_spec (hex i))), ?_⟩
    ext i
    simp only [Function.comp_apply]
    rw [Language.DirectLimit.of_f (G := G) (f := f)]
    exact (Classical.choose_spec (Classical.choose_spec (hex i))).symm
  obtain ⟨k, a, rfl⟩ := hpull
  have hf_succ : ∀ y : G k, f k (k + 1) (Nat.le_succ k) y = stepEmb k y := fun y => by
    simp [f, FirstOrder.Language.DirectedSystem.natLERec, Nat.leRecOn_succ, Nat.leRecOn_self]
  let emb_k1 : G (k + 1) ↪[L] B := g.comp (Language.DirectLimit.of L ℕ G f (k + 1))
  let _ : L[[G (k + 1)]].Structure B := withConstantsStructureOfFun L emb_k1
  have _ : (L.lhomWithConstants (G (k + 1))).IsExpansionOn B :=
    isExpansionOn_withConstantsStructureOfFun L emb_k1
  have _ : Infinite B := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have _ : Fintype B := Fintype.ofFinite B
    let eB : B ≃ ULift.{max u v} (Fin (Fintype.card B)) :=
      (Fintype.equivFin B).trans Equiv.ulift.symm
    let _ : L.Structure (ULift.{max u v} (Fin (Fintype.card B))) := eB.inducedStructure
    let eBIso : B ≃[L] ULift.{max u v} (Fin (Fintype.card B)) := eB.inducedStructureEquiv
    have _ : ULift.{max u v} (Fin (Fintype.card B)) ⊨ T :=
      (eBIso.toElementaryEmbedding.theory_model_iff T).1 B.is_model
    have _ : Nonempty (ULift.{max u v} (Fin (Fintype.card B))) := ⟨eB (Classical.arbitrary B)⟩
    have hInf' : Infinite (ULift.{max u v} (Fin (Fintype.card B))) :=
      hInf (Theory.ModelType.of T (ULift.{max u v} (Fin (Fintype.card B))))
    exact not_finite_iff_infinite.2 hInf' (Finite.of_equiv B eB)
  have hLcard_k1 : Cardinal.lift.{w} (L[[G (k + 1)]]).card ≤ Cardinal.lift.{max u v w} κ := by
    rw [card_withConstants, Cardinal.lift_add, Cardinal.lift_lift, Cardinal.lift_lift]
    have h1' : Cardinal.lift.{w, max u v} L.card ≤ Cardinal.lift.{max u v w, w} κ :=
      hLκ.trans (le_of_eq ((Cardinal.lift_id _).symm.trans (Cardinal.lift_lift _)))
    have h2 : Cardinal.lift.{max (max u v) w, w} #(G (k + 1)) ≤ Cardinal.lift.{max u v w, w} κ := by
      rw [Cardinal.lift_le, (seq (k + 1)).2]
    have hinf : ℵ₀ ≤ Cardinal.lift.{max u v w, w} κ := Cardinal.aleph0_le_lift.2 hκ₀
    exact (add_le_add h1' h2).trans (le_of_eq (Cardinal.add_eq_left hinf le_rfl))
  obtain ⟨B', hB'eq, hB'card⟩ :=
    exists_elementarilyEquivalent_card_eq L[[G (k + 1)]] B κ hκ₀ hLcard_k1
  have _ : Nonempty B' := hB'eq.nonempty
  let _ : L.Structure B' := (L.lhomWithConstants (G (k + 1))).reduct B'
  have _ : (L.lhomWithConstants (G (k + 1))).IsExpansionOn B' :=
    LHom.isExpansionOn_reduct (L.lhomWithConstants (G (k + 1))) B'
  have _ : B' ⊨ T := by
    have hBTc : B ⊨ (L.lhomWithConstants (G (k + 1))).onTheory T :=
      (LHom.onTheory_model _ _).2 B.is_model
    exact (LHom.onTheory_model _ _).1 (hB'eq.theory_model_iff.1 hBTc)
  have _ : B' ⊨ qfDiagram L (G (k + 1)) := by
    have hBqf : B ⊨ qfDiagram L (G (k + 1)) := models_qfDiagram_of_embedding emb_k1
    exact hB'eq.theory_model_iff.1 hBqf
  let g' : G (k + 1) ↪[L] B' := embeddingOfModelsQfDiagram L (G (k + 1)) B'
  have hB'_real : φ.Realize (g' ∘ stepEmb k ∘ a) := by
    let σ : L[[G (k + 1)]].Sentence := Formula.equivSentence (φ.relabel (stepEmb k ∘ a))
    have hBσ : B ⊨ σ := by
      apply (Formula.realize_equivSentence_symm_con (L := L) (M := B) σ).1
      simp only [σ, Equiv.symm_apply_apply]
      rw [Formula.realize_relabel]
      have hcomp : ((fun y : G (k + 1) => (L.con y : B)) ∘ stepEmb k ∘ a) =
          g ∘ Language.DirectLimit.of L ℕ G f k ∘ a := by
        ext i
        change g (Language.DirectLimit.of L ℕ G f (k + 1) (stepEmb k (a i))) =
          g (Language.DirectLimit.of L ℕ G f k (a i))
        rw [← hf_succ (a i), Language.DirectLimit.of_f (G := G) (f := f)]
      rw [hcomp]
      exact hBreal
    have hB'σ : B' ⊨ σ := (hB'eq.realize_sentence σ).1 hBσ
    have h1 := (Formula.realize_equivSentence_symm_con (L := L) (M := B') σ).2 hB'σ
    simp only [σ, Equiv.symm_apply_apply] at h1
    rw [Formula.realize_relabel] at h1
    exact h1
  let B'mod : T.ModelType.{u, v, w} := Theory.ModelType.of T B'
  have hk1_real : φ.Realize (stepEmb k ∘ a) :=
    (nextOf (seq k)).ec n φ hφ a ⟨B'mod, g', hB'card, hB'_real⟩
  have hcompE : Language.DirectLimit.of L ℕ G f (k + 1) ∘ (stepEmb k ∘ a) =
      Language.DirectLimit.of L ℕ G f k ∘ a := by
    ext i
    simp only [Function.comp_apply]
    rw [← hf_succ (a i), Language.DirectLimit.of_f (G := G) (f := f)]
  rw [← hcompE]
  have hres := hφ.realize_embedding (Language.DirectLimit.of L ℕ G f (k + 1)) hk1_real
  have h0 : Language.DirectLimit.of L ℕ G f (k + 1) ∘ (default : Fin 0 → G (k + 1)) = default :=
    funext (fun i => Fin.elim0 i)
  rwa [h0] at hres

/-! ### Step 2D: Pair-language relativization and completion of Lindström's test -/

private noncomputable def unaryRelLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => PUnit
    | _ => PEmpty

private noncomputable def predSymb (L : Language.{u, v}) : (L.sum unaryRelLang).Relations 1 :=
  Sum.inr PUnit.unit

private noncomputable def relPFormula {L : Language.{u, v}} {α : Type*} {k : ℕ}
    (t : (L.sum unaryRelLang).Term (α ⊕ Fin k)) : (L.sum unaryRelLang).BoundedFormula α k :=
  BoundedFormula.rel (predSymb L) ![t]

private noncomputable def relativizeP {L : Language.{u, v}} {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormula α k → (L.sum unaryRelLang).BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (LHom.sumInl.onTerm t₁) (LHom.sumInl.onTerm t₂)
  | _, .rel r ts => .rel (Sum.inl r) (fun i => LHom.sumInl.onTerm (ts i))
  | _, .imp φ₁ φ₂ => (relativizeP φ₁).imp (relativizeP φ₂)
  | k, .all φ => .all ((relPFormula (Term.var (Sum.inr (Fin.last k)))).imp (relativizeP φ))

private def subOfP {L : Language.{u, v}} {N : Type*}
    [L.Structure N] [(L.sum unaryRelLang).Structure N]
    [(LHom.sumInl (L := L) (L' := unaryRelLang)).IsExpansionOn N]
    (hclosed : ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → N),
      (∀ i, Structure.RelMap (predSymb L) ![xs i]) →
      Structure.RelMap (predSymb L) ![Structure.funMap (L := L) f xs]) :
    L.Substructure N where
  carrier := { y : N | Structure.RelMap (predSymb L) ![y] }
  fun_mem f xs hxs := hclosed f xs hxs

private lemma realize_relativizeP {L : Language.{u, v}} {α : Type*}
    {N : Type*} [L.Structure N] [(L.sum unaryRelLang).Structure N]
    [(LHom.sumInl (L := L) (L' := unaryRelLang)).IsExpansionOn N]
    (hclosed : ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → N),
      (∀ i, Structure.RelMap (predSymb L) ![xs i]) →
      Structure.RelMap (predSymb L) ![Structure.funMap (L := L) f xs]) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k)
      (v : α → subOfP hclosed) (xs : Fin k → subOfP hclosed),
      (relativizeP φ).Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs := by
  let S : L.Substructure N := subOfP hclosed
  intro k φ
  induction φ with
  | falsum =>
    intro _ _
    simp [relativizeP, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro v xs
    simp only [relativizeP, BoundedFormula.Realize, LHom.realize_onTerm]
    have hcomp :
        Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs) =
        S.subtype ∘ Sum.elim v xs := by
      ext y; cases y <;> rfl
    rw [hcomp, HomClass.realize_term S.subtype, HomClass.realize_term S.subtype]
    exact S.subtype.injective.eq_iff
  | rel R ts =>
    intro v xs
    simp only [relativizeP, BoundedFormula.Realize, LHom.realize_onTerm]
    have hcomp :
        Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs) =
        S.subtype ∘ Sum.elim v xs := by
      ext y; cases y <;> rfl
    have hts :
        (fun i => (ts i).realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs))) =
        S.subtype ∘ (fun i => (ts i).realize (Sum.elim v xs)) := by
      ext i
      rw [hcomp, Function.comp_apply, HomClass.realize_term S.subtype]
    have hrel := (LHom.sumInl (L := L) (L' := unaryRelLang)).map_onRelation (M := N) R
    change Structure.RelMap (L := L.sum unaryRelLang) (LHom.sumInl.onRelation R) _ ↔ _
    rw [hrel, hts]
    exact S.subtype.map_rel R _
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v xs
    simp only [relativizeP, BoundedFormula.Realize, ih₁ v xs, ih₂ v xs]
  | all φ ih =>
    intro v xs
    simp only [relativizeP, BoundedFormula.Realize, relPFormula]
    constructor
    · intro hN a
      have ha : Structure.RelMap (predSymb L)
          (fun i : Fin 1 =>
            Term.realize (L := L.sum unaryRelLang)
              (Sum.elim (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) a.1))
              (![(Term.var (Sum.inr (Fin.last _)) : (L.sum unaryRelLang).Term _)] i)) := by
        have hvec :
            (fun i : Fin 1 =>
              Term.realize (L := L.sum unaryRelLang)
                (Sum.elim (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) a.1))
                (![(Term.var (Sum.inr (Fin.last _)) : (L.sum unaryRelLang).Term _)] i)) = ![a.1] := by
          ext i
          rw [Subsingleton.elim i 0]
          simp
        rw [hvec]
        exact a.2
      have h1 := hN a.1 ha
      have hsnoc : Fin.snoc (Subtype.val ∘ xs) a.1 = Subtype.val ∘ Fin.snoc xs a := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc] at h1
      exact (ih v (Fin.snoc xs a)).1 h1
    · intro hS y hy
      have hy' : Structure.RelMap (predSymb L) ![y] := by
        have hvec :
            (fun i : Fin 1 =>
              Term.realize (L := L.sum unaryRelLang)
                (Sum.elim (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) y))
                (![(Term.var (Sum.inr (Fin.last _)) : (L.sum unaryRelLang).Term _)] i)) = ![y] := by
          ext i
          rw [Subsingleton.elim i 0]
          simp
        rwa [hvec] at hy
      have h1 := (ih v (Fin.snoc xs ⟨y, hy'⟩)).2 (hS ⟨y, hy'⟩)
      have hsnoc : Subtype.val ∘ Fin.snoc xs ⟨y, hy'⟩ = Fin.snoc (Subtype.val ∘ xs) y := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rwa [hsnoc] at h1

private def conjFin {L : Language.{u, v}} {α : Type*} {k : ℕ} :
    ∀ {m : ℕ}, (Fin m → L.BoundedFormula α k) → L.BoundedFormula α k
  | 0, _ => ⊤
  | _ + 1, fs => fs 0 ⊓ conjFin (fun i => fs i.succ)

private lemma realize_conjFin {L : Language.{u, v}} {α : Type*} {k : ℕ}
    {N : Type*} [L.Structure N] (v : α → N) (xs : Fin k → N) :
    ∀ {m : ℕ} (fs : Fin m → L.BoundedFormula α k),
      (conjFin fs).Realize v xs ↔ ∀ i : Fin m, (fs i).Realize v xs
  | 0, _ => by simp [conjFin]
  | _ + 1, fs => by
    simp only [conjFin, BoundedFormula.realize_inf, realize_conjFin v xs, Fin.forall_fin_succ]

private noncomputable def closureSentence {L : Language.{u, v}} {m : ℕ} (f : L.Functions m) :
    (L.sum unaryRelLang).Sentence :=
  let prem : (L.sum unaryRelLang).BoundedFormula Empty m :=
    conjFin (fun i : Fin m => relPFormula (Term.var (Sum.inr i)))
  let concl : (L.sum unaryRelLang).BoundedFormula Empty m :=
    relPFormula (Term.func (LHom.sumInl.onFunction f) (fun i => Term.var (Sum.inr i)))
  (prem.imp concl).alls

private lemma realize_closureSentence {L : Language.{u, v}} {m : ℕ} (f : L.Functions m)
    {N : Type*} [(L.sum unaryRelLang).Structure N] :
    (N ⊨ closureSentence f) ↔
      ∀ xs : Fin m → N,
        (∀ i, Structure.RelMap (predSymb L) ![xs i]) →
        Structure.RelMap (predSymb L)
          ![Structure.funMap (L := L.sum unaryRelLang) (LHom.sumInl.onFunction f) xs] := by
  change Formula.Realize (closureSentence f) default ↔ _
  unfold closureSentence
  rw [BoundedFormula.realize_alls]
  refine forall_congr' fun xs => ?_
  rw [BoundedFormula.realize_imp, realize_conjFin]
  have hprem :
      (∀ i : Fin m, (relPFormula (L := L) (α := Empty) (k := m) (Term.var (Sum.inr i))).Realize
        default xs) ↔ ∀ i : Fin m, Structure.RelMap (predSymb L) ![xs i] := by
    refine forall_congr' fun i => ?_
    simp only [relPFormula, BoundedFormula.Realize]
    have hvec : (fun j : Fin 1 => Term.realize (L := L.sum unaryRelLang)
        (Sum.elim (default : Empty → N) xs)
        (![(Term.var (Sum.inr i) : (L.sum unaryRelLang).Term _)] j)) = ![xs i] := by
      ext j; rw [Subsingleton.elim j 0]; simp
    rw [hvec]
  have hconcl :
      (relPFormula (L := L) (α := Empty) (k := m)
        (Term.func (LHom.sumInl.onFunction f) (fun i => Term.var (Sum.inr i)))).Realize default xs ↔
      Structure.RelMap (predSymb L)
        ![Structure.funMap (L := L.sum unaryRelLang) (LHom.sumInl.onFunction f) xs] := by
    simp only [relPFormula, BoundedFormula.Realize]
    have hvec : (fun j : Fin 1 => Term.realize (L := L.sum unaryRelLang)
        (Sum.elim (default : Empty → N) xs)
        (![Term.func (LHom.sumInl.onFunction f) (fun i => Term.var (Sum.inr i))] j)) =
        ![Structure.funMap (L := L.sum unaryRelLang) (LHom.sumInl.onFunction f) xs] := by
      ext j; rw [Subsingleton.elim j 0]
      simp only [Matrix.cons_val_zero, Term.realize_func, Term.realize_var, Sum.elim_inr]
    rw [hvec]
  rw [hprem, hconcl]

private lemma card_sum_unaryRelLang (L : Language.{u, v}) :
    (L.sum unaryRelLang).card ≤ L.card + 1 := by
  unfold Language.card Language.Symbols Language.sum unaryRelLang
  simp only [Cardinal.mk_sum, Cardinal.mk_sigma, Cardinal.lift_uzero, Cardinal.mk_pempty,
    Cardinal.lift_zero, add_zero]
  rw [Cardinal.sum_add_distrib', Cardinal.lift_add, add_assoc]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  have h1 : Cardinal.sum (fun i : ℕ =>
      Cardinal.lift.{v, 0} #(match i with | 1 => PUnit.{1} | _ => PEmpty.{1})) = 1 := by
    have hterm : ∀ i : ℕ,
        Cardinal.lift.{v, 0} #(match i with | 1 => PUnit.{1} | _ => PEmpty.{1}) =
        #(ULift.{v, 0} (match i with | 1 => PUnit.{1} | _ => PEmpty.{1})) := fun i =>
      (Cardinal.mk_uLift _).symm
    simp_rw [hterm]
    rw [← Cardinal.mk_sigma]
    have e1 : (Σ i : ℕ, ULift.{v, 0} (match i with | 1 => PUnit.{1} | _ => PEmpty.{1})) ≃
        PUnit.{v + 1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨1, ULift.up PUnit.unit⟩
        left_inv := fun ⟨i, x⟩ => by
          cases i with
          | zero => exact x.down.elim
          | succ m =>
            cases m with
            | zero => cases x with | up u => cases u; rfl
            | succ _ => exact x.down.elim
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr e1, Cardinal.mk_punit]
  rw [h1, Cardinal.lift_one]

theorem lindstrom_model_completeness_test_proof (L : Language.{u, v}) (T : L.Theory)
    (κ : Cardinal.{w})
    (hChain : PreservedUnderChains T) (hSat : T.IsSatisfiable)
    (hInf : ∀ M : T.ModelType.{u, v, max u v}, Infinite M)
    (hκ₀ : ℵ₀ ≤ κ) (hLκ : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ)
    (hCat : κ.Categorical T) :
    IsModelComplete T ∧ T.IsComplete := by
  classical
  have hComp : T.IsComplete := hCat.isComplete κ T hκ₀ hLκ hSat hInf
  refine ⟨?_, hComp⟩
  obtain ⟨E, hEcard, hEec⟩ := exists_ec_model_card_eq hChain hSat hInf hκ₀ hLκ
  have hall_ec : ∀ (M' N' : T.ModelType.{u, v, w}) (_ : #M' = κ) (f : M' ↪[L] N')
      (n : ℕ) (φ : L.Formula (Fin n)), φ.IsExistential →
      ∀ (x : Fin n → M'), φ.Realize (f ∘ x) → φ.Realize x := by
    intro M' N' hM'card f n φ hφ x hN'
    obtain ⟨iso⟩ := hCat M' E hM'card hEcard
    have hEreal : φ.Realize ((f.comp iso.symm.toEmbedding) ∘ (iso ∘ x)) := by
      have hcomp : (f.comp iso.symm.toEmbedding) ∘ (iso ∘ x) = f ∘ x := by
        ext i; simp
      rwa [hcomp]
    have hEx : φ.Realize (iso ∘ x) :=
      hEec N' (f.comp iso.symm.toEmbedding) n φ hφ (iso ∘ x) hEreal
    exact (iso.toElementaryEmbedding.map_formula φ x).1 hEx
  apply isModelComplete_of_isExistentiallyClosedModels
  intro M N f n φ hφ x hNreal
  let L_P := L.sum unaryRelLang
  let L_Pa := L_P[[Fin n]]
  let L_ext := L_Pa[[κ.out]]
  let _ : L_P.Structure N :=
    { funMap := fun {k} fn => Sum.elim (fun g => Structure.funMap (L := L) g) (fun g => g.elim) fn
      RelMap := fun {k} rel =>
        match k, rel with
        | _, Sum.inl r => Structure.RelMap (L := L) r
        | 1, Sum.inr _ => fun ys => ys 0 ∈ Set.range f
        | 0, Sum.inr r => r.elim
        | _ + 2, Sum.inr r => r.elim }
  have _ : (LHom.sumInl (L := L) (L' := unaryRelLang)).IsExpansionOn N :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let _ : L_Pa.Structure N := withConstantsStructureOfFun L_P (f ∘ x)
  have _ : (L_P.lhomWithConstants (Fin n)).IsExpansionOn N :=
    isExpansionOn_withConstantsStructureOfFun L_P (f ∘ x)
  let pRelExt : L_ext.Relations 1 := Sum.inl (Sum.inl (predSymb L))
  let inP : κ.out → L_ext.Sentence := fun α =>
    BoundedFormula.rel pRelExt ![(L_Pa.con α).term]
  let Θ : L_ext.Theory :=
    (L_Pa.lhomWithConstants κ.out).onTheory (L_Pa.completeTheory N) ∪
    L_Pa.distinctConstantsTheory (Set.univ : Set κ.out) ∪
    Set.range inP
  have hΘ_sat : Θ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro S hS
    have hfin_α : ∃ F : Finset κ.out, ∀ σ ∈ S,
        σ ∈ (L_Pa.lhomWithConstants κ.out).onTheory (L_Pa.completeTheory N) ∨
        σ ∈ L_Pa.distinctConstantsTheory (F : Set κ.out) ∨
        ∃ α ∈ F, σ = inP α := by
      have h1 : ∀ σ ∈ S, ∃ Fσ : Finset κ.out,
          σ ∈ (L_Pa.lhomWithConstants κ.out).onTheory (L_Pa.completeTheory N) ∨
          σ ∈ L_Pa.distinctConstantsTheory (Fσ : Set κ.out) ∨
          ∃ α ∈ Fσ, σ = inP α := by
        intro σ hσ
        rcases hS hσ with (hL | hD) | hP
        · exact ⟨∅, Or.inl hL⟩
        · rcases hD with ⟨⟨a, b⟩, ⟨⟨_, _⟩, hab⟩, rfl⟩
          exact ⟨{a, b}, Or.inr (Or.inl ⟨⟨a, b⟩, ⟨⟨by simp, by simp⟩, hab⟩, rfl⟩)⟩
        · rcases hP with ⟨α, rfl⟩
          exact ⟨{α}, Or.inr (Or.inr ⟨α, by simp, rfl⟩)⟩
      refine ⟨S.attach.biUnion (fun p => Classical.choose (h1 p.1 p.2)), ?_⟩
      intro σ hσ
      rcases Classical.choose_spec (h1 σ hσ) with hL | hD | ⟨α, hα, rfl⟩
      · exact Or.inl hL
      · refine Or.inr (Or.inl (Language.monotone_distinctConstantsTheory ?_ hD))
        intro a ha
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, ha⟩)
      · exact Or.inr (Or.inr ⟨α, Finset.mem_biUnion.2 ⟨⟨inP α, hσ⟩, Finset.mem_attach _ _, hα⟩, rfl⟩)
    obtain ⟨F, hF⟩ := hfin_α
    have _ : Infinite M := hInf M
    have hF_le_M : Cardinal.lift.{max u v} #F ≤ Cardinal.lift.{w} #M := by
      have h1 : Cardinal.lift.{max u v} #F ≤ ℵ₀ := by
        rw [Cardinal.mk_fintype, Cardinal.lift_natCast]
        exact Cardinal.natCast_lt_aleph0.le
      exact h1.trans (Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_mk M))
    obtain ⟨embFM⟩ := Cardinal.lift_mk_le'.1 hF_le_M
    let cFun : κ.out → N := fun α =>
      if h : α ∈ F then f (embFM ⟨α, h⟩) else f (Classical.arbitrary M)
    let _ : L_ext.Structure N := withConstantsStructureOfFun L_Pa cFun
    have _ : (L_Pa.lhomWithConstants κ.out).IsExpansionOn N :=
      isExpansionOn_withConstantsStructureOfFun L_Pa cFun
    have _ : N ⊨ (S : Set L_ext.Sentence) := by
      rw [Theory.model_iff]
      intro σ hσ
      rcases hF σ hσ with hL | hD | ⟨α, _, rfl⟩
      · have _ : N ⊨ (L_Pa.lhomWithConstants κ.out).onTheory (L_Pa.completeTheory N) :=
          (LHom.onTheory_model _ _).2 inferInstance
        exact Theory.realize_sentence_of_mem _ hL
      · rcases hD with ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
        change ¬ ((cFun a : N) = cFun b)
        simp only [cFun, dite_eq_left (Finset.mem_coe.1 ha), dite_eq_left (Finset.mem_coe.1 hb)]
        intro heq
        exact hab (congr_arg Subtype.val (embFM.injective (f.injective heq)))
      · change Structure.RelMap (L := L_ext) pRelExt ![cFun α]
        change cFun α ∈ Set.range f
        by_cases hα : α ∈ F
        · simp only [cFun, dite_eq_left hα]; exact ⟨_, rfl⟩
        · simp only [cFun, dite_eq_right hα]; exact ⟨_, rfl⟩
    exact Theory.Model.isSatisfiable N
  obtain ⟨N0mod⟩ := hΘ_sat
  have hκ_le_N0 : Cardinal.lift.{max u v w} κ ≤ Cardinal.lift.{w} #N0mod := by
    have _ : N0mod ⊨ L_Pa.distinctConstantsTheory (Set.univ : Set κ.out) :=
      N0mod.is_model.mono (Set.subset_union_right.trans Set.subset_union_left)
    have hle := Language.card_le_of_model_distinctConstantsTheory L_Pa (Set.univ : Set κ.out) N0mod
    rw [Cardinal.mk_univ, Cardinal.mk_out] at hle
    exact hle
  have hLext_card : Cardinal.lift.{w} L_ext.card ≤ Cardinal.lift.{max u v w} κ := by
    rw [card_withConstants, card_withConstants, Cardinal.mk_out, Cardinal.mk_fintype,
      Fintype.card_fin]
    simp only [Cardinal.lift_add, Cardinal.lift_lift, Cardinal.lift_uzero, Cardinal.lift_natCast]
    have hinf : ℵ₀ ≤ Cardinal.lift.{max u v w, w} κ := Cardinal.aleph0_le_lift.2 hκ₀
    have h1 : Cardinal.lift.{w, max u v} L_P.card ≤ Cardinal.lift.{max u v w, w} κ := by
      refine (Cardinal.lift_le.2 (card_sum_unaryRelLang L)).trans ?_
      rw [Cardinal.lift_add, Cardinal.lift_one]
      have hL' : Cardinal.lift.{w, max u v} L.card ≤ Cardinal.lift.{max u v w, w} κ :=
        hLκ.trans (le_of_eq ((Cardinal.lift_id _).symm.trans (Cardinal.lift_lift _)))
      have h1' : (1 : Cardinal.{max u v w}) ≤ Cardinal.lift.{max u v w, w} κ :=
        one_le_aleph0.trans hinf
      exact (add_le_add hL' h1').trans (le_of_eq (Cardinal.add_eq_left hinf le_rfl))
    have h2 : (n : Cardinal.{max u v w}) ≤ Cardinal.lift.{max u v w, w} κ :=
      Cardinal.natCast_lt_aleph0.le.trans hinf
    have h12 : Cardinal.lift.{w, max u v} L_P.card + (n : Cardinal.{max u v w}) ≤
        Cardinal.lift.{max u v w, w} κ :=
      (add_le_add h1 h2).trans (le_of_eq (Cardinal.add_eq_left hinf le_rfl))
    have h3 : Cardinal.lift.{max (max u v) w, w} κ ≤ Cardinal.lift.{max u v w, w} κ :=
      le_rfl
    exact (add_le_add h12 h3).trans (le_of_eq (Cardinal.add_eq_left hinf le_rfl))
  obtain ⟨N', ⟨eN'⟩, hN'card⟩ :=
    exists_elementaryEmbedding_card_eq_of_le L_ext N0mod κ hκ₀ hLext_card hκ_le_N0
  have hN'Θ : N' ⊨ Θ := (eN'.theory_model_iff Θ).2 N0mod.is_model
  let _ : L_Pa.Structure N' := (L_Pa.lhomWithConstants κ.out).reduct N'
  have _ : (L_Pa.lhomWithConstants κ.out).IsExpansionOn N' := LHom.isExpansionOn_reduct _ N'
  let _ : L_P.Structure N' := (L_P.lhomWithConstants (Fin n)).reduct N'
  have _ : (L_P.lhomWithConstants (Fin n)).IsExpansionOn N' := LHom.isExpansionOn_reduct _ N'
  let _ : L.Structure N' := (LHom.sumInl (L := L) (L' := unaryRelLang)).reduct N'
  have _ : (LHom.sumInl (L := L) (L' := unaryRelLang)).IsExpansionOn N' :=
    LHom.isExpansionOn_reduct _ N'
  have _ : Nonempty N' := by
    rw [← Cardinal.mk_ne_zero_iff, hN'card]
    exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hκ₀)
  have hN'equivN : N' ≅[L_Pa] N := by
    have _ : N' ⊨ L_Pa.completeTheory N :=
      (LHom.onTheory_model _ _).1 (hN'Θ.mono (Set.subset_union_left.trans Set.subset_union_left))
    rw [ElementarilyEquivalent]
    ext σ
    change (N' ⊨ σ) ↔ (N ⊨ σ)
    constructor
    · intro hN'σ
      by_contra hNσ
      have hnot : N ⊨ ∼σ := by simpa [Sentence.Realize] using hNσ
      have hN'not : N' ⊨ ∼σ := Theory.realize_sentence_of_mem (L_Pa.completeTheory N) hnot
      exact (by simpa [Sentence.Realize] using hN'not : ¬ N' ⊨ σ) hN'σ
    · intro hNσ
      exact Theory.realize_sentence_of_mem (L_Pa.completeTheory N) hNσ
  have hN'equivP : N' ≅[L_P] N := by
    rw [ElementarilyEquivalent]
    ext σ
    change (N' ⊨ σ) ↔ (N ⊨ σ)
    have h1 := hN'equivN.realize_sentence ((L_P.lhomWithConstants (Fin n)).onSentence σ)
    simpa [LHom.realize_onSentence] using h1
  have _ : N' ⊨ T := by
    have hN_T_P : N ⊨ (LHom.sumInl (L := L) (L' := unaryRelLang)).onTheory T :=
      (LHom.onTheory_model _ _).2 N.is_model
    exact (LHom.onTheory_model _ _).1 (hN'equivP.theory_model_iff.2 hN_T_P)
  have hN_closed : ∀ {m : ℕ} (g : L.Functions m) (xs : Fin m → N),
      (∀ i, Structure.RelMap (L := L_P) (predSymb L) ![xs i]) →
      Structure.RelMap (L := L_P) (predSymb L) ![Structure.funMap (L := L) g xs] := by
    intro m g xs hxs
    have hex : ∀ i, ∃ a : M, f a = xs i := hxs
    refine ⟨Structure.funMap g (fun i => Classical.choose (hex i)), ?_⟩
    rw [f.map_fun]
    congr 1
    ext i
    exact Classical.choose_spec (hex i)
  have hN'_closed : ∀ {m : ℕ} (g : L.Functions m) (xs : Fin m → N'),
      (∀ i, Structure.RelMap (L := L_P) (predSymb L) ![xs i]) →
      Structure.RelMap (L := L_P) (predSymb L) ![Structure.funMap (L := L) g xs] := by
    intro m g
    have h1 : N' ⊨ closureSentence g :=
      (hN'equivP.realize_sentence (closureSentence g)).2
        ((realize_closureSentence g).2 (hN_closed g))
    exact (realize_closureSentence g).1 h1
  let M' : L.Substructure N' := subOfP hN'_closed
  let M_N : L.Substructure N := subOfP hN_closed
  have hMN_eq : M_N = f.toHom.range := by
    ext y
    rfl
  let fIso : M ≃[L] M_N := (hMN_eq ▸ f.equivRange)
  have _ : M' ⊨ T := by
    rw [Theory.model_iff]
    intro σ hσ
    have hMσ : M ⊨ σ := Theory.realize_sentence_of_mem T hσ
    have hMNσ : M_N ⊨ σ := (fIso.toElementaryEmbedding.map_sentence σ).1 hMσ
    have hdefEN : Subtype.val ∘ (default : Empty → M_N) = default := funext fun e => e.elim
    have hdef0N : Subtype.val ∘ (default : Fin 0 → M_N) = default := funext fun i => Fin.elim0 i
    have hNσ : N ⊨ relativizeP σ := by
      have h1 := (realize_relativizeP hN_closed σ default default).2 hMNσ
      rwa [hdefEN, hdef0N] at h1
    have hN'σ : N' ⊨ relativizeP σ := (hN'equivP.realize_sentence (relativizeP σ)).2 hNσ
    have hdefEN' : Subtype.val ∘ (default : Empty → M') = default := funext fun e => e.elim
    have hdef0N' : Subtype.val ∘ (default : Fin 0 → M') = default := funext fun i => Fin.elim0 i
    have hN'σ' : (relativizeP σ).Realize (Subtype.val ∘ (default : Empty → M'))
        (Subtype.val ∘ (default : Fin 0 → M')) := by
      rwa [hdefEN', hdef0N']
    exact (realize_relativizeP hN'_closed σ default default).1 hN'σ'
  have hM'card : #M' = κ := by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_le _).trans (le_of_eq hN'card)
    · have hD' : N' ⊨ L_Pa.distinctConstantsTheory (Set.univ : Set κ.out) :=
        hN'Θ.mono (Set.subset_union_right.trans Set.subset_union_left)
      have hP' : ∀ α : κ.out, (L_Pa.con α : N') ∈ M' := by
        intro α
        have hsat : N' ⊨ inP α :=
          Theory.realize_sentence_of_mem Θ (Set.subset_union_right ⟨α, rfl⟩)
        change Structure.RelMap (L := L_P) (predSymb L) ![(L_Pa.con α : N')]
        have hvec :
            (fun j : Fin 1 =>
              Term.realize (Sum.elim (default : Empty → N') (default : Fin 0 → N'))
                (![(L_Pa.con α).term] j)) = ![(L_Pa.con α : N')] := by
          ext j; rw [Subsingleton.elim j 0]
          simp only [Matrix.cons_val_zero, Constants.term, Term.realize_func]
          exact congr_arg (Structure.funMap (L_Pa.con α)) (funext fun k => Fin.elim0 k)
        change Structure.RelMap (L := L_ext) pRelExt _ at hsat
        rwa [hvec] at hsat
      let embκ : κ.out ↪ M' :=
        ⟨fun α => ⟨(L_Pa.con α : N'), hP' α⟩, fun α₁ α₂ hEq =>
          (Language.model_distinctConstantsTheory L_Pa Set.univ).1 hD'
            (Set.mem_univ α₁) (Set.mem_univ α₂) (congr_arg Subtype.val hEq)⟩
      rw [← Cardinal.mk_out κ]
      exact Cardinal.mk_le_of_injective embκ.injective
  have _ : Nonempty M' := by
    rw [← Cardinal.mk_ne_zero_iff, hM'card]
    exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hκ₀)
  have hx'_mem : ∀ i : Fin n, (L_P.con i : N') ∈ M' := by
    intro i
    let σi : L_Pa.Sentence :=
      BoundedFormula.rel (Sum.inl (predSymb L)) ![(L_P.con i).term]
    have hNσi : N ⊨ σi := ⟨x i, rfl⟩
    have hN'σi : N' ⊨ σi := (hN'equivN.realize_sentence σi).2 hNσi
    change Structure.RelMap (L := L_P) (predSymb L) ![(L_P.con i : N')]
    have hvec :
        (fun j : Fin 1 =>
          Term.realize (Sum.elim (default : Empty → N') (default : Fin 0 → N'))
            (![(L_P.con i).term] j)) = ![(L_P.con i : N')] := by
      ext j; rw [Subsingleton.elim j 0]
      simp only [Matrix.cons_val_zero, Constants.term, Term.realize_func]
      exact congr_arg (Structure.funMap (L_P.con i)) (funext fun k => Fin.elim0 k)
    change Structure.RelMap (L := L_Pa) (Sum.inl (predSymb L)) _ at hN'σi
    rwa [hvec] at hN'σi
  let x' : Fin n → M' := fun i => ⟨(L_P.con i : N'), hx'_mem i⟩
  have hN'_φ : φ.Realize (M'.subtype ∘ x') := by
    let φ_Pa : L_Pa.Sentence := Formula.equivSentence (LHom.sumInl.onFormula φ)
    have hN_φPa : N ⊨ φ_Pa := by
      apply (Formula.realize_equivSentence_symm_con (L := L_P) (M := N) φ_Pa).1
      simp only [φ_Pa, Equiv.symm_apply_apply]
      rw [LHom.realize_onFormula]
      exact hNreal
    have hN'_φPa : N' ⊨ φ_Pa := (hN'equivN.realize_sentence φ_Pa).2 hN_φPa
    have h1 := (Formula.realize_equivSentence_symm_con (L := L_P) (M := N') φ_Pa).2 hN'_φPa
    simp only [φ_Pa, Equiv.symm_apply_apply] at h1
    rw [LHom.realize_onFormula] at h1
    exact h1
  let M'mod : T.ModelType.{u, v, w} := Theory.ModelType.of T M'
  let N'mod : T.ModelType.{u, v, w} := Theory.ModelType.of T N'
  have hM'_φ : φ.Realize x' := hall_ec M'mod N'mod hM'card M'.subtype n φ hφ x' hN'_φ
  have hdef0M' : Subtype.val ∘ (default : Fin 0 → M') = default := funext fun i => Fin.elim0 i
  have hN'_rel : Formula.Realize (relativizeP φ) (Subtype.val ∘ x') := by
    have h1 := (realize_relativizeP hN'_closed φ x' default).2 hM'_φ
    rwa [hdef0M'] at h1
  let rel_Pa : L_Pa.Sentence := Formula.equivSentence (relativizeP φ)
  have hN'_relPa : N' ⊨ rel_Pa := by
    have h1 := (Formula.realize_equivSentence_symm_con (L := L_P) (M := N') rel_Pa).1
    simp only [rel_Pa, Equiv.symm_apply_apply] at h1
    exact h1 hN'_rel
  have hN_relPa : N ⊨ rel_Pa := (hN'equivN.realize_sentence rel_Pa).1 hN'_relPa
  have hN_rel : Formula.Realize (relativizeP φ) (f ∘ x) := by
    have h1 := (Formula.realize_equivSentence_symm_con (L := L_P) (M := N) rel_Pa).2 hN_relPa
    simp only [rel_Pa, Equiv.symm_apply_apply] at h1
    exact h1
  have hMN_φ : φ.Realize (fIso ∘ x) := by
    have hcomp : Subtype.val ∘ (fIso ∘ x) = f ∘ x := by
      ext i
      simp only [Function.comp_apply, fIso]
      cases hMN_eq
      rfl
    have hdef0MN : Subtype.val ∘ (default : Fin 0 → M_N) = default := funext fun i => Fin.elim0 i
    have hN_rel' : (relativizeP φ).Realize (Subtype.val ∘ (fIso ∘ x))
        (Subtype.val ∘ (default : Fin 0 → M_N)) := by
      rwa [hcomp, hdef0MN]
    exact (realize_relativizeP hN_closed φ (fIso ∘ x) default).1 hN_rel'
  exact (fIso.toElementaryEmbedding.map_formula φ x).1 hMN_φ

end TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof
