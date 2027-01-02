module

public import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Statement
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.FormulaComplexity
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.LosTarski

/-!
# Chang–Łoś–Suszko Preservation Theorem

Proves that a first-order theory is preserved under unions of chains if and only if it is
semantically equivalent to a universal-existential (`∀∃`) theory (Hodges 1993, Theorem 6.5.9),
together with the corollary that chain-closed theories are preserved under arbitrary directed
limits.
-/

set_option autoImplicit false

public section

namespace TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof

open FirstOrder FirstOrder.Language

universe u v

/-- Step A of Chang–Łoś–Suszko: any nonempty model of the `∀∃`-consequences of `T` embeds into a
model of `T` via an existentially reflecting embedding. -/
lemma exists_extension_models_univDiagram {L : Language.{u, v}} (T : L.Theory)
    (M : Type (max u v)) [L.Structure M] [Nonempty M]
    (hM : M ⊨ { φ : L.Sentence | IsUniversalExistential φ ∧ T ⊨ᵇ φ }) :
    ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
      (f : M ↪[L] N),
      ∀ (n : ℕ) (φ : L.Formula (Fin n)), φ.IsExistential →
        ∀ (x : Fin n → M), φ.Realize (f ∘ x) → φ.Realize x := by
  let T_AE : L.Theory := { φ : L.Sentence | IsUniversalExistential φ ∧ T ⊨ᵇ φ }
  let TM : L[[M]].Theory := (L.lhomWithConstants M).onTheory T ∪ univDiagram L M
  have hsat : TM.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro S hS
    classical
    let S_u : Finset L[[M]].Sentence := S.filter (fun σ => σ ∈ univDiagram L M)
    have hSu_sub : ∀ σ ∈ S_u, σ ∈ univDiagram L M := fun σ hσ => (Finset.mem_filter.1 hσ).2
    obtain ⟨θ, hθU, hθiff⟩ := exists_isUniversal_finset_inf S_u (fun σ hσ => (hSu_sub σ hσ).1)
    have hθM : M ⊨ θ := (hθiff M default default).2 (fun σ hσ => (hSu_sub σ hσ).2)
    obtain ⟨r, c, ψ, hc_inj, _, hψU, _, hψiff⟩ := sentence_to_fin_formula θ
    have hψM : ψ.Realize c := (hψiff M).1 hθM
    obtain ⟨η, hηE, hηiff⟩ := exists_isExistential_not_of_isUniversal (hψU hθU)
    by_contra hunsat
    have hT_η : T ⊨ᵇ (formulaToBounded η).alls := by
      rw [Theory.models_sentence_iff]
      intro N
      rw [realize_formulaToBounded_alls]
      intro d
      change η.Realize d default
      rw [hηiff N d default]
      intro hψd
      obtain ⟨g, hg⟩ := exists_fun_comp_eq hc_inj d
      let _ : L[[M]].Structure N := withConstantsStructureOfFun L g
      have _ : (L.lhomWithConstants M).IsExpansionOn N :=
        isExpansionOn_withConstantsStructureOfFun L g
      have hN_S : N ⊨ (S : L[[M]].Theory) := by
        rw [Theory.model_iff]
        intro σ hσ
        rcases hS hσ with hTσ | hUσ
        · obtain ⟨τ, hτ, rfl⟩ := hTσ
          rw [LHom.realize_onSentence]
          exact Theory.realize_sentence_of_mem T hτ
        · have hθN : N ⊨ θ := by
            rw [hψiff N]
            have hfun : (fun i => (L.con (c i) : N)) = d := hg
            rw [hfun]
            exact hψd
          exact (hθiff N default default).1 hθN σ (Finset.mem_filter.2 ⟨hσ, hUσ⟩)
      exact hunsat (Theory.Model.isSatisfiable N)
    have hmem : (formulaToBounded η).alls ∈ T_AE :=
      ⟨isUniversalExistential_alls (isUniversalExistential_of_isExistential
        (isExistential_formulaToBounded hηE)), hT_η⟩
    have hM_all := Theory.realize_sentence_of_mem T_AE hmem (M := M)
    rw [realize_formulaToBounded_alls] at hM_all
    exact (hηiff M c default).1 (hM_all c) hψM
  let N0 := hsat.some
  let _ : L.Structure N0 := (L.lhomWithConstants M).reduct N0
  have _ : (L.lhomWithConstants M).IsExpansionOn N0 := LHom.isExpansionOn_reduct _ _
  have _ : N0 ⊨ (L.lhomWithConstants M).onTheory T :=
    N0.is_model.mono Set.subset_union_left
  have _ : N0 ⊨ univDiagram L M :=
    N0.is_model.mono Set.subset_union_right
  have _ : N0 ⊨ qfDiagram L M :=
    (inferInstance : N0 ⊨ univDiagram L M).mono (qfDiagram_subset_univDiagram L M)
  have hN0_T : N0 ⊨ T :=
    (LHom.onTheory_model (L.lhomWithConstants M) T).1 inferInstance
  let f : M ↪[L] N0 := embeddingOfModelsQfDiagram L M N0
  refine ⟨N0, inferInstance, inferInstance, hN0_T, f, ?_⟩
  intro n φ hφE x hNφ
  by_contra hMφ
  obtain ⟨ψ, hψU, hψiff⟩ := exists_isUniversal_not_of_isExistential hφE
  let ψM : L.Formula M := Formula.relabel x ψ
  have hψMU : ψM.IsUniversal := isUniversal_relabel hψU (Sum.inl ∘ x)
  let σ : L[[M]].Sentence := Formula.equivSentence ψM
  have hσU : σ.IsUniversal := by
    have hcv : ∀ {k : ℕ} {θ : L.BoundedFormula (M ⊕ Empty) k},
        θ.IsUniversal → (BoundedFormula.constantsVarsEquiv.symm θ).IsUniversal := by
      intro k θ hθ
      induction hθ with
      | of_isQF hqf => exact (isQF_constantsVarsEquiv_symm hqf).isUniversal
      | all _ ih => exact ih.all
    change (BoundedFormula.constantsVarsEquiv.symm
      ((BoundedFormula.relabelEquiv (Equiv.sumEmpty M Empty)).symm ψM)).IsUniversal
    have h1 : ((BoundedFormula.relabelEquiv (Equiv.sumEmpty M Empty)).symm ψM).IsUniversal := by
      have : (BoundedFormula.relabelEquiv (Equiv.sumEmpty M Empty)).symm ψM =
          BoundedFormula.relabelEquiv (Equiv.sumEmpty M Empty).symm ψM := rfl
      rw [this]
      exact isUniversal_relabelEquiv _ hψMU
    exact hcv h1
  have hσM : M ⊨ σ := by
    rw [Formula.realize_equivSentence]
    change ψM.Realize id
    rw [Formula.realize_relabel]
    exact (hψiff M x default).2 hMφ
  have hσN := Theory.realize_sentence_of_mem (univDiagram L M) ⟨hσU, hσM⟩ (M := N0)
  rw [Formula.realize_equivSentence] at hσN
  rw [Formula.realize_relabel] at hσN
  exact (hψiff N0 (f ∘ x) default).1 hσN hNφ

/-- Bundled stage of the Chang–Łoś–Suszko interleaving chain `M_k ↪ N_k ↪ M_{k+1}`. -/
private structure SandwichStage (L : Language.{u, v}) (T : L.Theory) where
  M : Type (max u v)
  N : Type (max u v)
  [instM : L.Structure M]
  [instN : L.Structure N]
  [nonemptyM : Nonempty M]
  [nonemptyN : Nonempty N]
  [modMAE : M ⊨ { φ : L.Sentence | IsUniversalExistential φ ∧ T ⊨ᵇ φ }]
  [modNT : N ⊨ T]
  incl : M ↪[L] N
  hrefl : ∀ (n : ℕ) (φ : L.Formula (Fin n)), φ.IsExistential →
    ∀ (x : Fin n → M), φ.Realize (incl ∘ x) → φ.Realize x

attribute [instance] SandwichStage.instM SandwichStage.instN
  SandwichStage.nonemptyM SandwichStage.nonemptyN
  SandwichStage.modMAE SandwichStage.modNT

private structure SandwichTransition {L : Language.{u, v}} {T : L.Theory}
    (s₁ s₂ : SandwichStage L T) where
  j : s₁.N ↪[L] s₂.M
  e : s₁.M ↪ₑ[L] s₂.M
  comm : ∀ x : s₁.M, j (s₁.incl x) = e x

private noncomputable def nextSandwichStage {L : Language.{u, v}} {T : L.Theory}
    (s : SandwichStage L T) :
    Σ s' : SandwichStage L T, SandwichTransition s s' := by
  have hex := exists_elementary_extension_of_existential_embedding s.incl s.hrefl
  let M' := Classical.choose hex
  have h1 := Classical.choose_spec hex
  let instM' : L.Structure M' := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let neM' : Nonempty M' := Classical.choose h2
  have h3 := Classical.choose_spec h2
  let j : s.N ↪[L] M' := Classical.choose h3
  have h4 := Classical.choose_spec h3
  let e : s.M ↪ₑ[L] M' := Classical.choose h4
  have comm : ∀ x : s.M, j (s.incl x) = e x := Classical.choose_spec h4
  have hM'AE : M' ⊨ { φ : L.Sentence | IsUniversalExistential φ ∧ T ⊨ᵇ φ } :=
    (e.theory_model_iff _).1 s.modMAE
  have hstepA := exists_extension_models_univDiagram T M' hM'AE
  let N' := Classical.choose hstepA
  have ha1 := Classical.choose_spec hstepA
  let instN' : L.Structure N' := Classical.choose ha1
  have ha2 := Classical.choose_spec ha1
  let neN' : Nonempty N' := Classical.choose ha2
  have ha3 := Classical.choose_spec ha2
  let modN' : N' ⊨ T := Classical.choose ha3
  have ha4 := Classical.choose_spec ha3
  let incl' : M' ↪[L] N' := Classical.choose ha4
  have hrefl' := Classical.choose_spec ha4
  exact ⟨⟨M', N', incl', hrefl'⟩, ⟨j, e, comm⟩⟩

private noncomputable def sandwichStage {L : Language.{u, v}} {T : L.Theory}
    (s₀ : SandwichStage L T) : ℕ → SandwichStage L T
  | 0 => s₀
  | k + 1 => (nextSandwichStage (sandwichStage s₀ k)).1

/-- **Chang–Łoś–Suszko Preservation Theorem** (Hodges 1993, Theorem 6.5.9). -/
theorem chang_los_suszko_proof (L : Language.{u, v}) (T : L.Theory) :
    PreservedUnderChains T ↔
      ∃ T' : L.Theory, TheoryIsUniversalExistential T' ∧ TheoryEquivalent T T' := by
  constructor
  · intro hChain
    let T_AE : L.Theory := { φ : L.Sentence | IsUniversalExistential φ ∧ T ⊨ᵇ φ }
    have hTAE : TheoryIsUniversalExistential T_AE := fun _ h => h.1
    refine ⟨T_AE, hTAE, fun M₀ _ _ => ⟨?_, ?_⟩⟩
    · intro hM₀
      rw [Theory.model_iff]
      intro φ hφ
      exact hφ.2.realize_sentence M₀
    · intro hM₀AE
      -- Build base stage from M₀
      have hbase := exists_extension_models_univDiagram T M₀ hM₀AE
      let N₀ := Classical.choose hbase
      have hb1 := Classical.choose_spec hbase
      let _ : L.Structure N₀ := Classical.choose hb1
      have hb2 := Classical.choose_spec hb1
      let _ : Nonempty N₀ := Classical.choose hb2
      have hb3 := Classical.choose_spec hb2
      let _ : N₀ ⊨ T := Classical.choose hb3
      have hb4 := Classical.choose_spec hb3
      let incl₀ : M₀ ↪[L] N₀ := Classical.choose hb4
      have hrefl₀ := Classical.choose_spec hb4
      let s₀ : SandwichStage L T := ⟨M₀, N₀, incl₀, hrefl₀⟩
      let stage : ℕ → SandwichStage L T := sandwichStage s₀
      let trans (k : ℕ) : SandwichTransition (stage k) (stage (k + 1)) :=
        (nextSandwichStage (stage k)).2
      -- Even chain on `M_k` and odd chain on `N_k`
      let GM : ℕ → Type (max u v) := fun k => (stage k).M
      let GN : ℕ → Type (max u v) := fun k => (stage k).N
      let stepM : ∀ k, GM k ↪[L] GM (k + 1) := fun k => (trans k).e.toEmbedding
      let stepN : ∀ k, GN k ↪[L] GN (k + 1) := fun k => (stage (k + 1)).incl.comp (trans k).j
      let fM : ∀ i j, i ≤ j → GM i ↪[L] GM j := FirstOrder.Language.DirectedSystem.natLERec stepM
      let fN : ∀ i j, i ≤ j → GN i ↪[L] GN j := FirstOrder.Language.DirectedSystem.natLERec stepN
      have hfM_succ : ∀ k (x : GM k), fM k (k + 1) (Nat.le_succ k) x = stepM k x := by
        intro k x
        simp [fM, FirstOrder.Language.DirectedSystem.coe_natLERec, Nat.leRecOn_succ,
          Nat.leRecOn_self]
      have hfN_succ : ∀ k (y : GN k), fN k (k + 1) (Nat.le_succ k) y = stepN k y := by
        intro k y
        simp [fN, FirstOrder.Language.DirectedSystem.coe_natLERec, Nat.leRecOn_succ,
          Nat.leRecOn_self]
      -- Step commutativity: `incl_{k+1} ∘ e_k = stepN_k ∘ incl_k`
      have hcomm_MN : ∀ k (x : GM k), (stage (k + 1)).incl (stepM k x) = stepN k ((stage k).incl x) := by
        intro k x
        simp only [stepM, stepN, Embedding.comp_apply, ElementaryEmbedding.coe_toEmbedding]
        rw [(trans k).comm x]
      -- Step commutativity: `j_{k+1} ∘ stepN_k = stepM_{k+1} ∘ j_k`
      have hcomm_NM : ∀ k (y : GN k), (trans (k + 1)).j (stepN k y) = stepM (k + 1) ((trans k).j y) := by
        intro k y
        simp only [stepM, stepN, Embedding.comp_apply, ElementaryEmbedding.coe_toEmbedding]
        exact (trans (k + 1)).comm ((trans k).j y)
      -- Lift `incl_k` to `Φ : DirectLimit GM fM ↪[L] DirectLimit GN fN`
      have hΦ_compat : ∀ i j (hij : i ≤ j) (x : GM i),
          DirectLimit.of L ℕ GN fN j ((stage j).incl (fM i j hij x)) =
            DirectLimit.of L ℕ GN fN i ((stage i).incl x) := by
        intro i j hij
        induction j, hij using Nat.le_induction with
        | base =>
          intro x
          have hself : fM i i le_rfl x = x :=
            DirectedSystem.map_self (f := fun a b h => (fM a b h : GM a → GM b)) x
          rw [hself]
        | succ k hik ih =>
          intro x
          have hstep : fM i (k + 1) (Nat.le_succ_of_le hik) x =
              stepM k (fM i k hik x) := by
            have := DirectedSystem.map_map (f := fun a b h => (fM a b h : GM a → GM b))
              hik (Nat.le_succ k) x
            rw [← this]
            exact hfM_succ k _
          rw [hstep, hcomm_MN k]
          have hof : DirectLimit.of L ℕ GN fN (k + 1) (stepN k ((stage k).incl (fM i k hik x))) =
              DirectLimit.of L ℕ GN fN k ((stage k).incl (fM i k hik x)) := by
            rw [← hfN_succ k]
            exact DirectLimit.of_f
          rw [hof]
          exact ih x
      let Φ : Language.DirectLimit GM fM ↪[L] Language.DirectLimit GN fN :=
        Language.DirectLimit.lift L ℕ GM fM
          (fun k => (DirectLimit.of L ℕ GN fN k).comp (stage k).incl)
          (fun i j hij x => hΦ_compat i j hij x)
      -- Lift `j_k` to `Ψ : DirectLimit GN fN ↪[L] DirectLimit GM fM`
      have hΨ_compat : ∀ i j (hij : i ≤ j) (y : GN i),
          DirectLimit.of L ℕ GM fM (j + 1) ((trans j).j (fN i j hij y)) =
            DirectLimit.of L ℕ GM fM (i + 1) ((trans i).j y) := by
        intro i j hij
        induction j, hij using Nat.le_induction with
        | base =>
          intro y
          have hself : fN i i le_rfl y = y :=
            DirectedSystem.map_self (f := fun a b h => (fN a b h : GN a → GN b)) y
          rw [hself]
        | succ k hik ih =>
          intro y
          have hstep : fN i (k + 1) (Nat.le_succ_of_le hik) y =
              stepN k (fN i k hik y) := by
            have := DirectedSystem.map_map (f := fun a b h => (fN a b h : GN a → GN b))
              hik (Nat.le_succ k) y
            rw [← this]
            exact hfN_succ k _
          rw [hstep, hcomm_NM k]
          have hof : DirectLimit.of L ℕ GM fM (k + 2) (stepM (k + 1) ((trans k).j (fN i k hik y))) =
              DirectLimit.of L ℕ GM fM (k + 1) ((trans k).j (fN i k hik y)) := by
            rw [← hfM_succ (k + 1)]
            exact DirectLimit.of_f
          rw [hof]
          exact ih y
      let Ψ : Language.DirectLimit GN fN ↪[L] Language.DirectLimit GM fM :=
        Language.DirectLimit.lift L ℕ GN fN
          (fun k => (DirectLimit.of L ℕ GM fM (k + 1)).comp (trans k).j)
          (fun i j hij y => hΨ_compat i j hij y)
      -- Show `Φ` is surjective (with right inverse `Ψ`)
      have hΦ_surj : Function.Surjective Φ := by
        intro z
        refine DirectLimit.inductionOn z fun k y => ?_
        refine ⟨Ψ (DirectLimit.of L ℕ GN fN k y), ?_⟩
        have hΨy : Ψ (DirectLimit.of L ℕ GN fN k y) =
            DirectLimit.of L ℕ GM fM (k + 1) ((trans k).j y) :=
          Language.DirectLimit.lift_quotient_mk'_sigma_mk' _ _ y
        rw [hΨy]
        have hΦx : Φ (DirectLimit.of L ℕ GM fM (k + 1) ((trans k).j y)) =
            DirectLimit.of L ℕ GN fN (k + 1) ((stage (k + 1)).incl ((trans k).j y)) :=
          Language.DirectLimit.lift_of (ι := ℕ) (G := GM) (f := fM) _ _ ((trans k).j y)
        rw [hΦx]
        have hstep : (stage (k + 1)).incl ((trans k).j y) = fN k (k + 1) (Nat.le_succ k) y :=
          (hfN_succ k y).symm
        rw [hstep]
        exact DirectLimit.of_f
      let eLim : Language.DirectLimit GM fM ≃[L] Language.DirectLimit GN fN :=
        ⟨Equiv.ofBijective Φ ⟨Φ.injective, hΦ_surj⟩, Φ.map_fun', Φ.map_rel'⟩
      -- `DirectLimit GN fN ⊨ T` by `hChain`
      have hUN_T : Language.DirectLimit GN fN ⊨ T := hChain GN fN
      have hUM_T : Language.DirectLimit GM fM ⊨ T :=
        (eLim.symm.toElementaryEmbedding.theory_model_iff T).1 hUN_T
      -- All `fM i j hij` are elementary, so `DirectLimit.of 0 : M₀ ↪ₑ DirectLimit GM fM`
      have hfM_elem : ∀ i j (hij : i ≤ j) (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → GM i),
          φ.Realize (fM i j hij ∘ x) ↔ φ.Realize x := by
        intro i j hij
        induction j, hij using Nat.le_induction with
        | base =>
          intro n φ x
          have hself : fM i i le_rfl ∘ x = x := by
            ext t
            exact DirectedSystem.map_self (f := fun a b h => (fM a b h : GM a → GM b)) (x t)
          rw [hself]
        | succ k hik ih =>
          intro n φ x
          have hcomp : fM i (k + 1) (Nat.le_succ_of_le hik) ∘ x =
              (trans k).e ∘ (fM i k hik ∘ x) := by
            ext t
            have h1 := DirectedSystem.map_map (f := fun a b h => (fM a b h : GM a → GM b))
              hik (Nat.le_succ k) (x t)
            exact h1.symm.trans (hfM_succ k _)
          rw [hcomp, (trans k).e.map_formula, ih]
      let e₀ : M₀ ↪ₑ[L] Language.DirectLimit GM fM :=
        directLimit_of_elementaryEmbedding fM hfM_elem 0
      exact (e₀.theory_model_iff T).2 hUM_T
  · rintro ⟨T', hTAE, hEq⟩ G _ _ _ f _
    have _ : ∀ i, G i ⊨ T' := fun i => (theoryEquivalent_models_all_univ hEq (G i)).1 inferInstance
    have hLimT' : Language.DirectLimit G f ⊨ T' :=
      models_directLimit_of_isUniversalExistential hTAE f
    have _ : Nonempty (Language.DirectLimit G f) :=
      ⟨DirectLimit.of L ℕ G f 0 (Classical.arbitrary (G 0))⟩
    exact (theoryEquivalent_models_all_univ hEq (Language.DirectLimit G f)).2 hLimT'

/-- Corollary of Chang–Łoś–Suszko: any theory preserved under `ω`-chains is preserved under
arbitrary nonempty directed limits of nonempty models in any universe. -/
lemma models_directLimit_of_preservedUnderChains {L : Language.{u, v}} {T : L.Theory}
    (hChain : PreservedUnderChains T)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)] [∀ i, G i ⊨ T]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h] :
    Language.DirectLimit G f ⊨ T := by
  obtain ⟨T', hTAE, hEq⟩ := (chang_los_suszko_proof L T).1 hChain
  have _ : ∀ i, G i ⊨ T' := fun i => (theoryEquivalent_models_all_univ hEq (G i)).1 inferInstance
  have hLimT' : Language.DirectLimit G f ⊨ T' :=
    models_directLimit_of_isUniversalExistential hTAE f
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have _ : Nonempty (Language.DirectLimit G f) :=
    ⟨DirectLimit.of L ι G f i₀ (Classical.arbitrary (G i₀))⟩
  exact (theoryEquivalent_models_all_univ hEq (Language.DirectLimit G f)).2 hLimT'

end TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof
