module

public import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Statement
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.FormulaComplexity
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.ModelCompleteness
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.QuantifierElimination
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.PartialEquiv
import Mathlib.ModelTheory.Skolem

/-!
# Quantifier Elimination and Model-Completeness for `DLO`

Application of Lindström's model-completeness test and the substructure-completeness criterion
for quantifier elimination to `Language.order.dlo`, the first-order theory of dense linear orders
without endpoints (Langford 1926; Hodges 1993, Theorems 8.3.4 and 8.4.1).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof

open FirstOrder FirstOrder.Language Cardinal

universe u v w

private lemma isUniversal_imp_isUniversalExistential {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → IsUniversalExistential φ
  | _, .falsum, _ => BoundedFormula.IsQF.falsum.isExistential
  | _, .equal _ _, _ => (BoundedFormula.IsQF.of_isAtomic (.equal _ _)).isExistential
  | _, .rel _ _, _ => (BoundedFormula.IsQF.of_isAtomic (.rel _ _)).isExistential
  | _, .imp _ _, .of_isQF h => h.isExistential
  | _, .all φ, .all h => isUniversal_imp_isUniversalExistential (φ := φ) h

/-- `Language.order.dlo` is preserved under unions of countable chains of embeddings. -/
theorem dlo_preservedUnderChains : PreservedUnderChains Language.order.dlo := by
  intro G _ _ _ f _
  let DL := Language.DirectLimit G f
  have hlin : DL ⊨ Language.order.linearOrderTheory := by
    have hUE : TheoryIsUniversalExistential Language.order.linearOrderTheory := fun φ hφ =>
      isUniversal_imp_isUniversalExistential
        (Theory.IsUniversal.isUniversal_of_mem hφ)
    have _ : ∀ i, G i ⊨ Language.order.linearOrderTheory := fun i => inferInstance
    exact models_directLimit_of_isUniversalExistential hUE f
  let _ : Preorder DL := Language.order.preorderOfModels DL
  have hof_le : ∀ (i : ℕ) (x y : G i),
      Language.DirectLimit.of Language.order ℕ G f i x ≤
        Language.DirectLimit.of Language.order ℕ G f i y ↔
        Structure.RelMap (L := Language.order) IsOrdered.leSymb ![x, y] := by
    intro i x y
    change Structure.RelMap (L := Language.order) IsOrdered.leSymb
      ![Language.DirectLimit.of Language.order ℕ G f i x,
        Language.DirectLimit.of Language.order ℕ G f i y] ↔ _
    have hmap := (Language.DirectLimit.of Language.order ℕ G f i).map_rel
      (IsOrdered.leSymb : Language.order.Relations 2) ![x, y]
    have hcomp : Language.DirectLimit.of Language.order ℕ G f i ∘ ![x, y] =
        ![Language.DirectLimit.of Language.order ℕ G f i x,
          Language.DirectLimit.of Language.order ℕ G f i y] := by
      ext k
      match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    rwa [hcomp] at hmap
  have hNoTop : DL ⊨ Language.order.noTopOrderSentence := by
    rw [Language.realize_noTopOrder_iff]
    refine ⟨fun a => ?_⟩
    obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of a
    let _ : LE (G i) := Language.order.leOfStructure (G i)
    have _ : NoTopOrder (G i) := Language.order.noTopOrder_of_dlo (G i)
    obtain ⟨y, hy⟩ := exists_not_le x
    refine ⟨Language.DirectLimit.of Language.order ℕ G f i y, ?_⟩
    rw [hof_le i y x]
    exact hy
  have hNoBot : DL ⊨ Language.order.noBotOrderSentence := by
    rw [Language.realize_noBotOrder_iff]
    refine ⟨fun a => ?_⟩
    obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of a
    let _ : LE (G i) := Language.order.leOfStructure (G i)
    have _ : NoBotOrder (G i) := Language.order.noBotOrder_of_dlo (G i)
    obtain ⟨y, hy⟩ := exists_not_ge x
    refine ⟨Language.DirectLimit.of Language.order ℕ G f i y, ?_⟩
    rw [hof_le i x y]
    exact hy
  have hDense : DL ⊨ Language.order.denselyOrderedSentence := by
    rw [Language.realize_denselyOrdered_iff]
    refine ⟨fun a b hab => ?_⟩
    obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of a
    obtain ⟨j, y, rfl⟩ := Language.DirectLimit.exists_of b
    let k : ℕ := max i j
    let x' : G k := f i k (le_max_left i j) x
    let y' : G k := f j k (le_max_right i j) y
    have hx' : Language.DirectLimit.of Language.order ℕ G f k x' =
        Language.DirectLimit.of Language.order ℕ G f i x :=
      Language.DirectLimit.of_f (G := G) (f := f) (i := i) (j := k) (hij := le_max_left i j) (x := x)
    have hy' : Language.DirectLimit.of Language.order ℕ G f k y' =
        Language.DirectLimit.of Language.order ℕ G f j y :=
      Language.DirectLimit.of_f (G := G) (f := f) (i := j) (j := k) (hij := le_max_right i j) (x := y)
    rw [← hx', ← hy'] at hab ⊢
    let _ : Preorder (G k) := Language.order.preorderOfModels (G k)
    have _ : DenselyOrdered (G k) := Language.order.denselyOrdered_of_dlo (G k)
    have hlt : x' < y' := by
      rw [lt_iff_le_not_ge] at hab ⊢
      exact ⟨(hof_le k x' y').1 hab.1, fun h => hab.2 ((hof_le k y' x').2 h)⟩
    obtain ⟨z, hxz, hzy⟩ := exists_between hlt
    refine ⟨Language.DirectLimit.of Language.order ℕ G f k z, ?_, ?_⟩
    · rw [lt_iff_le_not_ge] at hxz ⊢
      exact ⟨(hof_le k x' z).2 hxz.1, fun h => hxz.2 ((hof_le k z x').1 h)⟩
    · rw [lt_iff_le_not_ge] at hzy ⊢
      exact ⟨(hof_le k z y').2 hzy.1, fun h => hzy.2 ((hof_le k y' z).1 h)⟩
  rw [Language.dlo]
  refine hlin.union ?_
  rw [Theory.model_insert_iff, Theory.model_insert_iff, Theory.model_singleton_iff]
  exact ⟨hNoTop, hNoBot, hDense⟩

/-- `Language.order.dlo` is model-complete, by Lindström's model-completeness test at `ℵ₀`. -/
theorem dlo_isModelComplete : IsModelComplete Language.order.dlo := by
  have hSat : Language.order.dlo.IsSatisfiable := by
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    have _ : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
    exact ⟨Theory.ModelType.of Language.order.dlo ℚ⟩
  exact (lindstrom_model_completeness_test_proof Language.order Language.order.dlo ℵ₀
    dlo_preservedUnderChains hSat (fun _ => inferInstance) le_rfl
    (by simp [Language.order.card_eq_one, Cardinal.one_le_aleph0])
    Language.aleph0_categorical_dlo.{0}).1

/-- `Language.order.dlo` is substructure-complete, proved via downward Löwenheim–Skolem and
Cantor's back-and-forth construction (`equiv_between_cg`). -/
theorem dlo_isSubstructureComplete : IsSubstructureComplete Language.order.dlo := by
  intro M A
  classical
  let L := Language.order
  let T_A : L[[A]].Theory := (L.lhomWithConstants A).onTheory L.dlo ∪ qfDiagram L A
  let _ : L[[A]].Structure M := withConstantsStructureOfFun L A.subtype
  have _ : (L.lhomWithConstants A).IsExpansionOn M :=
    isExpansionOn_withConstantsStructureOfFun L A.subtype
  have hM_TA : M ⊨ T_A :=
    ((LHom.onTheory_model _ _).2 M.is_model).union (models_qfDiagram_of_embedding A.subtype)
  have hSat : T_A.IsSatisfiable := ⟨Theory.ModelType.of T_A M⟩
  have hEquiv : ∀ (N : T_A.ModelType.{0, 0, 0}) (σ : L[[A]].Sentence), N ⊨ σ ↔ M ⊨ σ := by
    intro N σ
    let _ : L.Structure N := (L.lhomWithConstants A).reduct N
    have _ : (L.lhomWithConstants A).IsExpansionOn N := LHom.isExpansionOn_reduct _ N
    have _ : N ⊨ L.dlo := (LHom.onTheory_model _ _).1 (N.is_model.mono Set.subset_union_left)
    have _ : N ⊨ qfDiagram L A := N.is_model.mono Set.subset_union_right
    let eM : A ↪[L] M := A.subtype
    let eN : A ↪[L] N := embeddingOfModelsQfDiagram L A N
    obtain ⟨r, c, ψ, hc_inj, _, _, _, hψ_real⟩ := sentence_to_fin_formula σ
    rw [hψ_real N, hψ_real M]
    have hMcon : (fun i : Fin r => (L.con (c i) : M)) = eM ∘ c := rfl
    have hNcon : (fun i : Fin r => (L.con (c i) : N)) = eN ∘ c := rfl
    rw [hMcon, hNcon]
    have hLcard : Cardinal.lift.{0} L.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) := by
      simp [L, Language.order.card_eq_one, Cardinal.one_le_aleph0]
    have hsM_card : Cardinal.lift.{0} #(Set.range (eM ∘ c)) ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) := by
      simp only [Cardinal.lift_id]
      exact (Cardinal.mk_range_le.trans (by simp [Cardinal.natCast_le_aleph0]))
    have hsN_card : Cardinal.lift.{0} #(Set.range (eN ∘ c)) ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) := by
      simp only [Cardinal.lift_id]
      exact (Cardinal.mk_range_le.trans (by simp [Cardinal.natCast_le_aleph0]))
    have hM_inf : Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #M := by
      simp only [Cardinal.lift_id]
      exact Cardinal.aleph0_le_mk M
    have hN_inf : Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #N := by
      simp only [Cardinal.lift_id]
      exact Cardinal.aleph0_le_mk N
    obtain ⟨M₀, hM₀_sub, hM₀_card⟩ :=
      exists_elementarySubstructure_card_eq (L := L) (Set.range (eM ∘ c)) ℵ₀ le_rfl hsM_card hLcard hM_inf
    obtain ⟨N₀, hN₀_sub, hN₀_card⟩ :=
      exists_elementarySubstructure_card_eq (L := L) (Set.range (eN ∘ c)) ℵ₀ le_rfl hsN_card hLcard hN_inf
    simp only [Cardinal.lift_id] at hM₀_card hN₀_card
    have _ : Countable M₀ := Cardinal.mk_le_aleph0_iff.1 (le_of_eq hM₀_card)
    have _ : Countable N₀ := Cardinal.mk_le_aleph0_iff.1 (le_of_eq hN₀_card)
    have _ : Nonempty M₀ := by
      rw [← Cardinal.mk_ne_zero_iff, hM₀_card]
      exact Cardinal.aleph0_ne_zero
    have _ : Nonempty N₀ := by
      rw [← Cardinal.mk_ne_zero_iff, hN₀_card]
      exact Cardinal.aleph0_ne_zero
    have _ : M₀ ⊨ L.dlo := (M₀.subtype.theory_model_iff L.dlo).2 M.is_model
    have _ : N₀ ⊨ L.dlo := (N₀.subtype.theory_model_iff L.dlo).2 inferInstance
    let aM₀ : Fin r → M₀ := fun i => ⟨eM (c i), hM₀_sub ⟨i, rfl⟩⟩
    let aN₀ : Fin r → N₀ := fun i => ⟨eN (c i), hN₀_sub ⟨i, rfl⟩⟩
    have haM₀_inj : Function.Injective aM₀ := fun i j hij =>
      hc_inj (eM.injective (congr_arg (Subtype.val : M₀ → M) hij))
    have haN₀_inj : Function.Injective aN₀ := fun i j hij =>
      hc_inj (eN.injective (congr_arg (Subtype.val : N₀ → N) hij))
    let SM : L.Substructure M₀ := Substructure.closure L (Set.range aM₀)
    let SN : L.Substructure N₀ := Substructure.closure L (Set.range aN₀)
    have hSM_coe : (SM : Set M₀) = Set.range aM₀ :=
      LowerAdjoint.closure_eq_self_of_mem_closed _
        (Substructure.mem_closed_of_isRelational L (Set.range aM₀))
    have hSN_coe : (SN : Set N₀) = Set.range aN₀ :=
      LowerAdjoint.closure_eq_self_of_mem_closed _
        (Substructure.mem_closed_of_isRelational L (Set.range aN₀))
    have hSM_mem : ∀ x : M₀, x ∈ SM ↔ x ∈ Set.range aM₀ := fun x => Set.ext_iff.1 hSM_coe x
    have hSN_mem : ∀ x : N₀, x ∈ SN ↔ x ∈ Set.range aN₀ := fun x => Set.ext_iff.1 hSN_coe x
    have hSM_fg : SM.FG := by
      refine ⟨Finset.univ.image aM₀, ?_⟩
      simp [SM]
    let eFinSM : Fin r ≃ SM :=
      { toFun := fun i => ⟨aM₀ i, (hSM_mem (aM₀ i)).2 ⟨i, rfl⟩⟩
        invFun := fun x => Classical.choose ((hSM_mem x.1).1 x.2)
        left_inv := fun i => haM₀_inj (Classical.choose_spec ((hSM_mem (aM₀ i)).1 ((hSM_mem (aM₀ i)).2 ⟨i, rfl⟩)))
        right_inv := fun x => Subtype.ext (Classical.choose_spec ((hSM_mem x.1).1 x.2)) }
    let eFinSN : Fin r ≃ SN :=
      { toFun := fun i => ⟨aN₀ i, (hSN_mem (aN₀ i)).2 ⟨i, rfl⟩⟩
        invFun := fun x => Classical.choose ((hSN_mem x.1).1 x.2)
        left_inv := fun i => haN₀_inj (Classical.choose_spec ((hSN_mem (aN₀ i)).1 ((hSN_mem (aN₀ i)).2 ⟨i, rfl⟩)))
        right_inv := fun x => Subtype.ext (Classical.choose_spec ((hSN_mem x.1).1 x.2)) }
    let gEquiv : SM ≃[L] SN :=
      { toEquiv := eFinSM.symm.trans eFinSN
        map_fun' := fun {k} fn => isEmptyElim fn
        map_rel' := fun {k} rel xs => by
          cases rel
          have hrel_step : ∀ (x y : SM),
              Structure.RelMap (L := L) (IsOrdered.leSymb : L.Relations 2)
                ![((eFinSM.symm.trans eFinSN) x : N₀), ((eFinSM.symm.trans eFinSN) y : N₀)] ↔
              Structure.RelMap (L := L) (IsOrdered.leSymb : L.Relations 2)
                ![(x : M₀), (y : M₀)] := by
            intro x y
            set ix := eFinSM.symm x
            set iy := eFinSM.symm y
            have hx : (x : M₀) = aM₀ ix :=
              (congr_arg (Subtype.val : SM → M₀) (eFinSM.apply_symm_apply x)).symm
            have hy : (y : M₀) = aM₀ iy :=
              (congr_arg (Subtype.val : SM → M₀) (eFinSM.apply_symm_apply y)).symm
            have hgx : ((eFinSM.symm.trans eFinSN) x : N₀) = aN₀ ix := rfl
            have hgy : ((eFinSM.symm.trans eFinSN) y : N₀) = aN₀ iy := rfl
            rw [hx, hy, hgx, hgy]
            have hN0 := N₀.subtype.toEmbedding.map_rel (IsOrdered.leSymb : L.Relations 2) ![aN₀ ix, aN₀ iy]
            have hM0 := M₀.subtype.toEmbedding.map_rel (IsOrdered.leSymb : L.Relations 2) ![aM₀ ix, aM₀ iy]
            have hN1 := eN.map_rel (IsOrdered.leSymb : L.Relations 2) ![c ix, c iy]
            have hM1 := eM.map_rel (IsOrdered.leSymb : L.Relations 2) ![c ix, c iy]
            have hcompN : (N₀.subtype.toEmbedding ∘ ![aN₀ ix, aN₀ iy]) = (eN ∘ ![c ix, c iy]) := by
              ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            have hcompM : (M₀.subtype.toEmbedding ∘ ![aM₀ ix, aM₀ iy]) = (eM ∘ ![c ix, c iy]) := by
              ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            rw [hcompN] at hN0
            rw [hcompM] at hM0
            exact ((hN0.symm.trans hN1).trans hM1.symm).trans hM0
          have hvec1 : (fun i : Fin 2 => (((eFinSM.symm.trans eFinSN) (xs i)) : N₀)) =
              ![((eFinSM.symm.trans eFinSN) (xs 0) : N₀), ((eFinSM.symm.trans eFinSN) (xs 1) : N₀)] := by
            ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          have hvec2 : (fun i : Fin 2 => ((xs i) : M₀)) = ![(xs 0 : M₀), (xs 1 : M₀)] := by
            ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          change Structure.RelMap (L := L) (IsOrdered.leSymb : L.Relations 2)
              (fun i => (((eFinSM.symm.trans eFinSN) (xs i)) : N₀)) ↔
            Structure.RelMap (L := L) (IsOrdered.leSymb : L.Relations 2) (fun i => ((xs i) : M₀))
          rw [hvec1, hvec2]
          exact hrel_step (xs 0) (xs 1) }
    let g : L.FGEquiv M₀ N₀ := ⟨⟨SM, SN, gEquiv⟩, hSM_fg⟩
    obtain ⟨hIso, hgle⟩ := equiv_between_cg Structure.cg_of_countable Structure.cg_of_countable g
      (Language.dlo_isExtensionPair M₀ N₀) (Language.dlo_isExtensionPair N₀ M₀)
    have hh_eq : hIso ∘ aM₀ = aN₀ := funext fun i => by
      have hsub := PartialEquiv.subtype_toEquiv_inclusion hgle
      have hpt := congr_arg (fun emb => emb (eFinSM i)) hsub
      change hIso (aM₀ i) = (gEquiv (eFinSM i) : N₀) at hpt
      change hIso (aM₀ i) = aN₀ i
      rw [hpt]
      change (eFinSN (eFinSM.symm (eFinSM i)) : N₀) = aN₀ i
      rw [eFinSM.symm_apply_apply]
      rfl
    have hM0_real : ψ.Realize (eM ∘ c) ↔ ψ.Realize aM₀ :=
      M₀.subtype.map_formula ψ aM₀
    have hN0_real : ψ.Realize (eN ∘ c) ↔ ψ.Realize aN₀ :=
      N₀.subtype.map_formula ψ aN₀
    have hIso_real : ψ.Realize aN₀ ↔ ψ.Realize aM₀ := by
      rw [← hh_eq]
      exact hIso.toElementaryEmbedding.map_formula ψ aM₀
    exact (hN0_real.trans hIso_real).trans hM0_real.symm
  refine ⟨hSat, fun σ => ?_⟩
  by_cases h : M ⊨ σ
  · left
    intro N v xs
    have hv : v = default := funext fun e => e.elim
    have hxs : xs = default := funext fun i => Fin.elim0 i
    subst hv; subst hxs
    exact (hEquiv N σ).2 h
  · right
    intro N v xs
    have hv : v = default := funext fun e => e.elim
    have hxs : xs = default := funext fun i => Fin.elim0 i
    subst hv; subst hxs
    have hnot : ¬ N ⊨ σ := fun hN => h ((hEquiv N σ).1 hN)
    simpa [BoundedFormula.realize_not, Sentence.Realize, Formula.Realize] using hnot

/-- `Language.order.dlo` admits quantifier elimination, via substructure-completeness. -/
theorem dlo_hasQuantifierElimination : HasQuantifierElimination Language.order.dlo :=
  (quantifier_elimination_iff_substructure_complete_proof Language.order Language.order.dlo).2
    dlo_isSubstructureComplete

/-- Proof of `Claim.dlo_quantifier_elimination_and_model_complete`. -/
theorem dlo_quantifier_elimination_and_model_complete_proof :
    Claim.dlo_quantifier_elimination_and_model_complete :=
  ⟨dlo_isModelComplete, dlo_hasQuantifierElimination⟩

end TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof
