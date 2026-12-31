/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Quotients
public import Mathlib.ModelTheory.Topology.Types
import TruthMines.Core.ModelTheory.CraigInterpolation.RobinsonCraig

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.OmittingTypes

open FirstOrder FirstOrder.Language Set TopologicalSpace

universe u v w w' w₁

/-!
# Omitting Types Theorem

This module formalizes partial types, realization, omission, algebraic and topological isolation
in Mathlib's Stone space of complete types `FirstOrder.Language.Theory.CompleteType`, and the
**Extended (Countable) Omitting Types Theorem** (Henkin 1954; Orey 1956).

## Main Definitions

- `RealizesType M p a`: a tuple `a : α → M` realizes every formula in a partial type
  `p : Set (L.Formula α)`.
- `OmitsType M p`: no tuple `a : α → M` in `M` realizes `p`.
- `completeTypeFormulaSet p`: the set of `L`-formulas corresponding to a complete type
  `p : T.CompleteType α` via `Formula.equivSentence`.
- `IsConsistentFormula T θ`: `θ : L.Formula α` is consistent with `T` (`¬ T ⊨ᵇ θ.not`).
- `IsolatesType T θ p`: `θ` is consistent with `T` and implies every formula in `p` over `T`.
- `IsIsolatedType T p`, `IsIsolatedCompleteType T p`: existence of an isolating formula.

## Main Results

- `isIsolatedCompleteType_iff_exists_typesWith_eq_singleton`,
  `isIsolatedCompleteType_iff_isOpen_singleton`,
  `isIsolatedCompleteType_iff_nhds_eq_pure`: exact equivalence between algebraic isolation of a
  complete type `p : T.CompleteType α` and topological isolation in `CompleteType T α`.
- `exists_countable_model_omitting_family`: Extended Omitting Types Theorem for any countable
  indexed family `P : ι → Σ n : ℕ, Set (L.Formula (Fin n))` of non-isolated partial types over a
  satisfiable theory `T` in a countable language `L`.
- `exists_countable_model_omitting_types`: `ℕ`-indexed Extended Omitting Types Theorem.
- `exists_countable_model_omitting_type`: Single-type Omitting Types Theorem.
- `exists_countable_model_omitting_completeType`: Omitting a non-isolated complete type.
- `exists_countable_model_of_isSatisfiable`: Countable model existence for a satisfiable theory
  in a countable language.
-/

section PartialTypes

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w}

/-- A tuple `a : α → M` realizes a partial type `p : Set (L.Formula α)` in `M` when every
formula in `p` holds at `a`. -/
def RealizesType (M : Type w') [L.Structure M] (p : Set (L.Formula α)) (a : α → M) : Prop :=
  ∀ φ ∈ p, φ.Realize a

/-- A structure `M` omits a partial type `p : Set (L.Formula α)` when no tuple in `M` realizes
`p`. -/
def OmitsType (M : Type w') [L.Structure M] (p : Set (L.Formula α)) : Prop :=
  ∀ a : α → M, ¬ RealizesType M p a

/-- The set of `L`-formulas in free variables `α` belonging to a complete type `p`. -/
def completeTypeFormulaSet (p : T.CompleteType α) : Set (L.Formula α) :=
  Formula.equivSentence ⁻¹' (p : Set L[[α]].Sentence)

@[simp]
theorem mem_completeTypeFormulaSet_iff (p : T.CompleteType α) (φ : L.Formula α) :
    φ ∈ completeTypeFormulaSet p ↔ Formula.equivSentence φ ∈ p :=
  Iff.rfl

theorem realizesType_comp_elementaryEmbedding {M : Type w'} {N : Type w₁}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) (p : Set (L.Formula α)) (a : α → M) :
    RealizesType N p (f ∘ a) ↔ RealizesType M p a := by
  simp only [RealizesType, f.map_formula]

theorem omitsType_of_elementaryEmbedding {M : Type w'} {N : Type w₁}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) {p : Set (L.Formula α)}
    (hN : OmitsType N p) : OmitsType M p := fun a ha =>
  hN (f ∘ a) ((realizesType_comp_elementaryEmbedding f p a).2 ha)

theorem omitsType_iff_of_equiv {M : Type w'} {N : Type w₁}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (p : Set (L.Formula α)) :
    OmitsType M p ↔ OmitsType N p :=
  ⟨omitsType_of_elementaryEmbedding e.symm.toElementaryEmbedding,
    omitsType_of_elementaryEmbedding e.toElementaryEmbedding⟩

theorem typeOf_comp_elementaryEmbedding {M : Type w'} {N : Type w₁}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (f : M ↪ₑ[L] N) (a : α → M) :
    T.typeOf (f ∘ a) = T.typeOf a := by
  refine SetLike.ext fun φ => ?_
  simp only [Theory.CompleteType.mem_typeOf, f.map_formula]

theorem realizesType_completeTypeFormulaSet_iff {M : Type w'} [L.Structure M] [Nonempty M]
    [M ⊨ T] (p : T.CompleteType α) (a : α → M) :
    RealizesType M (completeTypeFormulaSet p) a ↔ T.typeOf a = p := by
  constructor
  · intro h
    refine SetLike.ext fun ψ => ?_
    constructor
    · intro hψ
      by_contra hnot
      have hneg : ψ.not ∈ p := (p.not_mem_iff ψ).2 hnot
      have hnot_real : (Formula.equivSentence.symm ψ).not.Realize a :=
        h (Formula.equivSentence.symm ψ).not (by simpa [Formula.equivSentence_not] using hneg)
      rw [Formula.realize_not] at hnot_real
      exact hnot_real (Theory.CompleteType.mem_typeOf.1 hψ)
    · intro hψ
      exact Theory.CompleteType.mem_typeOf.2
        (h (Formula.equivSentence.symm ψ) (by simpa using hψ))
  · rintro rfl φ hφ
    exact Theory.CompleteType.formula_mem_typeOf.1 hφ

theorem omitsType_completeTypeFormulaSet_iff {M : Type w'} [L.Structure M] [Nonempty M] [M ⊨ T]
    (p : T.CompleteType α) :
    OmitsType M (completeTypeFormulaSet p) ↔ p ∉ T.realizedTypes M α := by
  simp only [OmitsType, realizesType_completeTypeFormulaSet_iff, Theory.realizedTypes,
    Set.mem_range, not_exists]

/-- A formula `θ : L.Formula α` is consistent with `T` when `T` does not entail `∼θ`. -/
def IsConsistentFormula (T : L.Theory) (θ : L.Formula α) : Prop :=
  ¬ (T ⊨ᵇ θ.not)

theorem isConsistentFormula_iff_exists_model (θ : L.Formula α) :
    IsConsistentFormula T θ ↔
      ∃ (M : Theory.ModelType.{u, v, max u v w} T) (a : α → M), θ.Realize a := by
  rw [IsConsistentFormula, Theory.models_formula_iff]
  simp only [Formula.realize_not, not_forall, not_not]

theorem isConsistentFormula_iff_isSatisfiable (θ : L.Formula α) :
    IsConsistentFormula T θ ↔
      ((L.lhomWithConstants α).onTheory T ∪ {Formula.equivSentence θ}).IsSatisfiable := by
  rw [IsConsistentFormula, Theory.models_formula_iff_onTheory_models_equivSentence,
    Formula.equivSentence_not, Theory.models_iff_not_satisfiable, not_not]
  constructor
  · rintro ⟨M⟩
    have hM : M ⊨ ((L.lhomWithConstants α).onTheory T ∪ {Formula.equivSentence θ}) := by
      rw [Theory.model_iff]
      rintro φ (hT | rfl)
      · exact Theory.realize_sentence_of_mem
          ((L.lhomWithConstants α).onTheory T ∪ {(Formula.equivSentence θ).not.not}) (Or.inl hT)
      · have hnn : M ⊨ (Formula.equivSentence θ).not.not :=
          Theory.realize_sentence_of_mem
            ((L.lhomWithConstants α).onTheory T ∪ {(Formula.equivSentence θ).not.not}) (Or.inr rfl)
        rwa [Sentence.realize_not, Sentence.realize_not, not_not] at hnn
    exact Theory.Model.isSatisfiable M
  · rintro ⟨M⟩
    have hM : M ⊨ ((L.lhomWithConstants α).onTheory T ∪ {(Formula.equivSentence θ).not.not}) := by
      rw [Theory.model_iff]
      rintro φ (hT | rfl)
      · exact Theory.realize_sentence_of_mem
          ((L.lhomWithConstants α).onTheory T ∪ {Formula.equivSentence θ}) (Or.inl hT)
      · rw [Sentence.realize_not, Sentence.realize_not, not_not]
        exact Theory.realize_sentence_of_mem
          ((L.lhomWithConstants α).onTheory T ∪ {Formula.equivSentence θ}) (Or.inr rfl)
    exact Theory.Model.isSatisfiable M

theorem isConsistentFormula_iff_typesWith_nonempty (θ : L.Formula α) :
    IsConsistentFormula T θ ↔ (T.typesWith (Formula.equivSentence θ)).Nonempty := by
  rw [isConsistentFormula_iff_isSatisfiable, Set.nonempty_iff_ne_empty]
  have h := Theory.CompleteType.setOfPred_subset_eq_empty_iff (T := T)
    ({Formula.equivSentence θ} : L[[α]].Theory)
  have hset : {p : T.CompleteType α | ({Formula.equivSentence θ} : L[[α]].Theory) ⊆ ↑p} =
      T.typesWith (Formula.equivSentence θ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.singleton_subset_iff, SetLike.mem_coe,
      Theory.CompleteType.mem_typesWith_iff]
  rw [hset] at h
  rw [Ne, h, not_not]

theorem isConsistentFormula_of_realize {M : Type w'} [L.Structure M] [Nonempty M] [M ⊨ T]
    {θ : L.Formula α} {a : α → M} (h : θ.Realize a) :
    IsConsistentFormula T θ := by
  rw [isConsistentFormula_iff_isSatisfiable]
  let _ : (constantsOn α).Structure M := constantsOn.structure a
  have hT' : M ⊨ (L.lhomWithConstants α).onTheory T :=
    (LHom.onTheory_model (L.lhomWithConstants α) T).2 inferInstance
  have hθ' : M ⊨ Formula.equivSentence θ := (Formula.realize_equivSentence M θ).2 h
  have hU : M ⊨ ((L.lhomWithConstants α).onTheory T ∪ {Formula.equivSentence θ}) := by
    rw [Theory.model_iff]
    rintro ψ (hψ | rfl)
    · exact Theory.realize_sentence_of_mem ((L.lhomWithConstants α).onTheory T) hψ
    · exact hθ'
  exact Theory.Model.isSatisfiable M

/-- A formula `θ : L.Formula α` isolates (supports / generates) a partial type `p` over `T` when
`θ` is consistent with `T` and `T ⊨ θ → φ` for every `φ ∈ p`. -/
def IsolatesType (T : L.Theory) (θ : L.Formula α) (p : Set (L.Formula α)) : Prop :=
  IsConsistentFormula T θ ∧ ∀ φ ∈ p, T ⊨ᵇ θ.imp φ

/-- A partial type `p : Set (L.Formula α)` is isolated (principal / locally realized) over `T`
when some formula `θ : L.Formula α` isolates `p` over `T`. -/
def IsIsolatedType (T : L.Theory) (p : Set (L.Formula α)) : Prop :=
  ∃ θ : L.Formula α, IsolatesType T θ p

/-- A complete type `p : T.CompleteType α` is isolated (principal) over `T` when its formula
set is isolated over `T`. -/
def IsIsolatedCompleteType (T : L.Theory) (p : T.CompleteType α) : Prop :=
  IsIsolatedType T (completeTypeFormulaSet p)

theorem IsolatesType.mem_completeType {θ : L.Formula α} {p : T.CompleteType α}
    (h : IsolatesType T θ (completeTypeFormulaSet p)) : Formula.equivSentence θ ∈ p := by
  by_contra hnot
  have hneg : θ.not ∈ completeTypeFormulaSet p := by
    simpa [mem_completeTypeFormulaSet_iff, Formula.equivSentence_not] using (p.not_mem_iff _).2 hnot
  have himp : T ⊨ᵇ θ.imp θ.not := h.2 θ.not hneg
  apply h.1
  rw [Theory.models_formula_iff]
  intro M v
  have h1 := (Theory.models_formula_iff.1 himp) M v
  simp only [Formula.realize_imp, Formula.realize_not] at h1 ⊢
  intro ht
  exact h1 ht ht

theorem IsolatesType.typesWith_eq_singleton {θ : L.Formula α} {p : T.CompleteType α}
    (h : IsolatesType T θ (completeTypeFormulaSet p)) :
    T.typesWith (Formula.equivSentence θ) = {p} := by
  ext q
  simp only [Theory.CompleteType.mem_typesWith_iff, Set.mem_singleton_iff]
  constructor
  · intro hθq
    have hsub : ∀ χ ∈ p, χ ∈ q := by
      intro χ hχ
      have himp : T ⊨ᵇ θ.imp (Formula.equivSentence.symm χ) := h.2 _ (by simpa using hχ)
      have himp' : (L.lhomWithConstants α).onTheory T ⊨ᵇ
          (Formula.equivSentence θ).imp χ := by
        have h1 := (Theory.models_formula_iff_onTheory_models_equivSentence).1 himp
        have h2 : Formula.equivSentence (θ.imp (Formula.equivSentence.symm χ)) =
            (Formula.equivSentence θ).imp χ := by
          change (Formula.equivSentence θ).imp (Formula.equivSentence (Formula.equivSentence.symm χ))
            = (Formula.equivSentence θ).imp χ
          rw [Equiv.apply_symm_apply]
        rwa [h2] at h1
      have himp_q : (Formula.equivSentence θ).imp χ ∈ q := q.mem_of_models himp'
      rw [← SetLike.mem_coe, q.isMaximal.mem_iff_models] at himp_q hθq ⊢
      rw [Theory.models_sentence_iff] at himp_q hθq ⊢
      intro M
      exact ((Sentence.realize_imp M).1 (himp_q M)) (hθq M)
    refine SetLike.ext fun ψ => ⟨fun hψq => ?_, hsub ψ⟩
    by_contra hnot
    have hnegq : ψ.not ∈ q := hsub _ ((p.not_mem_iff ψ).2 hnot)
    exact (q.not_mem_iff ψ).1 hnegq hψq
  · rintro rfl
    exact h.mem_completeType

theorem IsolatesType.typeOf_eq_of_realize {M : Type w'} [L.Structure M] [Nonempty M] [M ⊨ T]
    {θ : L.Formula α} {p : T.CompleteType α} (h : IsolatesType T θ (completeTypeFormulaSet p))
    {a : α → M} (ha : θ.Realize a) : T.typeOf a = p := by
  have hmem : T.typeOf a ∈ T.typesWith (Formula.equivSentence θ) :=
    Theory.CompleteType.formula_mem_typeOf.2 ha
  rw [h.typesWith_eq_singleton, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Algebraic isolation of a complete type `p : T.CompleteType α` is equivalent to `{p}` being a
basic clopen set `T.typesWith φ`. -/
theorem isIsolatedCompleteType_iff_exists_typesWith_eq_singleton (p : T.CompleteType α) :
    IsIsolatedCompleteType T p ↔ ∃ φ : L[[α]].Sentence, T.typesWith φ = {p} := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨Formula.equivSentence θ, hθ.typesWith_eq_singleton⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨Formula.equivSentence.symm φ, ?_, ?_⟩
    · rw [isConsistentFormula_iff_typesWith_nonempty, Equiv.apply_symm_apply, hφ]
      exact Set.singleton_nonempty p
    · intro ψ hψ
      rw [Theory.models_formula_iff_onTheory_models_equivSentence]
      have hEq : Formula.equivSentence ((Formula.equivSentence.symm φ).imp ψ) =
          φ.imp (Formula.equivSentence ψ) := by
        change (Formula.equivSentence (Formula.equivSentence.symm φ)).imp
          (Formula.equivSentence ψ) = φ.imp (Formula.equivSentence ψ)
        rw [Equiv.apply_symm_apply]
      rw [hEq, ← Theory.CompleteType.setOfPred_mem_eq_univ_iff]
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [← SetLike.mem_coe, q.isMaximal.mem_iff_models, Theory.models_sentence_iff]
      intro M
      rw [Sentence.realize_imp]
      intro hMφ
      have hφq : φ ∈ q := by
        by_contra hnot
        have hneg : φ.not ∈ q := (q.not_mem_iff φ).2 hnot
        have h1 := Theory.realize_sentence_of_mem (q : L[[α]].Theory) hneg (M := M)
        exact (Sentence.realize_not M).1 h1 hMφ
      have hqp : q = p := by
        have h1 : q ∈ T.typesWith φ := hφq
        rwa [hφ, Set.mem_singleton_iff] at h1
      subst hqp
      exact Theory.realize_sentence_of_mem (q : L[[α]].Theory) hψ

/-- Algebraic isolation of `p : T.CompleteType α` is equivalent to `{p}` being open in Mathlib's
Stone topology on `CompleteType T α`. -/
theorem isIsolatedCompleteType_iff_isOpen_singleton (p : T.CompleteType α) :
    IsIsolatedCompleteType T p ↔ IsOpen ({p} : Set (T.CompleteType α)) := by
  rw [isIsolatedCompleteType_iff_exists_typesWith_eq_singleton]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [← hφ]
    exact CompleteType.isOpen_typesWith φ
  · intro hopen
    obtain ⟨U, ⟨φ, rfl⟩, hpU, hUsub⟩ :=
      CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff.1 hopen p rfl
    exact ⟨φ, Set.Subset.antisymm hUsub (Set.singleton_subset_iff.2 hpU)⟩

/-- Algebraic isolation of `p : T.CompleteType α` is equivalent to `nhds p = pure p`. -/
theorem isIsolatedCompleteType_iff_nhds_eq_pure (p : T.CompleteType α) :
    IsIsolatedCompleteType T p ↔ nhds p = pure p := by
  rw [isIsolatedCompleteType_iff_isOpen_singleton]
  constructor
  · intro hopen
    exact le_antisymm (Filter.le_pure_iff.2 (hopen.mem_nhds rfl)) (pure_le_nhds p)
  · intro hnhds
    rw [isOpen_iff_mem_nhds]
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    rw [hnhds]
    exact Filter.mem_pure.2 rfl

end PartialTypes

/-! ### Stagewise Henkin + Diagonal Omission Construction -/

section StagewiseConstruction

variable {L : Language.{u, v}}

private def usedConstSent (σ : L[[ℕ]].Sentence) : Finset ℕ :=
  (Formula.equivSentence.symm σ).freeVarFinset

private def usedConstOne (ψ : L[[ℕ]].BoundedFormula Empty 1) : Finset ℕ :=
  (BoundedFormula.constantsVarsEquiv ψ).freeVarFinset.image (Sum.elim id Empty.elim)

private lemma realize_sent_congr_usedConst {M : Type w} [L.Structure M]
    (σ : L[[ℕ]].Sentence) (v₁ v₂ : ℕ → M) (h : ∀ k ∈ usedConstSent σ, v₁ k = v₂ k) :
    @Sentence.Realize L[[ℕ]] M (@Language.withConstantsStructure L M _ ℕ (constantsOn.structure v₁))
      σ ↔
    @Sentence.Realize L[[ℕ]] M (@Language.withConstantsStructure L M _ ℕ (constantsOn.structure v₂))
      σ := by
  rw [← Formula.realize_equivSentence_symm (M := M) σ v₁,
    ← Formula.realize_equivSentence_symm (M := M) σ v₂]
  have h1 := BoundedFormula.realize_restrictFreeVar (M := M)
    (φ := Formula.equivSentence.symm σ) (f := id) (v := v₁ ∘ Subtype.val) (xs := default)
    v₁ (fun _ => rfl)
  have h2 := BoundedFormula.realize_restrictFreeVar (M := M)
    (φ := Formula.equivSentence.symm σ) (f := id) (v := v₁ ∘ Subtype.val) (xs := default)
    v₂ (fun a => h a.1 a.2)
  exact h1.symm.trans h2

private lemma realize_one_congr_usedConst {M : Type w} [L.Structure M]
    (ψ : L[[ℕ]].BoundedFormula Empty 1) (v₁ v₂ : ℕ → M)
    (h : ∀ k ∈ usedConstOne ψ, v₁ k = v₂ k) (x : M) :
    @BoundedFormula.Realize L[[ℕ]] M
      (@Language.withConstantsStructure L M _ ℕ (constantsOn.structure v₁)) _ _ ψ default ![x] ↔
    @BoundedFormula.Realize L[[ℕ]] M
      (@Language.withConstantsStructure L M _ ℕ (constantsOn.structure v₂)) _ _ ψ default ![x] := by
  have h1 : @BoundedFormula.Realize L[[ℕ]] M
      (@Language.withConstantsStructure L M _ ℕ (constantsOn.structure v₁)) _ _ ψ default ![x] ↔
      (BoundedFormula.constantsVarsEquiv ψ).Realize (Sum.elim v₁ default) ![x] := by
    let _ : (constantsOn ℕ).Structure M := constantsOn.structure v₁
    exact (BoundedFormula.realize_constantsVarsEquiv (L := L) (M := M) (α := ℕ) (φ := ψ)
      (v := default) (xs := ![x])).symm
  have h2 : @BoundedFormula.Realize L[[ℕ]] M
      (@Language.withConstantsStructure L M _ ℕ (constantsOn.structure v₂)) _ _ ψ default ![x] ↔
      (BoundedFormula.constantsVarsEquiv ψ).Realize (Sum.elim v₂ default) ![x] := by
    let _ : (constantsOn ℕ).Structure M := constantsOn.structure v₂
    exact (BoundedFormula.realize_constantsVarsEquiv (L := L) (M := M) (α := ℕ) (φ := ψ)
      (v := default) (xs := ![x])).symm
  rw [h1, h2]
  have h3 := BoundedFormula.realize_restrictFreeVar (M := M)
    (φ := BoundedFormula.constantsVarsEquiv ψ) (f := id)
    (v := Sum.elim v₁ default ∘ Subtype.val) (xs := ![x])
    (Sum.elim v₁ default) (fun _ => rfl)
  have h4 := BoundedFormula.realize_restrictFreeVar (M := M)
    (φ := BoundedFormula.constantsVarsEquiv ψ) (f := id)
    (v := Sum.elim v₁ default ∘ Subtype.val) (xs := ![x])
    (Sum.elim v₂ default) (fun a => by
      cases ha : a.1 with
      | inl k =>
        change Sum.elim v₁ default a.1 = Sum.elim v₂ default (Sum.inl k)
        rw [ha]
        exact h k (Finset.mem_image.2 ⟨Sum.inl k, ha ▸ a.2, rfl⟩)
      | inr e => exact Empty.elim e)
  exact h3.symm.trans h4

private lemma exists_witness_extension {T : L.Theory} {Δ : Finset L[[ℕ]].Sentence}
    {ψ : L[[ℕ]].BoundedFormula Empty 1}
    (hSat : ((L.lhomWithConstants ℕ).onTheory T ∪ insert ψ.ex (↑Δ : Set L[[ℕ]].Sentence)).IsSatisfiable) :
    let c : ℕ := (Δ.biUnion usedConstSent ∪ usedConstOne ψ).sup id + 1
    ((L.lhomWithConstants ℕ).onTheory T ∪
      insert (CraigInterpolation.instConstants ψ ![c])
        (insert ψ.ex (↑Δ : Set L[[ℕ]].Sentence))).IsSatisfiable := by
  classical
  intro c
  obtain ⟨M⟩ := hSat
  let Th0 : L[[ℕ]].Theory := (L.lhomWithConstants ℕ).onTheory T ∪ insert ψ.ex (↑Δ : Set L[[ℕ]].Sentence)
  have hc_not_Δ : ∀ σ ∈ Δ, c ∉ usedConstSent σ := by
    intro σ hσ hmem
    have hle : c ≤ (Δ.biUnion usedConstSent ∪ usedConstOne ψ).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨σ, hσ, hmem⟩))
    omega
  have hc_not_ψ : c ∉ usedConstOne ψ := by
    intro hmem
    have hle : c ≤ (Δ.biUnion usedConstSent ∪ usedConstOne ψ).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_right _ hmem)
    omega
  have hM_ex : M ⊨ ψ.ex := Theory.realize_sentence_of_mem Th0 (Or.inr (Set.mem_insert _ _))
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at hM_ex
  obtain ⟨x, hx⟩ := hM_ex
  let _ : L.Structure M := (L.lhomWithConstants ℕ).reduct M
  have hMT : M ⊨ T := by
    have h1 : M ⊨ (L.lhomWithConstants ℕ).onTheory T :=
      ⟨fun φ hφ => Theory.realize_sentence_of_mem Th0 (Or.inl hφ)⟩
    exact (LHom.onTheory_model (L.lhomWithConstants ℕ) T).1 h1
  let v₀ : ℕ → M := fun k => @Language.constantMap L[[ℕ]] M _ (L.con k)
  let v₁ : ℕ → M := Function.update v₀ c x
  have hM_eq_v₀ : @Language.withConstantsStructure L M ((L.lhomWithConstants ℕ).reduct M) ℕ
      (constantsOn.structure v₀) = M.struc := by
    ext n f a
    · cases f with
      | inl f => rfl
      | inr f =>
        cases n with
        | zero =>
          change v₀ f = @Structure.funMap L[[ℕ]] M M.struc 0 (Sum.inr f) a
          have ha : a = default := funext fun i => Fin.elim0 i
          rw [ha]
          rfl
        | succ _ => exact f.elim
    · cases f with
      | inl r => rfl
      | inr r => exact r.elim
  let str₁ : L[[ℕ]].Structure M :=
    @Language.withConstantsStructure L M ((L.lhomWithConstants ℕ).reduct M) ℕ
      (constantsOn.structure v₁)
  have hM1_T : @Theory.Model L[[ℕ]] M str₁ ((L.lhomWithConstants ℕ).onTheory T) := by
    let _ : (constantsOn ℕ).Structure M := constantsOn.structure v₁
    exact (LHom.onTheory_model (L.lhomWithConstants ℕ) T).2 hMT
  have hM1_ψ : @BoundedFormula.Realize L[[ℕ]] M str₁ _ _ ψ default ![x] := by
    rw [← realize_one_congr_usedConst ψ v₀ v₁ (fun k hk => by
      have hne : k ≠ c := fun h => hc_not_ψ (h ▸ hk)
      simp [v₁, Function.update_of_ne hne]) x]
    rw [hM_eq_v₀]
    have hsnoc : Fin.snoc (default : Fin 0 → M) x = ![x] := by
      funext i; fin_cases i; rfl
    rwa [← hsnoc]
  have hM1_all : @Theory.Model L[[ℕ]] M str₁
      ((L.lhomWithConstants ℕ).onTheory T ∪
        insert (CraigInterpolation.instConstants ψ ![c])
          (insert ψ.ex (↑Δ : Set L[[ℕ]].Sentence))) := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with hT | hσ
    · exact @Theory.realize_sentence_of_mem L[[ℕ]] M str₁ ((L.lhomWithConstants ℕ).onTheory T)
        hM1_T σ hT
    · rcases hσ with rfl | rfl | hΔ
      · rw [(@CraigInterpolation.realize_instConstants L ℕ M str₁ 1 ψ ![c])]
        have hcval : (fun i : Fin 1 =>
            @Language.constantMap L[[ℕ]] M str₁ (L.con ((![c] : Fin 1 → ℕ) i))) = ![x] := by
          funext i
          fin_cases i
          change v₁ c = x
          simp [v₁]
        have hdefE : (Empty.elim : Empty → M) = default := funext fun e => e.elim
        rw [hdefE, hcval]
        exact hM1_ψ
      · change @BoundedFormula.Realize L[[ℕ]] M str₁ _ _ ψ.ex default default
        rw [BoundedFormula.realize_ex]
        refine ⟨x, ?_⟩
        have hsnoc : Fin.snoc (default : Fin 0 → M) x = ![x] := by
          funext i; fin_cases i; rfl
        rwa [hsnoc]
      · rw [← realize_sent_congr_usedConst σ v₀ v₁ (fun k hk => by
          have hne : k ≠ c := fun h => hc_not_Δ σ hΔ (h ▸ hk)
          simp [v₁, Function.update_of_ne hne])]
        rw [hM_eq_v₀]
        exact @Theory.realize_sentence_of_mem L[[ℕ]] M M.struc Th0 M.is_model σ
          (Or.inr (Set.mem_insert_of_mem _ hΔ))
  exact @Theory.Model.isSatisfiable L[[ℕ]] _ M M.nonempty' str₁ hM1_all

private lemma exists_omission_extension {T : L.Theory} {Δ : Finset L[[ℕ]].Sentence}
    {n : ℕ} {p : Set (L.Formula (Fin n))} (hp : ¬ IsIsolatedType T p) (a : Fin n → ℕ)
    (hSat : ((L.lhomWithConstants ℕ).onTheory T ∪ (↑Δ : Set L[[ℕ]].Sentence)).IsSatisfiable) :
    ∃ φ ∈ p,
      ((L.lhomWithConstants ℕ).onTheory T ∪
        insert ((L.lhomWithConstantsMap a).onSentence (Formula.equivSentence φ)).not
          (↑Δ : Set L[[ℕ]].Sentence)).IsSatisfiable := by
  classical
  let δ : L[[ℕ]].Sentence := Δ.toList.foldr (· ⊓ ·) ⊤
  let δ₀ : L.Formula ℕ := Formula.equivSentence.symm δ
  let S : Finset ℕ := δ₀.freeVarFinset.filter (fun k => ¬ ∃ i : Fin n, a i = k)
  let f : δ₀.freeVarFinset → Fin n ⊕ {k // k ∈ S} := fun k =>
    if h : ∃ i : Fin n, a i = k.1 then Sum.inl (Classical.choose h)
    else Sum.inr ⟨k.1, Finset.mem_filter.2 ⟨k.2, h⟩⟩
  let ψ : L.Formula (Fin n ⊕ {k // k ∈ S}) := δ₀.restrictFreeVar f
  let θ_ex : L.Formula (Fin n) := ψ.iExs {k // k ∈ S}
  let θ_eq : L.Formula (Fin n) :=
    Formula.iInf (fun q : {q : Fin n × Fin n // a q.1 = a q.2} =>
      (Term.var q.1.1).equal (Term.var q.1.2))
  let θ : L.Formula (Fin n) := θ_ex ⊓ θ_eq
  have hθ_cons : IsConsistentFormula T θ := by
    obtain ⟨M⟩ := hSat
    let Th0 : L[[ℕ]].Theory := (L.lhomWithConstants ℕ).onTheory T ∪ (↑Δ : Set L[[ℕ]].Sentence)
    let _ : L.Structure M := (L.lhomWithConstants ℕ).reduct M
    have hMT : M ⊨ T := by
      have h1 : M ⊨ (L.lhomWithConstants ℕ).onTheory T :=
        ⟨fun φ hφ => Theory.realize_sentence_of_mem Th0 (Or.inl hφ)⟩
      exact (LHom.onTheory_model (L.lhomWithConstants ℕ) T).1 h1
    let v₀ : ℕ → M := fun k => @Language.constantMap L[[ℕ]] M _ (L.con k)
    have hM_δ : M ⊨ δ := by
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_foldr_inf]
      intro σ hσ
      rw [Finset.mem_toList] at hσ
      exact Theory.realize_sentence_of_mem Th0 (Or.inr hσ)
    have hδ₀ : δ₀.Realize (M := M) v₀ := by
      have h1 := @Formula.realize_equivSentence_symm_con L M
        ((L.lhomWithConstants ℕ).reduct M) ℕ M.struc
        (LHom.isExpansionOn_reduct (L.lhomWithConstants ℕ) M) δ
      exact h1.2 hM_δ
    have hθ_real : θ.Realize (M := M) (v₀ ∘ a) := by
      rw [Formula.realize_inf]
      refine ⟨?_, ?_⟩
      · rw [Formula.realize_iExs]
        refine ⟨fun s => v₀ s.1, ?_⟩
        refine (BoundedFormula.realize_restrictFreeVar (M := M) (φ := δ₀) (f := f)
          (v := Sum.elim (v₀ ∘ a) (fun s => v₀ s.1)) (xs := default) v₀ (fun k => ?_)).2 hδ₀
        simp only [f]
        split_ifs with h
        · simp [Classical.choose_spec h]
        · rfl
      · rw [Formula.realize_iInf]
        intro q
        simp only [Formula.realize_equal, Term.realize_var, Function.comp_apply, q.2]
    exact @isConsistentFormula_of_realize L T (Fin n) M ((L.lhomWithConstants ℕ).reduct M)
      M.nonempty' hMT θ (v₀ ∘ a) hθ_real
  have hnot_iso : ¬ IsolatesType T θ p := fun h => hp ⟨θ, h⟩
  simp only [IsolatesType, hθ_cons, true_and, not_forall] at hnot_iso
  obtain ⟨φ, hφp, hnot_imp⟩ := hnot_iso
  rw [Theory.models_formula_iff, not_forall] at hnot_imp
  obtain ⟨M, hM⟩ := hnot_imp
  rw [not_forall] at hM
  obtain ⟨v, hv⟩ := hM
  rw [Formula.realize_imp, not_imp] at hv
  obtain ⟨hv_θ, hv_nφ⟩ := hv
  rw [Formula.realize_inf, Formula.realize_iExs, Formula.realize_iInf] at hv_θ
  obtain ⟨⟨w, hw⟩, heq⟩ := hv_θ
  have ha_eq : ∀ i j : Fin n, a i = a j → v i = v j := by
    intro i j hij
    have hq := heq ⟨(i, j), hij⟩
    simpa [Formula.realize_equal] using hq
  let interp : ℕ → M := fun k =>
    if h : ∃ i : Fin n, a i = k then v (Classical.choose h)
    else if hs : k ∈ S then w ⟨k, hs⟩
    else Classical.arbitrary M
  have hinterp_a : interp ∘ a = v := by
    funext i
    simp only [Function.comp_apply, interp]
    have hex : ∃ j : Fin n, a j = a i := ⟨i, rfl⟩
    rw [dite_eq_left hex]
    exact ha_eq (Classical.choose hex) i (Classical.choose_spec hex)
  have hδ₀_interp : δ₀.Realize (M := M) interp := by
    refine (BoundedFormula.realize_restrictFreeVar (M := M) (φ := δ₀) (f := f)
      (v := Sum.elim v w) (xs := default) interp (fun k => ?_)).1 hw
    simp only [f, interp]
    by_cases h : ∃ i : Fin n, a i = k.1
    · rw [dite_eq_left h, dite_eq_left h]
      rfl
    · have hs : k.1 ∈ S := Finset.mem_filter.2 ⟨k.2, h⟩
      rw [dite_eq_right h, dite_eq_right h, dite_eq_left hs]
      rfl
  let str : L[[ℕ]].Structure M :=
    @Language.withConstantsStructure L M M.struc ℕ (constantsOn.structure interp)
  have hM_δ : @Sentence.Realize L[[ℕ]] M str δ :=
    (Formula.realize_equivSentence_symm (M := M) δ interp).1 hδ₀_interp
  have hM_T : @Theory.Model L[[ℕ]] M str ((L.lhomWithConstants ℕ).onTheory T) := by
    let _ : (constantsOn ℕ).Structure M := constantsOn.structure interp
    exact (LHom.onTheory_model (L.lhomWithConstants ℕ) T).2 M.is_model
  have hM_all : @Theory.Model L[[ℕ]] M str
      ((L.lhomWithConstants ℕ).onTheory T ∪
        insert ((L.lhomWithConstantsMap a).onSentence (Formula.equivSentence φ)).not
          (↑Δ : Set L[[ℕ]].Sentence)) := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with hT | hσ
    · exact @Theory.realize_sentence_of_mem L[[ℕ]] M str ((L.lhomWithConstants ℕ).onTheory T)
        hM_T σ hT
    · rcases hσ with rfl | hΔ
      · rw [@Sentence.realize_not L[[ℕ]] M str]
        intro hreal
        let str_n : L[[Fin n]].Structure M :=
          @LHom.reduct L[[Fin n]] L[[ℕ]] (L.lhomWithConstantsMap a) M str
        have h1 : @Sentence.Realize L[[Fin n]] M str_n (Formula.equivSentence φ) := by
          have hExp1 : @LHom.IsExpansionOn L[[Fin n]] L[[ℕ]] (L.lhomWithConstantsMap a)
              M str_n str :=
            @LHom.isExpansionOn_reduct L[[Fin n]] L[[ℕ]] (L.lhomWithConstantsMap a) M str
          exact (@LHom.realize_onSentence L[[Fin n]] L[[ℕ]] M str_n str
            (L.lhomWithConstantsMap a) hExp1 (Formula.equivSentence φ)).1 hreal
        have h2 : φ.Realize (M := M) (fun i =>
            @Language.constantMap L[[Fin n]] M str_n (L.con i)) := by
          have hExp2 : @LHom.IsExpansionOn L L[[Fin n]] (L.lhomWithConstants (Fin n))
              M M.struc str_n := by
            constructor
            · intro k f xs; rfl
            · intro k r xs; rfl
          exact (@Formula.realize_equivSentence L M M.struc (Fin n) str_n hExp2 φ).1 h1
        have hcon : (fun i => @Language.constantMap L[[Fin n]] M str_n (L.con i)) = v := by
          funext i
          change interp (a i) = v i
          exact congrFun hinterp_a i
        rw [hcon] at h2
        exact hv_nφ h2
      · rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_foldr_inf] at hM_δ
        exact hM_δ σ (Finset.mem_toList.2 hΔ)
  exact ⟨φ, hφp, @Theory.Model.isSatisfiable L[[ℕ]] _ M M.nonempty' str hM_all⟩

/-- **Extended (Countable) Omitting Types Theorem (Henkin 1954; Orey 1956)** for an arbitrary
countable index type `ι`: given a satisfiable theory `T` in a countable language `L` and a
countable family of non-isolated partial `n`-types over `T`, there exists a countable model of `T`
(in any target universe `w`) omitting every type in the family simultaneously. -/
theorem exists_countable_model_omitting_family [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsSatisfiable) {ι : Type*} [Countable ι]
    (P : ι → Σ n : ℕ, Set (L.Formula (Fin n)))
    (hP : ∀ i, ¬ IsIsolatedType T (P i).2) :
    ∃ M : Theory.ModelType.{u, v, w} T, Countable M ∧ ∀ i, OmitsType M (P i).2 := by
  classical
  have hNonemptySent : Nonempty L[[ℕ]].Sentence := ⟨⊤⟩
  have hNonemptyOne : Nonempty (L[[ℕ]].BoundedFormula Empty 1) := ⟨⊥⟩
  have hCountOne : Countable (L[[ℕ]].BoundedFormula Empty 1) :=
    Function.Injective.countable
      (f := fun ψ : L[[ℕ]].BoundedFormula Empty 1 =>
        (⟨1, ψ⟩ : Σ n, L[[ℕ]].BoundedFormula Empty n))
      sigma_mk_injective
  obtain ⟨enumSent, hEnumSent⟩ := exists_surjective_nat L[[ℕ]].Sentence
  obtain ⟨enumEx, hEnumEx⟩ := exists_surjective_nat (L[[ℕ]].BoundedFormula Empty 1)
  obtain ⟨enumOmit, hEnumOmit⟩ := exists_surjective_nat (Option (Σ i : ι, Fin (P i).1 → ℕ))
  let T' : L[[ℕ]].Theory := (L.lhomWithConstants ℕ).onTheory T
  let stepDecide : Finset L[[ℕ]].Sentence → L[[ℕ]].Sentence → Finset L[[ℕ]].Sentence :=
    fun Δ σ =>
      if (T' ∪ insert σ (↑Δ : Set L[[ℕ]].Sentence)).IsSatisfiable then insert σ Δ
      else insert σ.not Δ
  let stepWitness : Finset L[[ℕ]].Sentence → L[[ℕ]].BoundedFormula Empty 1 →
      Finset L[[ℕ]].Sentence :=
    fun Δ ψ =>
      if (T' ∪ insert ψ.ex (↑Δ : Set L[[ℕ]].Sentence)).IsSatisfiable then
        let c : ℕ := (Δ.biUnion usedConstSent ∪ usedConstOne ψ).sup id + 1
        insert (CraigInterpolation.instConstants ψ ![c]) (insert ψ.ex Δ)
      else insert ψ.ex.not Δ
  let stepOmit : Finset L[[ℕ]].Sentence → (Σ i : ι, Fin (P i).1 → ℕ) →
      Finset L[[ℕ]].Sentence :=
    fun Δ ia =>
      if h : (T' ∪ (↑Δ : Set L[[ℕ]].Sentence)).IsSatisfiable then
        let φ := Classical.choose (exists_omission_extension (hP ia.1) ia.2 h)
        insert ((L.lhomWithConstantsMap ia.2).onSentence (Formula.equivSentence φ)).not Δ
      else Δ
  let step : ℕ → Finset L[[ℕ]].Sentence → Finset L[[ℕ]].Sentence := fun m Δ =>
    match m % 3 with
    | 0 => stepDecide Δ (enumSent (m / 3))
    | 1 => stepWitness Δ (enumEx (m / 3))
    | _ =>
      match enumOmit (m / 3) with
      | none => Δ
      | some ia => stepOmit Δ ia
  let Δseq : ℕ → Finset L[[ℕ]].Sentence := fun m => Nat.rec ∅ (fun k ih => step k ih) m
  have hSub_step : ∀ m Δ, Δ ⊆ step m Δ := by
    intro m Δ
    dsimp only [step]
    split
    · dsimp only [stepDecide]
      split_ifs <;> exact Finset.subset_insert _ _
    · dsimp only [stepWitness]
      split_ifs
      · exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      · exact Finset.subset_insert _ _
    · split
      · exact Finset.Subset.refl _
      · dsimp only [stepOmit]
        split_ifs
        · exact Finset.subset_insert _ _
        · exact Finset.Subset.refl _
  have hMono : Monotone Δseq := monotone_nat_of_le_succ fun m => hSub_step m (Δseq m)
  have hSat_decide : ∀ {Δ : Finset L[[ℕ]].Sentence} {σ : L[[ℕ]].Sentence},
      (T' ∪ (↑Δ : Set L[[ℕ]].Sentence)).IsSatisfiable →
      (T' ∪ (↑(stepDecide Δ σ) : Set L[[ℕ]].Sentence)).IsSatisfiable := by
    intro Δ σ hSat
    dsimp only [stepDecide]
    split_ifs with h
    · simpa [Finset.coe_insert] using h
    · obtain ⟨M⟩ := hSat
      have hMnot : M ⊨ σ.not := by
        rw [Sentence.realize_not]
        intro hMσ
        apply h
        have hM' : M ⊨ (T' ∪ insert σ (↑Δ : Set L[[ℕ]].Sentence)) := by
          refine ⟨fun τ hτ => ?_⟩
          rcases hτ with hTτ | (rfl | hΔτ)
          · exact Theory.realize_sentence_of_mem (T' ∪ (↑Δ : Set L[[ℕ]].Sentence)) (Or.inl hTτ)
          · exact hMσ
          · exact Theory.realize_sentence_of_mem (T' ∪ (↑Δ : Set L[[ℕ]].Sentence)) (Or.inr hΔτ)
        exact Theory.Model.isSatisfiable M
      have hM' : M ⊨ (T' ∪ (↑(insert σ.not Δ) : Set L[[ℕ]].Sentence)) := by
        refine ⟨fun τ hτ => ?_⟩
        rcases hτ with hTτ | hΔτ
        · exact Theory.realize_sentence_of_mem (T' ∪ (↑Δ : Set L[[ℕ]].Sentence)) (Or.inl hTτ)
        · rw [Finset.coe_insert] at hΔτ
          rcases hΔτ with rfl | hΔτ
          · exact hMnot
          · exact Theory.realize_sentence_of_mem (T' ∪ (↑Δ : Set L[[ℕ]].Sentence)) (Or.inr hΔτ)
      exact Theory.Model.isSatisfiable M
  have hSat_seq : ∀ m, (T' ∪ (SetLike.coe (Δseq m))).IsSatisfiable := by
    intro m
    induction m with
    | zero =>
      change (T' ∪ (↑(∅ : Finset L[[ℕ]].Sentence) : Set L[[ℕ]].Sentence)).IsSatisfiable
      rw [Finset.coe_empty, Set.union_empty]
      exact (Theory.isSatisfiable_onTheory_iff (lhomWithConstants_injective L ℕ)).2 hT
    | succ m ih =>
      change (T' ∪ (SetLike.coe (step m (Δseq m)))).IsSatisfiable
      dsimp only [step]
      split
      · exact hSat_decide ih
      · dsimp only [stepWitness]
        split_ifs with h
        · simpa [Finset.coe_insert] using exists_witness_extension (Δ := Δseq m) h
        · obtain ⟨M⟩ := ih
          have hMnot : M ⊨ (enumEx (m / 3)).ex.not := by
            rw [Sentence.realize_not]
            intro hMex
            apply h
            have hM' : M ⊨ (T' ∪ insert (enumEx (m / 3)).ex (SetLike.coe (Δseq m))) := by
              refine ⟨fun τ hτ => ?_⟩
              rcases hτ with hTτ | (rfl | hΔτ)
              · exact Theory.realize_sentence_of_mem (T' ∪ (SetLike.coe (Δseq m))) (Or.inl hTτ)
              · exact hMex
              · exact Theory.realize_sentence_of_mem (T' ∪ (SetLike.coe (Δseq m))) (Or.inr hΔτ)
            exact Theory.Model.isSatisfiable M
          have hM' : M ⊨ (T' ∪ (SetLike.coe (insert (enumEx (m / 3)).ex.not (Δseq m)))) := by
            refine ⟨fun τ hτ => ?_⟩
            rcases hτ with hTτ | hΔτ
            · exact Theory.realize_sentence_of_mem (T' ∪ (SetLike.coe (Δseq m))) (Or.inl hTτ)
            · rw [Finset.coe_insert] at hΔτ
              rcases hΔτ with rfl | hΔτ
              · exact hMnot
              · exact Theory.realize_sentence_of_mem (T' ∪ (SetLike.coe (Δseq m))) (Or.inr hΔτ)
          exact Theory.Model.isSatisfiable M
      · split
        · exact ih
        · rename_i ia _
          dsimp only [stepOmit]
          rw [dite_eq_left ih]
          have hSpec := Classical.choose_spec (exists_omission_extension (hP ia.1) ia.2 ih)
          simpa [Finset.coe_insert] using hSpec.2
  let Tbar : L[[ℕ]].Theory := T' ∪ ⋃ m, (SetLike.coe (Δseq m))
  have hTbar_sat : Tbar.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    have hex_stage : ∀ σ ∈ F, ∃ m, σ ∈ T' ∪ (SetLike.coe (Δseq m)) := by
      intro σ hσ
      rcases hF hσ with hTσ | hUσ
      · exact ⟨0, Or.inl hTσ⟩
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hUσ
        exact ⟨m, Or.inr hm⟩
    let Mstage : ℕ := F.attach.sup fun x => Classical.choose (hex_stage x.1 x.2)
    refine (hSat_seq Mstage).mono fun σ hσ => ?_
    have hle : Classical.choose (hex_stage σ hσ) ≤ Mstage :=
      Finset.le_sup (f := fun x : {x // x ∈ F} => Classical.choose (hex_stage x.1 x.2))
        (Finset.mem_attach F ⟨σ, hσ⟩)
    rcases Classical.choose_spec (hex_stage σ hσ) with hTσ | hΔσ
    · exact Or.inl hTσ
    · exact Or.inr (hMono hle hΔσ)
  have hTbar_max : Tbar.IsMaximal := by
    refine ⟨hTbar_sat, fun σ => ?_⟩
    obtain ⟨k, rfl⟩ := hEnumSent σ
    have hstep : Δseq (3 * k + 1) = stepDecide (Δseq (3 * k)) (enumSent k) := by
      change step (3 * k) (Δseq (3 * k)) = _
      have hmod : (3 * k) % 3 = 0 := by omega
      have hdiv : (3 * k) / 3 = k := by omega
      simp [step, hmod, hdiv]
    dsimp only [stepDecide] at hstep
    split_ifs at hstep
    · left
      refine Or.inr (Set.mem_iUnion.2 ⟨3 * k + 1, ?_⟩)
      rw [hstep]
      exact Finset.mem_insert_self _ _
    · right
      refine Or.inr (Set.mem_iUnion.2 ⟨3 * k + 1, ?_⟩)
      rw [hstep]
      exact Finset.mem_insert_self _ _
  have hTbar_wit : ∀ ψ : L[[ℕ]].BoundedFormula Empty 1,
      ψ.ex ∈ Tbar → ∃ c : ℕ, CraigInterpolation.instConstants ψ ![c] ∈ Tbar := by
    intro ψ hψ
    obtain ⟨k, rfl⟩ := hEnumEx ψ
    have hstep : Δseq (3 * k + 2) = stepWitness (Δseq (3 * k + 1)) (enumEx k) := by
      change step (3 * k + 1) (Δseq (3 * k + 1)) = _
      have hmod : (3 * k + 1) % 3 = 1 := by omega
      have hdiv : (3 * k + 1) / 3 = k := by omega
      simp [step, hmod, hdiv]
    dsimp only [stepWitness] at hstep
    split_ifs at hstep with h
    · refine ⟨((Δseq (3 * k + 1)).biUnion usedConstSent ∪ usedConstOne (enumEx k)).sup id + 1, ?_⟩
      refine Or.inr (Set.mem_iUnion.2 ⟨3 * k + 2, ?_⟩)
      rw [hstep]
      exact Finset.mem_insert_self _ _
    · exfalso
      have hneg : (enumEx k).ex.not ∈ Tbar := by
        refine Or.inr (Set.mem_iUnion.2 ⟨3 * k + 2, ?_⟩)
        rw [hstep]
        exact Finset.mem_insert_self _ _
      obtain ⟨M⟩ := hTbar_sat
      exact (Sentence.realize_not M).1 (Theory.realize_sentence_of_mem Tbar hneg)
        (Theory.realize_sentence_of_mem Tbar hψ)
  let s : Setoid ℕ :=
    { r := fun c₁ c₂ => ((L.con c₁).term.equal (L.con c₂).term : L[[ℕ]].Sentence) ∈ Tbar
      iseqv :=
        { refl := fun c => by
            apply hTbar_max.mem_of_models
            rw [Theory.models_sentence_iff]
            intro N
            simp [Sentence.Realize, Formula.realize_equal]
          symm := fun {c₁ c₂} h => by
            apply hTbar_max.mem_of_models
            rw [Theory.models_sentence_iff]
            intro N
            have hN := Theory.realize_sentence_of_mem Tbar h (M := N)
            simp only [Sentence.Realize, Formula.realize_equal] at hN ⊢
            exact hN.symm
          trans := fun {c₁ c₂ c₃} h₁ h₂ => by
            apply hTbar_max.mem_of_models
            rw [Theory.models_sentence_iff]
            intro N
            have hN₁ := Theory.realize_sentence_of_mem Tbar h₁ (M := N)
            have hN₂ := Theory.realize_sentence_of_mem Tbar h₂ (M := N)
            simp only [Sentence.Realize, Formula.realize_equal] at hN₁ hN₂ ⊢
            exact hN₁.trans hN₂ } }
  let ps : L[[ℕ]].Prestructure s :=
    CraigInterpolation.henkinPrestructure hTbar_max hTbar_wit s (fun _ _ => Iff.rfl)
  let _ : L[[ℕ]].Prestructure s := ps
  have hfun_ps : ∀ {n : ℕ} (f : L[[ℕ]].Functions n) (cs : Fin n → ℕ),
      (Term.func f (fun i => (L.con (cs i)).term)).equal
        (L.con (@Structure.funMap L[[ℕ]] ℕ ps.toStructure n f cs)).term ∈ Tbar :=
    fun f cs => (CraigInterpolation.henkin_witness_func hTbar_max hTbar_wit f cs).choose_spec
  let Q := Quotient s
  have _ : Countable Q := Quotient.mk'_surjective.countable
  have _ : Nonempty Q := ⟨⟦(0 : ℕ)⟧⟩
  have hQ_model_Tbar : Q ⊨ Tbar :=
    CraigInterpolation.henkin_model hTbar_max hTbar_wit s (fun _ _ => Iff.rfl)
      hfun_ps (fun _ _ => Iff.rfl)
  let Q_L : Theory.ModelType.{u, v, 0} T :=
    ((Theory.ModelType.of Tbar Q).subtheoryModel Set.subset_union_left).reduct
      (L.lhomWithConstants ℕ)
  have _ : Countable Q_L := inferInstanceAs (Countable Q)
  have _ : Small.{w} Q_L := Countable.toSmall Q_L
  let M_out : Theory.ModelType.{u, v, w} T := Q_L.shrink
  have hEquiv : Q_L ≃[L] M_out := (equivShrink Q_L).inducedStructureEquiv
  have hCount_out : Countable M_out := hEquiv.surjective.countable
  refine ⟨M_out, hCount_out, fun i => ?_⟩
  rw [← omitsType_iff_of_equiv hEquiv (P i).2]
  intro x hx
  have ha_ex : ∀ j : Fin (P i).1, ∃ c : ℕ, (⟦c⟧ : Q) = x j :=
    fun j => Quotient.exists_rep (x j)
  let a : Fin (P i).1 → ℕ := fun j => Classical.choose (ha_ex j)
  have ha_eq : ∀ j : Fin (P i).1, (⟦a j⟧ : Q) = x j :=
    fun j => Classical.choose_spec (ha_ex j)
  obtain ⟨k, hk⟩ := hEnumOmit (some ⟨i, a⟩)
  have hstep : Δseq (3 * k + 3) = stepOmit (Δseq (3 * k + 2)) ⟨i, a⟩ := by
    change step (3 * k + 2) (Δseq (3 * k + 2)) = _
    have hmod : (3 * k + 2) % 3 = 2 := by omega
    have hdiv : (3 * k + 2) / 3 = k := by omega
    simp [step, hmod, hdiv, hk]
  dsimp only [stepOmit] at hstep
  rw [dite_eq_left (hSat_seq (3 * k + 2))] at hstep
  set φ := Classical.choose (exists_omission_extension (hP i) a (hSat_seq (3 * k + 2)))
  have hφ_mem : φ ∈ (P i).2 :=
    (Classical.choose_spec (exists_omission_extension (hP i) a (hSat_seq (3 * k + 2)))).1
  have hneg_mem : ((L.lhomWithConstantsMap a).onSentence (Formula.equivSentence φ)).not ∈ Tbar := by
    refine Or.inr (Set.mem_iUnion.2 ⟨3 * k + 3, ?_⟩)
    rw [hstep]
    exact Finset.mem_insert_self _ _
  have hQ_neg : Q ⊨ ((L.lhomWithConstantsMap a).onSentence (Formula.equivSentence φ)).not :=
    Theory.realize_sentence_of_mem Tbar hneg_mem
  rw [Sentence.realize_not] at hQ_neg
  apply hQ_neg
  let str_Q_n : L[[Fin (P i).1]].Structure Q := (L.lhomWithConstantsMap a).reduct Q
  have hExp1 : @LHom.IsExpansionOn L[[Fin (P i).1]] L[[ℕ]] (L.lhomWithConstantsMap a)
      Q str_Q_n _ :=
    LHom.isExpansionOn_reduct (L.lhomWithConstantsMap a) Q
  rw [@LHom.realize_onSentence L[[Fin (P i).1]] L[[ℕ]] Q str_Q_n _
    (L.lhomWithConstantsMap a) hExp1 (Formula.equivSentence φ)]
  have hExp2 : @LHom.IsExpansionOn L L[[Fin (P i).1]] (L.lhomWithConstants (Fin (P i).1))
      Q Q_L.struc str_Q_n :=
    @LHom.IsExpansionOn.mk L L[[Fin (P i).1]] (L.lhomWithConstants (Fin (P i).1))
      Q Q_L.struc str_Q_n (fun _ _ => rfl) (fun _ _ => rfl)
  rw [@Formula.realize_equivSentence L Q Q_L.struc (Fin (P i).1) str_Q_n hExp2 φ]
  have hcon_x : (fun j : Fin (P i).1 =>
      @Language.constantMap L[[Fin (P i).1]] Q str_Q_n (L.con j)) = x := by
    funext j
    have h1 : @Language.constantMap L[[Fin (P i).1]] Q str_Q_n (L.con j) = (⟦a j⟧ : Q) :=
      CraigInterpolation.henkin_con_eq_mk hTbar_max s (fun _ _ => Iff.rfl) hfun_ps (a j)
    rw [h1, ha_eq j]
  rw [hcon_x]
  exact hx φ hφ_mem

/-- **Extended (Countable) Omitting Types Theorem (Henkin 1954; Orey 1956)** for an `ℕ`-indexed
family of non-isolated partial `n`-types over a satisfiable theory `T` in a countable language
`L`. -/
theorem exists_countable_model_omitting_types [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsSatisfiable)
    (P : ℕ → Σ n : ℕ, Set (L.Formula (Fin n)))
    (hP : ∀ k, ¬ IsIsolatedType T (P k).2) :
    ∃ M : Theory.ModelType.{u, v, w} T, Countable M ∧ ∀ k, OmitsType M (P k).2 :=
  exists_countable_model_omitting_family.{u, v, w} hT P hP

/-- **Omitting Types Theorem** (single-type corollary): any non-isolated partial `n`-type over a
satisfiable theory `T` in a countable language `L` is omitted by a countable model of `T`. -/
theorem exists_countable_model_omitting_type [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsSatisfiable) {n : ℕ} {p : Set (L.Formula (Fin n))} (hp : ¬ IsIsolatedType T p) :
    ∃ M : Theory.ModelType.{u, v, w} T, Countable M ∧ OmitsType M p := by
  obtain ⟨M, hCount, hOmit⟩ :=
    exists_countable_model_omitting_family.{u, v, w} hT (ι := Unit) (fun _ => ⟨n, p⟩) (fun _ => hp)
  exact ⟨M, hCount, hOmit ()⟩

/-- Any non-isolated complete `n`-type over a satisfiable theory `T` in a countable language `L` is
omitted by a countable model of `T`. -/
theorem exists_countable_model_omitting_completeType [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsSatisfiable) {n : ℕ} {p : T.CompleteType (Fin n)}
    (hp : ¬ IsIsolatedCompleteType T p) :
    ∃ M : Theory.ModelType.{u, v, w} T, Countable M ∧ p ∉ T.realizedTypes M (Fin n) := by
  obtain ⟨M, hCount, hOmit⟩ :=
    exists_countable_model_omitting_type.{u, v, w} hT hp
  exact ⟨M, hCount, (omitsType_completeTypeFormulaSet_iff p).1 hOmit⟩

/-- Every satisfiable theory in a countable language admits a countable model (in any target
universe `w`). -/
theorem exists_countable_model_of_isSatisfiable [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsSatisfiable) :
    ∃ M : Theory.ModelType.{u, v, w} T, Countable M := by
  obtain ⟨M, hCount, _⟩ :=
    exists_countable_model_omitting_family.{u, v, w} hT (ι := Empty) Empty.elim (fun e => Empty.elim e)
  exact ⟨M, hCount⟩

end StagewiseConstruction

end TruthMines.Core.ModelTheory.OmittingTypes
