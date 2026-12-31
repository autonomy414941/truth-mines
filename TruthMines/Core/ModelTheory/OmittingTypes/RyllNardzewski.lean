/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.ModelTheory.Equivalence
public import Mathlib.Topology.Connected.Separation
public import TruthMines.Core.ModelTheory.OmittingTypes.AtomicAndPrime

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.OmittingTypes

open FirstOrder FirstOrder.Language Set TopologicalSpace Cardinal

universe u v w w₁ w₂

/-!
# The Ryll-Nardzewski–Engeler–Svenonius Theorem (1959)

This module formalizes the **Ryll-Nardzewski–Engeler–Svenonius Theorem** characterizing
$\aleph_0$-categorical complete first-order theories in countable languages (Ryll-Nardzewski 1959;
Engeler 1959; Svenonius 1959; Marker §4.4; Chang & Keisler §2.3; Hodges §7.3).

## Main Definitions

- `LindenbaumTarski T n`: the Lindenbaum–Tarski quotient of `L.Formula (Fin n)` modulo
  `T`-equivalence (`FirstOrder.Language.Theory.iffSetoid`).
- `CountablyCategorical T`: any two countable models `M, N : Theory.ModelType.{u, v, max u v} T`
  are `L`-isomorphic.

## Main Results

- `exists_countable_model_realizing_completeType`: every complete `n`-type over `T` in a countable
  language is realized in some countable model of `T`.
- `forall_infinite_iff_exists_infinite`: a complete theory has no finite models iff it has an
  infinite model.
- `aleph0_categorical_iff_countablyCategorical`: for a complete theory with no finite models,
  Mathlib's `(Cardinal.aleph0 : Cardinal.{w}).Categorical T` (in any universe `w`) is equivalent
  to `CountablyCategorical T`.
- `isCompact_univ_completeType`, `discreteTopology_completeType_iff_forall_isolated`,
  `finite_completeType_iff_forall_isolated`, `finite_completeType_iff_finite_lindenbaumTarski`:
  topological and algebraic equivalences on Stone spaces and Lindenbaum–Tarski algebras.
- `ryll_nardzewski_tfae` (and direct equivalences `aleph0_categorical_iff_finite_completeType`,
  `aleph0_categorical_iff_forall_isolated`, `aleph0_categorical_iff_discreteTopology_completeType`,
  `aleph0_categorical_iff_forall_countable_atomic`,
  `aleph0_categorical_iff_finite_lindenbaumTarski`): the full 5-way equivalence for any complete
  theory `T` in a countable language `L` having no finite models (equivalently having an infinite
  model).
-/

section Helpers

variable {L : Language.{u, v}} (T : L.Theory)

/-- The Lindenbaum–Tarski algebra of `n`-ary formulas modulo `T`-equivalence
(`FirstOrder.Language.Theory.iffSetoid`). -/
abbrev LindenbaumTarski (n : ℕ) : Type max u v :=
  Quotient (T.iffSetoid (α := Fin n) (n := 0))

/-- All countable models of `T` in `Theory.ModelType.{u, v, max u v} T` are `L`-isomorphic. -/
def CountablyCategorical : Prop :=
  ∀ M N : Theory.ModelType.{u, v, max u v} T, Countable M → Countable N → Nonempty (M ≃[L] N)

variable {T}

/-- Every complete `n`-type over a theory `T` in a countable language `L` is realized in some
countable model of `T` (in any target universe `w`). -/
theorem exists_countable_model_realizing_completeType [Countable L.Symbols] {n : ℕ}
    (p : T.CompleteType (Fin n)) :
    ∃ M : Theory.ModelType.{u, v, w} T, Countable M ∧ p ∈ T.realizedTypes M (Fin n) := by
  obtain ⟨M, hCount⟩ :=
    exists_countable_model_of_isSatisfiable.{u, v, w} (L := L[[Fin n]]) p.isMaximal.1
  let M_L : Theory.ModelType.{u, v, w} T :=
    (M.subtheoryModel p.subset).reduct (L.lhomWithConstants (Fin n))
  let v : Fin n → M_L := fun i => @Language.constantMap L[[Fin n]] M M.struc (L.con i)
  refine ⟨M_L, hCount, v, ?_⟩
  refine SetLike.ext fun ψ => ?_
  rw [Theory.CompleteType.mem_typeOf]
  have h1 : (Formula.equivSentence.symm ψ).Realize (M := M_L) v ↔ M ⊨ ψ :=
    @Formula.realize_equivSentence_symm_con L M M_L.struc (Fin n) M.struc
      (LHom.isExpansionOn_reduct (L.lhomWithConstants (Fin n)) M) ψ
  rw [h1]
  have h2 : M ⊨ ψ ↔ (p : L[[Fin n]].Theory) ⊨ᵇ ψ :=
    p.isMaximal.isComplete.realize_sentence_iff ψ M
  exact h2.trans (p.isMaximal.mem_iff_models ψ).symm

/-- For a complete theory `T`, having no finite models is equivalent to having an infinite model. -/
theorem forall_infinite_iff_exists_infinite (hT : T.IsComplete) :
    (∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) ↔
      (∃ M : Theory.ModelType.{u, v, max u v} T, Infinite M) := by
  constructor
  · intro h
    obtain ⟨M⟩ := hT.1
    exact ⟨M, h M⟩
  · rintro ⟨M, hM⟩ N
    have hEq : M ≅[L] N := hT.models_elementarily_equivalent M N
    exact (L.model_infiniteTheory_iff (M := N)).1
      (hEq.theory_model_iff.1 ((L.model_infiniteTheory_iff (M := M)).2 hM))

/-- If `T` is complete and has no finite models in `ModelType.{u, v, max u v}`, then every
nonempty model of `T` in any universe `w` is infinite. -/
theorem infinite_of_isComplete_of_forall_infinite (hT : T.IsComplete)
    (hInf : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M)
    (N : Type w) [L.Structure N] [Nonempty N] [N ⊨ T] : Infinite N := by
  obtain ⟨M⟩ := hT.1
  have hEq : M ≅[L] N := hT.models_elementarily_equivalent M N
  exact (L.model_infiniteTheory_iff (M := N)).1
    (hEq.theory_model_iff.1 ((L.model_infiniteTheory_iff (M := M)).2 (hInf M)))

/-- Universe-polymorphic form of `CountablyCategorical`: when `CountablyCategorical T` holds, any
two countable nonempty models of `T` in arbitrary universes `w₁, w₂` are `L`-isomorphic. -/
theorem CountablyCategorical.nonempty_equiv (hCat : CountablyCategorical T)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (hM : Countable M) (hN : Countable N) :
    Nonempty (M ≃[L] N) := by
  let M_mod : Theory.ModelType.{u, v, w₁} T := Theory.ModelType.of T M
  let N_mod : Theory.ModelType.{u, v, w₂} T := Theory.ModelType.of T N
  have _ : Countable M_mod := hM
  have _ : Countable N_mod := hN
  have _ : Small.{max u v} M_mod := Countable.toSmall M_mod
  have _ : Small.{max u v} N_mod := Countable.toSmall N_mod
  let M' : Theory.ModelType.{u, v, max u v} T := M_mod.shrink
  let N' : Theory.ModelType.{u, v, max u v} T := N_mod.shrink
  let _ : L.Structure (Shrink.{max u v} M_mod) := M'.struc
  let _ : L.Structure (Shrink.{max u v} N_mod) := N'.struc
  let eM : M ≃[L] M' := _root_.Equiv.inducedStructureEquiv (L := L) (equivShrink M_mod)
  let eN : N ≃[L] N' := _root_.Equiv.inducedStructureEquiv (L := L) (equivShrink N_mod)
  have hM' : Countable M' := eM.surjective.countable
  have hN' : Countable N' := eN.surjective.countable
  obtain ⟨e⟩ := hCat M' N' hM' hN'
  exact ⟨(eN.symm.comp e).comp eM⟩

/-- For a complete theory `T` with no finite models, Mathlib's
`(Cardinal.aleph0 : Cardinal.{w}).Categorical T` (in any universe `w`) is equivalent to
`CountablyCategorical T`. -/
theorem aleph0_categorical_iff_countablyCategorical (hT : T.IsComplete)
    (hInf : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) :
    (Cardinal.aleph0 : Cardinal.{w}).Categorical T ↔ CountablyCategorical T := by
  constructor
  · intro hCat M N hM hN
    have _ : Small.{w} M := Countable.toSmall M
    have _ : Small.{w} N := Countable.toSmall N
    let M' : Theory.ModelType.{u, v, w} T := M.shrink
    let N' : Theory.ModelType.{u, v, w} T := N.shrink
    let _ : L.Structure (Shrink.{w} M) := M'.struc
    let _ : L.Structure (Shrink.{w} N) := N'.struc
    let eM : M ≃[L] M' := _root_.Equiv.inducedStructureEquiv (L := L) (equivShrink M)
    let eN : N ≃[L] N' := _root_.Equiv.inducedStructureEquiv (L := L) (equivShrink N)
    have hCountM' : Countable M' := eM.surjective.countable
    have hCountN' : Countable N' := eN.surjective.countable
    have hInfM' : Infinite M' := infinite_of_isComplete_of_forall_infinite hT hInf M'
    have hInfN' : Infinite N' := infinite_of_isComplete_of_forall_infinite hT hInf N'
    have hCardM' : #M' = ℵ₀ :=
      le_antisymm (Cardinal.mk_le_aleph0) (Cardinal.aleph0_le_mk_iff.2 hInfM')
    have hCardN' : #N' = ℵ₀ :=
      le_antisymm (Cardinal.mk_le_aleph0) (Cardinal.aleph0_le_mk_iff.2 hInfN')
    obtain ⟨e⟩ := hCat M' N' hCardM' hCardN'
    exact ⟨(eN.symm.comp e).comp eM⟩
  · intro hCat M N hM hN
    have hCountM : Countable M := Cardinal.mk_le_aleph0_iff.1 (le_of_eq hM)
    have hCountN : Countable N := Cardinal.mk_le_aleph0_iff.1 (le_of_eq hN)
    exact hCat.nonempty_equiv hCountM hCountN

end Helpers

/-! ### Topological and Lindenbaum–Tarski Equivalences -/

section StoneAndLindenbaum

variable {L : Language.{u, v}} {T : L.Theory}

/-- Compactness of the Stone space `CompleteType T α`, proved directly from first-order
compactness (`Theory.isSatisfiable_iff_isFinitelySatisfiable`) via basic clopen covers (stated as
a theorem rather than an orphan instance). -/
theorem isCompact_univ_completeType {α : Type w} :
    IsCompact (Set.univ : Set (T.CompleteType α)) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hOpen hCover
  have hElem : ∀ p : T.CompleteType α,
      ∃ i : ι, ∃ φ : L[[α]].Sentence, p ∈ T.typesWith φ ∧ T.typesWith φ ⊆ U i := by
    intro p
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hCover (Set.mem_univ p))
    obtain ⟨_, ⟨φ, rfl⟩, hpφ, hφU⟩ :=
      CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff.1 (hOpen i) p hi
    exact ⟨i, φ, hpφ, hφU⟩
  let idx : T.CompleteType α → ι := fun p => Classical.choose (hElem p)
  let sent : T.CompleteType α → L[[α]].Sentence := fun p => Classical.choose (Classical.choose_spec (hElem p))
  have hMem : ∀ p, p ∈ T.typesWith (sent p) :=
    fun p => (Classical.choose_spec (Classical.choose_spec (hElem p))).1
  have hSub : ∀ p, T.typesWith (sent p) ⊆ U (idx p) :=
    fun p => (Classical.choose_spec (Classical.choose_spec (hElem p))).2
  let S : L[[α]].Theory := Set.range fun p => (sent p).not
  have hUnsat : ¬ ((L.lhomWithConstants α).onTheory T ∪ S).IsSatisfiable := by
    rw [← Theory.CompleteType.setOfPred_subset_eq_empty_iff]
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    have hneg : (sent q).not ∈ q := hq ⟨q, rfl⟩
    exact (q.not_mem_iff (sent q)).1 hneg (hMem q)
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at hUnsat
  simp only [not_forall] at hUnsat
  obtain ⟨F, hFsub, hFunsat⟩ := hUnsat
  let F_S : Finset L[[α]].Sentence := F.filter (fun σ => σ ∈ S)
  have hPick : ∀ σ ∈ F_S, ∃ p : T.CompleteType α, (sent p).not = σ :=
    fun σ hσ => (Finset.mem_filter.1 hσ).2
  let t : Finset ι := F_S.attach.image fun x => idx (Classical.choose (hPick x.1 x.2))
  refine ⟨t, fun q _ => ?_⟩
  by_contra hNotCover
  apply hFunsat
  refine q.isMaximal.1.mono fun σ hσ => ?_
  rcases hFsub hσ with hTσ | hSσ
  · exact q.subset hTσ
  · have hσFS : σ ∈ F_S := Finset.mem_filter.2 ⟨hσ, hSσ⟩
    let p : T.CompleteType α := Classical.choose (hPick σ hσFS)
    have hp_eq : (sent p).not = σ := Classical.choose_spec (hPick σ hσFS)
    have hidx_mem : idx p ∈ t :=
      Finset.mem_image.2 ⟨⟨σ, hσFS⟩, Finset.mem_attach _ _, rfl⟩
    have hq_not_U : q ∉ U (idx p) := by
      intro hqU
      exact hNotCover (Set.mem_iUnion₂.2 ⟨idx p, hidx_mem, hqU⟩)
    have hq_not_sent : sent p ∉ q := fun h => hq_not_U (hSub p h)
    rw [← hp_eq]
    exact (q.not_mem_iff (sent p)).2 hq_not_sent

/-- Every complete `n`-type is isolated if and only if the Stone space `CompleteType T (Fin n)`
carries the discrete topology. -/
theorem discreteTopology_completeType_iff_forall_isolated (n : ℕ) :
    DiscreteTopology (T.CompleteType (Fin n)) ↔
      ∀ p : T.CompleteType (Fin n), IsIsolatedCompleteType T p := by
  rw [discreteTopology_iff_forall_isOpen]
  constructor
  · intro h p
    exact (isIsolatedCompleteType_iff_isOpen_singleton p).2 (h {p})
  · intro h s
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    exact ⟨{p}, Set.singleton_subset_iff.2 hp,
      (isIsolatedCompleteType_iff_isOpen_singleton p).1 (h p), rfl⟩

/-- `CompleteType T (Fin n)` is finite if and only if every complete `n`-type is isolated. -/
theorem finite_completeType_iff_forall_isolated (n : ℕ) :
    Finite (T.CompleteType (Fin n)) ↔
      ∀ p : T.CompleteType (Fin n), IsIsolatedCompleteType T p := by
  rw [← discreteTopology_completeType_iff_forall_isolated]
  constructor
  · intro _
    exact Finite.instDiscreteTopology
  · intro _
    exact Set.finite_univ_iff.1 (isCompact_iff_finite.1 (isCompact_univ_completeType (T := T)))

/-- The Stone map sending an equivalence class of `n`-ary formulas modulo `T` to its clopen set
in `CompleteType T (Fin n)`. -/
private def lindenbaumToClopen (T : L.Theory) (n : ℕ) :
    LindenbaumTarski T n → Set (T.CompleteType (Fin n)) :=
  Quotient.lift (fun φ : L.Formula (Fin n) => T.typesWith (Formula.equivSentence φ))
    (fun φ ψ (h : φ ⇔[T] ψ) => by
      ext p
      simp only [Theory.CompleteType.mem_typesWith_iff]
      have himp1 : (L.lhomWithConstants (Fin n)).onTheory T ⊨ᵇ
          (Formula.equivSentence φ).imp (Formula.equivSentence ψ) :=
        Theory.models_formula_iff_onTheory_models_equivSentence.1 h.mp
      have himp2 : (L.lhomWithConstants (Fin n)).onTheory T ⊨ᵇ
          (Formula.equivSentence ψ).imp (Formula.equivSentence φ) :=
        Theory.models_formula_iff_onTheory_models_equivSentence.1 h.mpr
      have hp1 : (Formula.equivSentence φ).imp (Formula.equivSentence ψ) ∈ p :=
        p.mem_of_models himp1
      have hp2 : (Formula.equivSentence ψ).imp (Formula.equivSentence φ) ∈ p :=
        p.mem_of_models himp2
      rw [← SetLike.mem_coe, p.isMaximal.mem_iff_models, Theory.models_sentence_iff] at hp1 hp2
      constructor
      · intro hφ
        rw [← SetLike.mem_coe, p.isMaximal.mem_iff_models, Theory.models_sentence_iff] at hφ ⊢
        intro M
        exact ((Sentence.realize_imp M).1 (hp1 M)) (hφ M)
      · intro hψ
        rw [← SetLike.mem_coe, p.isMaximal.mem_iff_models, Theory.models_sentence_iff] at hψ ⊢
        intro M
        exact ((Sentence.realize_imp M).1 (hp2 M)) (hψ M))

private lemma lindenbaumToClopen_injective (T : L.Theory) (n : ℕ) :
    Function.Injective (lindenbaumToClopen T n) := by
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun φ ψ h => ?_) hxy
  apply Quotient.sound
  change φ ⇔[T] ψ
  rw [Theory.Iff, Theory.models_formula_iff]
  intro M v
  rw [Formula.realize_iff]
  have hp : T.typeOf v ∈ T.typesWith (Formula.equivSentence φ) ↔
      T.typeOf v ∈ T.typesWith (Formula.equivSentence ψ) := by
    change T.typeOf v ∈ lindenbaumToClopen T n ⟦φ⟧ ↔ T.typeOf v ∈ lindenbaumToClopen T n ⟦ψ⟧
    rw [h]
  simpa only [Theory.CompleteType.mem_typesWith_iff, Theory.CompleteType.formula_mem_typeOf] using hp

/-- The dual map sending a complete `n`-type to its ultrafilter of equivalence classes in the
Lindenbaum–Tarski algebra `LindenbaumTarski T n`. -/
private def completeTypeToFilter (T : L.Theory) (n : ℕ) (p : T.CompleteType (Fin n)) :
    Set (LindenbaumTarski T n) :=
  Quotient.lift (fun φ : L.Formula (Fin n) => Formula.equivSentence φ ∈ p)
    (fun φ ψ (h : φ ⇔[T] ψ) => by
      apply propext
      have hset : T.typesWith (Formula.equivSentence φ) = T.typesWith (Formula.equivSentence ψ) :=
        congrArg (lindenbaumToClopen T n) (Quotient.sound h)
      have hp : p ∈ T.typesWith (Formula.equivSentence φ) ↔
          p ∈ T.typesWith (Formula.equivSentence ψ) := by rw [hset]
      exact hp)

private lemma completeTypeToFilter_injective (T : L.Theory) (n : ℕ) :
    Function.Injective (completeTypeToFilter T n) := by
  intro p q hpq
  refine SetLike.ext fun ψ => ?_
  have hmem : (⟦Formula.equivSentence.symm ψ⟧ : LindenbaumTarski T n) ∈
      completeTypeToFilter T n p ↔
      (⟦Formula.equivSentence.symm ψ⟧ : LindenbaumTarski T n) ∈
      completeTypeToFilter T n q := by rw [hpq]
  change (Formula.equivSentence (Formula.equivSentence.symm ψ) ∈ p) ↔
    (Formula.equivSentence (Formula.equivSentence.symm ψ) ∈ q) at hmem
  rwa [Equiv.apply_symm_apply] at hmem

/-- `CompleteType T (Fin n)` is finite if and only if the Lindenbaum–Tarski quotient
`LindenbaumTarski T n` is finite. -/
theorem finite_completeType_iff_finite_lindenbaumTarski (n : ℕ) :
    Finite (T.CompleteType (Fin n)) ↔ Finite (LindenbaumTarski T n) :=
  ⟨fun _ => Finite.of_injective (lindenbaumToClopen T n) (lindenbaumToClopen_injective T n),
    fun _ => Finite.of_injective (completeTypeToFilter T n) (completeTypeToFilter_injective T n)⟩

end StoneAndLindenbaum

/-! ### The Ryll-Nardzewski–Engeler–Svenonius Theorem -/

section RyllNardzewskiTheorem

variable {L : Language.{u, v}} {T : L.Theory}

/-- Core 5-way equivalence (without needing the no-finite-models hypothesis): for any complete
theory `T` in a countable language `L`, the following five conditions are equivalent:
1. Any two countable models of `T` are `L`-isomorphic (`CountablyCategorical T`).
2. `CompleteType T (Fin n)` is finite for every `n : ℕ`.
3. Every complete `n`-type over `T` is isolated for every `n : ℕ`.
4. Every countable model of `T` is atomic.
5. The Lindenbaum–Tarski quotient `LindenbaumTarski T n` is finite for every `n : ℕ`. -/
theorem countablyCategorical_tfae [Countable L.Symbols] (hT : T.IsComplete) :
    List.TFAE
      [ CountablyCategorical T,
        ∀ n : ℕ, Finite (T.CompleteType (Fin n)),
        ∀ n : ℕ, ∀ p : T.CompleteType (Fin n), IsIsolatedCompleteType T p,
        ∀ M : Theory.ModelType.{u, v, max u v} T, Countable M → IsAtomicModel T M,
        ∀ n : ℕ, Finite (LindenbaumTarski T n) ] := by
  tfae_have 1 → 3 := by
    intro hCat n p
    by_contra hNotIso
    obtain ⟨M₁, hCount₁, hOmit⟩ :=
      exists_countable_model_omitting_completeType.{u, v, max u v} hT.1 hNotIso
    obtain ⟨M₂, hCount₂, a, ha⟩ :=
      exists_countable_model_realizing_completeType.{u, v, max u v} p
    obtain ⟨e⟩ := hCat M₂ M₁ hCount₂ hCount₁
    apply hOmit
    refine ⟨e ∘ a, ?_⟩
    rw [← Equiv.coe_toElementaryEmbedding e, typeOf_comp_elementaryEmbedding e.toElementaryEmbedding a,
      ha]
  tfae_have 3 → 4 := fun hIso M _ n a => hIso n (T.typeOf a)
  tfae_have 4 → 1 := fun hAt M N hM hN =>
    nonempty_equiv_of_isAtomicModel hT hM hN (hAt M hM) (hAt N hN)
  tfae_have 2 ↔ 3 := forall_congr' fun n => finite_completeType_iff_forall_isolated n
  tfae_have 2 ↔ 5 := forall_congr' fun n => finite_completeType_iff_finite_lindenbaumTarski n
  tfae_finish

/-- **The Ryll-Nardzewski–Engeler–Svenonius Theorem (1959)**: for any complete theory `T` in a
countable language `L` having no finite models (equivalently having an infinite model; see
`forall_infinite_iff_exists_infinite`), the following five conditions are equivalent (for any
cardinal universe `w`):
1. `T` is `ℵ₀`-categorical (`(Cardinal.aleph0 : Cardinal.{w}).Categorical T`).
2. `CompleteType T (Fin n)` is finite for every `n : ℕ`.
3. Every complete `n`-type over `T` is isolated for every `n : ℕ` (equivalently
   `DiscreteTopology (T.CompleteType (Fin n))` for every `n : ℕ`).
4. Every countable model of `T` is atomic.
5. The Lindenbaum–Tarski quotient `LindenbaumTarski T n` of `L.Formula (Fin n)` modulo `⇔[T]`
   is finite for every `n : ℕ`. -/
theorem ryll_nardzewski_tfae [Countable L.Symbols] (hT : T.IsComplete)
    (hInf : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) :
    List.TFAE
      [ (Cardinal.aleph0 : Cardinal.{w}).Categorical T,
        ∀ n : ℕ, Finite (T.CompleteType (Fin n)),
        ∀ n : ℕ, ∀ p : T.CompleteType (Fin n), IsIsolatedCompleteType T p,
        ∀ M : Theory.ModelType.{u, v, max u v} T, Countable M → IsAtomicModel T M,
        ∀ n : ℕ, Finite (LindenbaumTarski T n) ] := by
  have h0 : (Cardinal.aleph0 : Cardinal.{w}).Categorical T ↔ CountablyCategorical T :=
    aleph0_categorical_iff_countablyCategorical.{u, v, w} hT hInf
  have hCore := countablyCategorical_tfae hT
  tfae_have 1 ↔ 2 := h0.trans (hCore.out 1 2)
  tfae_have 1 ↔ 3 := h0.trans (hCore.out 1 3)
  tfae_have 1 ↔ 4 := h0.trans (hCore.out 1 4)
  tfae_have 1 ↔ 5 := h0.trans (hCore.out 1 5)
  tfae_finish

/-- Ryll-Nardzewski (1 ↔ 2): `T` is `ℵ₀`-categorical iff `CompleteType T (Fin n)` is finite for
every `n : ℕ`. -/
theorem aleph0_categorical_iff_finite_completeType [Countable L.Symbols] (hT : T.IsComplete)
    (hInf : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) :
    (Cardinal.aleph0 : Cardinal.{w}).Categorical T ↔
      ∀ n : ℕ, Finite (T.CompleteType (Fin n)) :=
  (ryll_nardzewski_tfae.{u, v, w} hT hInf).out 1 2

/-- Ryll-Nardzewski (1 ↔ 3): `T` is `ℵ₀`-categorical iff every complete `n`-type over `T` is
isolated for every `n : ℕ`. -/
theorem aleph0_categorical_iff_forall_isolated [Countable L.Symbols] (hT : T.IsComplete)
    (hInf : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) :
    (Cardinal.aleph0 : Cardinal.{w}).Categorical T ↔
      ∀ n : ℕ, ∀ p : T.CompleteType (Fin n), IsIsolatedCompleteType T p :=
  (ryll_nardzewski_tfae.{u, v, w} hT hInf).out 1 3

/-- Ryll-Nardzewski (topological form): `T` is `ℵ₀`-categorical iff `CompleteType T (Fin n)` is
discrete for every `n : ℕ`. -/
theorem aleph0_categorical_iff_discreteTopology_completeType [Countable L.Symbols]
    (hT : T.IsComplete) (hInf : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) :
    (Cardinal.aleph0 : Cardinal.{w}).Categorical T ↔
      ∀ n : ℕ, DiscreteTopology (T.CompleteType (Fin n)) :=
  (aleph0_categorical_iff_forall_isolated.{u, v, w} hT hInf).trans
    (forall_congr' fun n => (discreteTopology_completeType_iff_forall_isolated n).symm)

/-- Ryll-Nardzewski (1 ↔ 4): `T` is `ℵ₀`-categorical iff every countable model of `T` is atomic. -/
theorem aleph0_categorical_iff_forall_countable_atomic [Countable L.Symbols] (hT : T.IsComplete)
    (hInf : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) :
    (Cardinal.aleph0 : Cardinal.{w}).Categorical T ↔
      ∀ M : Theory.ModelType.{u, v, max u v} T, Countable M → IsAtomicModel T M :=
  (ryll_nardzewski_tfae.{u, v, w} hT hInf).out 1 4

/-- Ryll-Nardzewski (1 ↔ 5): `T` is `ℵ₀`-categorical iff the Lindenbaum–Tarski quotient
`LindenbaumTarski T n` is finite for every `n : ℕ`. -/
theorem aleph0_categorical_iff_finite_lindenbaumTarski [Countable L.Symbols] (hT : T.IsComplete)
    (hInf : ∀ M : Theory.ModelType.{u, v, max u v} T, Infinite M) :
    (Cardinal.aleph0 : Cardinal.{w}).Categorical T ↔
      ∀ n : ℕ, Finite (LindenbaumTarski T n) :=
  (ryll_nardzewski_tfae.{u, v, w} hT hInf).out 1 5

/-- Variant of `ryll_nardzewski_tfae` assuming existence of an infinite model of `T` (equivalent
to having no finite models for a complete theory by `forall_infinite_iff_exists_infinite`). -/
theorem ryll_nardzewski_tfae_of_exists_infinite [Countable L.Symbols] (hT : T.IsComplete)
    (hInf : ∃ M : Theory.ModelType.{u, v, max u v} T, Infinite M) :
    List.TFAE
      [ (Cardinal.aleph0 : Cardinal.{w}).Categorical T,
        ∀ n : ℕ, Finite (T.CompleteType (Fin n)),
        ∀ n : ℕ, ∀ p : T.CompleteType (Fin n), IsIsolatedCompleteType T p,
        ∀ M : Theory.ModelType.{u, v, max u v} T, Countable M → IsAtomicModel T M,
        ∀ n : ℕ, Finite (LindenbaumTarski T n) ] :=
  ryll_nardzewski_tfae.{u, v, w} hT ((forall_infinite_iff_exists_infinite hT).2 hInf)

end RyllNardzewskiTheorem

end TruthMines.Core.ModelTheory.OmittingTypes
