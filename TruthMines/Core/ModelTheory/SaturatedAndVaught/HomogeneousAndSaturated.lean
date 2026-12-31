/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.DirectLimit
public import TruthMines.Core.ModelTheory.OmittingTypes.RyllNardzewski
public import TruthMines.Core.ModelTheory.SaturatedAndVaught.EhrenfeuchtFraisse

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.SaturatedAndVaught

open FirstOrder FirstOrder.Language Set
open TruthMines.Core.ModelTheory.OmittingTypes

universe u v w w' w₁

/-!
# Countable Homogeneous and Countable Saturated Models

This module formalizes countable elementary homogeneity, countable ($\omega$-)saturation,
homogeneity and $\omega$-universality of countably saturated models, uniqueness of countable
saturated models, the Tarski–Vaught Elementary Chain Theorem for Mathlib's `DirectLimit`, and
the existence criterion for countable saturated models (Marker §4.2–4.3, Thm 4.3.7; Hodges
§10.1; Chang & Keisler §2.3 & §5.1).

## Main Definitions

- `paramTheory L M a`: the complete theory `Th(M, a)` of `M` expanded by constants for a finite
  tuple `a : Fin n → M` in `L[[Fin n]]`.
- `withConstantsAddLEquiv L n m`: canonical language equivalence
  `L[[Fin n]][[Fin m]] ≃ᴸ L[[Fin (n + m)]]`.
- `IsCountablyHomogeneous L M`: countable elementary homogeneity (every finite partial
  elementary map extends by one element; distinct from Mathlib's quantifier-free
  `IsUltrahomogeneous`).
- `IsCountablySaturated L M`: countable ($\omega$-)saturation (for every finite tuple
  `a : Fin n → M`, every complete `1`-type over `Th(M, a)` is realized in `M`).

## Main Results

- `exists_equiv_extending_of_isCountablyHomogeneous`, `isCountablyHomogeneous_iff_exists_equiv`:
  in a countable structure, countable homogeneity is equivalent to extending every finite
  partial elementary map to an automorphism `M ≃[L] M`.
- `isCountablyHomogeneous_of_isAtomicModel`: every atomic model is countably homogeneous.
- `isCountablySaturated_iff_snoc_typeOf`: characterization of countable saturation in terms of
  realizing `(n + 1)`-types extending `T.typeOf a`.
- `isCountablySaturated_withConstants`: expanding a countably saturated model by finitely many
  parameters preserves countable saturation.
- `isCountablyHomogeneous_of_isCountablySaturated`: every countably saturated model is
  countably homogeneous.
- `nonempty_elementaryEmbedding_of_isCountablySaturated`: $\omega$-universality of countably
  saturated models (every countable elementarily equivalent model elementarily embeds into it).
- `completeType_realized_of_isCountablySaturated`: every complete `n`-type over a complete
  theory `T` is realized in every countably saturated model of `T`.
- `nonempty_equiv_of_isCountablySaturated`: uniqueness of countable saturated models
  (Marker Thm 4.3.7(a)).
- `elementaryChainOf`: Tarski–Vaught Elementary Chain Theorem for directed systems of
  elementary embeddings (`Language.DirectLimit`).
- `exists_countablySaturated_iff_countable_types`: Marker Thm 4.3.7(b) — a complete theory `T`
  in a countable language admits a countable saturated model iff `CompleteType T (Fin n)` is
  countable for every `n : ℕ`.
-/

/-! ### Parameter Expansions and Iterated Constant Languages -/

section ParameterExpansions

variable {L : Language.{u, v}}

private lemma lhom_comp_onSentence {L₁ L₂ L₃ : Language} (φ : L₂ →ᴸ L₃) (ψ : L₁ →ᴸ L₂)
    (σ : L₁.Sentence) : (φ.comp ψ).onSentence σ = φ.onSentence (ψ.onSentence σ) :=
  congrFun (LHom.comp_onBoundedFormula φ ψ) σ

private lemma lhom_id_onSentence {L₁ : Language} (σ : L₁.Sentence) :
    (LHom.id L₁).onSentence σ = σ :=
  congrFun (LHom.id_onBoundedFormula (L := L₁)) σ

private lemma lhom_onSentence_not {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂) (σ : L₁.Sentence) :
    φ.onSentence σ.not = (φ.onSentence σ).not := rfl

private lemma lhomWithConstantsMap_comp_lhom (L : Language.{u, v}) {α β : Type*} (f : α → β) :
    (L.lhomWithConstantsMap f).comp (L.lhomWithConstants α) = L.lhomWithConstants β := by
  ext k g
  · cases k <;> rfl
  · rfl

/-- The complete theory `Th(M, a)` of `M` expanded by constant symbols for a finite parameter
tuple `a : Fin n → M` in the language `L[[Fin n]]`. -/
abbrev paramTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ} (a : Fin n → M) :
    L[[Fin n]].Theory :=
  @Language.completeTheory L[[Fin n]] M
    (@Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure a))

theorem paramTheory_isComplete (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M]
    {n : ℕ} (a : Fin n → M) : (paramTheory L M a).IsComplete :=
  @Language.completeTheory.isComplete L[[Fin n]] M
    (@Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure a)) _

theorem mem_paramTheory_iff {M : Type w} [L.Structure M] {n : ℕ} (a : Fin n → M)
    (φ : L[[Fin n]].Sentence) :
    φ ∈ paramTheory L M a ↔ (Formula.equivSentence.symm φ).Realize a := by
  let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
  change M ⊨ φ ↔ _
  exact (Formula.realize_equivSentence_symm M φ a).symm

theorem formula_mem_paramTheory_iff {M : Type w} [L.Structure M] {n : ℕ} (a : Fin n → M)
    (φ : L.Formula (Fin n)) :
    Formula.equivSentence φ ∈ paramTheory L M a ↔ φ.Realize a := by
  rw [mem_paramTheory_iff, Equiv.symm_apply_apply]

/-- Canonical language equivalence `L[[Fin n]][[Fin m]] ≃ᴸ L[[Fin (n + m)]]` identifying the
first `n` constants with `Fin.castAdd m` and the next `m` constants with `Fin.natAdd n`. -/
def withConstantsAddLEquiv (L : Language.{u, v}) (n m : ℕ) :
    L[[Fin n]][[Fin m]] ≃ᴸ L[[Fin (n + m)]] where
  toLHom :=
    { onFunction := fun {k} f =>
        match k, f with
        | 0, Sum.inl (Sum.inl g) => Sum.inl g
        | 0, Sum.inl (Sum.inr i) => Sum.inr (Fin.castAdd m i)
        | 0, Sum.inr j => Sum.inr (Fin.natAdd n j)
        | _ + 1, Sum.inl (Sum.inl g) => Sum.inl g
        | _ + 1, Sum.inl (Sum.inr e) => PEmpty.elim e
        | _ + 1, Sum.inr e => PEmpty.elim e
      onRelation := fun {_} r =>
        match r with
        | Sum.inl (Sum.inl R) => Sum.inl R
        | Sum.inl (Sum.inr e) => Empty.elim e
        | Sum.inr e => Empty.elim e }
  invLHom :=
    { onFunction := fun {k} f =>
        match k, f with
        | 0, Sum.inl g => Sum.inl (Sum.inl g)
        | 0, Sum.inr i => Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr (finSumFinEquiv.symm i)
        | _ + 1, Sum.inl g => Sum.inl (Sum.inl g)
        | _ + 1, Sum.inr e => PEmpty.elim e
      onRelation := fun {_} r =>
        match r with
        | Sum.inl R => Sum.inl (Sum.inl R)
        | Sum.inr e => Empty.elim e }
  left_inv := by
    ext k f
    · cases k with
      | zero =>
        rcases f with (g | i) | j
        · rfl
        · change Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = Sum.inl (Sum.inr i)
          rw [Equiv.symm_apply_apply]
          rfl
        · change Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = Sum.inr j
          rw [Equiv.symm_apply_apply]
          rfl
      | succ k =>
        rcases f with (g | e) | e
        · rfl
        · exact PEmpty.elim e
        · exact PEmpty.elim e
    · rcases f with (R | e) | e
      · rfl
      · exact Empty.elim e
      · exact Empty.elim e
  right_inv := by
    ext k f
    · cases k with
      | zero =>
        rcases f with g | i
        · rfl
        · cases h : finSumFinEquiv.symm (i : Fin (n + m)) with
          | inl a =>
            have ha : (i : Fin (n + m)) = Fin.castAdd m a := by
              have h1 := congrArg finSumFinEquiv h
              rw [finSumFinEquiv.apply_symm_apply (i : Fin (n + m)), finSumFinEquiv_apply_left] at h1
              exact h1
            dsimp only [LHom.comp, LHom.id]
            rw [show finSumFinEquiv.symm i = Sum.inl a from h, show i = Fin.castAdd m a from ha]
            rfl
          | inr b =>
            have hb : (i : Fin (n + m)) = Fin.natAdd n b := by
              have h1 := congrArg finSumFinEquiv h
              rw [finSumFinEquiv.apply_symm_apply (i : Fin (n + m)), finSumFinEquiv_apply_right] at h1
              exact h1
            dsimp only [LHom.comp, LHom.id]
            rw [show finSumFinEquiv.symm i = Sum.inr b from h, show i = Fin.natAdd n b from hb]
            rfl
      | succ k =>
        rcases f with g | e
        · rfl
        · exact PEmpty.elim e
    · rcases f with R | e
      · rfl
      · exact Empty.elim e

theorem withConstantsAddLEquiv_comp_lhomWithConstants (L : Language.{u, v}) (n m : ℕ) :
    (withConstantsAddLEquiv L n m).toLHom.comp
      ((L[[Fin n]].lhomWithConstants (Fin m)).comp (L.lhomWithConstants (Fin n))) =
    L.lhomWithConstants (Fin (n + m)) := by
  ext k f
  · cases k <;> rfl
  · rfl

theorem withConstantsAddLEquiv_comp_lhomWithConstants_right (L : Language.{u, v}) (n m : ℕ) :
    (withConstantsAddLEquiv L n m).toLHom.comp (L[[Fin n]].lhomWithConstants (Fin m)) =
      L.lhomWithConstantsMap (Fin.castAdd m) := by
  ext k f
  · cases k with
    | zero =>
      rcases f with g | i <;> rfl
    | succ k =>
      rcases f with g | e
      · rfl
      · exact PEmpty.elim e
  · rcases f with R | e
    · rfl
    · exact Empty.elim e

theorem isExpansionOn_withConstantsAddLEquiv {M : Type w} [L.Structure M]
    {n m : ℕ} (a : Fin n → M) (b : Fin m → M) :
    let _ : L[[Fin n]].Structure M :=
      @Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure a)
    let _ : L[[Fin n]][[Fin m]].Structure M :=
      @Language.withConstantsStructure L[[Fin n]] M _ (Fin m) (constantsOn.structure b)
    let _ : L[[Fin (n + m)]].Structure M :=
      @Language.withConstantsStructure L M _ (Fin (n + m)) (constantsOn.structure (Fin.append a b))
    (withConstantsAddLEquiv L n m).toLHom.IsExpansionOn M := by
  let _ : L[[Fin n]].Structure M :=
    @Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure a)
  let _ : L[[Fin n]][[Fin m]].Structure M :=
    @Language.withConstantsStructure L[[Fin n]] M _ (Fin m) (constantsOn.structure b)
  let _ : L[[Fin (n + m)]].Structure M :=
    @Language.withConstantsStructure L M _ (Fin (n + m)) (constantsOn.structure (Fin.append a b))
  constructor
  · intro k f xs
    cases k with
    | zero =>
      rcases f with (g | i) | j
      · rfl
      · exact Fin.append_left a b i
      · exact Fin.append_right a b j
    | succ k =>
      rcases f with (g | e) | e
      · rfl
      · exact PEmpty.elim e
      · exact PEmpty.elim e
  · intro k r xs
    rcases r with (R | e) | e
    · rfl
    · exact Empty.elim e
    · exact Empty.elim e

private lemma realize_lhomWithConstantsMap_equivSentence {α β : Type*} (f : α → β)
    {M : Type w} [L[[β]].Structure M] (φ : L.Formula α) :
    M ⊨ (L.lhomWithConstantsMap f).onSentence (Formula.equivSentence φ) ↔
      M ⊨ Formula.equivSentence (φ.relabel f) := by
  let _ : L.Structure M := (L.lhomWithConstants β).reduct M
  have _ : (L.lhomWithConstants β).IsExpansionOn M := LHom.isExpansionOn_reduct _ M
  let sα : L[[α]].Structure M := (L.lhomWithConstantsMap f).reduct M
  have _ : (L.lhomWithConstantsMap f).IsExpansionOn M := LHom.isExpansionOn_reduct _ M
  have hExpL : @LHom.IsExpansionOn L L[[α]] (L.lhomWithConstants α) M _ sα := by
    have hcomp := lhomWithConstantsMap_comp_lhom L f
    constructor
    · intro k g xs
      change Structure.funMap ((L.lhomWithConstantsMap f).onFunction
        ((L.lhomWithConstants α).onFunction g)) xs = _
      have h1 : (L.lhomWithConstantsMap f).onFunction ((L.lhomWithConstants α).onFunction g) =
          (L.lhomWithConstants β).onFunction g := by
        simpa [LHom.comp] using
          congrFun (congrArg (fun ψ : L →ᴸ L[[β]] => @ψ.onFunction k) hcomp) g
      rw [h1]
      rfl
    · intro k R xs
      change Structure.RelMap ((L.lhomWithConstantsMap f).onRelation
        ((L.lhomWithConstants α).onRelation R)) xs = _
      have h1 : (L.lhomWithConstantsMap f).onRelation ((L.lhomWithConstants α).onRelation R) =
          (L.lhomWithConstants β).onRelation R := by
        simpa [LHom.comp] using
          congrFun (congrArg (fun ψ : L →ᴸ L[[β]] => @ψ.onRelation k) hcomp) R
      rw [h1]
      rfl
  rw [LHom.realize_onSentence M (L.lhomWithConstantsMap f),
    @Formula.realize_equivSentence L M _ α sα hExpL φ,
    Formula.realize_equivSentence M (φ.relabel f), Formula.realize_relabel]
  rfl

/-- Transport a complete `m`-type over `Th(M, a)` to a complete `(n + m)`-type over `T` along
`withConstantsAddLEquiv L n m`. -/
def paramCompleteTypeToCompleteType {T : L.Theory} {M : Type w} [L.Structure M] [M ⊨ T]
    {n m : ℕ} (a : Fin n → M) (p : (paramTheory L M a).CompleteType (Fin m)) :
    T.CompleteType (Fin (n + m)) where
  toTheory :=
    (withConstantsAddLEquiv L n m).invLHom.onSentence ⁻¹' (p : Set L[[Fin n]][[Fin m]].Sentence)
  subset' := by
    rintro _ ⟨σ, hσ, rfl⟩
    have hcomp : (withConstantsAddLEquiv L n m).invLHom.onSentence
        ((L.lhomWithConstants (Fin (n + m))).onSentence σ) =
        (L[[Fin n]].lhomWithConstants (Fin m)).onSentence
          ((L.lhomWithConstants (Fin n)).onSentence σ) := by
      rw [← withConstantsAddLEquiv_comp_lhomWithConstants L n m, lhom_comp_onSentence,
        lhom_comp_onSentence, ← lhom_comp_onSentence, (withConstantsAddLEquiv L n m).left_inv,
        lhom_id_onSentence]
    change (withConstantsAddLEquiv L n m).invLHom.onSentence
      ((L.lhomWithConstants (Fin (n + m))).onSentence σ) ∈ p
    rw [hcomp]
    apply p.subset
    refine ⟨(L.lhomWithConstants (Fin n)).onSentence σ, ?_, rfl⟩
    let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
    change M ⊨ (L.lhomWithConstants (Fin n)).onSentence σ
    rw [LHom.realize_onSentence]
    exact Theory.realize_sentence_of_mem T hσ
  isMaximal' := by
    refine ⟨?_, fun ψ => ?_⟩
    · obtain ⟨K⟩ := p.isMaximal.1
      let _ : L[[Fin (n + m)]].Structure K := (withConstantsAddLEquiv L n m).invLHom.reduct K
      have _ : (withConstantsAddLEquiv L n m).invLHom.IsExpansionOn K :=
        LHom.isExpansionOn_reduct _ K
      have hK : K ⊨ ((withConstantsAddLEquiv L n m).invLHom.onSentence ⁻¹'
          (p : Set L[[Fin n]][[Fin m]].Sentence)) := by
        rw [Theory.model_iff]
        intro ψ hψ
        exact (LHom.realize_onSentence K _ ψ).1
          (Theory.realize_sentence_of_mem (p : L[[Fin n]][[Fin m]].Theory) hψ)
      exact Theory.Model.isSatisfiable K
    · rcases p.mem_or_not_mem ((withConstantsAddLEquiv L n m).invLHom.onSentence ψ) with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa only [Set.mem_preimage, lhom_onSentence_not] using SetLike.mem_coe.2 h)

theorem mem_paramCompleteTypeToCompleteType_iff {T : L.Theory} {M : Type w} [L.Structure M]
    [M ⊨ T] {n m : ℕ} (a : Fin n → M) (p : (paramTheory L M a).CompleteType (Fin m))
    (ψ : L[[Fin (n + m)]].Sentence) :
    ψ ∈ paramCompleteTypeToCompleteType (T := T) a p ↔
      (withConstantsAddLEquiv L n m).invLHom.onSentence ψ ∈ p :=
  Iff.rfl

theorem paramCompleteTypeToCompleteType_injective {T : L.Theory} {M : Type w} [L.Structure M]
    [M ⊨ T] {n m : ℕ} (a : Fin n → M) :
    Function.Injective (paramCompleteTypeToCompleteType (T := T) (m := m) a) := by
  intro p₁ p₂ h
  refine SetLike.ext fun χ => ?_
  have hmem := SetLike.ext_iff.1 h ((withConstantsAddLEquiv L n m).toLHom.onSentence χ)
  simp only [mem_paramCompleteTypeToCompleteType_iff, ← lhom_comp_onSentence,
    (withConstantsAddLEquiv L n m).left_inv, lhom_id_onSentence] at hmem
  exact hmem

theorem countable_completeType_paramTheory {T : L.Theory} {M : Type w} [L.Structure M] [M ⊨ T]
    {n m : ℕ} (a : Fin n → M) [Countable (T.CompleteType (Fin (n + m)))] :
    Countable ((paramTheory L M a).CompleteType (Fin m)) :=
  Function.Injective.countable (paramCompleteTypeToCompleteType_injective (T := T) (m := m) a)

theorem paramCompleteTypeToCompleteType_restrict {T : L.Theory} {M : Type w} [L.Structure M]
    [M ⊨ T] {n m : ℕ} (a : Fin n → M) (p : (paramTheory L M a).CompleteType (Fin m))
    (φ : L.Formula (Fin n)) :
    Formula.equivSentence (φ.relabel (Fin.castAdd m)) ∈
      paramCompleteTypeToCompleteType (T := T) a p ↔ φ.Realize a := by
  let q := paramCompleteTypeToCompleteType (T := T) a p
  have hiff : ∀ (ψ : L[[Fin (n + m)]].Sentence), ψ ∈ q ↔ (q : L[[Fin (n + m)]].Theory) ⊨ᵇ ψ :=
    fun ψ => q.isMaximal.mem_iff_models ψ
  have h1 : Formula.equivSentence (φ.relabel (Fin.castAdd m)) ∈ q ↔
      (L.lhomWithConstantsMap (Fin.castAdd m)).onSentence (Formula.equivSentence φ) ∈ q := by
    rw [hiff, hiff, Theory.models_sentence_iff, Theory.models_sentence_iff]
    refine forall_congr' fun K => ?_
    exact (realize_lhomWithConstantsMap_equivSentence (Fin.castAdd m) (M := K) φ).symm
  rw [h1, ← withConstantsAddLEquiv_comp_lhomWithConstants_right L n m, lhom_comp_onSentence]
  change (withConstantsAddLEquiv L n m).invLHom.onSentence
    ((withConstantsAddLEquiv L n m).toLHom.onSentence
      ((L[[Fin n]].lhomWithConstants (Fin m)).onSentence (Formula.equivSentence φ))) ∈ p ↔ _
  rw [← lhom_comp_onSentence, (withConstantsAddLEquiv L n m).left_inv, lhom_id_onSentence]
  constructor
  · intro hmem
    by_contra hnot
    have hneg : (Formula.equivSentence φ).not ∈ paramTheory L M a := by
      rw [← Formula.equivSentence_not, formula_mem_paramTheory_iff, Formula.realize_not]
      exact hnot
    have hneg_p : ((L[[Fin n]].lhomWithConstants (Fin m)).onSentence (Formula.equivSentence φ)).not ∈ p :=
      p.subset (Set.mem_image_of_mem _ hneg)
    exact (p.not_mem_iff _).1 hneg_p hmem
  · intro hφ
    exact p.subset (Set.mem_image_of_mem _ ((formula_mem_paramTheory_iff a φ).2 hφ))

/-- Transport a complete `(n + m)`-type `q` over `T` whose restriction to the first `n`
coordinates agrees with `a : Fin n → M` to a complete `m`-type over `Th(M, a)`. -/
def completeTypeToParamCompleteType {T : L.Theory} {M : Type w} [L.Structure M] [M ⊨ T]
    {n m : ℕ} (a : Fin n → M) (q : T.CompleteType (Fin (n + m)))
    (hRestrict : ∀ φ : L.Formula (Fin n),
      Formula.equivSentence (φ.relabel (Fin.castAdd m)) ∈ q ↔ φ.Realize a) :
    (paramTheory L M a).CompleteType (Fin m) where
  toTheory :=
    (withConstantsAddLEquiv L n m).toLHom.onSentence ⁻¹' (q : Set L[[Fin (n + m)]].Sentence)
  subset' := by
    rintro _ ⟨ψ, hψ, rfl⟩
    change (withConstantsAddLEquiv L n m).toLHom.onSentence
      ((L[[Fin n]].lhomWithConstants (Fin m)).onSentence ψ) ∈ q
    let φ : L.Formula (Fin n) := Formula.equivSentence.symm ψ
    have hψ_eq : ψ = Formula.equivSentence φ := (Equiv.apply_symm_apply _ ψ).symm
    have hmem : Formula.equivSentence (φ.relabel (Fin.castAdd m)) ∈ q :=
      (hRestrict φ).2 ((mem_paramTheory_iff a ψ).1 hψ)
    rw [hψ_eq, ← lhom_comp_onSentence, withConstantsAddLEquiv_comp_lhomWithConstants_right L n m]
    rw [← SetLike.mem_coe, q.isMaximal.mem_iff_models, Theory.models_sentence_iff] at hmem ⊢
    intro K
    exact (realize_lhomWithConstantsMap_equivSentence (Fin.castAdd m) (M := K) φ).2 (hmem K)
  isMaximal' := by
    refine ⟨?_, fun ψ => ?_⟩
    · obtain ⟨K⟩ := q.isMaximal.1
      let _ : L[[Fin n]][[Fin m]].Structure K := (withConstantsAddLEquiv L n m).toLHom.reduct K
      have _ : (withConstantsAddLEquiv L n m).toLHom.IsExpansionOn K :=
        LHom.isExpansionOn_reduct _ K
      have hK : K ⊨ ((withConstantsAddLEquiv L n m).toLHom.onSentence ⁻¹'
          (q : Set L[[Fin (n + m)]].Sentence)) := by
        rw [Theory.model_iff]
        intro ψ hψ
        exact (LHom.realize_onSentence K _ ψ).1
          (Theory.realize_sentence_of_mem (q : L[[Fin (n + m)]].Theory) hψ)
      exact Theory.Model.isSatisfiable K
    · rcases q.mem_or_not_mem ((withConstantsAddLEquiv L n m).toLHom.onSentence ψ) with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa only [Set.mem_preimage, lhom_onSentence_not] using SetLike.mem_coe.2 h)

theorem paramCompleteTypeToCompleteType_completeTypeToParamCompleteType
    {T : L.Theory} {M : Type w} [L.Structure M] [M ⊨ T]
    {n m : ℕ} (a : Fin n → M) (q : T.CompleteType (Fin (n + m)))
    (hRestrict : ∀ φ : L.Formula (Fin n),
      Formula.equivSentence (φ.relabel (Fin.castAdd m)) ∈ q ↔ φ.Realize a) :
    paramCompleteTypeToCompleteType (T := T) a
      (completeTypeToParamCompleteType a q hRestrict) = q := by
  refine SetLike.ext fun ψ => ?_
  change (withConstantsAddLEquiv L n m).toLHom.onSentence
    ((withConstantsAddLEquiv L n m).invLHom.onSentence ψ) ∈ q ↔ ψ ∈ q
  rw [← lhom_comp_onSentence, (withConstantsAddLEquiv L n m).right_inv, lhom_id_onSentence]

theorem paramCompleteType_typeOf_eq_iff {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {n m : ℕ} (a : Fin n → M) (b : Fin m → M)
    (p : (paramTheory L M a).CompleteType (Fin m)) :
    (let _ : L[[Fin n]].Structure M :=
        @Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure a)
      have _ : M ⊨ paramTheory L M a := @Language.model_completeTheory L[[Fin n]] M _
      (paramTheory L M a).typeOf b = p) ↔
    T.typeOf (Fin.append a b) = paramCompleteTypeToCompleteType (T := T) a p := by
  let s_n : L[[Fin n]].Structure M :=
    @Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure a)
  have _ : M ⊨ paramTheory L M a := @Language.model_completeTheory L[[Fin n]] M s_n
  let s_nm : L[[Fin n]][[Fin m]].Structure M :=
    @Language.withConstantsStructure L[[Fin n]] M s_n (Fin m) (constantsOn.structure b)
  let s_add : L[[Fin (n + m)]].Structure M :=
    @Language.withConstantsStructure L M _ (Fin (n + m)) (constantsOn.structure (Fin.append a b))
  have hExp : @LHom.IsExpansionOn L[[Fin n]][[Fin m]] L[[Fin (n + m)]]
      (withConstantsAddLEquiv L n m).toLHom M s_nm s_add :=
    isExpansionOn_withConstantsAddLEquiv a b
  have hReal : ∀ χ : L[[Fin n]][[Fin m]].Sentence,
      @Sentence.Realize L[[Fin n]][[Fin m]] M s_nm χ ↔
      @Sentence.Realize L[[Fin (n + m)]] M s_add
        ((withConstantsAddLEquiv L n m).toLHom.onSentence χ) := fun χ =>
    (@LHom.realize_onSentence L[[Fin n]][[Fin m]] L[[Fin (n + m)]] M s_nm s_add
      (withConstantsAddLEquiv L n m).toLHom hExp χ).symm
  constructor
  · intro h
    refine SetLike.ext fun ψ => ?_
    rw [mem_paramCompleteTypeToCompleteType_iff, ← h,
      Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
    rw [Formula.realize_equivSentence_symm M ψ (Fin.append a b),
      @Formula.realize_equivSentence_symm L[[Fin n]] M s_n (Fin m) _ b,
      hReal, ← lhom_comp_onSentence, (withConstantsAddLEquiv L n m).right_inv, lhom_id_onSentence]
  · intro h
    refine SetLike.ext fun χ => ?_
    have hmem := SetLike.ext_iff.1 h ((withConstantsAddLEquiv L n m).toLHom.onSentence χ)
    rw [mem_paramCompleteTypeToCompleteType_iff, ← lhom_comp_onSentence,
      (withConstantsAddLEquiv L n m).left_inv, lhom_id_onSentence] at hmem
    rw [← hmem, Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
    rw [@Formula.realize_equivSentence_symm L[[Fin n]] M s_n (Fin m) _ b,
      Formula.realize_equivSentence_symm M _ (Fin.append a b), hReal]

private lemma append_singleton_eq_snoc {α : Type*} {n : ℕ} (a : Fin n → α) (c : α) :
    Fin.append a (fun _ : Fin 1 => c) = Fin.snoc a c := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have h : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext rfl
    rw [h, Fin.append_right, ← h, Fin.snoc_last]
  · intro j
    have h : Fin.castSucc j = Fin.castAdd 1 j := Fin.ext rfl
    rw [h, Fin.append_left, ← h, Fin.snoc_castSucc]

end ParameterExpansions

/-! ### Countable Elementary Homogeneity -/

section CountableHomogeneity

variable {L : Language.{u, v}}

/-- A structure `M` is countably ($\omega$-)homogeneous when every finite partial elementary
map `a, b : Fin n → M` (satisfying the same first-order `L`-formulas) extends by any single
element `c : M`. (Distinct from Mathlib's quantifier-free `IsUltrahomogeneous`.) -/
def IsCountablyHomogeneous (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (a b : Fin n → M),
    (∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b) →
    ∀ c : M, ∃ d : M, ∀ ψ : L.Formula (Fin (n + 1)),
      ψ.Realize (Fin.snoc a c) ↔ ψ.Realize (Fin.snoc b d)

theorem sameType_iff_typeOf_eq {T : L.Theory} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    (∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b) ↔ T.typeOf a = T.typeOf b := by
  constructor
  · intro h
    refine SetLike.ext fun ψ => ?_
    simp only [Theory.CompleteType.mem_typeOf]
    exact h (Formula.equivSentence.symm ψ)
  · intro h φ
    have hmem := SetLike.ext_iff.1 h (Formula.equivSentence φ)
    simpa only [Theory.CompleteType.formula_mem_typeOf] using hmem

theorem isPartialIso_of_sameType {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : ∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b) :
    IsPartialIso (L := L) a b := by
  constructor
  · intro t₁ t₂
    simpa [Formula.realize_equal] using h (t₁.equal t₂)
  · intro l R ts
    simpa [Formula.Realize, BoundedFormula.Realize, Term.realize_relabel] using
      h (BoundedFormula.rel R (fun i => (ts i).relabel Sum.inl))

theorem isCountablyHomogeneous_iff_typeOf {T : L.Theory} {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] :
    IsCountablyHomogeneous L M ↔
      ∀ (n : ℕ) (a b : Fin n → M), T.typeOf a = T.typeOf b →
        ∀ c : M, ∃ d : M, T.typeOf (Fin.snoc a c) = T.typeOf (Fin.snoc b d) := by
  simp only [IsCountablyHomogeneous, sameType_iff_typeOf_eq (T := T)]

/-- Every atomic model of a theory `T` is countably homogeneous. -/
theorem isCountablyHomogeneous_of_isAtomicModel {T : L.Theory} {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] (hAt : IsAtomicModel T M) :
    IsCountablyHomogeneous L M :=
  (isCountablyHomogeneous_iff_typeOf (T := T)).2 fun _ a b hab c =>
    exists_snoc_typeOf_eq_of_isAtomic hAt a b hab c

/-- **Automorphism Extension Theorem for Countable Homogeneous Structures** (Marker Prop 4.2.13):
if `M` is countable and countably homogeneous, then every finite partial elementary map
`(a, b)` extends to an automorphism `e : M ≃[L] M` with `∀ i, e (a i) = b i`. -/
theorem exists_equiv_extending_of_isCountablyHomogeneous {M : Type w} [L.Structure M]
    [Countable M] (hHom : IsCountablyHomogeneous L M) {n : ℕ} {a b : Fin n → M}
    (hab : ∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b) :
    ∃ e : M ≃[L] M, ∀ i : Fin n, e (a i) = b i := by
  let I : BackAndForthSystem L M M :=
    { rel := fun {k} u v => ∀ φ : L.Formula (Fin k), φ.Realize u ↔ φ.Realize v
      nonempty := ⟨n, a, b, hab⟩
      partialIso := fun h => isPartialIso_of_sameType h
      forth := fun {k} u v h c => hHom k u v h c
      back := fun {k} u v h d =>
        let ⟨c, hc⟩ := hHom k v u (fun φ => (h φ).symm) d
        ⟨c, fun ψ => (hc ψ).symm⟩ }
  exact exists_equiv_extending_of_backAndForth I hab

/-- For countable structures, countable homogeneity is equivalent to extending every finite
partial elementary map to a global automorphism. -/
theorem isCountablyHomogeneous_iff_exists_equiv {M : Type w} [L.Structure M] [Countable M] :
    IsCountablyHomogeneous L M ↔
      ∀ (n : ℕ) (a b : Fin n → M),
        (∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b) →
        ∃ e : M ≃[L] M, ∀ i : Fin n, e (a i) = b i := by
  constructor
  · intro hHom n a b hab
    exact exists_equiv_extending_of_isCountablyHomogeneous hHom hab
  · intro hExt n a b hab c
    obtain ⟨e, he⟩ := hExt n a b hab
    refine ⟨e c, fun ψ => ?_⟩
    have hsnoc : Fin.snoc b (e c) = e ∘ Fin.snoc a c := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp [he j]
    rw [hsnoc]
    exact (e.toElementaryEmbedding.map_formula ψ (Fin.snoc a c)).symm

end CountableHomogeneity

/-! ### Countable Saturation, Homogeneity, Universality, and Uniqueness -/

section CountableSaturation

variable {L : Language.{u, v}}

/-- A nonempty `L`-structure `M` is countably ($\omega$-)saturated when for every finite
parameter tuple `a : Fin n → M`, every complete `1`-type over `Th(M, a)` is realized in
`(M, a)` (Marker Def 4.3.1). -/
def IsCountablySaturated (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M) (p : (paramTheory L M a).CompleteType (Fin 1)),
    let _ : L[[Fin n]].Structure M :=
      @Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure a)
    have _ : M ⊨ paramTheory L M a := @Language.model_completeTheory L[[Fin n]] M _
    p ∈ (paramTheory L M a).realizedTypes M (Fin 1)

/-- Characterization of countable saturation via realizing `(n + 1)`-types over `T` whose
restriction to `Fin n` matches `a : Fin n → M`. -/
theorem isCountablySaturated_iff_snoc_typeOf {T : L.Theory} {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsCountablySaturated L M ↔
      ∀ (n : ℕ) (a : Fin n → M) (q : T.CompleteType (Fin (n + 1))),
        (∀ φ : L.Formula (Fin n),
          Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q ↔ φ.Realize a) →
        ∃ c : M, T.typeOf (Fin.snoc a c) = q := by
  have hcast : ∀ n : ℕ, (Fin.castAdd 1 : Fin n → Fin (n + 1)) = Fin.castSucc := fun _ =>
    funext fun _ => Fin.ext rfl
  constructor
  · intro hSat n a q hRest
    have hRest' : ∀ φ : L.Formula (Fin n),
        Formula.equivSentence (φ.relabel (Fin.castAdd 1)) ∈ q ↔ φ.Realize a := by
      simpa only [hcast n] using hRest
    let p : (paramTheory L M a).CompleteType (Fin 1) := completeTypeToParamCompleteType a q hRest'
    obtain ⟨b, hb⟩ := hSat n a p
    have htype := (paramCompleteType_typeOf_eq_iff (T := T) a b p).1 hb
    rw [paramCompleteTypeToCompleteType_completeTypeToParamCompleteType] at htype
    have hb_eq : b = fun _ : Fin 1 => b 0 := funext fun i => by fin_cases i; rfl
    rw [hb_eq, append_singleton_eq_snoc] at htype
    exact ⟨b 0, htype⟩
  · intro hSnoc n a p
    let q : T.CompleteType (Fin (n + 1)) := paramCompleteTypeToCompleteType (T := T) a p
    have hRest : ∀ φ : L.Formula (Fin n),
        Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q ↔ φ.Realize a := by
      rw [← hcast n]
      exact paramCompleteTypeToCompleteType_restrict (T := T) a p
    obtain ⟨c, hc⟩ := hSnoc n a q hRest
    refine ⟨fun _ => c, ?_⟩
    rw [paramCompleteType_typeOf_eq_iff (T := T) a (fun _ => c) p, append_singleton_eq_snoc]
    exact hc

theorem isCountablySaturated_of_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (e : M ≃[L] N) (hM : IsCountablySaturated L M) : IsCountablySaturated L N := by
  let T := L.completeTheory M
  have _ : N ⊨ T := e.toElementaryEmbedding.elementarilyEquivalent.theory_model_iff.1 inferInstance
  rw [isCountablySaturated_iff_snoc_typeOf (T := T)] at hM ⊢
  intro n b q hRest
  let a : Fin n → M := e.symm ∘ b
  have hRestA : ∀ φ : L.Formula (Fin n),
      Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q ↔ φ.Realize a := by
    intro φ
    rw [hRest φ]
    exact (e.symm.toElementaryEmbedding.map_formula φ b).symm
  obtain ⟨c, hc⟩ := hM n a q hRestA
  refine ⟨e c, ?_⟩
  have hsnoc : Fin.snoc b (e c) = e ∘ Fin.snoc a c := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [a]
  rw [hsnoc, ← Equiv.coe_toElementaryEmbedding e,
    typeOf_comp_elementaryEmbedding e.toElementaryEmbedding (Fin.snoc a c), hc]

/-- Expanding a countably saturated structure `M` by finitely many parameters `b : Fin n → M`
yields a countably saturated `L[[Fin n]]`-structure. -/
theorem isCountablySaturated_withConstants {M : Type w} [L.Structure M] [Nonempty M]
    (hSat : IsCountablySaturated L M) {n : ℕ} (b : Fin n → M) :
    @IsCountablySaturated L[[Fin n]] M
      (@Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure b)) _ := by
  let s_n : L[[Fin n]].Structure M :=
    @Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure b)
  let T := L.completeTheory M
  let T_b := paramTheory L M b
  have _ : @Theory.Model L[[Fin n]] M s_n T_b := @Language.model_completeTheory L[[Fin n]] M s_n
  rw [@isCountablySaturated_iff_snoc_typeOf L[[Fin n]] T_b M s_n _ _]
  intro k d q hRest
  let q_add : T.CompleteType (Fin (n + (k + 1))) :=
    paramCompleteTypeToCompleteType (T := T) b q
  let eFin : Fin (n + (k + 1)) ≃ Fin ((n + k) + 1) := finCongr (Nat.add_assoc n k 1).symm
  let L_e : L[[Fin (n + (k + 1))]] ≃ᴸ L[[Fin ((n + k) + 1)]] :=
    { toLHom := L.lhomWithConstantsMap eFin
      invLHom := L.lhomWithConstantsMap eFin.symm
      left_inv := by
        ext r f
        · cases r with
          | zero =>
            rcases f with g | i
            · rfl
            · exact congrArg Sum.inr (eFin.symm_apply_apply i)
          | succ r =>
            rcases f with g | e
            · rfl
            · exact PEmpty.elim e
        · rcases f with R | e
          · rfl
          · exact Empty.elim e
      right_inv := by
        ext r f
        · cases r with
          | zero =>
            rcases f with g | i
            · rfl
            · exact congrArg Sum.inr (eFin.apply_symm_apply i)
          | succ r =>
            rcases f with g | e
            · rfl
            · exact PEmpty.elim e
        · rcases f with R | e
          · rfl
          · exact Empty.elim e }
  let q' : T.CompleteType (Fin ((n + k) + 1)) :=
    { toTheory := L_e.invLHom.onSentence ⁻¹' (q_add : Set L[[Fin (n + (k + 1))]].Sentence)
      subset' := by
        rintro _ ⟨σ, hσ, rfl⟩
        change (L.lhomWithConstantsMap eFin.symm).onSentence
          ((L.lhomWithConstants (Fin ((n + k) + 1))).onSentence σ) ∈ q_add
        rw [← lhom_comp_onSentence, lhomWithConstantsMap_comp_lhom]
        exact q_add.subset ⟨σ, hσ, rfl⟩
      isMaximal' := by
        refine ⟨?_, fun ψ => ?_⟩
        · obtain ⟨K⟩ := q_add.isMaximal.1
          let sK : L[[Fin ((n + k) + 1)]].Structure K :=
            @LHom.reduct _ _ L_e.invLHom K K.struc
          have hExpK : @LHom.IsExpansionOn _ _ L_e.invLHom K sK K.struc :=
            @LHom.isExpansionOn_reduct _ _ L_e.invLHom K K.struc
          have hK : @Theory.Model L[[Fin ((n + k) + 1)]] K sK
              (L_e.invLHom.onSentence ⁻¹'
                (q_add : Set L[[Fin (n + (k + 1))]].Sentence)) := by
            rw [Theory.model_iff]
            intro ψ hψ
            exact (@LHom.realize_onSentence _ _ K sK K.struc L_e.invLHom hExpK ψ).1
              (@Theory.realize_sentence_of_mem L[[Fin (n + (k + 1))]] K K.struc
                (q_add : L[[Fin (n + (k + 1))]].Theory) K.is_model _ hψ)
          exact @Theory.Model.isSatisfiable _ _ K inferInstance sK hK
        · rcases q_add.mem_or_not_mem (L_e.invLHom.onSentence ψ) with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa only [Set.mem_preimage, lhom_onSentence_not] using SetLike.mem_coe.2 h) }
  have hSat' := (isCountablySaturated_iff_snoc_typeOf (T := T)).1 hSat
  have hRest' : ∀ φ : L.Formula (Fin (n + k)),
      Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q' ↔ φ.Realize (Fin.append b d) := by
    intro φ
    have hq_mem : Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q' ↔
        Formula.equivSentence (φ.relabel (eFin.symm ∘ Fin.castSucc)) ∈ q_add := by
      change L_e.invLHom.onSentence (Formula.equivSentence (φ.relabel Fin.castSucc)) ∈ q_add ↔ _
      rw [← SetLike.mem_coe, q_add.isMaximal.mem_iff_models, Theory.models_sentence_iff,
        ← SetLike.mem_coe, q_add.isMaximal.mem_iff_models, Theory.models_sentence_iff]
      refine forall_congr' fun K => ?_
      let _ : L.Structure K := (L.lhomWithConstants (Fin (n + (k + 1)))).reduct K
      have _ : (L.lhomWithConstants (Fin (n + (k + 1)))).IsExpansionOn K :=
        LHom.isExpansionOn_reduct _ K
      rw [realize_lhomWithConstantsMap_equivSentence eFin.symm (M := K) (φ.relabel Fin.castSucc),
        Formula.realize_equivSentence K, Formula.realize_equivSentence K,
        Formula.realize_relabel, Formula.realize_relabel, Formula.realize_relabel]
      rfl
    rw [hq_mem]
    let σ_add : L[[Fin (n + k)]].Sentence := Formula.equivSentence φ
    let χ : L[[Fin n]][[Fin k]].Sentence := (withConstantsAddLEquiv L n k).invLHom.onSentence σ_add
    let ψ_k : L[[Fin n]].Formula (Fin k) := Formula.equivSentence.symm χ
    have hReal_ψ : @Formula.Realize L[[Fin n]] M s_n _ ψ_k d ↔ φ.Realize (Fin.append b d) := by
      let s_nk : L[[Fin n]][[Fin k]].Structure M :=
        @Language.withConstantsStructure L[[Fin n]] M s_n (Fin k) (constantsOn.structure d)
      let s_add : L[[Fin (n + k)]].Structure M :=
        @Language.withConstantsStructure L M _ (Fin (n + k))
          (constantsOn.structure (Fin.append b d))
      have hExp : @LHom.IsExpansionOn L[[Fin n]][[Fin k]] L[[Fin (n + k)]]
          (withConstantsAddLEquiv L n k).toLHom M s_nk s_add :=
        isExpansionOn_withConstantsAddLEquiv b d
      rw [@Formula.realize_equivSentence_symm L[[Fin n]] M s_n (Fin k) χ d,
        ← @LHom.realize_onSentence L[[Fin n]][[Fin k]] L[[Fin (n + k)]] M s_nk s_add
          (withConstantsAddLEquiv L n k).toLHom hExp χ]
      dsimp only [χ]
      rw [← lhom_comp_onSentence, (withConstantsAddLEquiv L n k).right_inv, lhom_id_onSentence]
      exact (@Formula.realize_equivSentence L M _ (Fin (n + k)) s_add _ φ).trans (by rfl)
    rw [← hReal_ψ, ← hRest ψ_k]
    rw [mem_paramCompleteTypeToCompleteType_iff]
    rw [← SetLike.mem_coe, q.isMaximal.mem_iff_models, Theory.models_sentence_iff,
      ← SetLike.mem_coe, q.isMaximal.mem_iff_models, Theory.models_sentence_iff]
    refine forall_congr' fun K => ?_
    let sK_n : L[[Fin n]].Structure K := (L[[Fin n]].lhomWithConstants (Fin (k + 1))).reduct K
    have _ : (L[[Fin n]].lhomWithConstants (Fin (k + 1))).IsExpansionOn K :=
      LHom.isExpansionOn_reduct _ K
    let sK_L : L.Structure K := (L.lhomWithConstants (Fin n)).reduct K
    have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    let sK_add : L[[Fin (n + (k + 1))]].Structure K :=
      (withConstantsAddLEquiv L n (k + 1)).invLHom.reduct K
    have hExpK : (withConstantsAddLEquiv L n (k + 1)).invLHom.IsExpansionOn K :=
      LHom.isExpansionOn_reduct _ K
    rw [@LHom.realize_onSentence L[[Fin (n + (k + 1))]] L[[Fin n]][[Fin (k + 1)]] K sK_add _
      (withConstantsAddLEquiv L n (k + 1)).invLHom hExpK]
    let bK : Fin n → K := fun i => @Language.constantMap L[[Fin n]] K sK_n (L.con i)
    let dK : Fin (k + 1) → K := fun j =>
      @Language.constantMap L[[Fin n]][[Fin (k + 1)]] K _ (L[[Fin n]].con j)
    have hLHS : @Sentence.Realize L[[Fin (n + (k + 1))]] K sK_add
        (Formula.equivSentence (φ.relabel (eFin.symm ∘ Fin.castSucc))) ↔
        φ.Realize (Fin.append bK (dK ∘ Fin.castSucc)) := by
      have hExp_L : @LHom.IsExpansionOn L L[[Fin (n + (k + 1))]]
          (L.lhomWithConstants (Fin (n + (k + 1)))) K sK_L sK_add := by
        constructor
        · intro r g xs; cases r <;> rfl
        · intro r R xs; rfl
      rw [@Formula.realize_equivSentence L K sK_L (Fin (n + (k + 1))) sK_add hExp_L,
        Formula.realize_relabel]
      refine iff_of_eq (congrArg (@Formula.Realize L K sK_L _ φ) (funext fun i => ?_))
      refine Fin.addCases ?_ ?_ i
      · intro i₁
        have heq : (eFin.symm (Fin.castSucc (Fin.castAdd k i₁))) = Fin.castAdd (k + 1) i₁ := by
          apply Fin.ext; rfl
        rw [Function.comp_apply, Function.comp_apply, heq, Fin.append_left]
        change Structure.funMap ((withConstantsAddLEquiv L n (k + 1)).invLHom.onFunction
          (L.con (Fin.castAdd (k + 1) i₁))) default = bK i₁
        have hf : finSumFinEquiv.symm (Fin.castAdd (k + 1) i₁) = Sum.inl i₁ := by
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i₁)) = Sum.inl i₁
          simp
        simp only [withConstantsAddLEquiv, hf, bK, Language.constantMap, Language.con]
        rfl
      · intro i₂
        have heq : (eFin.symm (Fin.castSucc (Fin.natAdd n i₂))) =
            Fin.natAdd n (Fin.castSucc i₂) := by
          apply Fin.ext; rfl
        rw [Function.comp_apply, Function.comp_apply, heq, Fin.append_right]
        change Structure.funMap ((withConstantsAddLEquiv L n (k + 1)).invLHom.onFunction
          (L.con (Fin.natAdd n (Fin.castSucc i₂)))) default = dK (Fin.castSucc i₂)
        have hf : finSumFinEquiv.symm (Fin.natAdd n (Fin.castSucc i₂)) =
            Sum.inr (Fin.castSucc i₂) := by
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inr (Fin.castSucc i₂))) =
            Sum.inr (Fin.castSucc i₂)
          simp
        simp only [withConstantsAddLEquiv, hf, dK, Language.constantMap, Language.con]
        rfl
    have hRHS : K ⊨ Formula.equivSentence (ψ_k.relabel Fin.castSucc) ↔
        φ.Realize (Fin.append bK (dK ∘ Fin.castSucc)) := by
      rw [Formula.realize_equivSentence K (ψ_k.relabel Fin.castSucc), Formula.realize_relabel]
      change @Formula.Realize L[[Fin n]] K sK_n _ (Formula.equivSentence.symm χ) (dK ∘ Fin.castSucc) ↔ _
      let sK_nk : L[[Fin n]][[Fin k]].Structure K :=
        @Language.withConstantsStructure L[[Fin n]] K sK_n (Fin k)
          (constantsOn.structure (dK ∘ Fin.castSucc))
      let sK_add0 : L[[Fin (n + k)]].Structure K :=
        @Language.withConstantsStructure L K sK_L (Fin (n + k))
          (constantsOn.structure (Fin.append bK (dK ∘ Fin.castSucc)))
      have hExp_nk : @LHom.IsExpansionOn L[[Fin n]][[Fin k]] L[[Fin (n + k)]]
          (withConstantsAddLEquiv L n k).toLHom K sK_nk sK_add0 := by
        constructor
        · intro r f xs
          cases r with
          | zero =>
            rcases f with (g | i) | j
            · rfl
            · have hxs : xs = Fin.elim0 := funext fun j => Fin.elim0 j
              subst hxs
              change Fin.append bK (dK ∘ Fin.castSucc) (Fin.castAdd k i) = bK i
              exact Fin.append_left bK (dK ∘ Fin.castSucc) i
            · exact Fin.append_right bK (dK ∘ Fin.castSucc) j
          | succ r =>
            rcases f with (g | e) | e
            · rfl
            · exact PEmpty.elim e
            · exact PEmpty.elim e
        · intro r R xs
          rcases R with (R | e) | e
          · rfl
          · exact Empty.elim e
          · exact Empty.elim e
      rw [@Formula.realize_equivSentence_symm L[[Fin n]] K sK_n (Fin k) χ (dK ∘ Fin.castSucc),
        ← @LHom.realize_onSentence L[[Fin n]][[Fin k]] L[[Fin (n + k)]] K sK_nk sK_add0
          (withConstantsAddLEquiv L n k).toLHom hExp_nk χ]
      dsimp only [χ]
      rw [← lhom_comp_onSentence, (withConstantsAddLEquiv L n k).right_inv, lhom_id_onSentence]
      exact (@Formula.realize_equivSentence L K sK_L (Fin (n + k)) sK_add0 _ φ).trans (by rfl)
    rw [hLHS, hRHS]
  obtain ⟨c, hc⟩ := hSat' (n + k) (Fin.append b d) q' hRest'
  refine ⟨c, ?_⟩
  rw [paramCompleteType_typeOf_eq_iff (T := T) b (Fin.snoc d c) q]
  refine SetLike.ext fun ψ => ?_
  have hmem := SetLike.ext_iff.1 hc (L_e.toLHom.onSentence ψ)
  rw [Theory.CompleteType.mem_typeOf] at hmem
  change (Formula.equivSentence.symm (L_e.toLHom.onSentence ψ)).Realize (Fin.snoc (Fin.append b d) c) ↔
    L_e.invLHom.onSentence (L_e.toLHom.onSentence ψ) ∈ q_add at hmem
  rw [← lhom_comp_onSentence, L_e.left_inv, lhom_id_onSentence] at hmem
  rw [← hmem, Theory.CompleteType.mem_typeOf]
  let φ := Formula.equivSentence.symm ψ
  have hψ : ψ = Formula.equivSentence φ := (Equiv.apply_symm_apply _ ψ).symm
  rw [hψ, Formula.realize_equivSentence_symm M (L_e.toLHom.onSentence (Formula.equivSentence φ))]
  let _ : L[[Fin ((n + k) + 1)]].Structure M :=
    @Language.withConstantsStructure L M _ (Fin ((n + k) + 1))
      (constantsOn.structure (Fin.snoc (Fin.append b d) c))
  rw [Equiv.symm_apply_apply, realize_lhomWithConstantsMap_equivSentence eFin (M := M) φ,
    Formula.realize_equivSentence M (φ.relabel eFin), Formula.realize_relabel]
  refine iff_of_eq (congrArg (@Formula.Realize L M _ _ φ) (funext fun i => ?_))
  refine Fin.addCases ?_ ?_ i
  · intro i₁
    have heq : eFin (Fin.castAdd (k + 1) i₁) = Fin.castSucc (Fin.castAdd k i₁) := by
      apply Fin.ext; rfl
    rw [Fin.append_left, Function.comp_apply, heq]
    change b i₁ = Fin.snoc (α := fun _ => M) (Fin.append b d) c (Fin.castSucc (Fin.castAdd k i₁))
    simp only [Fin.snoc_castSucc, Fin.append_left]
  · intro i₂
    rw [Fin.append_right]
    refine Fin.lastCases ?_ ?_ i₂
    · have heq : eFin (Fin.natAdd n (Fin.last k)) = Fin.last (n + k) := by
        apply Fin.ext; rfl
      rw [Fin.snoc_last, Function.comp_apply, heq]
      change c = Fin.snoc (α := fun _ => M) (Fin.append b d) c (Fin.last (n + k))
      simp only [Fin.snoc_last]
    · intro j
      have heq : eFin (Fin.natAdd n (Fin.castSucc j)) = Fin.castSucc (Fin.natAdd n j) := by
        apply Fin.ext; rfl
      rw [Fin.snoc_castSucc, Function.comp_apply, heq]
      change d j = Fin.snoc (α := fun _ => M) (Fin.append b d) c (Fin.castSucc (Fin.natAdd n j))
      simp only [Fin.snoc_castSucc, Fin.append_right]

/-- **Homogeneity of Countably Saturated Models**: every countably saturated model is
countably homogeneous. -/
theorem isCountablyHomogeneous_of_isCountablySaturated {M : Type w}
    [L.Structure M] [Nonempty M] (hSat : IsCountablySaturated L M) :
    IsCountablyHomogeneous L M := by
  let T := L.completeTheory M
  rw [isCountablyHomogeneous_iff_typeOf (T := T)]
  rw [isCountablySaturated_iff_snoc_typeOf (T := T)] at hSat
  intro n a b hab c
  let q := T.typeOf (Fin.snoc a c)
  have hRest : ∀ φ : L.Formula (Fin n),
      Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q ↔ φ.Realize b := by
    intro φ
    rw [Theory.CompleteType.formula_mem_typeOf, Formula.realize_relabel]
    have hcomp : Fin.snoc a c ∘ Fin.castSucc = a := funext fun i => Fin.snoc_castSucc _ _ _
    rw [hcomp]
    exact (sameType_iff_typeOf_eq (T := T) a b).2 hab φ
  obtain ⟨d, hd⟩ := hSat n b q hRest
  exact ⟨d, hd.symm⟩

/-- One-step forth extension into a countably saturated model `M` from any model `N` of the
same theory `T`. -/
theorem exists_snoc_typeOf_eq_of_isCountablySaturated {T : L.Theory}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ T] [N ⊨ T] (hSat : IsCountablySaturated L M) {n : ℕ}
    (a : Fin n → N) (b : Fin n → M) (htype : T.typeOf a = T.typeOf b) (c : N) :
    ∃ d : M, T.typeOf (Fin.snoc a c) = T.typeOf (Fin.snoc b d) := by
  rw [isCountablySaturated_iff_snoc_typeOf (T := T)] at hSat
  let q := T.typeOf (Fin.snoc a c)
  have hRest : ∀ φ : L.Formula (Fin n),
      Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q ↔ φ.Realize b := by
    intro φ
    rw [Theory.CompleteType.formula_mem_typeOf, Formula.realize_relabel]
    have hcomp : Fin.snoc a c ∘ Fin.castSucc = a := funext fun i => Fin.snoc_castSucc _ _ _
    rw [hcomp]
    exact (sameType_iff_typeOf_eq (T := T) a b).2 htype φ
  obtain ⟨d, hd⟩ := hSat n b q hRest
  exact ⟨d, hd.symm⟩

/-- **$\omega$-Universality of Countably Saturated Models**: if `M` is countably saturated and
`N` is a countable structure elementarily equivalent to `M`, then `N` elementarily embeds into
`M`. -/
theorem nonempty_elementaryEmbedding_of_isCountablySaturated {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (hSat : IsCountablySaturated L M) (hEq : M ≅[L] N) [Countable N] :
    Nonempty (N ↪ₑ[L] M) := by
  let T := L.completeTheory M
  have hT : T.IsComplete := completeTheory.isComplete L M
  have _ : N ⊨ T := hEq.theory_model_iff.1 inferInstance
  obtain ⟨eN, heN⟩ := exists_surjective_nat N
  let State (k : ℕ) :=
    { b : Fin k → M // T.typeOf (fun i : Fin k => eN i) = T.typeOf b }
  let next : ∀ {k : ℕ}, State k → State (k + 1) := fun {k} s =>
    let hex := exists_snoc_typeOf_eq_of_isCountablySaturated hSat
      (fun i : Fin k => eN i) s.1 s.2 (eN k)
    ⟨Fin.snoc s.1 (Classical.choose hex), by
      have hsnoc : (fun i : Fin (k + 1) => eN i) = Fin.snoc (fun i : Fin k => eN i) (eN k) := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rw [hsnoc]
      exact Classical.choose_spec hex⟩
  let seq : ∀ k : ℕ, State k := fun k =>
    Nat.rec ⟨Fin.elim0, by
      have h0 : (fun i : Fin 0 => eN i) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [h0]
      exact typeOf_elim0_eq_of_isComplete hT N M⟩ (fun _ ih => next ih) k
  let seqB : ℕ → M := fun m => (seq (m + 1)).1 (Fin.last m)
  have hPrefix : ∀ (k : ℕ) (i : Fin k), (seq k).1 i = seqB i := by
    intro k
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · rfl
      · intro j
        change Fin.snoc (α := fun _ => M) (seq k).1 _ (Fin.castSucc j) = seqB j
        rw [Fin.snoc_castSucc]
        exact ih j
  have hMatch : ∀ k : ℕ,
      T.typeOf (fun i : Fin k => eN i) = T.typeOf (fun i : Fin k => seqB i) := by
    intro k
    have hEq' : (fun i : Fin k => seqB i) = (seq k).1 := funext fun i => (hPrefix k i).symm
    rw [hEq']
    exact (seq k).2
  refine ⟨{
    toFun := fun x => seqB (Classical.choose (heN x))
    map_formula' := fun n φ x => by
      let idx : Fin n → ℕ := fun i => Classical.choose (heN (x i))
      have hidx : ∀ i, eN (idx i) = x i := fun i => Classical.choose_spec (heN (x i))
      let K : ℕ := Finset.univ.sup idx + 1
      let j : Fin n → Fin K := fun i =>
        ⟨idx i, Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ i))⟩
      have hxN : x = (fun r : Fin K => eN r) ∘ j := funext fun i => (hidx i).symm
      have hxM : (fun y => seqB (Classical.choose (heN y))) ∘ x =
          (fun r : Fin K => seqB r) ∘ j := funext fun _ => rfl
      rw [hxM, hxN, ← Formula.realize_relabel, ← Formula.realize_relabel]
      have hmem := SetLike.ext_iff.1 (hMatch K) (Formula.equivSentence (φ.relabel j))
      simp only [Theory.CompleteType.formula_mem_typeOf] at hmem
      exact hmem.symm }⟩

/-- Every complete `n`-type over a complete theory `T` is realized in every countably saturated
model of `T` (in arbitrary languages). -/
theorem completeType_realized_of_isCountablySaturated {T : L.Theory} (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hSat : IsCountablySaturated L M) :
    ∀ {n : ℕ} (p : T.CompleteType (Fin n)), p ∈ T.realizedTypes M (Fin n)
  | 0, p => by
    obtain ⟨K⟩ := p.isMaximal.1
    let _ : L.Structure K := (L.lhomWithConstants (Fin 0)).reduct K
    have _ : (L.lhomWithConstants (Fin 0)).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    have _ : K ⊨ T := (LHom.onTheory_model (L.lhomWithConstants (Fin 0)) T).1
      (Theory.Model.mono (inferInstance : K ⊨ (p : L[[Fin 0]].Theory)) p.subset)
    refine ⟨Fin.elim0, ?_⟩
    have hK_type : T.typeOf (Fin.elim0 : Fin 0 → K) = p := by
      refine SetLike.ext fun ψ => ?_
      rw [Theory.CompleteType.mem_typeOf]
      have h1 : (Formula.equivSentence.symm ψ).Realize (Fin.elim0 : Fin 0 → K) ↔ K ⊨ ψ := by
        have hcon : (fun i : Fin 0 => (L.con i : K)) = Fin.elim0 := funext fun i => Fin.elim0 i
        rw [← hcon]
        exact Formula.realize_equivSentence_symm_con K ψ
      rw [h1]
      exact (p.isMaximal.isComplete.realize_sentence_iff ψ K).trans
        (p.isMaximal.mem_iff_models ψ).symm
    rw [← hK_type]
    exact typeOf_elim0_eq_of_isComplete hT M K
  | n + 1, p => by
    let p₀ : T.CompleteType (Fin n) :=
      { toTheory := (L.lhomWithConstantsMap Fin.castSucc).onSentence ⁻¹'
            (p : Set L[[Fin (n + 1)]].Sentence)
        subset' := by
          rintro _ ⟨σ, hσ, rfl⟩
          change (L.lhomWithConstantsMap Fin.castSucc).onSentence
            ((L.lhomWithConstants (Fin n)).onSentence σ) ∈ p
          rw [← lhom_comp_onSentence, lhomWithConstantsMap_comp_lhom]
          exact p.subset ⟨σ, hσ, rfl⟩
        isMaximal' := by
          refine ⟨?_, fun ψ => ?_⟩
          · obtain ⟨K⟩ := p.isMaximal.1
            let sK : L[[Fin n]].Structure K := (L.lhomWithConstantsMap Fin.castSucc).reduct K
            have hExpK : @LHom.IsExpansionOn _ _ (L.lhomWithConstantsMap Fin.castSucc) K sK K.struc :=
              LHom.isExpansionOn_reduct (L.lhomWithConstantsMap Fin.castSucc) K
            have hK : @Theory.Model L[[Fin n]] K sK
                ((L.lhomWithConstantsMap Fin.castSucc).onSentence ⁻¹'
                  (p : Set L[[Fin (n + 1)]].Sentence)) := by
              rw [Theory.model_iff]
              intro ψ hψ
              exact (@LHom.realize_onSentence _ _ K sK K.struc
                  (L.lhomWithConstantsMap Fin.castSucc) hExpK ψ).1
                (Theory.realize_sentence_of_mem (p : L[[Fin (n + 1)]].Theory) hψ)
            exact @Theory.Model.isSatisfiable _ _ K inferInstance sK hK
          · rcases p.mem_or_not_mem ((L.lhomWithConstantsMap Fin.castSucc).onSentence ψ) with h | h
            · exact Or.inl h
            · exact Or.inr (by simpa only [Set.mem_preimage, lhom_onSentence_not] using SetLike.mem_coe.2 h) }
    obtain ⟨a, ha⟩ := completeType_realized_of_isCountablySaturated hT hSat p₀
    have hRest : ∀ φ : L.Formula (Fin n),
        Formula.equivSentence (φ.relabel Fin.castSucc) ∈ p ↔ φ.Realize a := by
      intro φ
      rw [← Theory.CompleteType.formula_mem_typeOf (T := T), ha]
      change Formula.equivSentence (φ.relabel Fin.castSucc) ∈ p ↔
        (L.lhomWithConstantsMap Fin.castSucc).onSentence (Formula.equivSentence φ) ∈ p
      rw [← SetLike.mem_coe, p.isMaximal.mem_iff_models, Theory.models_sentence_iff,
        ← SetLike.mem_coe, p.isMaximal.mem_iff_models, Theory.models_sentence_iff]
      refine forall_congr' fun K => ?_
      exact (realize_lhomWithConstantsMap_equivSentence Fin.castSucc (M := K) φ).symm
    obtain ⟨c, hc⟩ := (isCountablySaturated_iff_snoc_typeOf (T := T)).1 hSat n a p hRest
    exact ⟨Fin.snoc a c, hc⟩

/-- **Uniqueness of Countable Saturated Models (Marker Thm 4.3.7(a))**: any two countable,
countably saturated, elementarily equivalent structures are `L`-isomorphic. -/
theorem nonempty_equiv_of_isCountablySaturated {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [Countable M] [Countable N]
    (hSatM : IsCountablySaturated L M) (hSatN : IsCountablySaturated L N)
    (hEq : M ≅[L] N) : Nonempty (M ≃[L] N) := by
  let T := L.completeTheory M
  have hT : T.IsComplete := completeTheory.isComplete L M
  have _ : N ⊨ T := hEq.theory_model_iff.1 inferInstance
  let I : BackAndForthSystem L M N :=
    { rel := fun {k} a b => T.typeOf a = T.typeOf b
      nonempty := ⟨0, Fin.elim0, Fin.elim0, typeOf_elim0_eq_of_isComplete hT M N⟩
      partialIso := fun h => isPartialIso_of_sameType ((sameType_iff_typeOf_eq _ _).2 h)
      forth := fun hab c => exists_snoc_typeOf_eq_of_isCountablySaturated hSatN _ _ hab c
      back := fun hab d =>
        let ⟨c, hc⟩ := exists_snoc_typeOf_eq_of_isCountablySaturated hSatM _ _ hab.symm d
        ⟨c, hc.symm⟩ }
  exact nonempty_equiv_of_backAndForth I

end CountableSaturation

/-! ### Tarski–Vaught Elementary Chain Theorem and Existence of Countable Saturated Models -/

section ElementaryChainsAndExistence

variable {L : Language.{u, v}}

/-- **Tarski–Vaught Elementary Chain Theorem** for Mathlib's `Language.DirectLimit`: in a
directed system of elementary embeddings `f : ∀ i j, i ≤ j → (G i ↪ₑ[L] G j)`, every canonical
embedding `DirectLimit.of` into `Language.DirectLimit G (fun i j h => (f i j h).toEmbedding)`
is elementary. -/
noncomputable def elementaryChainOf {ι : Type w₁} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → (G i ↪ₑ[L] G j))
    [DirectedSystem G fun i j h => (f i j h).toEmbedding] (i : ι) :
    G i ↪ₑ[L] Language.DirectLimit G (fun i j h => (f i j h).toEmbedding) where
  toFun := DirectLimit.of L ι G (fun i j h => (f i j h).toEmbedding) i
  map_formula' := by
    let fEmb : ∀ i j, i ≤ j → (G i ↪[L] G j) := fun i j h => (f i j h).toEmbedding
    have hMain : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (j : ι) (a : Fin n → G j),
        φ.Realize default (DirectLimit.of L ι G fEmb j ∘ a) ↔ φ.Realize default a := by
      intro n φ
      induction φ with
      | falsum => intro _ _; exact Iff.rfl
      | equal t₁ t₂ =>
        intro j a
        let hEmb := DirectLimit.of L ι G fEmb j
        change t₁.realize (Sum.elim default (hEmb ∘ a)) = t₂.realize (Sum.elim default (hEmb ∘ a)) ↔
          t₁.realize (Sum.elim default a) = t₂.realize (Sum.elim default a)
        have hsum : Sum.elim (default : Empty → Language.DirectLimit G fEmb) (hEmb ∘ a) =
            hEmb ∘ Sum.elim default a := by
          funext x; cases x with
          | inl e => exact Empty.elim e
          | inr k => rfl
        rw [hsum, HomClass.realize_term hEmb, HomClass.realize_term hEmb]
        exact hEmb.injective.eq_iff
      | rel R ts =>
        intro j a
        let hEmb := DirectLimit.of L ι G fEmb j
        change Structure.RelMap R (fun r => (ts r).realize (Sum.elim default (hEmb ∘ a))) ↔
          Structure.RelMap R (fun r => (ts r).realize (Sum.elim default a))
        have hsum : Sum.elim (default : Empty → Language.DirectLimit G fEmb) (hEmb ∘ a) =
            hEmb ∘ Sum.elim default a := by
          funext x; cases x with
          | inl e => exact Empty.elim e
          | inr k => rfl
        have hfun : (fun r => (ts r).realize (Sum.elim default (hEmb ∘ a))) =
            hEmb ∘ fun r => (ts r).realize (Sum.elim default a) := by
          funext r
          rw [hsum, HomClass.realize_term hEmb]
          rfl
        rw [hfun]
        exact hEmb.map_rel R _
      | imp φ₁ φ₂ ih₁ ih₂ =>
        intro j a
        simp only [BoundedFormula.realize_imp, ih₁ j a, ih₂ j a]
      | all φ ih =>
        intro j a
        simp only [BoundedFormula.realize_all]
        constructor
        · intro hD x
          have h1 := hD (DirectLimit.of L ι G fEmb j x)
          have hsnoc : Fin.snoc (DirectLimit.of L ι G fEmb j ∘ a)
              (DirectLimit.of L ι G fEmb j x) =
              DirectLimit.of L ι G fEmb j ∘ Fin.snoc a x := by
            funext r
            refine Fin.lastCases ?_ ?_ r
            · rw [Fin.snoc_last, Function.comp_apply, Fin.snoc_last]
            · intro s
              rw [Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply, Fin.snoc_castSucc]
          rw [hsnoc, ih j (Fin.snoc a x)] at h1
          exact h1
        · intro hGj y
          obtain ⟨j', x', rfl⟩ := DirectLimit.exists_of y
          obtain ⟨k, hjk, hj'k⟩ := directed_of (· ≤ ·) j j'
          have hGk : ∀ z : G k, φ.Realize default (Fin.snoc (f j k hjk ∘ a) z) := by
            have hAll : φ.all.Realize default a := by simpa using hGj
            have hAll' := (f j k hjk).map_boundedFormula φ.all default a
            have hdef : (f j k hjk ∘ (default : Empty → G j)) = default :=
              funext fun e => Empty.elim e
            rw [hdef] at hAll'
            simpa using hAll'.2 hAll
          have h1 := (ih k (Fin.snoc (f j k hjk ∘ a) (f j' k hj'k x'))).2 (hGk (f j' k hj'k x'))
          have hsnoc : DirectLimit.of L ι G fEmb k ∘ Fin.snoc (f j k hjk ∘ a) (f j' k hj'k x') =
              Fin.snoc (DirectLimit.of L ι G fEmb j ∘ a) (DirectLimit.of L ι G fEmb j' x') := by
            funext r
            refine Fin.lastCases ?_ ?_ r
            · simp only [Function.comp_apply, Fin.snoc_last]
              exact DirectLimit.of_f (L := L) (ι := ι) (G := G) (f := fEmb) (hij := hj'k)
            · intro s
              simp only [Function.comp_apply, Fin.snoc_castSucc]
              exact DirectLimit.of_f (L := L) (ι := ι) (G := G) (f := fEmb) (hij := hjk)
          rwa [hsnoc] at h1
    intro n φ x
    let φ' : L.BoundedFormula Empty n :=
      BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) φ
    have hRealD : φ'.Realize default (DirectLimit.of L ι G fEmb i ∘ x) ↔
        φ.Realize (DirectLimit.of L ι G fEmb i ∘ x) := by
      change (BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) φ).Realize default _ ↔ _
      rw [BoundedFormula.realize_relabel]
      have h0 : ((DirectLimit.of L ι G fEmb i ∘ x) ∘ Fin.natAdd n : Fin 0 → _) = default :=
        Subsingleton.elim _ _
      have h2 : (Sum.elim (default : Empty → _) ((DirectLimit.of L ι G fEmb i ∘ x) ∘ Fin.castAdd 0) ∘
          Sum.inr) = DirectLimit.of L ι G fEmb i ∘ x := by funext r; simp; rfl
      rw [h0, h2]
      rfl
    have hRealG : φ'.Realize default x ↔ φ.Realize x := by
      change (BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) φ).Realize default _ ↔ _
      rw [BoundedFormula.realize_relabel]
      have h0 : (x ∘ Fin.natAdd n : Fin 0 → G i) = default := Subsingleton.elim _ _
      have h2 : (Sum.elim (default : Empty → G i) (x ∘ Fin.castAdd 0) ∘ Sum.inr) = x := by
        funext r; simp
      rw [h0, h2]
      rfl
    exact hRealD.symm.trans ((hMain φ' i x).trans hRealG)

@[simp]
theorem coe_elementaryChainOf {ι : Type w₁} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → (G i ↪ₑ[L] G j))
    [DirectedSystem G fun i j h => (f i j h).toEmbedding] (i : ι) :
    (elementaryChainOf G f i :
        G i → Language.DirectLimit G (fun i j h => (f i j h).toEmbedding)) =
      DirectLimit.of L ι G (fun i j h => (f i j h).toEmbedding) i :=
  rfl

/-- Helper: existentially quantify the last coordinate of an `(n + 1)`-ary formula. -/
private def exLastF {n : ℕ} (θ : L.Formula (Fin (n + 1))) : L.Formula (Fin n) :=
  (BoundedFormula.relabel (Fin.lastCases (Sum.inr (0 : Fin 1)) Sum.inl) θ).ex

private lemma realize_exLastF {M : Type w} [L.Structure M] {n : ℕ}
    (θ : L.Formula (Fin (n + 1))) (v : Fin n → M) :
    (exLastF θ).Realize v ↔ ∃ x : M, θ.Realize (Fin.snoc v x) := by
  simp only [exLastF, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_relabel]
  refine exists_congr fun x => ?_
  have h0 : (Fin.snoc (default : Fin 0 → M) x ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
    Subsingleton.elim _ _
  rw [h0]
  have hfun : (Sum.elim v (Fin.snoc (default : Fin 0 → M) x ∘ Fin.castAdd 0) ∘
      Fin.lastCases (Sum.inr (0 : Fin 1)) Sum.inl) = Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.lastCases_last, Function.comp_apply, Sum.elim_inr,
        Fin.castAdd_zero, Fin.snoc_last]
      exact Fin.snoc_last (α := fun _ => M) x (default : Fin 0 → M)
    · intro j; simp
  rw [hfun]

/-- **One-step countable realization of all 1-types over finite tuples of a countable model**:
if `[Countable L.Symbols]` and `T.CompleteType (Fin n)` is countable for all `n`, then every
countable model `A ⊨ T` admits a countable elementary extension `A'` realizing every complete
`(n + 1)`-type extending `T.typeOf a` for every finite tuple `a : Fin n → A`. -/
theorem exists_countable_elementaryExtension_realizing_types [Countable L.Symbols] {T : L.Theory}
    (hTypes : ∀ n : ℕ, Countable (T.CompleteType (Fin n)))
    (A : Theory.ModelType.{u, v, w} T) [Countable A] :
    ∃ (A' : Theory.ModelType.{u, v, w} T) (_ : Countable A') (f : A ↪ₑ[L] A'),
      ∀ (n : ℕ) (a : Fin n → A) (q : T.CompleteType (Fin (n + 1))),
        (∀ φ : L.Formula (Fin n),
          Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q ↔ φ.Realize a) →
        ∃ c : A', T.typeOf (Fin.snoc (f ∘ a) c) = q := by
  let Task :=
    Σ n : ℕ, { aq : (Fin n → A) × T.CompleteType (Fin (n + 1)) //
      ∀ φ : L.Formula (Fin n),
        Formula.equivSentence (φ.relabel Fin.castSucc) ∈ aq.2 ↔ φ.Realize aq.1 }
  have _ : Countable Task := by
    have _ : ∀ n : ℕ, Countable (T.CompleteType (Fin (n + 1))) := fun n => hTypes (n + 1)
    infer_instance
  let idxMap (t : Task) : Fin (t.1 + 1) → A ⊕ Task :=
    Fin.snoc (Sum.inl ∘ t.2.1.1) (Sum.inr t)
  let Γ_diag : L[[A ⊕ Task]].Theory :=
    (L.lhomWithConstantsMap (Sum.inl : A → A ⊕ Task)).onTheory (L.elementaryDiagram A)
  let Γ_types : L[[A ⊕ Task]].Theory :=
    ⋃ t : Task,
      (fun φ : L.Formula (Fin (t.1 + 1)) =>
        Formula.equivSentence (φ.relabel (idxMap t))) '' completeTypeFormulaSet t.2.1.2
  let Γ : L[[A ⊕ Task]].Theory := Γ_diag ∪ Γ_types
  have hSatΓ : Γ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hFsub
    have hPick : ∀ t : Task, ∃ x : A, ∀ σ ∈ F,
        (∃ φ ∈ completeTypeFormulaSet t.2.1.2,
          Formula.equivSentence (φ.relabel (idxMap t)) = σ) →
        ∀ φ ∈ completeTypeFormulaSet t.2.1.2,
          Formula.equivSentence (φ.relabel (idxMap t)) = σ →
          φ.Realize (Fin.snoc t.2.1.1 x) := by
      intro t
      classical
      let F_t : Finset L[[A ⊕ Task]].Sentence :=
        F.filter fun σ => ∃ φ ∈ completeTypeFormulaSet t.2.1.2,
          Formula.equivSentence (φ.relabel (idxMap t)) = σ
      let pickF : (σ : F_t) → L.Formula (Fin (t.1 + 1)) := fun σ =>
        Classical.choose (Finset.mem_filter.1 σ.2).2
      have hpickF_mem : ∀ σ : F_t, pickF σ ∈ completeTypeFormulaSet t.2.1.2 := fun σ =>
        (Classical.choose_spec (Finset.mem_filter.1 σ.2).2).1
      have hpickF_eq : ∀ σ : F_t,
          Formula.equivSentence ((pickF σ).relabel (idxMap t)) = σ.1 := fun σ =>
        (Classical.choose_spec (Finset.mem_filter.1 σ.2).2).2
      let conj : L.Formula (Fin (t.1 + 1)) := Formula.iInf pickF
      have hconj_mem : Formula.equivSentence conj ∈ t.2.1.2 := by
        rw [← SetLike.mem_coe, t.2.1.2.isMaximal.mem_iff_models, Theory.models_sentence_iff]
        intro K
        let _ : L.Structure K := (L.lhomWithConstants (Fin (t.1 + 1))).reduct K
        have _ : (L.lhomWithConstants (Fin (t.1 + 1))).IsExpansionOn K :=
          LHom.isExpansionOn_reduct _ K
        rw [Formula.realize_equivSentence K conj, Formula.realize_iInf]
        intro σ
        rw [← Formula.realize_equivSentence K (pickF σ)]
        exact Theory.realize_sentence_of_mem (t.2.1.2 : L[[Fin (t.1 + 1)]].Theory)
          (hpickF_mem σ)
      have hex_mem : Formula.equivSentence ((exLastF conj).relabel Fin.castSucc) ∈ t.2.1.2 := by
        rw [← SetLike.mem_coe, t.2.1.2.isMaximal.mem_iff_models, Theory.models_sentence_iff]
        intro K
        let _ : L.Structure K := (L.lhomWithConstants (Fin (t.1 + 1))).reduct K
        have _ : (L.lhomWithConstants (Fin (t.1 + 1))).IsExpansionOn K :=
          LHom.isExpansionOn_reduct _ K
        rw [Formula.realize_equivSentence K, Formula.realize_relabel, realize_exLastF]
        have hK_conj : conj.Realize (fun i : Fin (t.1 + 1) => (L.con i : K)) :=
          (Formula.realize_equivSentence K conj).1
            (Theory.realize_sentence_of_mem (t.2.1.2 : L[[Fin (t.1 + 1)]].Theory) hconj_mem)
        refine ⟨(L.con (Fin.last t.1) : K), ?_⟩
        have hsnoc : Fin.snoc ((fun i : Fin (t.1 + 1) => (L.con i : K)) ∘ Fin.castSucc)
            (L.con (Fin.last t.1) : K) = (fun i : Fin (t.1 + 1) => (L.con i : K)) := by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        rwa [hsnoc]
      have hex_A : (exLastF conj).Realize t.2.1.1 := (t.2.2 (exLastF conj)).1 hex_mem
      obtain ⟨x, hx⟩ := (realize_exLastF conj t.2.1.1).1 hex_A
      refine ⟨x, fun σ hσF hEx φ hφ hφ_eq => ?_⟩
      have hσFt : σ ∈ F_t := Finset.mem_filter.2 ⟨hσF, hEx⟩
      have h1 : (pickF ⟨σ, hσFt⟩).Realize (Fin.snoc t.2.1.1 x) :=
        (Formula.realize_iInf.1 hx) ⟨σ, hσFt⟩
      have hEq_rel : φ.relabel (idxMap t) = (pickF ⟨σ, hσFt⟩).relabel (idxMap t) :=
        Formula.equivSentence.injective (hφ_eq.trans (hpickF_eq ⟨σ, hσFt⟩).symm)
      let assign : A ⊕ Task → A := Sum.elim id (fun _ => x)
      have hAssign : assign ∘ idxMap t = Fin.snoc t.2.1.1 x := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp [assign, idxMap]
      rw [← hAssign, ← Formula.realize_relabel, hEq_rel, Formula.realize_relabel, hAssign]
      exact h1
    let valTask : Task → A := fun t => Classical.choose (hPick t)
    have hvalTask : ∀ t : Task, ∀ σ ∈ F,
        (∃ φ ∈ completeTypeFormulaSet t.2.1.2,
          Formula.equivSentence (φ.relabel (idxMap t)) = σ) →
        ∀ φ ∈ completeTypeFormulaSet t.2.1.2,
          Formula.equivSentence (φ.relabel (idxMap t)) = σ →
          φ.Realize (Fin.snoc t.2.1.1 (valTask t)) :=
      fun t => Classical.choose_spec (hPick t)
    let _ : (constantsOn (A ⊕ Task)).Structure A :=
      constantsOn.structure (Sum.elim id valTask)
    have hModelF : A ⊨ (F : L[[A ⊕ Task]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσF
      rcases hFsub hσF with hDiag | hTyp
      · obtain ⟨τ, hτ, rfl⟩ := hDiag
        have hExp_inl : @LHom.IsExpansionOn L[[A]] L[[A ⊕ Task]]
            (L.lhomWithConstantsMap Sum.inl) A
            (@Language.withConstantsStructure L A _ A (constantsOn.structure id))
            (@Language.withConstantsStructure L A _ (A ⊕ Task)
              (constantsOn.structure (Sum.elim id valTask))) := by
          constructor
          · intro r g xs
            cases r with
            | zero => rcases g with g | a <;> rfl
            | succ r =>
              rcases g with g | e
              · rfl
              · exact PEmpty.elim e
          · intro r R xs
            rcases R with R | e
            · rfl
            · exact Empty.elim e
        exact (@LHom.realize_onSentence L[[A]] L[[A ⊕ Task]] A
          (@Language.withConstantsStructure L A _ A (constantsOn.structure id)) _
          (L.lhomWithConstantsMap Sum.inl) hExp_inl τ).2 hτ
      · rw [Set.mem_iUnion] at hTyp
        obtain ⟨t, φ, hφ, rfl⟩ := hTyp
        rw [Formula.realize_equivSentence A (φ.relabel (idxMap t)), Formula.realize_relabel]
        have hcomp : (fun z : A ⊕ Task => (L.con z : A)) ∘ idxMap t =
            Fin.snoc t.2.1.1 (valTask t) := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · change (fun z : A ⊕ Task => (L.con z : A)) (idxMap t (Fin.last t.1)) =
              Fin.snoc (α := fun _ => A) t.2.1.1 (valTask t) (Fin.last t.1)
            rw [Fin.snoc_last]
            dsimp only [idxMap]
            rw [Fin.snoc_last]
            rfl
          · intro j
            change (fun z : A ⊕ Task => (L.con z : A)) (idxMap t (Fin.castSucc j)) =
              Fin.snoc (α := fun _ => A) t.2.1.1 (valTask t) (Fin.castSucc j)
            rw [Fin.snoc_castSucc]
            dsimp only [idxMap]
            rw [Fin.snoc_castSucc]
            rfl
        rw [hcomp]
        exact hvalTask t _ hσF ⟨φ, hφ, rfl⟩ φ hφ rfl
    exact Theory.Model.isSatisfiable A
  obtain ⟨M, hCountM⟩ := exists_countable_model_of_isSatisfiable.{max u v w, v, w} hSatΓ
  let s_L : L.Structure M := (L.lhomWithConstants (A ⊕ Task)).reduct M
  have _ : (L.lhomWithConstants (A ⊕ Task)).IsExpansionOn M := LHom.isExpansionOn_reduct _ M
  let s_A : L[[A]].Structure M := (L.lhomWithConstantsMap (Sum.inl : A → A ⊕ Task)).reduct M
  have _ : (L.lhomWithConstantsMap (Sum.inl : A → A ⊕ Task)).IsExpansionOn M :=
    LHom.isExpansionOn_reduct _ M
  have hExp_LA : @LHom.IsExpansionOn L L[[A]] (L.lhomWithConstants A) M s_L s_A := by
    constructor
    · intro k g xs; cases k <;> rfl
    · intro k R xs; rfl
  have hM_diag : @Theory.Model L[[A]] M s_A (L.elementaryDiagram A) := by
    rw [Theory.model_iff]
    intro τ hτ
    have h1 : M ⊨ (L.lhomWithConstantsMap Sum.inl).onSentence τ :=
      Theory.realize_sentence_of_mem Γ (Or.inl ⟨τ, hτ, rfl⟩)
    exact (@LHom.realize_onSentence L[[A]] L[[A ⊕ Task]] M s_A _
      (L.lhomWithConstantsMap Sum.inl) _ τ).1 h1
  let f : A ↪ₑ[L] M :=
    @ElementaryEmbedding.ofModelsElementaryDiagram L A _ M s_L s_A hExp_LA hM_diag
  have _ : M ⊨ T := (f.theory_model_iff T).1 inferInstance
  let A' : Theory.ModelType.{u, v, w} T := Theory.ModelType.of T M
  refine ⟨A', hCountM, f, fun n a q hRest => ?_⟩
  let t : Task := ⟨n, ⟨(a, q), hRest⟩⟩
  let c : M := @Language.constantMap L[[A ⊕ Task]] M M.struc (L.con (Sum.inr t))
  have hcomp : (fun z : A ⊕ Task => @Language.constantMap L[[A ⊕ Task]] M M.struc (L.con z)) ∘
      idxMap t = Fin.snoc (f ∘ a) c := by
    funext i
    refine Fin.lastCases (n := n) ?_ ?_ i
    · change @Language.constantMap L[[A ⊕ Task]] M M.struc (L.con (idxMap t (Fin.last n))) =
        Fin.snoc (α := fun _ => M) (f ∘ a) c (Fin.last n)
      simp only [idxMap, t, c, Fin.snoc_last]
    · intro j
      change @Language.constantMap L[[A ⊕ Task]] M M.struc (L.con (idxMap t (Fin.castSucc j))) =
        Fin.snoc (α := fun _ => M) (f ∘ a) c (Fin.castSucc j)
      simp only [idxMap, t, Fin.snoc_castSucc]
      rfl
  refine ⟨c, ?_⟩
  refine SetLike.ext fun ψ => ?_
  rw [Theory.CompleteType.mem_typeOf]
  constructor
  · intro hReal
    by_contra hnot
    have hneg : (Formula.equivSentence.symm ψ).not ∈ completeTypeFormulaSet q := by
      simpa [mem_completeTypeFormulaSet_iff, Formula.equivSentence_not] using (q.not_mem_iff ψ).2 hnot
    have hM_neg : M ⊨ Formula.equivSentence
        ((Formula.equivSentence.symm ψ).not.relabel (idxMap t)) :=
      Theory.realize_sentence_of_mem Γ (Or.inr (Set.mem_iUnion.2 ⟨t, _, hneg, rfl⟩))
    rw [Formula.realize_equivSentence M, Formula.realize_relabel, Formula.realize_not, hcomp] at hM_neg
    exact hM_neg hReal
  · intro hq
    have hM_pos : M ⊨ Formula.equivSentence
        ((Formula.equivSentence.symm ψ).relabel (idxMap t)) :=
      Theory.realize_sentence_of_mem Γ
        (Or.inr (Set.mem_iUnion.2 ⟨t, Formula.equivSentence.symm ψ, by simpa using hq, rfl⟩))
    rw [Formula.realize_equivSentence M, Formula.realize_relabel, hcomp] at hM_pos
    exact hM_pos

/-- **Existence Criterion for Countable Saturated Models (Marker Thm 4.3.7(b))**:
a complete theory `T` in a countable language `L` admits a countable, countably saturated model
(in any target universe `w`) if and only if `CompleteType T (Fin n)` is countable for every
`n : ℕ`. -/
theorem exists_countablySaturated_iff_countable_types [Countable L.Symbols]
    {T : L.Theory} (hT : T.IsComplete) :
    (∃ M : Theory.ModelType.{u, v, w} T, Countable M ∧ IsCountablySaturated L M) ↔
      ∀ n : ℕ, Countable (T.CompleteType (Fin n)) := by
  constructor
  · rintro ⟨M, hCountM, hSatM⟩ n
    have hSurj : Function.Surjective (T.typeOf (M := M) (α := Fin n)) :=
      fun p => completeType_realized_of_isCountablySaturated hT hSatM p
    exact hSurj.countable
  · intro hTypes
    obtain ⟨M₀, hCount₀⟩ := exists_countable_model_of_isSatisfiable.{u, v, w} hT.1
    let Step (A : { M : Theory.ModelType.{u, v, w} T // Countable M }) :=
      letI : Countable A.1 := A.2
      exists_countable_elementaryExtension_realizing_types hTypes A.1
    let chain : ℕ → { M : Theory.ModelType.{u, v, w} T // Countable M } :=
      Nat.rec ⟨M₀, hCount₀⟩ fun _ A =>
        ⟨Classical.choose (Step A), Classical.choose (Classical.choose_spec (Step A))⟩
    let stepMap : ∀ k : ℕ, (chain k).1 ↪ₑ[L] (chain (k + 1)).1 := fun k =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Step (chain k))))
    have hStepReal : ∀ (k n : ℕ) (a : Fin n → (chain k).1) (q : T.CompleteType (Fin (n + 1))),
        (∀ φ : L.Formula (Fin n),
          Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q ↔ φ.Realize a) →
        ∃ c : (chain (k + 1)).1, T.typeOf (Fin.snoc (stepMap k ∘ a) c) = q := fun k =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Step (chain k))))
    let G : ℕ → Type w := fun k => (chain k).1
    let _ : ∀ k, L.Structure (G k) := fun k => (chain k).1.struc
    let fElem : ∀ i j, i ≤ j → (G i ↪ₑ[L] G j) := fun i j hij =>
      Nat.leRecOn hij (fun {k} g => (stepMap k).comp g) (ElementaryEmbedding.refl L (G i))
    have hCoe : ∀ i j (hij : i ≤ j),
        (fElem i j hij).toEmbedding =
        DirectedSystem.natLERec (fun k => (stepMap k).toEmbedding) i j hij := by
      intro i j hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero =>
        ext x
        dsimp only [fElem]
        rw [Nat.leRecOn_self, DirectedSystem.coe_natLERec]
        dsimp only
        rw [Nat.leRecOn_self]
        rfl
      | succ d ih =>
        ext x
        have hstep1 : fElem i (i + d + 1) (Nat.le_add_right i (d + 1)) =
            (stepMap (i + d)).comp (fElem i (i + d) (Nat.le_add_right i d)) := by
          dsimp only [fElem]
          exact Nat.leRecOn_succ (C := fun k => G i ↪ₑ[L] G k) (Nat.le_add_right i d)
            (ElementaryEmbedding.refl L (G i))
        have hstep2 : DirectedSystem.natLERec (fun k => (stepMap k).toEmbedding)
              i (i + d + 1) (Nat.le_add_right i (d + 1)) =
            (stepMap (i + d)).toEmbedding.comp
              (DirectedSystem.natLERec (fun k => (stepMap k).toEmbedding)
                i (i + d) (Nat.le_add_right i d)) := by
          ext y
          simp only [DirectedSystem.coe_natLERec, Embedding.comp_apply]
          exact Nat.leRecOn_succ (C := G) (Nat.le_add_right i d) y
        change (fElem i (i + d + 1) (Nat.le_add_right i (d + 1))) x =
          DirectedSystem.natLERec (fun k => (stepMap k).toEmbedding) i (i + d + 1)
            (Nat.le_add_right i (d + 1)) x
        rw [hstep1, hstep2]
        have ihx := congrFun (congrArg DFunLike.coe (ih (Nat.le_add_right i d))) x
        exact congrArg (stepMap (i + d)) ihx
    have _ : DirectedSystem G fun i j h => (fElem i j h).toEmbedding :=
      { map_self := fun i x => by
          rw [hCoe i i le_rfl]
          exact DirectedSystem.map_self (f := fun i j h =>
            DirectedSystem.natLERec (fun k => (stepMap k).toEmbedding) i j h) x
        map_map := fun _ _ _ hij hjk x => by
          rw [hCoe _ _ hij, hCoe _ _ hjk, hCoe _ _ (le_trans hij hjk)]
          exact DirectedSystem.map_map (f := fun i j h =>
            DirectedSystem.natLERec (fun k => (stepMap k).toEmbedding) i j h) hij hjk x }
    let D := Language.DirectLimit G (fun i j h => (fElem i j h).toEmbedding)
    let inc : ∀ k : ℕ, G k ↪ₑ[L] D := fun k => elementaryChainOf G fElem k
    have _ : Nonempty D := ⟨inc 0 (Classical.arbitrary (chain 0).1)⟩
    have _ : D ⊨ T := ((inc 0).theory_model_iff T).1 (chain 0).1.is_model
    have hCountD : Countable D := by
      have _ : ∀ k : ℕ, Countable (G k) := fun k => (chain k).2
      have hSurj : Function.Surjective (fun p : Σ k : ℕ, G k => inc p.1 p.2) := by
        intro z
        obtain ⟨k, x, rfl⟩ := DirectLimit.exists_of z
        exact ⟨⟨k, x⟩, rfl⟩
      exact hSurj.countable
    have hSatD : IsCountablySaturated L D := by
      rw [isCountablySaturated_iff_snoc_typeOf (T := T)]
      intro n a q hRest
      obtain ⟨k, a₀, ha₀⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G
        (fun i j h => (fElem i j h).toEmbedding) a
      have ha_eq : a = inc k ∘ a₀ := by
        funext i
        rw [ha₀]
        rfl
      have hRest₀ : ∀ φ : L.Formula (Fin n),
          Formula.equivSentence (φ.relabel Fin.castSucc) ∈ q ↔ φ.Realize a₀ := by
        intro φ
        rw [hRest φ, ha_eq, (inc k).map_formula]
      obtain ⟨c, hc⟩ := hStepReal k n a₀ q hRest₀
      refine ⟨inc (k + 1) c, ?_⟩
      have hStep_comm : ∀ x : G k, inc (k + 1) (stepMap k x) = inc k x := by
        intro x
        have h1 : fElem k (k + 1) (Nat.le_succ k) x = stepMap k x := by
          change (fElem k (k + 1) (Nat.le_succ k)).toEmbedding x = stepMap k x
          rw [hCoe k (k + 1) (Nat.le_succ k), DirectedSystem.coe_natLERec]
          dsimp only
          rw [Nat.leRecOn_succ le_rfl, Nat.leRecOn_self]
          rfl
        rw [← h1]
        exact DirectLimit.of_f (L := L) (ι := ℕ) (G := G)
          (f := fun i j h => (fElem i j h).toEmbedding) (hij := Nat.le_succ k)
      have hsnoc : Fin.snoc a (inc (k + 1) c) = inc (k + 1) ∘ Fin.snoc (stepMap k ∘ a₀) c := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp only [Fin.snoc_castSucc, Function.comp_apply, ha_eq]
          exact (hStep_comm (a₀ j)).symm
      rw [hsnoc, typeOf_comp_elementaryEmbedding (inc (k + 1)), hc]
    exact ⟨Theory.ModelType.of T D, hCountD, hSatD⟩

end ElementaryChainsAndExistence

end TruthMines.Core.ModelTheory.SaturatedAndVaught
