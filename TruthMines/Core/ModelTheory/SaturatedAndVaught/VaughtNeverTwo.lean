/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Equivalence
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Types
public import Mathlib.SetTheory.Cardinal.Basic
public import TruthMines.Core.ModelTheory.CraigInterpolation.LanguageSum
public import TruthMines.Core.ModelTheory.OmittingTypes.AtomicAndPrime
public import TruthMines.Core.ModelTheory.OmittingTypes.OmittingTypes
public import TruthMines.Core.ModelTheory.OmittingTypes.RyllNardzewski
public import TruthMines.Core.ModelTheory.SaturatedAndVaught.HomogeneousAndSaturated

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.SaturatedAndVaught

open FirstOrder FirstOrder.Language Set Cardinal
open TruthMines.Core.ModelTheory.OmittingTypes

universe u v w

/-!
# Vaught's Never-Two Theorem (1961)

This module formalizes **Vaught's Never-Two Theorem** (Vaught 1961; Marker, *Model Theory: An
Introduction*, GTM 217, Theorem 4.3.21; Hodges, *Model Theory*, Theorem 7.2.7; Chang & Keisler,
*Model Theory*, Theorem 2.3.15): a complete first-order theory in a countable language cannot have
exactly two countable models up to isomorphism.

## Main Results

- `dense_isolated_of_countable_completeType`: if `CompleteType T (Fin n)` is countable, then
  isolated types are dense in `CompleteType T (Fin n)` (proved via a binary splitting tree of
  consistent formulas, compactness, and Cantor's diagonal argument).
- `exists_primeModel_of_countable_types`: every complete theory `T` in a countable language with
  countably many complete `n`-types for each `n : ℕ` admits a prime (equivalently countable
  atomic) model.
- `isIsolatedCompleteType_of_forall_isolated_paramTheory`: if `T` is complete, `M ⊨ T`,
  `a : Fin n → M`, and every complete `n`-type over `Th(M, a)` is isolated over `Th(M, a)`, then
  `T.typeOf a` is isolated over `T`.
- `not_two_countable_models` and `exists_third_countable_model_of_not_equiv`: **Vaught's
  Never-Two Theorem** — given two non-isomorphic countable models `M₁, M₂` of a complete theory
  `T` in a countable language `L`, there exists a third countable model `M₃` of `T` non-isomorphic
  to both `M₁` and `M₂`.
- `card_countableModelClass_ne_two` and `card_countablyInfiniteModelClass_ne_two`: cardinality
  formulations `#(CountableModelClass T) ≠ 2` and `#(CountablyInfiniteModelClass T) ≠ 2`
  (`I(T, ℵ₀) ≠ 2`).
-/

/-! ### Countable Type Spaces and Prime Models -/

section CountableTypesAndPrime

variable {L : Language.{u, v}} {T : L.Theory}

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n => !(f n n)
  obtain ⟨k, hk⟩ := hf g
  have hkk : f k k = g k := congrFun hk k
  cases hfkk : f k k <;> simp [g, hfkk] at hkk

private lemma mem_completeType_of_imp {n : ℕ} {p : T.CompleteType (Fin n)}
    {φ ψ : L.Formula (Fin n)}
    (himp : ∀ (M : Theory.ModelType.{u, v, max u v} T) (a : Fin n → M),
      φ.Realize a → ψ.Realize a)
    (hφ : Formula.equivSentence φ ∈ p) :
    Formula.equivSentence ψ ∈ p := by
  rw [← SetLike.mem_coe, p.isMaximal.mem_iff_models, Theory.models_sentence_iff]
  intro K
  let sL : L.Structure K := (L.lhomWithConstants (Fin n)).reduct K
  have hExp : (L.lhomWithConstants (Fin n)).IsExpansionOn K :=
    LHom.isExpansionOn_reduct _ K
  have hKT : K ⊨ T := by
    rw [Theory.model_iff]
    intro σ hσ
    exact (LHom.realize_onSentence K (L.lhomWithConstants (Fin n)) σ).1
      (Theory.realize_sentence_of_mem (p : L[[Fin n]].Theory) (p.subset ⟨σ, hσ, rfl⟩))
  have hKφ : K ⊨ Formula.equivSentence φ :=
    Theory.realize_sentence_of_mem (p : L[[Fin n]].Theory) hφ
  rw [Formula.realize_equivSentence K φ] at hKφ
  rw [Formula.realize_equivSentence K ψ]
  exact himp (Theory.ModelType.of T K) (fun i => @Language.constantMap L[[Fin n]] K K.struc (L.con i)) hKφ

private lemma exists_split_of_no_isolated {n : ℕ} {ψ : L.Formula (Fin n)}
    (hCons : IsConsistentFormula T ψ)
    (hNoIso : ∀ p : T.CompleteType (Fin n),
      Formula.equivSentence ψ ∈ p → ¬ IsIsolatedCompleteType T p) :
    ∃ χ : L.Formula (Fin n),
      IsConsistentFormula T (ψ ⊓ χ) ∧ IsConsistentFormula T (ψ ⊓ χ.not) := by
  obtain ⟨M, a, hψa⟩ := (isConsistentFormula_iff_exists_model (T := T) ψ).1 hCons
  let p₀ : T.CompleteType (Fin n) := T.typeOf a
  have hψp₀ : Formula.equivSentence ψ ∈ p₀ := Theory.CompleteType.formula_mem_typeOf.2 hψa
  have hNotIso : ¬ IsolatesType T ψ (completeTypeFormulaSet p₀) := fun hIso =>
    hNoIso p₀ hψp₀ ⟨ψ, hIso⟩
  have hNotImp : ¬ ∀ χ ∈ completeTypeFormulaSet p₀, T ⊨ᵇ ψ.imp χ := fun hAll =>
    hNotIso ⟨hCons, hAll⟩
  push Not at hNotImp
  obtain ⟨χ, hχp₀, hNotMod⟩ := hNotImp
  refine ⟨χ, ?_, ?_⟩
  · refine (isConsistentFormula_iff_exists_model (T := T) (ψ ⊓ χ)).2 ⟨M, a, ?_⟩
    rw [Formula.realize_inf]
    exact ⟨hψa, Theory.CompleteType.formula_mem_typeOf.1
      ((mem_completeTypeFormulaSet_iff p₀ χ).1 hχp₀)⟩
  · rw [Theory.models_formula_iff] at hNotMod
    push Not at hNotMod
    obtain ⟨N, b, hNotImpN⟩ := hNotMod
    rw [Formula.realize_imp] at hNotImpN
    push Not at hNotImpN
    refine (isConsistentFormula_iff_exists_model (T := T) (ψ ⊓ χ.not)).2 ⟨N, b, ?_⟩
    rw [Formula.realize_inf, Formula.realize_not]
    exact hNotImpN

/-- **Countable Type Space Density Lemma (Marker Lemma 4.2.15 / Cor. 4.3.9)**:
if `CompleteType T (Fin n)` is countable, then isolated complete `n`-types are dense in
`CompleteType T (Fin n)`. -/
theorem dense_isolated_of_countable_completeType {n : ℕ}
    (hCount : Countable (T.CompleteType (Fin n))) :
    Dense {p : T.CompleteType (Fin n) | IsIsolatedCompleteType T p} := by
  rw [dense_isolated_iff_forall_consistent_formula]
  intro φ₀ hφ₀
  by_contra hNone
  push Not at hNone
  -- Construct a full binary tree of consistent formulas below `φ₀`.
  let Node := { ψ : L.Formula (Fin n) //
    IsConsistentFormula T ψ ∧
    ∀ (M : Theory.ModelType.{u, v, max u v} T) (a : Fin n → M), ψ.Realize a → φ₀.Realize a }
  have hNodeNoIso : ∀ u : Node, ∀ p : T.CompleteType (Fin n),
      Formula.equivSentence u.1 ∈ p → ¬ IsIsolatedCompleteType T p := by
    intro u p hup hIso
    exact hNone p hIso (mem_completeType_of_imp u.2.2 hup)
  let splitF (u : Node) : L.Formula (Fin n) :=
    Classical.choose (exists_split_of_no_isolated u.2.1 (hNodeNoIso u))
  have hSplitSpec (u : Node) :
      IsConsistentFormula T (u.1 ⊓ splitF u) ∧ IsConsistentFormula T (u.1 ⊓ (splitF u).not) :=
    Classical.choose_spec (exists_split_of_no_isolated u.2.1 (hNodeNoIso u))
  let stepNode (u : Node) (b : Bool) : Node :=
    match b with
    | false =>
      ⟨u.1 ⊓ splitF u, (hSplitSpec u).1, fun M a h => u.2.2 M a ((Formula.realize_inf.1 h).1)⟩
    | true =>
      ⟨u.1 ⊓ (splitF u).not, (hSplitSpec u).2, fun M a h => u.2.2 M a ((Formula.realize_inf.1 h).1)⟩
  let tree : ∀ k : ℕ, (Fin k → Bool) → Node :=
    Nat.rec (fun _ => ⟨φ₀, hφ₀, fun _ _ h => h⟩)
      (fun k rec s => stepNode (rec (s ∘ Fin.castSucc)) (s (Fin.last k)))
  have hTreeSucc : ∀ (k : ℕ) (f : ℕ → Bool),
      tree (k + 1) (fun i : Fin (k + 1) => f i.1) =
        stepNode (tree k (fun i : Fin k => f i.1)) (f k) := fun k f => rfl
  have hTreeMono : ∀ (f : ℕ → Bool) {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      ∀ (M : Theory.ModelType.{u, v, max u v} T) (a : Fin n → M),
        (tree k₂ (fun i : Fin k₂ => f i.1)).1.Realize a →
        (tree k₁ (fun i : Fin k₁ => f i.1)).1.Realize a := by
    intro f k₁ k₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => intro M a h; exact h
    | succ d ih =>
      intro M a h
      have hPrev : (tree (k₁ + d) (fun i : Fin (k₁ + d) => f i.1)).1.Realize a := by
        rw [show k₁ + (d + 1) = (k₁ + d) + 1 from rfl, hTreeSucc] at h
        cases hf : f (k₁ + d)
        · simp only [stepNode, hf] at h
          exact (Formula.realize_inf.1 h).1
        · simp only [stepNode, hf] at h
          exact (Formula.realize_inf.1 h).1
      exact ih (Nat.le_add_right k₁ d) M a hPrev
  -- Each infinite branch `f : ℕ → Bool` yields a satisfiable theory and hence a complete type.
  have hBranchSat : ∀ f : ℕ → Bool,
      ((L.lhomWithConstants (Fin n)).onTheory T ∪
        Set.range (fun k : ℕ => Formula.equivSentence (tree k (fun i : Fin k => f i.1)).1)).IsSatisfiable := by
    intro f
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro Δ hΔsub
    classical
    let ks : Finset ℕ :=
      Δ.biUnion fun σ =>
        if h : ∃ k : ℕ, Formula.equivSentence (tree k (fun i : Fin k => f i.1)).1 = σ then
          {Classical.choose h}
        else ∅
    let K : ℕ := ks.sup id
    obtain ⟨M, a, hMa⟩ :=
      (isConsistentFormula_iff_exists_model (T := T)
        (tree K (fun i : Fin K => f i.1)).1).1 (tree K (fun i : Fin K => f i.1)).2.1
    let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
    have hMod : M ⊨ (Δ : L[[Fin n]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσ
      rcases hΔsub hσ with hTσ | ⟨k, rfl⟩
      · rcases hTσ with ⟨τ, hτ, rfl⟩
        exact (LHom.realize_onSentence M (L.lhomWithConstants (Fin n)) τ).2
          (Theory.realize_sentence_of_mem T hτ)
      · have hex : ∃ m : ℕ,
            Formula.equivSentence (tree m (fun i : Fin m => f i.1)).1 =
              Formula.equivSentence (tree k (fun i : Fin k => f i.1)).1 := ⟨k, rfl⟩
        let k' := Classical.choose hex
        have hk'_eq : Formula.equivSentence (tree k' (fun i : Fin k' => f i.1)).1 =
            Formula.equivSentence (tree k (fun i : Fin k => f i.1)).1 := Classical.choose_spec hex
        have hk'_mem : k' ∈ ks := by
          refine Finset.mem_biUnion.2 ⟨_, hσ, ?_⟩
          simp [k']
        have hk'_le : k' ≤ K := Finset.le_sup (f := id) hk'_mem
        dsimp only
        rw [← hk'_eq, Formula.realize_equivSentence M]
        exact hTreeMono f hk'_le M a hMa
    exact Theory.Model.isSatisfiable M
  let Γ_f (f : ℕ → Bool) : L[[Fin n]].Theory :=
    (L.lhomWithConstants (Fin n)).onTheory T ∪
      Set.range (fun k : ℕ => Formula.equivSentence (tree k (fun i : Fin k => f i.1)).1)
  let branchType (f : ℕ → Bool) : T.CompleteType (Fin n) :=
    let K := Classical.choice (hBranchSat f)
    let _ : L.Structure K := (L.lhomWithConstants (Fin n)).reduct K
    have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    have _ : K ⊨ T := by
      rw [Theory.model_iff]
      intro σ hσ
      exact (LHom.realize_onSentence K (L.lhomWithConstants (Fin n)) σ).1
        (Theory.realize_sentence_of_mem (Γ_f f) (Or.inl ⟨σ, hσ, rfl⟩))
    T.typeOf (fun i : Fin n => @Language.constantMap L[[Fin n]] K K.struc (L.con i))
  have hBranchMem : ∀ (f : ℕ → Bool) (k : ℕ),
      Formula.equivSentence (tree k (fun i : Fin k => f i.1)).1 ∈ branchType f := by
    intro f k
    dsimp only [branchType]
    let K := Classical.choice (hBranchSat f)
    let _ : L.Structure K := (L.lhomWithConstants (Fin n)).reduct K
    have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    have _ : K ⊨ T := by
      rw [Theory.model_iff]
      intro σ hσ
      exact (LHom.realize_onSentence K (L.lhomWithConstants (Fin n)) σ).1
        (Theory.realize_sentence_of_mem (Γ_f f) (Or.inl ⟨σ, hσ, rfl⟩))
    rw [Theory.CompleteType.formula_mem_typeOf]
    exact (Formula.realize_equivSentence K _).1
      (Theory.realize_sentence_of_mem (Γ_f f) (Or.inr ⟨k, rfl⟩))
  -- `branchType : (ℕ → Bool) → T.CompleteType (Fin n)` is injective.
  have hInj : Function.Injective branchType := by
    intro f g hfg
    by_contra hne
    have hEx : ∃ k : ℕ, f k ≠ g k := by
      by_contra hAll
      push Not at hAll
      exact hne (funext hAll)
    classical
    let k := Nat.find hEx
    have hk_ne : f k ≠ g k := Nat.find_spec hEx
    have hPrefix : (fun i : Fin k => f i.1) = (fun i : Fin k => g i.1) := by
      funext i
      by_contra hne_i
      exact Nat.find_min hEx i.2 hne_i
    let u : Node := tree k (fun i : Fin k => f i.1)
    have hf_mem : Formula.equivSentence (stepNode u (f k)).1 ∈ branchType f := by
      simpa [hTreeSucc, u] using hBranchMem f (k + 1)
    have hg_mem : Formula.equivSentence (stepNode u (g k)).1 ∈ branchType f := by
      rw [hfg]
      have h1 := hBranchMem g (k + 1)
      rw [hTreeSucc, ← hPrefix] at h1
      exact h1
    obtain ⟨K⟩ := (branchType f).isMaximal.1
    let _ : L.Structure K := (L.lhomWithConstants (Fin n)).reduct K
    have _ : (L.lhomWithConstants (Fin n)).IsExpansionOn K := LHom.isExpansionOn_reduct _ K
    have h1 := (Formula.realize_equivSentence K _).1
      (Theory.realize_sentence_of_mem (branchType f : L[[Fin n]].Theory) hf_mem)
    have h2 := (Formula.realize_equivSentence K _).1
      (Theory.realize_sentence_of_mem (branchType f : L[[Fin n]].Theory) hg_mem)
    cases hfk : f k <;> cases hgk : g k
    · exact hk_ne (hfk.trans hgk.symm)
    · simp only [stepNode, hfk, hgk, Formula.realize_inf, Formula.realize_not] at h1 h2
      exact h2.2 h1.2
    · simp only [stepNode, hfk, hgk, Formula.realize_inf, Formula.realize_not] at h1 h2
      exact h1.2 h2.2
    · exact hk_ne (hfk.trans hgk.symm)
  exact not_countable_nat_bool (hInj.countable)

/-- Every complete theory `T` in a countable language with countably many complete `n`-types for
every `n : ℕ` admits a prime model (in any target universe `w`). -/
theorem exists_primeModel_of_countable_types [Countable L.Symbols] (hT : T.IsComplete)
    (hCount : ∀ n : ℕ, Countable (T.CompleteType (Fin n))) :
    ∃ M : Theory.ModelType.{u, v, w} T, IsPrimeModel T M :=
  (exists_primeModel_iff_dense_isolated.{u, v, w} hT).2 fun n =>
    dense_isolated_of_countable_completeType (hCount n)

end CountableTypesAndPrime

/-! ### Isolation Descent from Parameter Expansions -/

section IsolationDescent

variable {L : Language.{u, v}}

private def listConj {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ listConj l

private lemma realize_listConj {M : Type w} [L.Structure M] {α : Type*}
    (l : List (L.Formula α)) (v : α → M) :
    (listConj l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [listConj]
  | cons φ l ih =>
    simp [listConj, Formula.realize_inf, ih]

private def listDisj {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊥
  | φ :: l => φ ⊔ listDisj l

private lemma realize_listDisj {M : Type w} [L.Structure M] {α : Type*}
    (l : List (L.Formula α)) (v : α → M) :
    (listDisj l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [listDisj]
  | cons φ l ih =>
    simp [listDisj, Formula.realize_sup, ih]

/-- **Isolation Descent Lemma**: let `T` be a complete `L`-theory, `M ⊨ T`, and `a : Fin n → M`.
If every complete `n`-type over `Th(M, a)` is isolated over `Th(M, a)`, then `T.typeOf a` is
already isolated over `T`.

This is the key step in Vaught's Never-Two Theorem: if `Th(M, a)` has a model that is both atomic
and countably saturated, then every `n`-type over `Th(M, a)` is isolated, forcing `tp(a)` to be
isolated over `T`. -/
theorem isIsolatedCompleteType_of_forall_isolated_paramTheory {T : L.Theory}
    (hT : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {n : ℕ} (a : Fin n → M)
    (hIso : ∀ q : (paramTheory L M a).CompleteType (Fin n),
      IsIsolatedCompleteType (paramTheory L M a) q) :
    IsIsolatedCompleteType T (T.typeOf a) := by
  let T_a := paramTheory L M a
  let s_n : L[[Fin n]].Structure M :=
    @Language.withConstantsStructure L M _ (Fin n) (constantsOn.structure a)
  have hModTa : @Theory.Model L[[Fin n]] M s_n T_a := by
    let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
    infer_instance
  let p : T.CompleteType (Fin n) := T.typeOf a
  -- `S` is the set of complete `n`-types over `T_a` whose `L`-restriction equals `p`.
  let S : Set (T_a.CompleteType (Fin n)) :=
    { q | ∀ φ ∈ completeTypeFormulaSet p,
        Formula.equivSentence ((L.lhomWithConstants (Fin n)).onFormula φ) ∈ q }
  have hFinAll : Finite (T_a.CompleteType (Fin n)) :=
    (finite_completeType_iff_forall_isolated (T := T_a) n).2 hIso
  have hFinS : Finite S := inferInstance
  -- Choose an isolating `L[[Fin n]]`-formula `ψ q` for each `q ∈ S`.
  let ψ : S → L[[Fin n]].Formula (Fin n) := fun q => Classical.choose (hIso q.1)
  have hψ_iso : ∀ q : S, IsolatesType T_a (ψ q) (completeTypeFormulaSet q.1) :=
    fun q => Classical.choose_spec (hIso q.1)
  -- Take the finite disjunction `Φ` of all `ψ q` for `q ∈ S`.
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let Φ : L[[Fin n]].Formula (Fin n) := listDisj ((Finset.univ : Finset S).toList.map ψ)
  -- In `(M, a)`, `Φ` implies every formula of `p`.
  have hΦ_imp_p : ∀ (v : Fin n → M), @Formula.Realize L[[Fin n]] M s_n _ Φ v →
      ∀ χ ∈ completeTypeFormulaSet p, χ.Realize v := by
    intro v hΦv χ hχp
    have hExQ : ∃ q : S, @Formula.Realize L[[Fin n]] M s_n _ (ψ q) v := by
      rw [@realize_listDisj L[[Fin n]] M s_n (Fin n)] at hΦv
      obtain ⟨_, hmem, hreal⟩ := hΦv
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hmem
      obtain ⟨q, rfl⟩ := hmem
      exact ⟨q, hreal⟩
    obtain ⟨q, hqv⟩ := hExQ
    have hχq : (L.lhomWithConstants (Fin n)).onFormula χ ∈ completeTypeFormulaSet q.1 := by
      rw [mem_completeTypeFormulaSet_iff]
      exact q.2 χ hχp
    have hImp := (hψ_iso q).2 _ hχq
    have hExpM : @LHom.IsExpansionOn L L[[Fin n]] (L.lhomWithConstants (Fin n)) M _ s_n := by
      let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
      infer_instance
    have hModM : @Formula.Realize L[[Fin n]] M s_n _
        ((ψ q).imp ((L.lhomWithConstants (Fin n)).onFormula χ)) v := by
      by_contra hNotImp
      have hNotImp' : @Formula.Realize L[[Fin n]] M s_n _
          ((ψ q) ⊓ ((L.lhomWithConstants (Fin n)).onFormula χ).not) v := by
        rw [Formula.realize_imp] at hNotImp
        push Not at hNotImp
        rw [Formula.realize_inf, Formula.realize_not]
        exact hNotImp
      have hExM : @Sentence.Realize L[[Fin n]] M s_n
          (((ψ q) ⊓ ((L.lhomWithConstants (Fin n)).onFormula χ).not).exClosure) :=
        (@CraigInterpolation.realize_exClosure_iff L[[Fin n]] (Fin n) _ M s_n _ _).2 ⟨v, hNotImp'⟩
      have hTaComp : T_a.IsComplete := paramTheory_isComplete L M a
      obtain ⟨K⟩ := hTaComp.1
      have hEq : @ElementarilyEquivalent L[[Fin n]] M K s_n K.struc :=
        @Theory.IsComplete.models_elementarily_equivalent L[[Fin n]] T_a hTaComp M K s_n K.struc
          hModTa K.is_model inferInstance inferInstance
      have hExK : K ⊨ (((ψ q) ⊓ ((L.lhomWithConstants (Fin n)).onFormula χ).not).exClosure) :=
        (elementarilyEquivalent_iff.1 hEq _).1 hExM
      obtain ⟨u, hu⟩ := (CraigInterpolation.realize_exClosure_iff _).1 hExK
      rw [Formula.realize_inf, Formula.realize_not] at hu
      have hImpK := (Theory.models_formula_iff.1 hImp) K u
      rw [Formula.realize_imp] at hImpK
      exact hu.2 (hImpK hu.1)
    rw [Formula.realize_imp] at hModM
    exact (LHom.realize_onFormula (L := L) (L' := L[[Fin n]]) (M := M)
      (L.lhomWithConstants (Fin n)) χ (v := v)).1 (hModM hqv)
  -- Consider the `L[[Fin n]][[Fin n]]`-theory `Δ` asserting `T_a`, `p(c)`, and `¬ Φ(c)`.
  let Δ_T : L[[Fin n]][[Fin n]].Theory := (L[[Fin n]].lhomWithConstants (Fin n)).onTheory T_a
  let Δ_p : L[[Fin n]][[Fin n]].Theory :=
    (fun φ => Formula.equivSentence ((L.lhomWithConstants (Fin n)).onFormula φ)) ''
      completeTypeFormulaSet p
  let Δ : L[[Fin n]][[Fin n]].Theory := Δ_T ∪ Δ_p ∪ {(Formula.equivSentence Φ).not}
  have hUnsat : ¬ Δ.IsSatisfiable := by
    rintro ⟨K⟩
    let sK_a : L[[Fin n]].Structure K := (L[[Fin n]].lhomWithConstants (Fin n)).reduct K
    have hExpK_a : (L[[Fin n]].lhomWithConstants (Fin n)).IsExpansionOn K :=
      LHom.isExpansionOn_reduct _ K
    have hK_Ta : @Theory.Model L[[Fin n]] K sK_a T_a := by
      rw [Theory.model_iff]
      intro σ hσ
      exact (@LHom.realize_onSentence _ _ K sK_a K.struc _ hExpK_a σ).1
        (Theory.realize_sentence_of_mem Δ (Or.inl (Or.inl ⟨σ, hσ, rfl⟩)))
    let b : Fin n → K := fun i => @Language.constantMap L[[Fin n]][[Fin n]] K K.struc (L[[Fin n]].con i)
    let q : T_a.CompleteType (Fin n) := @Theory.typeOf L[[Fin n]] T_a (Fin n) K sK_a inferInstance hK_Ta b
    have hqS : q ∈ S := by
      intro φ hφp
      rw [@Theory.CompleteType.formula_mem_typeOf L[[Fin n]] T_a (Fin n) K sK_a inferInstance hK_Ta b]
      exact (@Formula.realize_equivSentence L[[Fin n]] K sK_a (Fin n) K.struc hExpK_a _).1
        (Theory.realize_sentence_of_mem Δ (Or.inl (Or.inr ⟨φ, hφp, rfl⟩)))
    have hψ_mem : Formula.equivSentence (ψ ⟨q, hqS⟩) ∈ q := (hψ_iso ⟨q, hqS⟩).mem_completeType
    have hψ_real : @Formula.Realize L[[Fin n]] K sK_a _ (ψ ⟨q, hqS⟩) b :=
      (@Theory.CompleteType.formula_mem_typeOf L[[Fin n]] T_a (Fin n) K sK_a inferInstance hK_Ta b _).1 hψ_mem
    have hΦ_real : @Formula.Realize L[[Fin n]] K sK_a _ Φ b := by
      rw [@realize_listDisj L[[Fin n]] K sK_a (Fin n)]
      exact ⟨ψ ⟨q, hqS⟩, List.mem_map.2 ⟨⟨q, hqS⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩,
        hψ_real⟩
    have hΦ_sent : K ⊨ Formula.equivSentence Φ :=
      (@Formula.realize_equivSentence L[[Fin n]] K sK_a (Fin n) K.struc hExpK_a Φ).2 hΦ_real
    have hNotΦ : K ⊨ (Formula.equivSentence Φ).not :=
      Theory.realize_sentence_of_mem Δ (Or.inr rfl)
    exact (Sentence.realize_not K).1 hNotΦ hΦ_sent
  -- By compactness, a finite subset `Δ₀ ⊆ Δ` is unsatisfiable.
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hUnsat
  dsimp only [Theory.IsFinitelySatisfiable] at hUnsat
  push Not at hUnsat
  obtain ⟨Δ₀, hΔ₀_sub, hΔ₀_unsat⟩ := hUnsat
  -- Extract the finite list of formulas from `completeTypeFormulaSet p` appearing in `Δ₀`.
  let φs : List (L.Formula (Fin n)) :=
    Δ₀.toList.filterMap fun σ =>
      if h : ∃ φ ∈ completeTypeFormulaSet p,
          Formula.equivSentence ((L.lhomWithConstants (Fin n)).onFormula φ) = σ then
        some (Classical.choose h)
      else none
  have hφs_mem : ∀ φ ∈ φs, φ ∈ completeTypeFormulaSet p := by
    intro φ hφ
    simp only [φs, List.mem_filterMap, Finset.mem_toList] at hφ
    obtain ⟨σ, _, hσ⟩ := hφ
    split_ifs at hσ with h
    exact (Option.some.inj hσ) ▸ (Classical.choose_spec h).1
  let φ₀ : L.Formula (Fin n) := listConj φs
  -- `φ₀` is realized by `a` in `M`, hence consistent with `T`.
  have hφ₀_a : φ₀.Realize a := by
    rw [realize_listConj]
    intro φ hφ
    exact Theory.CompleteType.formula_mem_typeOf.1
      ((mem_completeTypeFormulaSet_iff p φ).1 (hφs_mem φ hφ))
  have hφ₀_cons : IsConsistentFormula T φ₀ :=
    isConsistentFormula_of_realize (T := T) hφ₀_a
  -- In `M`, `φ₀` implies `Φ` and hence every `χ ∈ completeTypeFormulaSet p`.
  have hφ₀_imp_M : ∀ (v : Fin n → M), φ₀.Realize v →
      ∀ χ ∈ completeTypeFormulaSet p, χ.Realize v := by
    intro v hφ₀v χ hχp
    refine hΦ_imp_p v ?_ χ hχp
    by_contra hNotΦv
    let s_nn : L[[Fin n]][[Fin n]].Structure M :=
      @Language.withConstantsStructure L[[Fin n]] M s_n (Fin n) (constantsOn.structure v)
    have hExp_nn : @LHom.IsExpansionOn L[[Fin n]] L[[Fin n]][[Fin n]]
        (L[[Fin n]].lhomWithConstants (Fin n)) M s_n s_nn := by
      let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure v
      infer_instance
    have hExp_L : @LHom.IsExpansionOn L L[[Fin n]] (L.lhomWithConstants (Fin n)) M _ s_n := by
      let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure a
      infer_instance
    have hModΔ₀ : @Theory.Model L[[Fin n]][[Fin n]] M s_nn (Δ₀ : L[[Fin n]][[Fin n]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσ
      rcases hΔ₀_sub hσ with (⟨τ, hτ, rfl⟩ | ⟨φ, hφp, rfl⟩) | hEq
      · exact (@LHom.realize_onSentence _ _ M s_n s_nn _ hExp_nn τ).2
          (@Theory.realize_sentence_of_mem L[[Fin n]] M s_n T_a hModTa τ hτ)
      · have hex : ∃ φ' ∈ completeTypeFormulaSet p,
            Formula.equivSentence ((L.lhomWithConstants (Fin n)).onFormula φ') =
              Formula.equivSentence ((L.lhomWithConstants (Fin n)).onFormula φ) :=
          ⟨φ, hφp, rfl⟩
        let φ' := Classical.choose hex
        have hφ'_spec := Classical.choose_spec hex
        have hφ'_mem : φ' ∈ φs := by
          simp only [φs, List.mem_filterMap, Finset.mem_toList]
          exact ⟨_, hσ, dite_eq_left hex⟩
        have hφ'_real : φ'.Realize v := (realize_listConj φs v).1 hφ₀v φ' hφ'_mem
        dsimp only
        rw [← hφ'_spec.2,
          @Formula.realize_equivSentence L[[Fin n]] M s_n (Fin n) s_nn hExp_nn]
        exact (LHom.realize_onFormula (L := L) (L' := L[[Fin n]]) (M := M)
          (L.lhomWithConstants (Fin n)) φ' (v := v)).2 hφ'_real
      · rw [Set.mem_singleton_iff] at hEq
        rw [hEq, @Sentence.realize_not L[[Fin n]][[Fin n]] M s_nn,
          @Formula.realize_equivSentence L[[Fin n]] M s_n (Fin n) s_nn hExp_nn]
        exact hNotΦv
    exact hΔ₀_unsat (@Theory.Model.isSatisfiable _ _ M inferInstance s_nn hModΔ₀)
  -- Since `T` is complete, `φ₀` isolates `p` over `T`.
  refine ⟨φ₀, hφ₀_cons, fun χ hχp => ?_⟩
  rw [Theory.models_formula_iff]
  intro N v
  rw [Formula.realize_imp]
  intro hφ₀v
  by_contra hNotχv
  have hExN : N ⊨ (φ₀ ⊓ χ.not).exClosure :=
    (CraigInterpolation.realize_exClosure_iff (φ₀ ⊓ χ.not)).2
      ⟨v, Formula.realize_inf.2 ⟨hφ₀v, Formula.realize_not.2 hNotχv⟩⟩
  have hExM : M ⊨ (φ₀ ⊓ χ.not).exClosure := by
    have hEq : N ≅[L] M := hT.models_elementarily_equivalent N M
    exact (elementarilyEquivalent_iff.1 hEq _).1 hExN
  obtain ⟨u, hu⟩ := (CraigInterpolation.realize_exClosure_iff (φ₀ ⊓ χ.not)).1 hExM
  rw [Formula.realize_inf, Formula.realize_not] at hu
  exact hu.2 (hφ₀_imp_M u hu.1 χ hχp)

end IsolationDescent

/-! ### Vaught's Never-Two Theorem -/

section VaughtNeverTwo

variable {L : Language.{u, v}}

private lemma equiv_withConstantsStructure_of_reduct {M : Type w} {n : ℕ}
    [s : L[[Fin n]].Structure M] :
    let sL : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
    let b : Fin n → M := fun i => @Language.constantMap L[[Fin n]] M s (L.con i)
    let s_n : L[[Fin n]].Structure M :=
      @Language.withConstantsStructure L M sL (Fin n) (constantsOn.structure b)
    Nonempty (@Equiv L[[Fin n]] M M s_n s) := by
  intro sL b s_n
  refine ⟨@Language.Equiv.mk L[[Fin n]] M M s_n s (_root_.Equiv.refl M)
    (fun {k} f x => by
      cases k with
      | zero =>
        rcases f with g | i
        · rfl
        · change b i = @Structure.funMap L[[Fin n]] M s 0 (Sum.inr i) x
          rw [Subsingleton.elim x default]
          rfl
      | succ k =>
        rcases f with g | e
        · rfl
        · exact PEmpty.elim e)
    (fun {k} R x => by
      rcases R with R | e
      · rfl
      · exact Empty.elim e)⟩

/-- **Vaught's Never-Two Theorem (1961)** (Marker Thm 4.3.21; Hodges Thm 7.2.7; Chang & Keisler
Thm 2.3.15): for any complete first-order theory `T` in a countable language `L`, there do not
exist two non-isomorphic countable models `M₁, M₂` such that every countable model of `T` is
`L`-isomorphic to `M₁` or `M₂`. -/
theorem not_two_countable_models [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (M₁ M₂ : Theory.ModelType.{u, v, w} T) (hCount₁ : Countable M₁) (hCount₂ : Countable M₂)
    (hNe : ¬ Nonempty (M₁ ≃[L] M₂)) :
    ¬ ∀ M : Theory.ModelType.{u, v, w} T, Countable M →
        Nonempty (M ≃[L] M₁) ∨ Nonempty (M ≃[L] M₂) := by
  intro hAll
  -- Step 1: Since `M₁ ≄ M₂`, not every complete `n`-type over `T` is isolated.
  have hExNonIso : ∃ n : ℕ, ∃ p : T.CompleteType (Fin n), ¬ IsIsolatedCompleteType T p := by
    by_contra hAllIso
    push Not at hAllIso
    have hAt₁ : IsAtomicModel T M₁ := fun n a => hAllIso n (T.typeOf a)
    have hAt₂ : IsAtomicModel T M₂ := fun n a => hAllIso n (T.typeOf a)
    exact hNe (nonempty_equiv_of_isAtomicModel hT hCount₁ hCount₂ hAt₁ hAt₂)
  obtain ⟨n, p, hNotIso⟩ := hExNonIso
  -- Step 2: Every complete `k`-type over `T` is realized in `M₁` or `M₂`, so `S_k(T)` is countable.
  have hCountTypes : ∀ k : ℕ, Countable (T.CompleteType (Fin k)) := by
    intro k
    have hSurj : Function.Surjective (Sum.elim (T.typeOf (M := M₁) (α := Fin k))
        (T.typeOf (M := M₂) (α := Fin k))) := by
      intro q
      obtain ⟨N, hCountN, a, ha⟩ :=
        exists_countable_model_realizing_completeType.{u, v, w} q
      rcases hAll N hCountN with h1 | h2
      · obtain ⟨e⟩ := h1
        refine ⟨Sum.inl (e ∘ a), ?_⟩
        dsimp only [Sum.elim_inl]
        rw [← Equiv.coe_toElementaryEmbedding e,
          typeOf_comp_elementaryEmbedding e.toElementaryEmbedding a, ha]
      · obtain ⟨e⟩ := h2
        refine ⟨Sum.inr (e ∘ a), ?_⟩
        dsimp only [Sum.elim_inr]
        rw [← Equiv.coe_toElementaryEmbedding e,
          typeOf_comp_elementaryEmbedding e.toElementaryEmbedding a, ha]
    exact hSurj.countable
  -- Step 3: Obtain a countable saturated model `M_s` and a prime (countable atomic) model `M₀`.
  obtain ⟨M_s, hCountS, hSatS⟩ :=
    (exists_countablySaturated_iff_countable_types.{u, v, w} hT).2 hCountTypes
  obtain ⟨M₀, hPrime₀⟩ := exists_primeModel_of_countable_types.{u, v, w} hT hCountTypes
  have hCount₀ : Countable M₀ := countable_of_isPrimeModel hPrime₀
  have hAt₀ : IsAtomicModel T M₀ := isAtomicModel_of_isPrimeModel hPrime₀
  -- Step 4: `M_s` realizes `p`, so `M_s` is not atomic and hence `M₀ ≄ M_s`.
  obtain ⟨a, ha⟩ := completeType_realized_of_isCountablySaturated hT hSatS p
  have hNotAtS : ¬ IsAtomicModel T M_s := fun hAtS => hNotIso (ha ▸ hAtS n a)
  have hNe0S : ¬ Nonempty (M₀ ≃[L] M_s) := fun ⟨e⟩ =>
    hNotAtS ((isAtomicModel_iff_of_equiv e).1 hAt₀)
  -- Hence every countable model of `T` is isomorphic to `M₀` or `M_s`.
  have hAll0S : ∀ M : Theory.ModelType.{u, v, w} T, Countable M →
      Nonempty (M ≃[L] M₀) ∨ Nonempty (M ≃[L] M_s) := by
    intro M hCountM
    rcases hAll M₀ hCount₀ with h₀₁ | h₀₂
    · obtain ⟨e₀₁⟩ := h₀₁
      rcases hAll M_s hCountS with hs₁ | hs₂
      · obtain ⟨es₁⟩ := hs₁
        exact False.elim (hNe0S ⟨es₁.symm.comp e₀₁⟩)
      · obtain ⟨es₂⟩ := hs₂
        rcases hAll M hCountM with h₁ | h₂
        · obtain ⟨e₁⟩ := h₁; exact Or.inl ⟨e₀₁.symm.comp e₁⟩
        · obtain ⟨e₂⟩ := h₂; exact Or.inr ⟨es₂.symm.comp e₂⟩
    · obtain ⟨e₀₂⟩ := h₀₂
      rcases hAll M_s hCountS with hs₁ | hs₂
      · obtain ⟨es₁⟩ := hs₁
        rcases hAll M hCountM with h₁ | h₂
        · obtain ⟨e₁⟩ := h₁; exact Or.inr ⟨es₁.symm.comp e₁⟩
        · obtain ⟨e₂⟩ := h₂; exact Or.inl ⟨e₀₂.symm.comp e₂⟩
      · obtain ⟨es₂⟩ := hs₂
        exact False.elim (hNe0S ⟨es₂.symm.comp e₀₂⟩)
  -- Step 5: Expand `M_s` by `a`, form `T_a = Th(M_s, a)`, and take a prime model `N_a` of `T_a`.
  let T_a := paramTheory L M_s a
  have hTaComplete : T_a.IsComplete := paramTheory_isComplete L M_s a
  have hCountTaTypes : ∀ k : ℕ, Countable (T_a.CompleteType (Fin k)) := fun k =>
    @countable_completeType_paramTheory L T M_s _ _ n k a (hCountTypes (n + k))
  obtain ⟨N_a, hPrimeNa⟩ := exists_primeModel_of_countable_types.{u, v, w} hTaComplete hCountTaTypes
  have hCountNa : Countable N_a := countable_of_isPrimeModel hPrimeNa
  have hAtNa : IsAtomicModel T_a N_a := isAtomicModel_of_isPrimeModel hPrimeNa
  -- Step 6: The `L`-reduct `N` of `N_a` realizes `p`, so `N ≄ M₀`, hence `N ≃ M_s` is saturated.
  let sL_N : L.Structure N_a := (L.lhomWithConstants (Fin n)).reduct N_a
  have hExpN : (L.lhomWithConstants (Fin n)).IsExpansionOn N_a :=
    LHom.isExpansionOn_reduct _ N_a
  have hModNT : @Theory.Model L N_a sL_N T := by
    rw [Theory.model_iff]
    intro σ hσ
    have hσTa : (L.lhomWithConstants (Fin n)).onSentence σ ∈ T_a := by
      let _ : (constantsOn (Fin n)).Structure M_s := constantsOn.structure a
      change M_s ⊨ (L.lhomWithConstants (Fin n)).onSentence σ
      exact (LHom.realize_onSentence M_s (L.lhomWithConstants (Fin n)) σ).2
        (Theory.realize_sentence_of_mem T hσ)
    exact (@LHom.realize_onSentence L L[[Fin n]] N_a sL_N N_a.struc _ hExpN σ).1
      (Theory.realize_sentence_of_mem T_a hσTa)
  let N : Theory.ModelType.{u, v, w} T := @Theory.ModelType.of L T N_a sL_N hModNT inferInstance
  let b : Fin n → N := fun i => @Language.constantMap L[[Fin n]] N_a N_a.struc (L.con i)
  have hTypeb : T.typeOf b = p := by
    rw [← ha]
    refine SetLike.ext fun ψ => ?_
    rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
    let φ := Formula.equivSentence.symm ψ
    have h1 : φ.Realize b ↔ N_a ⊨ Formula.equivSentence φ :=
      (@Formula.realize_equivSentence L N_a sL_N (Fin n) N_a.struc hExpN φ).symm
    have h2 : N_a ⊨ Formula.equivSentence φ ↔ Formula.equivSentence φ ∈ T_a := by
      let s_ms : L[[Fin n]].Structure M_s :=
        @Language.withConstantsStructure L M_s _ (Fin n) (constantsOn.structure a)
      have hModMs : @Theory.Model L[[Fin n]] M_s s_ms T_a := by
        let _ : (constantsOn (Fin n)).Structure M_s := constantsOn.structure a
        infer_instance
      have hEqNaMs : @ElementarilyEquivalent L[[Fin n]] N_a M_s N_a.struc s_ms :=
        @Theory.IsComplete.models_elementarily_equivalent L[[Fin n]] T_a hTaComplete
          N_a M_s N_a.struc s_ms N_a.is_model hModMs inferInstance inferInstance
      exact (elementarilyEquivalent_iff.1 hEqNaMs (Formula.equivSentence φ))
    exact h1.trans (h2.trans (formula_mem_paramTheory_iff a φ))
  have hNotAtN : ¬ IsAtomicModel T N := fun hAtN => hNotIso (hTypeb ▸ hAtN n b)
  have hNeN0 : ¬ Nonempty (N ≃[L] M₀) := fun ⟨e⟩ =>
    hNotAtN ((isAtomicModel_iff_of_equiv e.symm).1 hAt₀)
  have hEquivNS : Nonempty (N ≃[L] M_s) := (hAll0S N hCountNa).resolve_left hNeN0
  obtain ⟨eNS⟩ := hEquivNS
  have hSatN : IsCountablySaturated L N := isCountablySaturated_of_equiv eNS.symm hSatS
  -- Step 7: Therefore `N_a` is also countably saturated in `L[[Fin n]]`.
  have hSatNa : IsCountablySaturated L[[Fin n]] N_a := by
    let s_n : L[[Fin n]].Structure N_a :=
      @Language.withConstantsStructure L N_a sL_N (Fin n) (constantsOn.structure b)
    have hSat_sn : @IsCountablySaturated L[[Fin n]] N_a s_n inferInstance :=
      @isCountablySaturated_withConstants L N_a sL_N inferInstance hSatN n b
    obtain ⟨eId⟩ := equiv_withConstantsStructure_of_reduct (L := L) (M := N_a) (n := n)
      (s := N_a.struc)
    exact @isCountablySaturated_of_equiv L[[Fin n]] N_a N_a s_n N_a.struc
      inferInstance inferInstance eId hSat_sn
  -- Step 8: Since `N_a` is both atomic and countably saturated over `T_a`, every `n`-type over
  -- `T_a` is isolated over `T_a`, contradicting `¬ IsIsolatedCompleteType T p`.
  have hAllIsoTa : ∀ q : T_a.CompleteType (Fin n), IsIsolatedCompleteType T_a q := by
    intro q
    obtain ⟨c, hc⟩ := completeType_realized_of_isCountablySaturated hTaComplete hSatNa q
    exact hc ▸ hAtNa n c
  exact hNotIso (ha ▸ isIsolatedCompleteType_of_forall_isolated_paramTheory hT a hAllIsoTa)

/-- **Vaught's Never-Two Theorem (constructive 3-model form)**: if `M₁, M₂` are two non-isomorphic
countable models of a complete theory `T` in a countable language `L`, then there exists a third
countable model `M₃` of `T` that is non-isomorphic to both `M₁` and `M₂`. -/
theorem exists_third_countable_model_of_not_equiv [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsComplete) (M₁ M₂ : Theory.ModelType.{u, v, w} T)
    (hCount₁ : Countable M₁) (hCount₂ : Countable M₂) (hNe : ¬ Nonempty (M₁ ≃[L] M₂)) :
    ∃ M₃ : Theory.ModelType.{u, v, w} T,
      Countable M₃ ∧ ¬ Nonempty (M₃ ≃[L] M₁) ∧ ¬ Nonempty (M₃ ≃[L] M₂) := by
  have h := not_two_countable_models hT M₁ M₂ hCount₁ hCount₂ hNe
  push Not at h
  obtain ⟨M₃, hC, h1, h2⟩ := h
  exact ⟨M₃, hC, not_nonempty_iff.2 h1, not_nonempty_iff.2 h2⟩

/-- Setoid of `L`-isomorphism on countable models of `T` in universe `w`. -/
def countableModelIsoSetoid (T : L.Theory) :
    Setoid { M : Theory.ModelType.{u, v, w} T // Countable M } where
  r M N := Nonempty (M.1 ≃[L] N.1)
  iseqv :=
    ⟨fun M => ⟨Language.Equiv.refl L M.1⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₂.comp e₁⟩⟩

/-- Isomorphism classes of countable models of `T` in universe `w`. -/
abbrev CountableModelClass (T : L.Theory) : Type (max u v (w + 1)) :=
  Quotient (countableModelIsoSetoid.{u, v, w} T)

/-- **Vaught's Never-Two Theorem (cardinal form for countable models)**: the number of isomorphism
classes of countable models of a complete theory `T` in a countable language `L` is never `2`. -/
theorem card_countableModelClass_ne_two [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsComplete) :
    Cardinal.mk (CountableModelClass.{u, v, w} T) ≠ 2 := by
  intro hCard
  have hEq : Cardinal.mk (CountableModelClass.{u, v, w} T) =
      Cardinal.mk (ULift.{max u v (w + 1)} (Fin 2)) := by
    rw [hCard, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]
    simp
  obtain ⟨e⟩ := Cardinal.eq.1 hEq
  let e' : CountableModelClass.{u, v, w} T ≃ Fin 2 := e.trans _root_.Equiv.ulift
  obtain ⟨M₁, hM₁⟩ := Quotient.exists_rep (e'.symm 0)
  obtain ⟨M₂, hM₂⟩ := Quotient.exists_rep (e'.symm 1)
  have hNe : ¬ Nonempty (M₁.1 ≃[L] M₂.1) := by
    intro hIso
    have hq : (⟦M₁⟧ : CountableModelClass.{u, v, w} T) = ⟦M₂⟧ := Quotient.sound hIso
    rw [hM₁, hM₂] at hq
    have h01 : (0 : Fin 2) = 1 := e'.symm.injective hq
    exact absurd h01 (by decide)
  apply not_two_countable_models hT M₁.1 M₂.1 M₁.2 M₂.2 hNe
  intro M hCountM
  have hcases : e' ⟦⟨M, hCountM⟩⟧ = 0 ∨ e' ⟦⟨M, hCountM⟩⟧ = 1 := by
    match h : e' ⟦⟨M, hCountM⟩⟧ with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases hcases with h0 | h1
  · left
    have hq : (⟦⟨M, hCountM⟩⟧ : CountableModelClass.{u, v, w} T) = ⟦M₁⟧ := by
      rw [hM₁, ← h0, e'.symm_apply_apply]
    exact Quotient.exact hq
  · right
    have hq : (⟦⟨M, hCountM⟩⟧ : CountableModelClass.{u, v, w} T) = ⟦M₂⟧ := by
      rw [hM₂, ← h1, e'.symm_apply_apply]
    exact Quotient.exact hq

/-- Setoid of `L`-isomorphism on countably infinite models of `T` in universe `w`. -/
def countablyInfiniteModelIsoSetoid (T : L.Theory) :
    Setoid { M : Theory.ModelType.{u, v, w} T // Countable M ∧ Infinite M } where
  r M N := Nonempty (M.1 ≃[L] N.1)
  iseqv :=
    ⟨fun M => ⟨Language.Equiv.refl L M.1⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₂.comp e₁⟩⟩

/-- Isomorphism classes of countably infinite models of `T` in universe `w` (representing the
countable spectrum `I(T, ℵ₀)`). -/
abbrev CountablyInfiniteModelClass (T : L.Theory) : Type (max u v (w + 1)) :=
  Quotient (countablyInfiniteModelIsoSetoid.{u, v, w} T)

/-- **Vaught's Never-Two Theorem (`I(T, ℵ₀) ≠ 2`)**: for any complete theory `T` in a countable
language `L`, the number of isomorphism classes of countably infinite models of `T` is never `2`. -/
theorem card_countablyInfiniteModelClass_ne_two [Countable L.Symbols] {T : L.Theory}
    (hT : T.IsComplete) :
    Cardinal.mk (CountablyInfiniteModelClass.{u, v, w} T) ≠ 2 := by
  intro hCard
  have hEq : Cardinal.mk (CountablyInfiniteModelClass.{u, v, w} T) =
      Cardinal.mk (ULift.{max u v (w + 1)} (Fin 2)) := by
    rw [hCard, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]
    simp
  obtain ⟨e⟩ := Cardinal.eq.1 hEq
  let e' : CountablyInfiniteModelClass.{u, v, w} T ≃ Fin 2 := e.trans _root_.Equiv.ulift
  obtain ⟨M₁, hM₁⟩ := Quotient.exists_rep (e'.symm 0)
  obtain ⟨M₂, hM₂⟩ := Quotient.exists_rep (e'.symm 1)
  have hNe : ¬ Nonempty (M₁.1 ≃[L] M₂.1) := by
    intro hIso
    have hq : (⟦M₁⟧ : CountablyInfiniteModelClass.{u, v, w} T) = ⟦M₂⟧ := Quotient.sound hIso
    rw [hM₁, hM₂] at hq
    have h01 : (0 : Fin 2) = 1 := e'.symm.injective hq
    exact absurd h01 (by decide)
  -- Since `T` is complete and `M₁` is infinite, every model of `T` is infinite.
  have hAllInf : ∀ M : Theory.ModelType.{u, v, w} T, Infinite M := by
    intro M
    have hEqM : M₁.1 ≅[L] M := hT.models_elementarily_equivalent M₁.1 M
    have _ : Infinite M₁.1 := M₁.2.2
    by_contra hNotInf
    rw [not_infinite_iff_finite] at hNotInf
    let _ : Fintype M := Fintype.ofFinite M
    have hGe₁ : M₁.1 ⊨ Sentence.cardGe L (Fintype.card M + 1) := by
      rw [Sentence.realize_cardGe]
      have hInj : Function.Injective (fun i : ULift.{w} (Fin (Fintype.card M + 1)) =>
          Infinite.natEmbedding M₁.1 i.down.1) :=
        fun _ _ h => ULift.ext (Fin.ext ((Infinite.natEmbedding M₁.1).injective h))
      simpa [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin] using
        Cardinal.mk_le_of_injective hInj
    have hGeM : M ⊨ Sentence.cardGe L (Fintype.card M + 1) :=
      (elementarilyEquivalent_iff.1 hEqM _).1 hGe₁
    rw [Sentence.realize_cardGe, Cardinal.mk_fintype, Nat.cast_le] at hGeM
    omega
  apply not_two_countable_models hT M₁.1 M₂.1 M₁.2.1 M₂.2.1 hNe
  intro M hCountM
  have hcases : e' ⟦⟨M, hCountM, hAllInf M⟩⟧ = 0 ∨ e' ⟦⟨M, hCountM, hAllInf M⟩⟧ = 1 := by
    match h : e' ⟦⟨M, hCountM, hAllInf M⟩⟧ with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases hcases with h0 | h1
  · left
    have hq : (⟦⟨M, hCountM, hAllInf M⟩⟧ : CountablyInfiniteModelClass.{u, v, w} T) = ⟦M₁⟧ := by
      rw [hM₁, ← h0, e'.symm_apply_apply]
    exact Quotient.exact hq
  · right
    have hq : (⟦⟨M, hCountM, hAllInf M⟩⟧ : CountablyInfiniteModelClass.{u, v, w} T) = ⟦M₂⟧ := by
      rw [hM₂, ← h1, e'.symm_apply_apply]
    exact Quotient.exact hq

end VaughtNeverTwo

end TruthMines.Core.ModelTheory.SaturatedAndVaught
