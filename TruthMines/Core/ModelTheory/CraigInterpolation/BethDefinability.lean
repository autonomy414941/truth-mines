/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.LanguageMap
public import TruthMines.Core.ModelTheory.CraigInterpolation.LanguageSum
public import TruthMines.Core.ModelTheory.CraigInterpolation.RobinsonCraig

/-!
# Beth's Definability Theorem

This file proves **Beth's Definability Theorem** (E. W. Beth, 1953) as a consequence of
Craig's Interpolation Theorem (`craig_interpolation_theory`).

## Main definitions

- `ImplicitlyDefinesFormula ι ψ T` / `ExplicitlyDefinesFormula ι ψ T`: implicit and explicit
  definability of an arbitrary `L'`-formula `ψ` over a sublanguage `ι : L →ᴸ L'` modulo `T`.
- `ImplicitlyDefinesRel ι R T` / `ExplicitlyDefinesRel ι R T`: implicit and explicit definability
  of an `n`-ary relation symbol `R : L'.Relations n` over `ι : L →ᴸ L'` modulo `T`.
- `ImplicitlyDefinesFunc ι f T` / `ExplicitlyDefinesFunc ι f T`: implicit and explicit definability
  of an `n`-ary function symbol `f : L'.Functions n` (via its graph) over `ι : L →ᴸ L'` modulo `T`.
- `singleRelation`, `addRelation`, `newRelation`, `singleFunction`, `addFunction`, `newFunction`:
  canonical single-symbol language extensions `L ⊕ singleRelation n` and `L ⊕ singleFunction n`.

## Main results

- `beth_definability_formula`: general projective Beth definability for arbitrary formulas.
- `implicitlyDefinesFormula_iff_explicitlyDefinesFormula`: equivalence of implicit and explicit
  definability for arbitrary formulas.
- `beth_definability_rel` and `implicitlyDefinesRel_iff_explicitlyDefinesRel`: Beth's Definability
  Theorem for relation symbols (Chang & Keisler Thm. 2.2.22; Hodges Thm. 6.6.4; Marker Thm. 4.2.3).
- `beth_definability_func` and `implicitlyDefinesFunc_iff_explicitlyDefinesFunc`: Beth's
  Definability Theorem for function symbols via their graphs.
- `beth_definability_addRelation` and `beth_definability_addFunction`: specializations to
  single-symbol extensions `addRelation L n` and `addFunction L n`.

## References

- C. C. Chang & H. J. Keisler, *Model Theory* (3rd ed., 1990), §2.2, Theorem 2.2.22.
- W. Hodges, *Model Theory* (1993), §6.6, Theorem 6.6.4 (Projective Beth's Theorem).
- D. Marker, *Model Theory: An Introduction* (GTM 217, 2002), §4.2, Theorem 4.2.3.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.CraigInterpolation

open FirstOrder FirstOrder.Language

universe u v u' v' w

private theorem addConstants_isExpansionOn' {L L' : Language} (φ : L →ᴸ L') (α : Type*)
    (M : Type*) [L'.Structure M] (v : α → M) :
    @LHom.IsExpansionOn L[[α]] L'[[α]] (φ.addConstants α) M
      (@Language.withConstantsStructure L M (φ.reduct M) α (constantsOn.structure v))
      (@Language.withConstantsStructure L' M _ α (constantsOn.structure v)) := by
  let _ : L.Structure M := φ.reduct M
  let _ : (constantsOn α).Structure M := constantsOn.structure v
  exact LHom.sumMap_isExpansionOn φ (LHom.id _) M

private theorem structure_eq_of_funMap_relMap {L : Language} {M : Type*}
    {s₁ s₂ : L.Structure M}
    (hfun : ∀ {n} (f : L.Functions n) (xs : Fin n → M),
      @Structure.funMap L M s₁ n f xs = @Structure.funMap L M s₂ n f xs)
    (hrel : ∀ {n} (r : L.Relations n) (xs : Fin n → M),
      @Structure.RelMap L M s₁ n r xs ↔ @Structure.RelMap L M s₂ n r xs) :
    s₁ = s₂ := by
  cases s₁
  cases s₂
  congr 1
  · funext n f xs
    exact hfun f xs
  · funext n r xs
    exact propext (hrel r xs)

section FormulaDefinability

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {α : Type w}

/-- A theory `T : L'.Theory` *implicitly defines* a formula `ψ : L'.Formula α` over `ι : L →ᴸ L'`
if any two models of `T` on the same carrier with identical `L`-reducts assign `ψ` the same truth
value at every variable assignment `v : α → M`. -/
def ImplicitlyDefinesFormula (ι : L →ᴸ L') (ψ : L'.Formula α) (T : L'.Theory) : Prop :=
  ∀ (M : Type max u' v' w) [Nonempty M] (s₁ s₂ : L'.Structure M),
    @Theory.Model L' M s₁ T →
    @Theory.Model L' M s₂ T →
    @LHom.reduct L L' ι M s₁ = @LHom.reduct L L' ι M s₂ →
    ∀ v : α → M, @Formula.Realize L' M s₁ α ψ v ↔ @Formula.Realize L' M s₂ α ψ v

/-- A theory `T : L'.Theory` *explicitly defines* a formula `ψ : L'.Formula α` over `ι : L →ᴸ L'`
if there exists an `L`-formula `φ : L.Formula α` such that `T` entails `ψ ↔ ι(φ)`. -/
def ExplicitlyDefinesFormula (ι : L →ᴸ L') (ψ : L'.Formula α) (T : L'.Theory) : Prop :=
  ∃ φ : L.Formula α, T ⊨ᵇ ψ.iff (ι.onFormula φ)

/-- Explicit definability implies implicit definability. -/
theorem ExplicitlyDefinesFormula.implicitlyDefinesFormula {ι : L →ᴸ L'} {ψ : L'.Formula α}
    {T : L'.Theory} (hexp : ExplicitlyDefinesFormula ι ψ T) :
    ImplicitlyDefinesFormula ι ψ T := by
  rcases hexp with ⟨φ, hφ⟩
  intro M hne s₁ s₂ hM₁ hM₂ hred v
  have h1 : @Formula.Realize L' M s₁ α ψ v ↔ @Formula.Realize L' M s₁ α (ι.onFormula φ) v := by
    let M₁ : Theory.ModelType.{u', v', max u' v' w} T :=
      { Carrier := M, struc := s₁, is_model := hM₁, nonempty' := hne }
    have hreal := (Theory.models_formula_iff.1 hφ) M₁ v
    simpa [Formula.Realize, BoundedFormula.realize_iff] using hreal
  have h2 : @Formula.Realize L' M s₂ α ψ v ↔ @Formula.Realize L' M s₂ α (ι.onFormula φ) v := by
    let M₂ : Theory.ModelType.{u', v', max u' v' w} T :=
      { Carrier := M, struc := s₂, is_model := hM₂, nonempty' := hne }
    have hreal := (Theory.models_formula_iff.1 hφ) M₂ v
    simpa [Formula.Realize, BoundedFormula.realize_iff] using hreal
  have hr₁ : @Formula.Realize L' M s₁ α (ι.onFormula φ) v ↔
      @Formula.Realize L M (@LHom.reduct L L' ι M s₁) α φ v :=
    @LHom.realize_onFormula L L' M (@LHom.reduct L L' ι M s₁) α s₁ ι
      (@LHom.isExpansionOn_reduct L L' ι M s₁) φ v
  have hr₂ : @Formula.Realize L' M s₂ α (ι.onFormula φ) v ↔
      @Formula.Realize L M (@LHom.reduct L L' ι M s₂) α φ v :=
    @LHom.realize_onFormula L L' M (@LHom.reduct L L' ι M s₂) α s₂ ι
      (@LHom.isExpansionOn_reduct L L' ι M s₂) φ v
  rw [h1, h2, hr₁, hr₂, hred]

/-- **Projective Beth Definability Theorem (Formula Form)** (Hodges Thm. 6.6.4):
If `T : L'.Theory` implicitly defines `ψ : L'.Formula α` over `ι : L →ᴸ L'`, then `T` explicitly
defines `ψ` by an `L`-formula `φ : L.Formula α`. -/
theorem beth_definability_formula {ι : L →ᴸ L'} {ψ : L'.Formula α} {T : L'.Theory}
    (himp : ImplicitlyDefinesFormula ι ψ T) :
    ExplicitlyDefinesFormula ι ψ T := by
  let ιC : L[[α]] →ᴸ L'[[α]] := ι.addConstants α
  let σ : L'[[α]].Sentence := Formula.equivSentence ψ
  let T₁ : L'[[α]].Theory := (L'.lhomWithConstants α).onTheory T ∪ {σ}
  let T₂ : L'[[α]].Theory := (L'.lhomWithConstants α).onTheory T ∪ {σ.not}
  have hunsat :
      ¬ ((pushoutInl ιC ιC).onTheory T₁ ∪ (pushoutInr ιC ιC).onTheory T₂).IsSatisfiable := by
    rintro ⟨M⟩
    let TU := (pushoutInl ιC ιC).onTheory T₁ ∪ (pushoutInr ιC ιC).onTheory T₂
    have hM₁T : ∀ τ ∈ T, M ⊨ (pushoutInl ιC ιC).onSentence ((L'.lhomWithConstants α).onSentence τ) :=
      fun τ hτ => Theory.realize_sentence_of_mem TU (Or.inl ⟨_, Or.inl ⟨τ, hτ, rfl⟩, rfl⟩)
    have hM₂T : ∀ τ ∈ T, M ⊨ (pushoutInr ιC ιC).onSentence ((L'.lhomWithConstants α).onSentence τ) :=
      fun τ hτ => Theory.realize_sentence_of_mem TU (Or.inr ⟨_, Or.inl ⟨τ, hτ, rfl⟩, rfl⟩)
    have hM₁σ : M ⊨ (pushoutInl ιC ιC).onSentence σ :=
      Theory.realize_sentence_of_mem TU (Or.inl ⟨σ, Or.inr rfl, rfl⟩)
    have hM₂σ : M ⊨ (pushoutInr ιC ιC).onSentence σ.not :=
      Theory.realize_sentence_of_mem TU (Or.inr ⟨σ.not, Or.inr rfl, rfl⟩)
    let s₁C : L'[[α]].Structure M := (pushoutInl ιC ιC).reduct M
    let s₂C : L'[[α]].Structure M := (pushoutInr ιC ιC).reduct M
    let s₁ : L'.Structure M := @LHom.reduct L' L'[[α]] (L'.lhomWithConstants α) M s₁C
    let s₂ : L'.Structure M := @LHom.reduct L' L'[[α]] (L'.lhomWithConstants α) M s₂C
    have hmod₁ : @Theory.Model L' M s₁ T := by
      rw [@Theory.model_iff L' M s₁ T]
      intro τ hτ
      have h1 : @Sentence.Realize L'[[α]] M s₁C ((L'.lhomWithConstants α).onSentence τ) :=
        (@LHom.realize_onSentence L'[[α]] _ M s₁C _ (pushoutInl ιC ιC)
          (LHom.isExpansionOn_reduct _ _) _).1 (hM₁T τ hτ)
      exact (@LHom.realize_onSentence L' L'[[α]] M s₁ s₁C (L'.lhomWithConstants α)
        (@LHom.isExpansionOn_reduct L' L'[[α]] (L'.lhomWithConstants α) M s₁C) τ).1 h1
    have hmod₂ : @Theory.Model L' M s₂ T := by
      rw [@Theory.model_iff L' M s₂ T]
      intro τ hτ
      have h2 : @Sentence.Realize L'[[α]] M s₂C ((L'.lhomWithConstants α).onSentence τ) :=
        (@LHom.realize_onSentence L'[[α]] _ M s₂C _ (pushoutInr ιC ιC)
          (LHom.isExpansionOn_reduct _ _) _).1 (hM₂T τ hτ)
      exact (@LHom.realize_onSentence L' L'[[α]] M s₂ s₂C (L'.lhomWithConstants α)
        (@LHom.isExpansionOn_reduct L' L'[[α]] (L'.lhomWithConstants α) M s₂C) τ).1 h2
    have hred : @LHom.reduct L L' ι M s₁ = @LHom.reduct L L' ι M s₂ := by
      apply structure_eq_of_funMap_relMap
      · intro k f xs
        have heq := congrArg (fun τ : L[[α]] →ᴸ _ => τ.onFunction (Sum.inl f))
          (pushoutInl_comp_eq_pushoutInr_comp ιC ιC)
        exact congrArg (fun g => Structure.funMap g xs) heq
      · intro k r xs
        have heq := congrArg (fun τ : L[[α]] →ᴸ _ => τ.onRelation (Sum.inl r))
          (pushoutInl_comp_eq_pushoutInr_comp ιC ιC)
        exact iff_of_eq (congrArg (fun g => Structure.RelMap g xs) heq)
    let v : α → M := fun a => @Structure.funMap L'[[α]] M s₁C 0 (L'.con a) ![]
    have hv₂ : (fun a => @Structure.funMap L'[[α]] M s₂C 0 (L'.con a) ![]) = v := by
      funext a
      have heq := congrArg (fun τ : L[[α]] →ᴸ _ => τ.onFunction (L.con a))
        (pushoutInl_comp_eq_pushoutInr_comp ιC ιC)
      exact (congrArg (fun g => Structure.funMap g ![]) heq).symm
    have hψ₁ : @Formula.Realize L' M s₁ α ψ v := by
      have h1 : @Sentence.Realize L'[[α]] M s₁C σ :=
        (@LHom.realize_onSentence L'[[α]] _ M s₁C _ (pushoutInl ιC ιC)
          (LHom.isExpansionOn_reduct _ _) σ).1 hM₁σ
      exact (@Formula.realize_equivSentence L' M s₁ α s₁C
        (@LHom.isExpansionOn_reduct L' L'[[α]] (L'.lhomWithConstants α) M s₁C) ψ).1 h1
    have hψ₂ : ¬ @Formula.Realize L' M s₂ α ψ v := by
      have h2 : ¬ @Sentence.Realize L'[[α]] M s₂C σ :=
        (@LHom.realize_onSentence L'[[α]] _ M s₂C _ (pushoutInr ιC ιC)
          (LHom.isExpansionOn_reduct _ _) σ.not).1 hM₂σ
      intro hreal
      apply h2
      rw [@Formula.realize_equivSentence L' M s₂ α s₂C
        (@LHom.isExpansionOn_reduct L' L'[[α]] (L'.lhomWithConstants α) M s₂C) ψ]
      change @Formula.Realize L' M s₂ α ψ (fun a => @Structure.funMap L'[[α]] M s₂C 0 (L'.con a) ![])
      rw [hv₂]
      exact hreal
    exact hψ₂ ((himp M s₁ s₂ hmod₁ hmod₂ hred v).1 hψ₁)
  rcases craig_interpolation_theory hunsat with ⟨θ, hθ₁, hθ₂⟩
  refine ⟨Formula.equivSentence.symm θ, ?_⟩
  rw [Theory.models_formula_iff]
  intro M v
  rw [Formula.Realize, BoundedFormula.realize_iff]
  change ψ.Realize v ↔ (ι.onFormula (Formula.equivSentence.symm θ)).Realize v
  let _ : (constantsOn α).Structure M := constantsOn.structure v
  have hMT : M ⊨ (L'.lhomWithConstants α).onTheory T := by
    rw [Theory.model_iff]
    rintro _ ⟨τ, hτ, rfl⟩
    exact (LHom.realize_onSentence (M := M) (L'.lhomWithConstants α) τ).2
      (Theory.realize_sentence_of_mem T hτ)
  constructor
  · intro hψ
    have hMσ : M ⊨ σ := (Formula.realize_equivSentence M ψ).2 hψ
    have hMT₁ : M ⊨ T₁ := by
      rw [Theory.model_iff]
      rintro τ (hτ | rfl)
      · exact Theory.realize_sentence_of_mem _ hτ
      · exact hMσ
    have hMθ : M ⊨ ιC.onSentence θ := hθ₁.realize_sentence M
    let _ : L.Structure M := ι.reduct M
    have hexp := addConstants_isExpansionOn' ι α M v
    have hreduct : @Sentence.Realize L[[α]] M
        (@Language.withConstantsStructure L M (ι.reduct M) α (constantsOn.structure v)) θ :=
      (@LHom.realize_onSentence L[[α]] L'[[α]] M
        (@Language.withConstantsStructure L M (ι.reduct M) α (constantsOn.structure v))
        (@Language.withConstantsStructure L' M _ α (constantsOn.structure v))
        ιC hexp θ).1 hMθ
    have hθv : (Formula.equivSentence.symm θ).Realize v :=
      (Formula.realize_equivSentence_symm (M := M) θ v).2 hreduct
    exact (LHom.realize_onFormula ι (Formula.equivSentence.symm θ)).2 hθv
  · intro hφ
    by_contra hψ
    have hMσ : M ⊨ σ.not :=
      (Sentence.realize_not M).2 fun hsat => hψ ((Formula.realize_equivSentence M ψ).1 hsat)
    have hMT₂ : M ⊨ T₂ := by
      rw [Theory.model_iff]
      rintro τ (hτ | rfl)
      · exact Theory.realize_sentence_of_mem _ hτ
      · exact hMσ
    have hMnθ : ¬ M ⊨ ιC.onSentence θ :=
      (Sentence.realize_not M).1 (hθ₂.realize_sentence M)
    let _ : L.Structure M := ι.reduct M
    have hθv : (Formula.equivSentence.symm θ).Realize v :=
      (LHom.realize_onFormula ι (Formula.equivSentence.symm θ)).1 hφ
    have hreduct : @Sentence.Realize L[[α]] M
        (@Language.withConstantsStructure L M (ι.reduct M) α (constantsOn.structure v)) θ :=
      (Formula.realize_equivSentence_symm (M := M) θ v).1 hθv
    have hexp := addConstants_isExpansionOn' ι α M v
    exact hMnθ ((@LHom.realize_onSentence L[[α]] L'[[α]] M
      (@Language.withConstantsStructure L M (ι.reduct M) α (constantsOn.structure v))
      (@Language.withConstantsStructure L' M _ α (constantsOn.structure v))
      ιC hexp θ).2 hreduct)

/-- Implicit and explicit definability of a formula over a sublanguage are equivalent. -/
theorem implicitlyDefinesFormula_iff_explicitlyDefinesFormula
    {ι : L →ᴸ L'} {ψ : L'.Formula α} {T : L'.Theory} :
    ImplicitlyDefinesFormula ι ψ T ↔ ExplicitlyDefinesFormula ι ψ T :=
  ⟨beth_definability_formula, ExplicitlyDefinesFormula.implicitlyDefinesFormula⟩

end FormulaDefinability

private theorem realize_rel_var {L' : Language} {M : Type*} [L'.Structure M]
    {n : ℕ} (R : L'.Relations n) (xs : Fin n → M) :
    (R.formula Term.var).Realize xs ↔ Structure.RelMap R xs :=
  Iff.rfl

section RelationAndFunctionDefinability

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {n : ℕ}

/-- A theory `T : L'.Theory` *implicitly defines* an `n`-ary relation symbol `R : L'.Relations n`
over `ι : L →ᴸ L'` if any two models of `T` on the same carrier with identical `L`-reducts assign
`R` the same interpretation. -/
def ImplicitlyDefinesRel (ι : L →ᴸ L') (R : L'.Relations n) (T : L'.Theory) : Prop :=
  ∀ (M : Type max u' v') [Nonempty M] (s₁ s₂ : L'.Structure M),
    @Theory.Model L' M s₁ T →
    @Theory.Model L' M s₂ T →
    @LHom.reduct L L' ι M s₁ = @LHom.reduct L L' ι M s₂ →
    ∀ xs : Fin n → M, @Structure.RelMap L' M s₁ n R xs ↔ @Structure.RelMap L' M s₂ n R xs

/-- A theory `T : L'.Theory` *explicitly defines* an `n`-ary relation symbol `R : L'.Relations n`
over `ι : L →ᴸ L'` if there exists an `L`-formula `φ : L.Formula (Fin n)` such that `T` entails
`∀ x₁ ... xₙ, R(x₁, ..., xₙ) ↔ ι(φ)(x₁, ..., xₙ)`. -/
def ExplicitlyDefinesRel (ι : L →ᴸ L') (R : L'.Relations n) (T : L'.Theory) : Prop :=
  ∃ φ : L.Formula (Fin n), T ⊨ᵇ (R.formula Term.var).iff (ι.onFormula φ)

/-- **Beth's Definability Theorem (Relation Form)** (Chang & Keisler Thm. 2.2.22; Hodges Thm. 6.6.4;
Marker Thm. 4.2.3):
If `T : L'.Theory` implicitly defines an `n`-ary relation symbol `R : L'.Relations n` over
`ι : L →ᴸ L'`, then `T` explicitly defines `R` by an `L`-formula `φ : L.Formula (Fin n)`. -/
theorem beth_definability_rel {ι : L →ᴸ L'} {R : L'.Relations n} {T : L'.Theory}
    (himp : ImplicitlyDefinesRel ι R T) :
    ExplicitlyDefinesRel ι R T := by
  apply beth_definability_formula (ψ := R.formula Term.var)
  intro M _ s₁ s₂ hM₁ hM₂ hred xs
  rw [@realize_rel_var L' M s₁, @realize_rel_var L' M s₂]
  exact himp M s₁ s₂ hM₁ hM₂ hred xs

/-- Explicit definability of a relation symbol implies implicit definability. -/
theorem ExplicitlyDefinesRel.implicitlyDefinesRel {ι : L →ᴸ L'} {R : L'.Relations n}
    {T : L'.Theory} (hexp : ExplicitlyDefinesRel ι R T) :
    ImplicitlyDefinesRel ι R T := by
  have h := ExplicitlyDefinesFormula.implicitlyDefinesFormula (ψ := R.formula Term.var) hexp
  intro M _ s₁ s₂ hM₁ hM₂ hred xs
  have h' := h M s₁ s₂ hM₁ hM₂ hred xs
  rwa [@realize_rel_var L' M s₁, @realize_rel_var L' M s₂] at h'

/-- Equivalence of implicit and explicit definability for relation symbols. -/
theorem implicitlyDefinesRel_iff_explicitlyDefinesRel
    {ι : L →ᴸ L'} {R : L'.Relations n} {T : L'.Theory} :
    ImplicitlyDefinesRel ι R T ↔ ExplicitlyDefinesRel ι R T :=
  ⟨beth_definability_rel, ExplicitlyDefinesRel.implicitlyDefinesRel⟩

/-- A theory `T : L'.Theory` *implicitly defines* an `n`-ary function symbol `f : L'.Functions n`
over `ι : L →ᴸ L'` if any two models of `T` on the same carrier with identical `L`-reducts assign
`f` the same interpretation. -/
def ImplicitlyDefinesFunc (ι : L →ᴸ L') (f : L'.Functions n) (T : L'.Theory) : Prop :=
  ∀ (M : Type max u' v') [Nonempty M] (s₁ s₂ : L'.Structure M),
    @Theory.Model L' M s₁ T →
    @Theory.Model L' M s₂ T →
    @LHom.reduct L L' ι M s₁ = @LHom.reduct L L' ι M s₂ →
    ∀ xs : Fin n → M, @Structure.funMap L' M s₁ n f xs = @Structure.funMap L' M s₂ n f xs

/-- A theory `T : L'.Theory` *explicitly defines* an `n`-ary function symbol `f : L'.Functions n`
over `ι : L →ᴸ L'` if there exists an `L`-formula `φ : L.Formula (Fin (n + 1))` such that `T`
entails `∀ y x₁ ... xₙ, (f(x₁, ..., xₙ) = y) ↔ ι(φ)(y, x₁, ..., xₙ)` (using Mathlib's
`Formula.graph f`, where coordinate `0` is the output `y` and coordinates `1, ..., n` are the
inputs `x₁, ..., xₙ`). -/
def ExplicitlyDefinesFunc (ι : L →ᴸ L') (f : L'.Functions n) (T : L'.Theory) : Prop :=
  ∃ φ : L.Formula (Fin (n + 1)), T ⊨ᵇ (Formula.graph f).iff (ι.onFormula φ)

/-- **Beth's Definability Theorem (Function Form)**:
If `T : L'.Theory` implicitly defines an `n`-ary function symbol `f : L'.Functions n` over
`ι : L →ᴸ L'`, then `T` explicitly defines the graph of `f` by an `L`-formula
`φ : L.Formula (Fin (n + 1))`. -/
theorem beth_definability_func {ι : L →ᴸ L'} {f : L'.Functions n} {T : L'.Theory}
    (himp : ImplicitlyDefinesFunc ι f T) :
    ExplicitlyDefinesFunc ι f T := by
  apply beth_definability_formula (ψ := Formula.graph f)
  intro M _ s₁ s₂ hM₁ hM₂ hred v
  have hv : Fin.cons (v 0) (v ∘ Fin.succ) = v := Fin.cons_self_tail v
  rw [← hv, @Formula.realize_graph L' M s₁ n f (v ∘ Fin.succ) (v 0),
      @Formula.realize_graph L' M s₂ n f (v ∘ Fin.succ) (v 0),
      himp M s₁ s₂ hM₁ hM₂ hred (v ∘ Fin.succ)]

/-- Explicit definability of a function symbol implies implicit definability. -/
theorem ExplicitlyDefinesFunc.implicitlyDefinesFunc {ι : L →ᴸ L'} {f : L'.Functions n}
    {T : L'.Theory} (hexp : ExplicitlyDefinesFunc ι f T) :
    ImplicitlyDefinesFunc ι f T := by
  have h := ExplicitlyDefinesFormula.implicitlyDefinesFormula (ψ := Formula.graph f) hexp
  intro M _ s₁ s₂ hM₁ hM₂ hred xs
  have hiff := h M s₁ s₂ hM₁ hM₂ hred (Fin.cons (@Structure.funMap L' M s₁ n f xs) xs)
  rw [@Formula.realize_graph L' M s₁ n f xs (@Structure.funMap L' M s₁ n f xs),
      @Formula.realize_graph L' M s₂ n f xs (@Structure.funMap L' M s₁ n f xs)] at hiff
  exact (hiff.1 rfl).symm

/-- Equivalence of implicit and explicit definability for function symbols. -/
theorem implicitlyDefinesFunc_iff_explicitlyDefinesFunc
    {ι : L →ᴸ L'} {f : L'.Functions n} {T : L'.Theory} :
    ImplicitlyDefinesFunc ι f T ↔ ExplicitlyDefinesFunc ι f T :=
  ⟨beth_definability_func, ExplicitlyDefinesFunc.implicitlyDefinesFunc⟩

end RelationAndFunctionDefinability

section SingleSymbolExtensions

variable (L : Language.{u, v}) (n : ℕ)

/-- The language consisting of a single `n`-ary relation symbol. -/
def singleRelation (n : ℕ) : Language.{0, 0} where
  Functions _ := PEmpty
  Relations k := PLift (k = n)

/-- The language `L` extended by a single fresh `n`-ary relation symbol. -/
abbrev addRelation (L : Language.{u, v}) (n : ℕ) : Language.{u, v} :=
  L.sum (singleRelation n)

/-- The fresh `n`-ary relation symbol in `addRelation L n`. -/
def newRelation (L : Language.{u, v}) (n : ℕ) : (addRelation L n).Relations n :=
  Sum.inr ⟨rfl⟩

/-- The canonical inclusion `L →ᴸ addRelation L n`. -/
def addRelationInl (L : Language.{u, v}) (n : ℕ) : L →ᴸ addRelation L n :=
  LHom.sumInl

/-- The language consisting of a single `n`-ary function symbol. -/
def singleFunction (n : ℕ) : Language.{0, 0} where
  Functions k := PLift (k = n)
  Relations _ := PEmpty

/-- The language `L` extended by a single fresh `n`-ary function symbol. -/
abbrev addFunction (L : Language.{u, v}) (n : ℕ) : Language.{u, v} :=
  L.sum (singleFunction n)

/-- The fresh `n`-ary function symbol in `addFunction L n`. -/
def newFunction (L : Language.{u, v}) (n : ℕ) : (addFunction L n).Functions n :=
  Sum.inr ⟨rfl⟩

/-- The canonical inclusion `L →ᴸ addFunction L n`. -/
def addFunctionInl (L : Language.{u, v}) (n : ℕ) : L →ᴸ addFunction L n :=
  LHom.sumInl

/-- **Beth's Definability Theorem for a single adjoined `n`-ary relation symbol**. -/
theorem beth_definability_addRelation {L : Language.{u, v}} {n : ℕ}
    {T : (addRelation L n).Theory}
    (himp : ImplicitlyDefinesRel (addRelationInl L n) (newRelation L n) T) :
    ExplicitlyDefinesRel (addRelationInl L n) (newRelation L n) T :=
  beth_definability_rel himp

/-- **Beth's Definability Theorem for a single adjoined `n`-ary function symbol**. -/
theorem beth_definability_addFunction {L : Language.{u, v}} {n : ℕ}
    {T : (addFunction L n).Theory}
    (himp : ImplicitlyDefinesFunc (addFunctionInl L n) (newFunction L n) T) :
    ExplicitlyDefinesFunc (addFunctionInl L n) (newFunction L n) T :=
  beth_definability_func himp

end SingleSymbolExtensions

end TruthMines.Core.ModelTheory.CraigInterpolation
