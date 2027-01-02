module

public import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Statement

/-!
# Formula Complexity, Diagrams, Finite Support, and Direct-Limit Preservation

Core reusable infrastructure for the preservation, model-completeness, and quantifier-elimination
theorems:
- syntactic closure of `IsQF`, `IsUniversal`, `IsExistential`, and `IsUniversalExistential`;
- quantifier-free and universal diagrams, canonical embeddings from diagram models, and finite
  constant support for sentences in `L[[M]]`;
- constructing embeddings on generated substructures from quantifier-free agreement;
- direct-limit preservation for `∀∃` theories, the Tarski–Vaught elementary chain theorem, and
  elementary extensions of existentially closed embeddings.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w w'

/-! ## `IsUniversalExistential` basic API -/

lemma isUniversalExistential_all_iff {L : Language.{u, v}} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α (n + 1)} :
    IsUniversalExistential φ.all ↔ IsUniversalExistential φ :=
  Iff.rfl

lemma isUniversalExistential_of_isExistential {L : Language.{u, v}} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsExistential) : IsUniversalExistential φ := by
  cases φ with
  | all ψ =>
    exfalso
    cases h with
    | of_isQF hqf => exact BoundedFormula.not_all_isQF _ hqf
  | falsum | equal _ _ | rel _ _ | imp _ _ => exact h

lemma isUniversalExistential_of_isQF {L : Language.{u, v}} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) : IsUniversalExistential φ :=
  isUniversalExistential_of_isExistential h.isExistential

lemma isUniversalExistential_of_isUniversal {L : Language.{u, v}} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsUniversal) : IsUniversalExistential φ := by
  induction h with
  | of_isQF hqf => exact isUniversalExistential_of_isQF hqf
  | all _ ih => exact ih

lemma isUniversalExistential_alls {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n},
      IsUniversalExistential φ → IsUniversalExistential φ.alls := by
  intro n
  induction n with
  | zero => intro φ h; exact h
  | succ n ih => intro φ h; exact ih (φ := φ.all) h

lemma isUniversal_alls {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → φ.alls.IsUniversal := by
  intro n
  induction n with
  | zero => intro φ h; exact h
  | succ n ih => intro φ h; exact ih (φ := φ.all) h.all

lemma isExistential_exs {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsExistential → φ.exs.IsExistential := by
  intro n
  induction n with
  | zero => intro φ h; exact h
  | succ n ih => intro φ h; exact ih (φ := φ.ex) h.ex

lemma isQF_relabel {L : Language.{u, v}} {α β : Type*} {m n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA => exact (hA.relabel g).isQF
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

lemma isUniversal_relabel {L : Language.{u, v}} {α β : Type*} {m n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsUniversal) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsUniversal := by
  induction h with
  | of_isQF hqf => exact (isQF_relabel hqf g).isUniversal
  | all _ ih => rw [BoundedFormula.relabel_all]; exact ih.all

lemma isExistential_relabel {L : Language.{u, v}} {α β : Type*} {m n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsExistential) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsExistential := by
  induction h with
  | of_isQF hqf => exact (isQF_relabel hqf g).isExistential
  | ex _ ih => rw [BoundedFormula.relabel_ex]; exact ih.ex

lemma isQF_castLE {L : Language.{u, v}} {α : Type*} {l n : ℕ} {h : l ≤ n}
    {φ : L.BoundedFormula α l} (hφ : φ.IsQF) : (φ.castLE h).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA => exact hA.castLE.isQF
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

lemma isUniversal_castLE {L : Language.{u, v}} {α : Type*} {l : ℕ}
    {φ : L.BoundedFormula α l} (hφ : φ.IsUniversal) :
    ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsUniversal := by
  induction hφ with
  | of_isQF hqf => intro _ _; exact (isQF_castLE hqf).isUniversal
  | all _ ih => intro n h; exact (ih (n := n + 1) (h := Nat.add_le_add_right h 1)).all

lemma isExistential_castLE {L : Language.{u, v}} {α : Type*} {l : ℕ}
    {φ : L.BoundedFormula α l} (hφ : φ.IsExistential) :
    ∀ {n : ℕ} {h : l ≤ n}, (φ.castLE h).IsExistential := by
  induction hφ with
  | of_isQF hqf => intro _ _; exact (isQF_castLE hqf).isExistential
  | ex _ ih => intro n h; exact (ih (n := n + 1) (h := Nat.add_le_add_right h 1)).ex

lemma isQF_liftAt {L : Language.{u, v}} {α : Type*} {n k m : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) : (φ.liftAt k m).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA => exact (hA.liftAt).isQF
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

lemma isUniversal_liftAt {L : Language.{u, v}} {α : Type*} {n k m : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsUniversal) : (φ.liftAt k m).IsUniversal := by
  induction h with
  | of_isQF hqf => exact (isQF_liftAt hqf).isUniversal
  | all _ ih => exact (isUniversal_castLE ih).all

lemma isExistential_liftAt {L : Language.{u, v}} {α : Type*} {n k m : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsExistential) : (φ.liftAt k m).IsExistential := by
  induction h with
  | of_isQF hqf => exact (isQF_liftAt hqf).isExistential
  | ex _ ih => exact (isExistential_castLE ih).ex

lemma isQF_constantsVarsEquiv {L : Language.{u, v}} {γ α : Type*} {n : ℕ}
    {φ : L[[γ]].BoundedFormula α n} (h : φ.IsQF) :
    (BoundedFormula.constantsVarsEquiv φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

lemma isQF_constantsVarsEquiv_symm {L : Language.{u, v}} {γ α : Type*} {n : ℕ}
    {φ : L.BoundedFormula (γ ⊕ α) n} (h : φ.IsQF) :
    (BoundedFormula.constantsVarsEquiv.symm φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

lemma isUniversal_constantsVarsEquiv {L : Language.{u, v}} {γ α : Type*} {n : ℕ}
    {φ : L[[γ]].BoundedFormula α n} (h : φ.IsUniversal) :
    (BoundedFormula.constantsVarsEquiv φ).IsUniversal := by
  induction h with
  | of_isQF hqf => exact (isQF_constantsVarsEquiv hqf).isUniversal
  | all _ ih => exact ih.all

lemma isExistential_constantsVarsEquiv {L : Language.{u, v}} {γ α : Type*} {n : ℕ}
    {φ : L[[γ]].BoundedFormula α n} (h : φ.IsExistential) :
    (BoundedFormula.constantsVarsEquiv φ).IsExistential := by
  induction h with
  | of_isQF hqf => exact (isQF_constantsVarsEquiv hqf).isExistential
  | ex _ ih => exact ih.ex

lemma isQF_relabelEquiv {L : Language.{u, v}} {α β : Type*} (g : α ≃ β) {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) : (BoundedFormula.relabelEquiv g φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

lemma isUniversal_relabelEquiv {L : Language.{u, v}} {α β : Type*} (g : α ≃ β) {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsUniversal) : (BoundedFormula.relabelEquiv g φ).IsUniversal := by
  induction h with
  | of_isQF hqf => exact (isQF_relabelEquiv g hqf).isUniversal
  | all _ ih => exact ih.all

lemma isExistential_relabelEquiv {L : Language.{u, v}} {α β : Type*} (g : α ≃ β) {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsExistential) : (BoundedFormula.relabelEquiv g φ).IsExistential := by
  induction h with
  | of_isQF hqf => exact (isQF_relabelEquiv g hqf).isExistential
  | ex _ ih => exact ih.ex

lemma isQF_equivSentence {L : Language.{u, v}} {α : Type*} {φ : L.Formula α} (h : φ.IsQF) :
    (Formula.equivSentence φ).IsQF := by
  simp only [Formula.equivSentence, Equiv.symm_trans_apply]
  have h1 : ((BoundedFormula.relabelEquiv (Equiv.sumEmpty α Empty)).symm φ).IsQF := by
    have : (BoundedFormula.relabelEquiv (Equiv.sumEmpty α Empty)).symm φ =
        BoundedFormula.relabelEquiv (Equiv.sumEmpty α Empty).symm φ := rfl
    rw [this]
    exact isQF_relabelEquiv _ h
  exact isQF_constantsVarsEquiv_symm h1

lemma isQF_equivSentence_symm {L : Language.{u, v}} {α : Type*} {φ : L[[α]].Sentence}
    (h : φ.IsQF) : (Formula.equivSentence.symm φ).IsQF := by
  simp only [Formula.equivSentence, Equiv.symm_symm, Equiv.trans_apply]
  exact isQF_relabelEquiv _ (isQF_constantsVarsEquiv h)

lemma isUniversal_equivSentence_symm {L : Language.{u, v}} {α : Type*} {φ : L[[α]].Sentence}
    (h : φ.IsUniversal) : (Formula.equivSentence.symm φ).IsUniversal := by
  simp only [Formula.equivSentence, Equiv.symm_symm, Equiv.trans_apply]
  exact isUniversal_relabelEquiv _ (isUniversal_constantsVarsEquiv h)

lemma isExistential_equivSentence_symm {L : Language.{u, v}} {α : Type*} {φ : L[[α]].Sentence}
    (h : φ.IsExistential) : (Formula.equivSentence.symm φ).IsExistential := by
  simp only [Formula.equivSentence, Equiv.symm_symm, Equiv.trans_apply]
  exact isExistential_relabelEquiv _ (isExistential_constantsVarsEquiv h)

lemma isQF_restrictFreeVar {L : Language.{u, v}} {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) (f : φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp (ih1 _) (ih2 _)

lemma isUniversal_restrictFreeVar {L : Language.{u, v}} {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsUniversal) (f : φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsUniversal := by
  induction h with
  | of_isQF hqf => exact (isQF_restrictFreeVar hqf f).isUniversal
  | all _ ih => exact (ih f).all

lemma isExistential_restrictFreeVar {L : Language.{u, v}} {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsExistential) (f : φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsExistential := by
  induction h with
  | of_isQF hqf => exact (isQF_restrictFreeVar hqf f).isExistential
  | ex _ ih =>
    change (BoundedFormula.ex
      (BoundedFormula.restrictFreeVar _ ((f ∘ Set.inclusion _) ∘ Set.inclusion _))).IsExistential
    exact (ih _).ex

/-! ## Negation Duality and Conjunction Closure -/

lemma exists_isExistential_not_of_isUniversal {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsUniversal) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsExistential ∧
      ∀ (M : Type*) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction h with
  | of_isQF hqf =>
    refine ⟨_, hqf.not.isExistential, fun M _ v xs => BoundedFormula.realize_not⟩
  | all _ ih =>
    obtain ⟨ψ, hψ, hiff⟩ := ih
    refine ⟨ψ.ex, hψ.ex, fun M _ v xs => ?_⟩
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, not_forall]
    exact exists_congr fun a => hiff M v (Fin.snoc xs a)

lemma exists_isUniversal_not_of_isExistential {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsExistential) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsUniversal ∧
      ∀ (M : Type*) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction h with
  | of_isQF hqf =>
    refine ⟨_, hqf.not.isUniversal, fun M _ v xs => BoundedFormula.realize_not⟩
  | ex _ ih =>
    obtain ⟨ψ, hψ, hiff⟩ := ih
    refine ⟨ψ.all, hψ.all, fun M _ v xs => ?_⟩
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, not_exists]
    exact forall_congr' fun a => hiff M v (Fin.snoc xs a)

lemma realize_liftAt_one_snoc {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} {M : Type*} [L.Structure M]
    {v : α → M} {xs : Fin n → M} {a : M} :
    (φ.liftAt 1 n).Realize v (Fin.snoc xs a) ↔ φ.Realize v xs := by
  rw [BoundedFormula.realize_liftAt (le_refl n)]
  have hfun : (Fin.snoc xs a ∘ fun i : Fin n =>
      if (i : ℕ) < n then Fin.castAdd 1 i else Fin.addNat i 1) = xs := by
    ext i
    simp only [Function.comp_apply, Fin.is_lt, ↓reduceIte]
    have hi : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl; rw [hi, Fin.snoc_castSucc]
  rw [hfun]

lemma exists_isUniversal_inf {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) :
    ∃ θ : L.BoundedFormula α n, θ.IsUniversal ∧
      ∀ (M : Type*) [L.Structure M] [Nonempty M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  induction hφ with
  | of_isQF hφqf =>
    induction hψ with
    | of_isQF hψqf =>
      exact ⟨_, (hφqf.inf hψqf).isUniversal, fun M _ _ v xs => BoundedFormula.realize_inf⟩
    | all hψ' ihψ =>
      obtain ⟨θ, hθ, hiff⟩ := ihψ (isQF_liftAt hφqf)
      refine ⟨θ.all, hθ.all, fun M _ _ v xs => ?_⟩
      simp only [BoundedFormula.realize_all]
      rw [forall_congr' fun a => (hiff M v (Fin.snoc xs a)).trans
        (and_congr_left' realize_liftAt_one_snoc)]
      exact forall_and.trans (and_congr_left' (forall_const M))
  | all hφ' ihφ =>
    obtain ⟨θ, hθ, hiff⟩ := ihφ (isUniversal_liftAt hψ)
    refine ⟨θ.all, hθ.all, fun M _ _ v xs => ?_⟩
    simp only [BoundedFormula.realize_all]
    rw [forall_congr' fun a => (hiff M v (Fin.snoc xs a)).trans
      (and_congr_right' realize_liftAt_one_snoc)]
    exact forall_and.trans (and_congr_right' (forall_const M))

lemma exists_isUniversal_finset_inf {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (s : Finset (L.BoundedFormula α n)) (hs : ∀ φ ∈ s, φ.IsUniversal) :
    ∃ θ : L.BoundedFormula α n, θ.IsUniversal ∧
      ∀ (M : Type*) [L.Structure M] [Nonempty M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ ∀ φ ∈ s, φ.Realize v xs := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨⊤, BoundedFormula.IsQF.top.isUniversal, fun M _ _ v xs => by simp⟩
  | insert a s ha ih =>
    have haU : a.IsUniversal := hs a (Finset.mem_insert_self a s)
    obtain ⟨θs, hθs, hiffs⟩ := ih (fun φ hφ => hs φ (Finset.mem_insert_of_mem hφ))
    obtain ⟨θ, hθ, hiff⟩ := exists_isUniversal_inf haU hθs
    refine ⟨θ, hθ, fun M _ _ v xs => ?_⟩
    rw [hiff, hiffs]
    simp

lemma exists_isQF_finset_inf {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (s : Finset (L.BoundedFormula α n)) (hs : ∀ φ ∈ s, φ.IsQF) :
    ∃ θ : L.BoundedFormula α n, θ.IsQF ∧
      ∀ (M : Type*) [L.Structure M] (v : α → M) (xs : Fin n → M),
        θ.Realize v xs ↔ ∀ φ ∈ s, φ.Realize v xs := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨⊤, BoundedFormula.IsQF.top, fun M _ v xs => by simp⟩
  | insert a s ha ih =>
    have haQ : a.IsQF := hs a (Finset.mem_insert_self a s)
    obtain ⟨θs, hθs, hiffs⟩ := ih (fun φ hφ => hs φ (Finset.mem_insert_of_mem hφ))
    refine ⟨a ⊓ θs, haQ.inf hθs, fun M _ v xs => ?_⟩
    rw [BoundedFormula.realize_inf, hiffs]
    simp

/-! ## Diagrams and Finite Constant Support -/

/-- The universal diagram of `M`: all universal `L[[M]]`-sentences true in `M`. -/
def univDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] : L[[M]].Theory :=
  { φ : L[[M]].Sentence | φ.IsUniversal ∧ M ⊨ φ }

lemma qfDiagram_subset_univDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    qfDiagram L M ⊆ univDiagram L M :=
  fun _ ⟨hqf, hreal⟩ => ⟨hqf.isUniversal, hreal⟩

/-- Expand an `L`-structure on `N` to `L[[α]]` by interpreting constants via `f : α → N`. -/
@[instance_reducible]
def withConstantsStructureOfFun (L : Language.{u, v}) {α : Type w} {N : Type w'}
    [L.Structure N] (f : α → N) : L[[α]].Structure N :=
  @Language.withConstantsStructure L N _ α (Language.constantsOn.structure f)

lemma isExpansionOn_withConstantsStructureOfFun (L : Language.{u, v}) {α : Type w} {N : Type w'}
    [L.Structure N] (f : α → N) :
    @LHom.IsExpansionOn L L[[α]] (L.lhomWithConstants α) N _ (withConstantsStructureOfFun L f) := by
  let _ := Language.constantsOn.structure f
  exact Language.withConstants_expansion L α

lemma models_qfDiagram_of_embedding {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    @Theory.Model L[[M]] N (withConstantsStructureOfFun L f) (qfDiagram L M) := by
  let _ : L[[M]].Structure N := withConstantsStructureOfFun L f
  have _ : (L.lhomWithConstants M).IsExpansionOn N :=
    isExpansionOn_withConstantsStructureOfFun L f
  rw [Theory.model_iff]
  intro σ ⟨hQF, hM⟩
  have hQF' : (Formula.equivSentence.symm σ).IsQF := isQF_equivSentence_symm hQF
  have hM' : (Formula.equivSentence.symm σ).Realize (id : M → M) :=
    (Formula.realize_equivSentence_symm_con M σ).2 hM
  have hN' : (Formula.equivSentence.symm σ).Realize (fun m : M => f m) := by
    have h1 := (hQF'.realize_embedding f (v := (id : M → M)) (xs := default)).2 hM'
    change BoundedFormula.Realize (Formula.equivSentence.symm σ) (f ∘ id) (f ∘ default) at h1
    rwa [Subsingleton.elim (f ∘ default) default] at h1
  exact (Formula.realize_equivSentence_symm_con N σ).1 hN'

/-- Any model of `qfDiagram L M` admits a canonical `L`-embedding from `M`. -/
noncomputable def embeddingOfModelsQfDiagram (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ qfDiagram L M] : M ↪[L] N where
  toFun m := (L.con m : N)
  inj' m₁ m₂ h := by
    by_contra hne
    let σ : L[[M]].Sentence := ((L.con m₁).term =' (L.con m₂).term).not
    have hmem : σ ∈ qfDiagram L M := by
      refine ⟨(BoundedFormula.IsAtomic.equal _ _).isQF.not, ?_⟩
      change ¬ ((L.con m₁).term.realize (Sum.elim default default : Empty ⊕ Fin 0 → M) =
        (L.con m₂).term.realize (Sum.elim default default))
      simp only [Term.realize_constants]
      exact hne
    have hN := Theory.realize_sentence_of_mem (qfDiagram L M) hmem (M := N)
    exact hN (by simpa [σ] using h)
  map_fun' {n} F x := by
    let σ : L[[M]].Sentence :=
      Term.func (Sum.inl F : L[[M]].Functions n) (fun i => (L.con (x i)).term) ='
        (L.con (funMap F x)).term
    have hmem : σ ∈ qfDiagram L M := by
      refine ⟨(BoundedFormula.IsAtomic.equal _ _).isQF, ?_⟩
      simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
        Term.realize, Term.realize_constants, Language.withConstants_funMap_sumInl]
      rfl
    have hN := Theory.realize_sentence_of_mem (qfDiagram L M) hmem (M := N)
    simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      Term.realize, Term.realize_constants, Language.withConstants_funMap_sumInl] at hN
    exact hN.symm
  map_rel' {n} R x := by
    let σ : L[[M]].Sentence :=
      Relations.boundedFormula (Sum.inl R : L[[M]].Relations n) (fun i => (L.con (x i)).term)
    constructor
    · intro hN
      by_contra hM
      have hmem : σ.not ∈ qfDiagram L M := by
        refine ⟨(Relations.isQF _ _).not, ?_⟩
        simp only [σ, Sentence.Realize, Formula.Realize,
          Relations.boundedFormula, BoundedFormula.Realize, Term.realize_constants,
          Language.withConstants_relMap_sumInl]
        exact hM
      have hN' := Theory.realize_sentence_of_mem (qfDiagram L M) hmem (M := N)
      simp only [σ, Sentence.Realize, Formula.Realize,
        Relations.boundedFormula, BoundedFormula.Realize, Term.realize_constants,
        Language.withConstants_relMap_sumInl] at hN'
      exact hN' hN
    · intro hM
      have hmem : σ ∈ qfDiagram L M := by
        refine ⟨Relations.isQF _ _, ?_⟩
        simp only [σ, Sentence.Realize, Formula.Realize,
          Relations.boundedFormula, BoundedFormula.Realize, Term.realize_constants,
          Language.withConstants_relMap_sumInl]
        exact hM
      have hN := Theory.realize_sentence_of_mem (qfDiagram L M) hmem (M := N)
      simp only [σ, Sentence.Realize, Formula.Realize,
        Relations.boundedFormula, BoundedFormula.Realize, Term.realize_constants,
        Language.withConstants_relMap_sumInl] at hN
      exact hN

@[simp]
lemma embeddingOfModelsQfDiagram_apply (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] [L[[M]].Structure N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ qfDiagram L M] (m : M) :
    embeddingOfModelsQfDiagram L M N m = (L.con m : N) := rfl

/-- Extract a finite injective tuple of constants `c : Fin r → M` and an `L`-formula
`ψ : L.Formula (Fin r)` realizing the same truth value as `σ : L[[M]].Sentence` in every
`L[[M]]`-expansion. -/
lemma sentence_to_fin_formula {L : Language.{u, v}} {M : Type w} (σ : L[[M]].Sentence) :
    ∃ (r : ℕ) (c : Fin r → M) (ψ : L.Formula (Fin r)),
      Function.Injective c ∧
      (σ.IsQF → ψ.IsQF) ∧
      (σ.IsUniversal → ψ.IsUniversal) ∧
      (σ.IsExistential → ψ.IsExistential) ∧
      ∀ (N : Type*) [L.Structure N] [L[[M]].Structure N]
        [(L.lhomWithConstants M).IsExpansionOn N],
        (N ⊨ σ) ↔ ψ.Realize (fun i => (L.con (c i) : N)) := by
  classical
  let φ : L.Formula M := Formula.equivSentence.symm σ
  let s : Finset M := φ.freeVarFinset
  let e : s ≃ Fin s.card := s.equivFin
  refine ⟨s.card, fun i => (e.symm i).1, φ.restrictFreeVar e, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact e.symm.injective (Subtype.ext h)
  · intro hQF
    exact isQF_restrictFreeVar (isQF_equivSentence_symm hQF) e
  · intro hU
    exact isUniversal_restrictFreeVar (isUniversal_equivSentence_symm hU) e
  · intro hE
    exact isExistential_restrictFreeVar (isExistential_equivSentence_symm hE) e
  · intro N _ _ _
    have h1 : (N ⊨ σ) ↔ φ.Realize (fun m : M => (L.con m : N)) :=
      (Formula.realize_equivSentence_symm_con N σ).symm
    have h2 : BoundedFormula.Realize (φ.restrictFreeVar e) (fun i => (L.con (e.symm i).1 : N)) default ↔
        BoundedFormula.Realize φ (fun m : M => (L.con m : N)) default := by
      exact BoundedFormula.realize_restrictFreeVar (v' := fun m : M => (L.con m : N))
        (by intro a; simp)
    exact h1.trans h2.symm

/-- Given an injective map `c : Fin r → M` and any `d : Fin r → N` into a nonempty `N`, extend `d`
to a function `g : M → N` with `g ∘ c = d`. -/
lemma exists_fun_comp_eq {M N : Type*} [Nonempty N] {r : ℕ} {c : Fin r → M}
    (hc : Function.Injective c) (d : Fin r → N) :
    ∃ g : M → N, g ∘ c = d := by
  classical
  refine ⟨fun m => if h : ∃ i, c i = m then d (Classical.choose h) else Classical.arbitrary N, ?_⟩
  ext i
  dsimp only [Function.comp_apply]
  split_ifs with h
  · congr 1
    exact hc (Classical.choose_spec h)
  · exact False.elim (h ⟨i, rfl⟩)

/-- Convert a formula `φ : L.Formula (Fin r)` into a bounded formula `L.BoundedFormula Empty r`
with the same realization and complexity. -/
def formulaToBounded {L : Language.{u, v}} {r : ℕ} (φ : L.Formula (Fin r)) :
    L.BoundedFormula Empty r :=
  BoundedFormula.relabel (fun i => (Sum.inr i : Empty ⊕ Fin r)) φ

lemma realize_formulaToBounded {L : Language.{u, v}} {r : ℕ} (φ : L.Formula (Fin r))
    {M : Type*} [L.Structure M] (x : Fin r → M) :
    (formulaToBounded φ).Realize default x ↔ φ.Realize x := by
  simp only [formulaToBounded, BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : Sum.elim (default : Empty → M) (x ∘ Fin.castAdd 0) ∘ (Sum.inr : Fin r → Empty ⊕ Fin r) = x := by
    ext i; simp
  have h2 : (x ∘ Fin.natAdd r : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [h1, h2]

lemma isQF_formulaToBounded {L : Language.{u, v}} {r : ℕ} {φ : L.Formula (Fin r)} (h : φ.IsQF) :
    (formulaToBounded φ).IsQF :=
  isQF_relabel h _

lemma isUniversal_formulaToBounded {L : Language.{u, v}} {r : ℕ} {φ : L.Formula (Fin r)}
    (h : φ.IsUniversal) : (formulaToBounded φ).IsUniversal :=
  isUniversal_relabel h _

lemma isExistential_formulaToBounded {L : Language.{u, v}} {r : ℕ} {φ : L.Formula (Fin r)}
    (h : φ.IsExistential) : (formulaToBounded φ).IsExistential :=
  isExistential_relabel h _

lemma realize_formulaToBounded_alls {L : Language.{u, v}} {r : ℕ} (φ : L.Formula (Fin r))
    {M : Type*} [L.Structure M] :
    (M ⊨ (formulaToBounded φ).alls) ↔ ∀ x : Fin r → M, φ.Realize x := by
  change (formulaToBounded φ).alls.Realize default ↔ _
  rw [BoundedFormula.realize_alls]
  exact forall_congr' fun x => realize_formulaToBounded φ x

lemma realize_formulaToBounded_exs {L : Language.{u, v}} {r : ℕ} (φ : L.Formula (Fin r))
    {M : Type*} [L.Structure M] :
    (M ⊨ (formulaToBounded φ).exs) ↔ ∃ x : Fin r → M, φ.Realize x := by
  change (formulaToBounded φ).exs.Realize default ↔ _
  rw [BoundedFormula.realize_exs]
  exact exists_congr fun x => realize_formulaToBounded φ x

/-! ## Substructure Closure Embedding from Quantifier-Free Agreement -/

lemma mem_closure_range_iff_exists_term {L : Language.{u, v}} {α : Type*} {M : Type*}
    [L.Structure M] (b : α → M) (x : M) :
    x ∈ Substructure.closure L (Set.range b) ↔ ∃ t : L.Term α, t.realize b = x := by
  constructor
  · intro hx
    refine Substructure.closure_induction (p := fun y => ∃ t : L.Term α, t.realize b = y) hx
      (fun y hy => ?_) (fun {n} F xs ih => ?_)
    · rcases hy with ⟨i, rfl⟩
      exact ⟨Term.var i, rfl⟩
    · choose ts hts using ih
      refine ⟨Term.func F ts, ?_⟩
      simp [hts]
  · rintro ⟨t, rfl⟩
    induction t with
    | var i => exact Substructure.subset_closure ⟨i, rfl⟩
    | func F ts ih => exact (Substructure.closure L (Set.range b)).fun_mem F _ ih

/-- If `b : α → N` and `a : α → M` agree on all quantifier-free `L`-formulas, then the map
`t.realize b ↦ t.realize a` defines an `L`-embedding from `closure L (range b)` into `M`. -/
lemma exists_embedding_closure_of_qf_agree {L : Language.{u, v}} {α : Type*} {M N : Type*}
    [L.Structure M] [L.Structure N] (b : α → N) (a : α → M)
    (hagree : ∀ φ : L.Formula α, φ.IsQF → (φ.Realize b ↔ φ.Realize a)) :
    ∃ e : Substructure.closure L (Set.range b) ↪[L] M,
      ∀ i, e ⟨b i, Substructure.subset_closure ⟨i, rfl⟩⟩ = a i := by
  have heq : ∀ t₁ t₂ : L.Term α, t₁.realize b = t₂.realize b ↔ t₁.realize a = t₂.realize a := by
    intro t₁ t₂
    let φ : L.Formula α := (t₁.relabel Sum.inl) =' (t₂.relabel Sum.inl)
    have h := hagree φ (BoundedFormula.IsAtomic.equal _ _).isQF
    simpa [φ, Formula.Realize, BoundedFormula.Realize] using h
  have hrel : ∀ {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term α),
      RelMap R (fun i => (ts i).realize b) ↔ RelMap R (fun i => (ts i).realize a) := by
    intro n R ts
    let φ : L.Formula α := Relations.boundedFormula R (fun i => (ts i).relabel Sum.inl)
    have h := hagree φ (Relations.isQF R _)
    simpa [φ, Formula.Realize, BoundedFormula.Realize] using h
  have hterm : ∀ x : Substructure.closure L (Set.range b), ∃ t : L.Term α, t.realize b = x.1 :=
    fun x => (mem_closure_range_iff_exists_term b x.1).1 x.2
  let pick : Substructure.closure L (Set.range b) → L.Term α := fun x => Classical.choose (hterm x)
  have hpick : ∀ x, (pick x).realize b = x.1 := fun x => Classical.choose_spec (hterm x)
  let e : Substructure.closure L (Set.range b) ↪[L] M :=
    { toFun := fun x => (pick x).realize a
      inj' := fun x y h => by
        apply Subtype.ext
        rw [← hpick x, ← hpick y]
        exact (heq (pick x) (pick y)).2 h
      map_fun' := fun {n} F xs => by
        have h1 : (pick (funMap F xs)).realize b =
            (Term.func F (fun i => pick (xs i))).realize b := by
          rw [hpick]
          simp [hpick]
          rfl
        exact (heq (pick (funMap F xs)) (Term.func F (fun i => pick (xs i)))).1 h1
      map_rel' := fun {n} R xs => by
        have h1 : (fun i => (pick (xs i)).realize b) = fun i => (xs i).1 := by
          ext i; exact hpick (xs i)
        change RelMap R (fun i => (pick (xs i)).realize a) ↔ RelMap R (fun i => (xs i).1)
        rw [← h1]
        exact (hrel R (fun i => pick (xs i))).symm }
  refine ⟨e, fun i => ?_⟩
  have h1 : (pick ⟨b i, Substructure.subset_closure ⟨i, rfl⟩⟩).realize b =
      (Term.var i : L.Term α).realize b := hpick _
  exact (heq _ _).1 h1

/-! ## Direct-Limit Preservation and Elementary Chain Theorem -/

lemma realize_directLimit_of_isUniversalExistential {L : Language.{u, v}}
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h]
    {n : ℕ} (φ : L.BoundedFormula Empty n) (hφ : IsUniversalExistential φ) :
    ∀ (i : ι) (xs : Fin n → G i),
      (∀ j (hij : i ≤ j), φ.Realize default (f i j hij ∘ xs)) →
      φ.Realize default (DirectLimit.of L ι G f i ∘ xs) := by
  induction φ with
  | all ψ ih =>
    intro i xs hxs
    rw [BoundedFormula.realize_all]
    intro z
    obtain ⟨j, y, rfl⟩ := DirectLimit.exists_of z
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    have hsnoc : Fin.snoc (DirectLimit.of L ι G f i ∘ xs) (DirectLimit.of L ι G f j y) =
        DirectLimit.of L ι G f k ∘ Fin.snoc (f i k hik ∘ xs) (f j k hjk y) := by
      ext t
      refine Fin.lastCases ?_ ?_ t
      · rw [Fin.snoc_last, Function.comp_apply, Fin.snoc_last, DirectLimit.of_f]
      · intro l
        rw [Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply, Fin.snoc_castSucc,
          Function.comp_apply, DirectLimit.of_f]
    rw [hsnoc]
    refine ih hφ k (Fin.snoc (f i k hik ∘ xs) (f j k hjk y)) ?_
    intro m hkm
    have hm := hxs m (le_trans hik hkm)
    rw [BoundedFormula.realize_all] at hm
    have hcomp : f k m hkm ∘ Fin.snoc (f i k hik ∘ xs) (f j k hjk y) =
        Fin.snoc (f i m (le_trans hik hkm) ∘ xs) (f k m hkm (f j k hjk y)) := by
      ext t
      refine Fin.lastCases ?_ ?_ t
      · simp
      · intro l
        simp only [Function.comp_apply, Fin.snoc_castSucc]
        exact DirectedSystem.map_map (f := fun a b h => (f a b h : G a → G b)) hik hkm (xs l)
    rw [hcomp]
    exact hm (f k m hkm (f j k hjk y))
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    intro i xs hxs
    have hE : BoundedFormula.IsExistential _ := hφ
    have hi := hxs i le_rfl
    have hid : f i i le_rfl ∘ xs = xs := by
      ext t
      exact DirectedSystem.map_self (f := fun a b h => (f a b h : G a → G b)) (xs t)
    rw [hid] at hi
    have hres := hE.realize_embedding (DirectLimit.of L ι G f i) hi
    rwa [Subsingleton.elim (DirectLimit.of L ι G f i ∘ default) default] at hres

/-- Every `∀∃` theory is preserved under arbitrary nonempty directed limits of embeddings. -/
lemma models_directLimit_of_isUniversalExistential {L : Language.{u, v}} {T : L.Theory}
    (hT : TheoryIsUniversalExistential T)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, L.Structure (G i)] [∀ i, G i ⊨ T]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h] :
    Language.DirectLimit G f ⊨ T := by
  rw [Theory.model_iff]
  intro φ hφ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hres := realize_directLimit_of_isUniversalExistential f φ (hT hφ) i₀ default
    (fun j _ => by
      have hj : BoundedFormula.Realize φ default default :=
        Theory.realize_sentence_of_mem T hφ (M := G j)
      simpa [Subsingleton.elim (f i₀ j _ ∘ default) default] using hj)
  change BoundedFormula.Realize φ default default
  simpa [Subsingleton.elim (DirectLimit.of L ι G f i₀ ∘ default) default] using hres

/-- **Tarski–Vaught Elementary Chain Theorem** for directed limits of elementary embeddings. -/
lemma directLimit_of_isElementary {L : Language.{u, v}}
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h]
    (helem : ∀ i j (hij : i ≤ j) (n : ℕ) (φ : L.BoundedFormula Empty n) (xs : Fin n → G i),
      φ.Realize default (f i j hij ∘ xs) ↔ φ.Realize default xs) :
    ∀ (i : ι) (n : ℕ) (φ : L.BoundedFormula Empty n) (xs : Fin n → G i),
      φ.Realize default (DirectLimit.of L ι G f i ∘ xs) ↔ φ.Realize default xs := by
  intro i n φ
  induction φ generalizing i with
  | falsum => intro xs; rfl
  | equal t₁ t₂ =>
    intro xs
    have h := (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.realize_embedding
      (DirectLimit.of L ι G f i) (v := default) (xs := xs)
    rwa [Subsingleton.elim (DirectLimit.of L ι G f i ∘ default) default] at h
  | rel R ts =>
    intro xs
    have h := (BoundedFormula.IsAtomic.rel R ts).isQF.realize_embedding
      (DirectLimit.of L ι G f i) (v := default) (xs := xs)
    rwa [Subsingleton.elim (DirectLimit.of L ι G f i ∘ default) default] at h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp [BoundedFormula.realize_imp, ih₁, ih₂]
  | all ψ ih =>
    intro xs
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h a
      have ha := h (DirectLimit.of L ι G f i a)
      rw [← Fin.comp_snoc] at ha
      exact (ih i (Fin.snoc xs a)).1 ha
    · intro h z
      obtain ⟨j, y, rfl⟩ := DirectLimit.exists_of z
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      have hsnoc : Fin.snoc (DirectLimit.of L ι G f i ∘ xs) (DirectLimit.of L ι G f j y) =
          DirectLimit.of L ι G f k ∘ Fin.snoc (f i k hik ∘ xs) (f j k hjk y) := by
        ext t
        refine Fin.lastCases ?_ ?_ t
        · rw [Fin.snoc_last, Function.comp_apply, Fin.snoc_last, DirectLimit.of_f]
        · intro l
          rw [Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply, Fin.snoc_castSucc,
            Function.comp_apply, DirectLimit.of_f]
      rw [hsnoc, ih k]
      have hk := (helem i k hik _ ψ.all xs).2 (by simpa [BoundedFormula.realize_all] using h)
      rw [BoundedFormula.realize_all] at hk
      exact hk (f j k hjk y)

noncomputable def directLimit_of_elementaryEmbedding {L : Language.{u, v}}
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h]
    (helem : ∀ i j (hij : i ≤ j) (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j hij ∘ x) ↔ φ.Realize x)
    (i : ι) : G i ↪ₑ[L] Language.DirectLimit G f where
  toFun := DirectLimit.of L ι G f i
  map_formula' {n} φ x := by
    have hbd : ∀ i j (hij : i ≤ j) (m : ℕ) (ψ : L.BoundedFormula Empty m) (xs : Fin m → G i),
        ψ.Realize default (f i j hij ∘ xs) ↔ ψ.Realize default xs := by
      intro i j hij m ψ xs
      let ψ' : L.Formula (Fin m) :=
        Formula.relabel (Sum.elim Empty.elim id) ψ.toFormula
      have h2 := helem i j hij m ψ' xs
      have hreal : ∀ (k : ι) (y : Fin m → G k), ψ'.Realize y ↔ ψ.Realize default y := by
        intro k y
        simp only [ψ', Formula.realize_relabel, BoundedFormula.realize_toFormula]
        rw [Subsingleton.elim ((y ∘ Sum.elim Empty.elim id) ∘ Sum.inl) default]
        rfl
      exact (hreal j (f i j hij ∘ xs)).symm.trans (h2.trans (hreal i xs))
    have hres := directLimit_of_isElementary f hbd i n (formulaToBounded φ) x
    simpa [realize_formulaToBounded] using hres

/-! ## Step B: Elementary Extension of an Existentially Reflecting Embedding -/

/-- If `f : M ↪[L] N` reflects existential formulas, then there exists a structure `M'` (in the
same universe `max u v`) with an embedding `j : N ↪[L] M'` such that `j ∘ f : M ↪ₑ[L] M'` is
elementary. -/
lemma exists_elementary_extension_of_existential_embedding {L : Language.{u, v}}
    {M N : Type (max u v)} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (f : M ↪[L] N)
    (hrefl : ∀ (n : ℕ) (φ : L.Formula (Fin n)), φ.IsExistential →
      ∀ (x : Fin n → M), φ.Realize (f ∘ x) → φ.Realize x) :
    ∃ (M' : Type (max u v)) (_ : L.Structure M') (_ : Nonempty M')
      (j : N ↪[L] M') (e : M ↪ₑ[L] M'), ∀ x : M, j (f x) = e x := by
  classical
  let lMN : L[[M]] →ᴸ L[[N]] := L.lhomWithConstantsMap f
  let T' : L[[N]].Theory := lMN.onTheory (L.elementaryDiagram M) ∪ qfDiagram L N
  have hsat : T'.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro S hS
    let S_qf : Finset L[[N]].Sentence := S.filter (fun σ => σ ∈ qfDiagram L N)
    have hSqf_sub : ∀ σ ∈ S_qf, σ ∈ qfDiagram L N := fun σ hσ => (Finset.mem_filter.1 hσ).2
    obtain ⟨θ, hθQF, hθiff⟩ := exists_isQF_finset_inf S_qf (fun σ hσ => (hSqf_sub σ hσ).1)
    have hθN : N ⊨ θ := (hθiff N default default).2 (fun σ hσ => (hSqf_sub σ hσ).2)
    obtain ⟨r, c, ψ, hc_inj, hψQF, _, _, hψiff⟩ := sentence_to_fin_formula θ
    have hψN : ψ.Realize c := by
      have := (hψiff N).1 hθN
      have hcon : (fun i => (L.con (c i) : N)) = c := rfl
      rwa [hcon] at this
    let inRng : Fin r → Prop := fun i => ∃ m : M, f m = c i
    let sIn : Finset (Fin r) := Finset.univ.filter inRng
    let sOut : Finset (Fin r) := Finset.univ.filter (fun i => ¬ inRng i)
    let eIn : sIn ≃ Fin sIn.card := sIn.equivFin
    let eOut : sOut ≃ Fin sOut.card := sOut.equivFin
    let mIn : Fin sIn.card → M := fun j =>
      Classical.choose (Finset.mem_filter.1 (eIn.symm j).2).2
    have hmIn : ∀ j, f (mIn j) = c (eIn.symm j).1 := fun j =>
      Classical.choose_spec (Finset.mem_filter.1 (eIn.symm j).2).2
    let nOut : Fin sOut.card → N := fun j => c (eOut.symm j).1
    let idxMap : Fin r → Fin sIn.card ⊕ Fin sOut.card := fun i =>
      if h : i ∈ sIn then Sum.inl (eIn ⟨i, h⟩)
      else Sum.inr (eOut ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i,
        fun hi => h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩⟩)
    let ψ_bd : L.BoundedFormula (Fin sIn.card) sOut.card := BoundedFormula.relabel idxMap ψ
    have hψ_bd_QF : ψ_bd.IsQF := isQF_relabel (hψQF hθQF) idxMap
    let η : L.Formula (Fin sIn.card) := ψ_bd.exs
    have hηE : η.IsExistential := isExistential_exs hψ_bd_QF.isExistential
    have hηN : η.Realize (f ∘ mIn) := by
      change ψ_bd.exs.Realize (f ∘ mIn)
      rw [BoundedFormula.realize_exs]
      refine ⟨nOut, ?_⟩
      simp only [ψ_bd, BoundedFormula.realize_relabel]
      have hcomp : (fun i => Sum.elim (f ∘ mIn) nOut (idxMap i)) = c := by
        ext i
        dsimp only [idxMap]
        split_ifs with h
        · exact (hmIn (eIn ⟨i, h⟩)).trans (congrArg (fun x : sIn => c x.1) (eIn.symm_apply_apply ⟨i, h⟩))
        · exact congrArg (fun x : sOut => c x.1) (eOut.symm_apply_apply _)
      have h1 : (Sum.elim (f ∘ mIn) (nOut ∘ Fin.castAdd 0) ∘ idxMap) = c := by
        rw [← hcomp]
        ext i
        change Sum.elim (f ∘ mIn) (nOut ∘ Fin.castAdd 0) (idxMap i) =
          Sum.elim (f ∘ mIn) nOut (idxMap i)
        cases idxMap i with
        | inl j => rfl
        | inr j => exact congrArg nOut (Fin.ext rfl)
      have h0 : (nOut ∘ Fin.natAdd sOut.card : Fin 0 → N) = default := Subsingleton.elim _ _
      exact Eq.mpr (congrArg₂ (BoundedFormula.Realize ψ) h1 h0) hψN
    have hηM : η.Realize mIn := hrefl _ η hηE mIn hηN
    change ψ_bd.exs.Realize mIn at hηM
    rw [BoundedFormula.realize_exs] at hηM
    obtain ⟨aOut, haOut⟩ := hηM
    have hψM : ψ.Realize (Sum.elim mIn aOut ∘ idxMap) := by
      simp only [ψ_bd, BoundedFormula.realize_relabel] at haOut
      have h0 : (aOut ∘ Fin.natAdd sOut.card : Fin 0 → M) = default := Subsingleton.elim _ _
      rw [h0] at haOut
      exact haOut
    let g : N → M := fun y =>
      if h1 : ∃ m : M, f m = y then Classical.choose h1
      else if h2 : ∃ j : Fin sOut.card, nOut j = y then aOut (Classical.choose h2)
      else Classical.arbitrary M
    have hg_f : ∀ m : M, g (f m) = m := by
      intro m
      dsimp only [g]
      have h1 : ∃ m' : M, f m' = f m := ⟨m, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      exact f.injective (Classical.choose_spec h1)
    have hg_c : ∀ i : Fin r, g (c i) = (Sum.elim mIn aOut ∘ idxMap) i := by
      intro i
      by_cases hi : inRng i
      · have hi' : i ∈ sIn := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
        have hEq : f (mIn (eIn ⟨i, hi'⟩)) = c i := by
          simpa using hmIn (eIn ⟨i, hi'⟩)
        rw [← hEq, hg_f]
        dsimp only [Function.comp_apply, idxMap]
        rw [dite_eq_left_of_eq_true (eq_true hi')]
        rfl
      · have hi_not_in : i ∉ sIn := fun h => hi (Finset.mem_filter.1 h).2
        have hi_out : i ∈ sOut := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
        have h2 : ∃ j : Fin sOut.card, nOut j = c i := ⟨eOut ⟨i, hi_out⟩, by simp [nOut]⟩
        dsimp only [g, Function.comp_apply, idxMap]
        rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true h2),
          dite_eq_right_of_eq_false (eq_false hi_not_in)]
        simp only [Sum.elim_inr]
        congr 1
        have hspec : c (eOut.symm (Classical.choose h2)).1 = c i := Classical.choose_spec h2
        have hval : (eOut.symm (Classical.choose h2) : sOut) = ⟨i, hi_out⟩ :=
          Subtype.ext (hc_inj hspec)
        simpa using congrArg eOut hval
    let _ : L[[N]].Structure M := withConstantsStructureOfFun L g
    have _ : (L.lhomWithConstants N).IsExpansionOn M :=
      isExpansionOn_withConstantsStructureOfFun L g
    have _ : lMN.IsExpansionOn M := by
      refine ⟨?_, ?_⟩
      · intro k F x
        cases k with
        | zero =>
          cases F with
          | inl F => rfl
          | inr m =>
            change (g (f m) : M) = m
            exact hg_f m
        | succ k =>
          cases F with
          | inl F => rfl
          | inr F => exact F.elim
      · intro k R x
        cases R with
        | inl R => rfl
        | inr R => exact R.elim
    have hM_S : M ⊨ (S : L[[N]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσ
      rcases hS hσ with hE | hQ
      · obtain ⟨τ, hτ, rfl⟩ := hE
        rw [LHom.realize_onSentence]
        exact hτ
      · have hσ' : σ ∈ S_qf := Finset.mem_filter.2 ⟨hσ, hQ⟩
        have hθM : M ⊨ θ := by
          rw [hψiff M]
          have hfun : (fun i => (L.con (c i) : M)) = Sum.elim mIn aOut ∘ idxMap := by
            ext i; exact hg_c i
          rw [hfun]
          exact hψM
        exact (hθiff M default default).1 hθM σ hσ'
    exact Theory.Model.isSatisfiable M
  let M0 := hsat.some
  let _ : L.Structure M0 := (L.lhomWithConstants N).reduct M0
  have _ : (L.lhomWithConstants N).IsExpansionOn M0 := LHom.isExpansionOn_reduct _ _
  have _ : M0 ⊨ lMN.onTheory (L.elementaryDiagram M) :=
    M0.is_model.mono Set.subset_union_left
  have _ : M0 ⊨ qfDiagram L N :=
    M0.is_model.mono Set.subset_union_right
  let j : N ↪[L] M0 := embeddingOfModelsQfDiagram L N M0
  let _ : L[[M]].Structure M0 := lMN.reduct M0
  have _ : lMN.IsExpansionOn M0 := LHom.isExpansionOn_reduct _ _
  have _ : (L.lhomWithConstants M).IsExpansionOn M0 := by
    refine ⟨?_, ?_⟩
    · intro k F x
      change funMap ((L.lhomWithConstants N).onFunction F) x = funMap F x
      exact (L.lhomWithConstants N).map_onFunction F x
    · intro k R x
      exact (L.lhomWithConstants N).map_onRelation R x
  have _ : M0 ⊨ L.elementaryDiagram M :=
    (LHom.onTheory_model lMN (L.elementaryDiagram M)).1 inferInstance
  let e : M ↪ₑ[L] M0 := ElementaryEmbedding.ofModelsElementaryDiagram L M M0
  refine ⟨M0, inferInstance, inferInstance, j, e, fun x => ?_⟩
  exact lMN.map_onFunction (Sum.inr x : L[[M]].Functions 0) default

end TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof
