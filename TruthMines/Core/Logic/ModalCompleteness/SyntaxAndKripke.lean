/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFounded

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.ModalCompleteness

universe u v

/-!
# Propositional Modal Logic: Syntax, Kripke Semantics, and Hilbert Systems

This module establishes the syntax of propositional modal logic (`ModalFormula`),
Kripke frames and models (`KripkeFrame`, `KripkeModel`, `Satisfies`), validity and
local semantic consequence (`ValidInModel`, `ValidInFrame`, `ValidOnClass`,
`SemConseq`), normal modal Hilbert proof systems (`Provable`, `ProvableFrom`), the
Deduction Theorem, standard normal modal logics (`K`, `T`, `K4`, `S4`, `S5`, `GL`),
the derivation of axiom `4` inside `GL` (`provable_GL_four`), and soundness theorems
for each logic over its characteristic class of Kripke frames.

Standard references:
* Blackburn, de Rijke, and Venema, *Modal Logic* (Cambridge, 2001), Ch. 1 and Ch. 4.
* Boolos, *The Logic of Provability* (Cambridge, 1993), Ch. 1 and Ch. 4.
* Chagrov and Zakharyaschev, *Modal Logic* (Oxford, 1997), Ch. 3 and Ch. 5.
-/

/-! ## 1. Modal Formula Syntax -/

/-- Propositional modal formulas over an arbitrary type `α` of propositional atoms. -/
inductive ModalFormula (α : Type u) : Type u
  | atom : α → ModalFormula α
  | bot : ModalFormula α
  | imp : ModalFormula α → ModalFormula α → ModalFormula α
  | box : ModalFormula α → ModalFormula α
  deriving DecidableEq

namespace ModalFormula

variable {α : Type u}

/-- Negation `¬φ`, defined as `φ → ⊥`. -/
def neg (φ : ModalFormula α) : ModalFormula α := φ.imp .bot

/-- Truth constant `⊤`, defined as `¬⊥`. -/
def top : ModalFormula α := ModalFormula.bot.neg

/-- Disjunction `φ ∨ ψ`, defined as `¬φ → ψ`. -/
def or (φ ψ : ModalFormula α) : ModalFormula α := φ.neg.imp ψ

/-- Conjunction `φ ∧ ψ`, defined as `¬(φ → ¬ψ)`. -/
def and (φ ψ : ModalFormula α) : ModalFormula α := (φ.imp ψ.neg).neg

/-- Biconditional `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : ModalFormula α) : ModalFormula α := (φ.imp ψ).and (ψ.imp φ)

/-- Possibility modality `◇φ`, defined as `¬□¬φ`. -/
def dia (φ : ModalFormula α) : ModalFormula α := φ.neg.box.neg

end ModalFormula

/-! ## 2. Kripke Frames, Models, Satisfaction, and Validity -/

/-- A Kripke frame consists of a carrier type `W` of worlds and an accessibility
relation `rel : W → W → Prop`. -/
structure KripkeFrame : Type (v + 1) where
  W : Type v
  rel : W → W → Prop

/-- A Kripke model equips a Kripke frame with a propositional valuation. -/
structure KripkeModel (α : Type u) : Type (max u (v + 1)) where
  frame : KripkeFrame.{v}
  val : frame.W → α → Prop

/-- Kripke satisfaction `M, w ⊨ φ`. -/
def Satisfies {α : Type u} (M : KripkeModel.{u, v} α) : M.frame.W → ModalFormula α → Prop
  | w, .atom a => M.val w a
  | _, .bot => False
  | w, .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | w, .box φ => ∀ v, M.frame.rel w v → Satisfies M v φ

section SatisfiesLemmas

variable {α : Type u} {M : KripkeModel.{u, v} α} {w : M.frame.W} {φ ψ : ModalFormula α}

@[simp] theorem satisfies_atom {a : α} : Satisfies M w (.atom a) ↔ M.val w a := Iff.rfl

@[simp] theorem satisfies_bot : Satisfies M w .bot ↔ False := Iff.rfl

@[simp] theorem satisfies_imp :
    Satisfies M w (φ.imp ψ) ↔ (Satisfies M w φ → Satisfies M w ψ) := Iff.rfl

@[simp] theorem satisfies_box :
    Satisfies M w φ.box ↔ ∀ v, M.frame.rel w v → Satisfies M v φ := Iff.rfl

@[simp] theorem satisfies_neg : Satisfies M w φ.neg ↔ ¬ Satisfies M w φ := Iff.rfl

@[simp] theorem satisfies_top : Satisfies M w .top := fun h => h

@[simp] theorem satisfies_or :
    Satisfies M w (φ.or ψ) ↔ Satisfies M w φ ∨ Satisfies M w ψ := by
  simp only [ModalFormula.or, satisfies_imp, satisfies_neg]
  tauto

@[simp] theorem satisfies_and :
    Satisfies M w (φ.and ψ) ↔ Satisfies M w φ ∧ Satisfies M w ψ := by
  simp only [ModalFormula.and, satisfies_neg, satisfies_imp]
  tauto

@[simp] theorem satisfies_iff :
    Satisfies M w (φ.iff ψ) ↔ (Satisfies M w φ ↔ Satisfies M w ψ) := by
  simp only [ModalFormula.iff, satisfies_and, satisfies_imp]
  tauto

@[simp] theorem satisfies_dia :
    Satisfies M w φ.dia ↔ ∃ v, M.frame.rel w v ∧ Satisfies M v φ := by
  simp only [ModalFormula.dia, satisfies_neg, satisfies_box]
  push Not
  rfl

end SatisfiesLemmas

/-- A formula is valid in a Kripke model `M` if it holds at every world of `M`. -/
def ValidInModel {α : Type u} (M : KripkeModel.{u, v} α) (φ : ModalFormula α) : Prop :=
  ∀ w : M.frame.W, Satisfies M w φ

/-- A formula is valid in a Kripke frame `F` if it is valid in every model based on `F`. -/
def ValidInFrame {α : Type u} (F : KripkeFrame.{v}) (φ : ModalFormula α) : Prop :=
  ∀ val : F.W → α → Prop, ValidInModel ⟨F, val⟩ φ

/-- A formula is valid on a class `𝒞` of Kripke frames if it is valid in every frame in `𝒞`. -/
def ValidOnClass {α : Type u} (𝒞 : Set KripkeFrame.{v}) (φ : ModalFormula α) : Prop :=
  ∀ F ∈ 𝒞, ValidInFrame F φ

/-- Local semantic consequence `Γ ⊨_𝒞 φ` over a class `𝒞` of Kripke frames: in every model
based on a frame in `𝒞` and at every world `w`, if all formulas in `Γ` hold at `w`, then
`φ` holds at `w`. -/
def SemConseq {α : Type u} (𝒞 : Set KripkeFrame.{v})
    (Γ : Set (ModalFormula α)) (φ : ModalFormula α) : Prop :=
  ∀ F ∈ 𝒞, ∀ (val : F.W → α → Prop) (w : F.W),
    (∀ ψ ∈ Γ, Satisfies ⟨F, val⟩ w ψ) → Satisfies ⟨F, val⟩ w φ

theorem semConseq_empty_iff_validOnClass {α : Type u} (𝒞 : Set KripkeFrame.{v})
    (φ : ModalFormula α) :
    SemConseq 𝒞 ∅ φ ↔ ValidOnClass 𝒞 φ := by
  constructor
  · intro h F hF val w
    exact h F hF val w (fun _ hmem => False.elim hmem)
  · intro h F hF val w _
    exact h F hF val w

/-- Satisfaction is invariant under frame isomorphisms preserving the valuation. -/
theorem satisfies_of_frame_equiv {α : Type u} {F₁ : KripkeFrame.{v}} {F₂ : KripkeFrame.{u}}
    (e : F₁.W ≃ F₂.W) (he : ∀ x y, F₁.rel x y ↔ F₂.rel (e x) (e y))
    (val : F₂.W → α → Prop) (w : F₁.W) (φ : ModalFormula α) :
    Satisfies ⟨F₁, fun x a => val (e x) a⟩ w φ ↔ Satisfies ⟨F₂, val⟩ (e w) φ := by
  induction φ generalizing w with
  | atom a => rfl
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
    simp only [satisfies_imp, ihφ, ihψ]
  | box φ ih =>
    simp only [satisfies_box]
    constructor
    · intro h v hv
      have hv' : F₁.rel w (e.symm v) := (he w (e.symm v)).2 (by simpa using hv)
      simpa using (ih (e.symm v)).1 (h (e.symm v) hv')
    · intro h u hu
      exact (ih u).2 (h (e u) ((he w u).1 hu))

/-- Frame validity is invariant under frame isomorphisms (across arbitrary universes). -/
theorem validInFrame_iff_of_equiv {α : Type u} {F₁ : KripkeFrame.{v}} {F₂ : KripkeFrame.{u}}
    (e : F₁.W ≃ F₂.W) (he : ∀ x y, F₁.rel x y ↔ F₂.rel (e x) (e y))
    (φ : ModalFormula α) :
    ValidInFrame F₁ φ ↔ ValidInFrame F₂ φ := by
  constructor
  · intro h val w
    have := h (fun x a => val (e x) a) (e.symm w)
    have hiff := satisfies_of_frame_equiv e he val (e.symm w) φ
    simpa using hiff.1 this
  · intro h val w
    have := h (fun y a => val (e.symm y) a) (e w)
    have hiff := satisfies_of_frame_equiv e he (fun y a => val (e.symm y) a) w φ
    have hval : (fun x a => val (e.symm (e x)) a) = val := by
      funext x a; simp
    rw [hval] at hiff
    exact hiff.2 this

/-! ## 3. Frame Properties and Standard Frame Classes -/

def IsReflexiveFrame (F : KripkeFrame.{v}) : Prop := ∀ w, F.rel w w

def IsTransitiveFrame (F : KripkeFrame.{v}) : Prop :=
  ∀ w u v, F.rel w u → F.rel u v → F.rel w v

def IsSymmetricFrame (F : KripkeFrame.{v}) : Prop := ∀ w v, F.rel w v → F.rel v w

def IsEuclideanFrame (F : KripkeFrame.{v}) : Prop :=
  ∀ w u v, F.rel w u → F.rel w v → F.rel u v

def IsIrreflexiveFrame (F : KripkeFrame.{v}) : Prop := ∀ w, ¬ F.rel w w

def IsEquivalenceFrame (F : KripkeFrame.{v}) : Prop :=
  IsReflexiveFrame F ∧ IsSymmetricFrame F ∧ IsTransitiveFrame F

/-- Converse well-foundedness: `F.rel` has no infinite ascending chains
`w₀ R w₁ R w₂ R ...`, i.e., `flip F.rel` is well-founded. -/
def IsConverseWellFoundedFrame (F : KripkeFrame.{v}) : Prop :=
  WellFounded (flip F.rel)

def IsTransConvWFFrame (F : KripkeFrame.{v}) : Prop :=
  IsTransitiveFrame F ∧ IsConverseWellFoundedFrame F

def IsFiniteIrreflTransFrame (F : KripkeFrame.{v}) : Prop :=
  Finite F.W ∧ IsIrreflexiveFrame F ∧ IsTransitiveFrame F

/-- A reflexive and Euclidean Kripke frame is an equivalence frame. -/
theorem isEquivalenceFrame_of_refl_eucl {F : KripkeFrame.{v}}
    (hrefl : IsReflexiveFrame F) (heucl : IsEuclideanFrame F) :
    IsEquivalenceFrame F := by
  have hsymm : IsSymmetricFrame F := fun w v hwv => heucl w v w hwv (hrefl w)
  have htrans : IsTransitiveFrame F := fun w u v hwu huv => heucl u w v (hsymm w u hwu) huv
  exact ⟨hrefl, hsymm, htrans⟩

/-- Every equivalence frame is Euclidean. -/
theorem isEuclideanFrame_of_equiv {F : KripkeFrame.{v}} (heq : IsEquivalenceFrame F) :
    IsEuclideanFrame F :=
  fun w u v hwu hwv => heq.2.2 u w v (heq.2.1 w u hwu) hwv

/-- Every finite irreflexive transitive frame is transitive and conversely well-founded. -/
theorem isTransConvWFFrame_of_finite_irrefl_trans {F : KripkeFrame.{v}}
    (h : IsFiniteIrreflTransFrame F) : IsTransConvWFFrame F := by
  rcases h with ⟨hfin, hirrefl, htrans⟩
  have : IsTrans F.W (flip F.rel) := ⟨fun _ _ _ h₁ h₂ => htrans _ _ _ h₂ h₁⟩
  have : Std.Irrefl (flip F.rel) := ⟨fun w hw => hirrefl w hw⟩
  exact ⟨htrans, Finite.wellFounded_of_trans_of_irrefl (flip F.rel)⟩

/-- Class of all Kripke frames. -/
def AllFrames : Set KripkeFrame.{v} := Set.univ

/-- Class of all reflexive Kripke frames (characterizes `T`). -/
def ReflexiveFrames : Set KripkeFrame.{v} := {F | IsReflexiveFrame F}

/-- Class of all transitive Kripke frames (characterizes `K4`). -/
def TransitiveFrames : Set KripkeFrame.{v} := {F | IsTransitiveFrame F}

/-- Class of all reflexive transitive Kripke frames (characterizes `S4`). -/
def PreorderFrames : Set KripkeFrame.{v} := {F | IsReflexiveFrame F ∧ IsTransitiveFrame F}

/-- Class of all equivalence Kripke frames (characterizes `S5`). -/
def EquivalenceFrames : Set KripkeFrame.{v} := {F | IsEquivalenceFrame F}

/-- Class of all transitive, conversely well-founded frames (characterizes `GL`). -/
def TransConvWFFrames : Set KripkeFrame.{v} := {F | IsTransConvWFFrame F}

/-- Class of all finite irreflexive transitive frames (also characterizes `GL`). -/
def FiniteIrreflTransFrames : Set KripkeFrame.{v} := {F | IsFiniteIrreflTransFrame F}

theorem finiteIrreflTransFrames_subset_transConvWFFrames :
    FiniteIrreflTransFrames.{v} ⊆ TransConvWFFrames.{v} :=
  fun _ h => isTransConvWFFrame_of_finite_irrefl_trans h

/-! ## 4. Normal Modal Hilbert Proof System and Deduction Theorem -/

/-- Normal modal Hilbert provability `⊢_Λ φ`: theorems generated from propositional
axioms (`k1`, `k2`, `dne`), the normality axiom `K`, extra axioms in `Λ`, modus ponens,
and necessitation. -/
inductive Provable {α : Type u} (Λ : Set (ModalFormula α)) : ModalFormula α → Prop
  | ax {φ : ModalFormula α} : φ ∈ Λ → Provable Λ φ
  | k1 (φ ψ : ModalFormula α) : Provable Λ (φ.imp (ψ.imp φ))
  | k2 (φ ψ χ : ModalFormula α) :
      Provable Λ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | dne (φ : ModalFormula α) : Provable Λ (φ.neg.neg.imp φ)
  | kAx (φ ψ : ModalFormula α) : Provable Λ ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | mp {φ ψ : ModalFormula α} : Provable Λ (φ.imp ψ) → Provable Λ φ → Provable Λ ψ
  | nec {φ : ModalFormula α} : Provable Λ φ → Provable Λ φ.box

/-- Local derivability `Γ ⊢_Λ φ` from a set of assumptions `Γ`, closing `Provable Λ` and
`Γ` under modus ponens (without applying necessitation to open hypotheses). -/
inductive ProvableFrom {α : Type u} (Λ : Set (ModalFormula α))
    (Γ : Set (ModalFormula α)) : ModalFormula α → Prop
  | thm {φ : ModalFormula α} : Provable Λ φ → ProvableFrom Λ Γ φ
  | hyp {φ : ModalFormula α} : φ ∈ Γ → ProvableFrom Λ Γ φ
  | mp {φ ψ : ModalFormula α} :
      ProvableFrom Λ Γ (φ.imp ψ) → ProvableFrom Λ Γ φ → ProvableFrom Λ Γ ψ

section ProofSystem

variable {α : Type u} {Λ Λ' Γ Δ : Set (ModalFormula α)} {φ ψ χ : ModalFormula α}

theorem provable_mono (hsub : Λ ⊆ Λ') (h : Provable Λ φ) : Provable Λ' φ := by
  induction h with
  | ax hmem => exact .ax (hsub hmem)
  | k1 φ ψ => exact .k1 φ ψ
  | k2 φ ψ χ => exact .k2 φ ψ χ
  | dne φ => exact .dne φ
  | kAx φ ψ => exact .kAx φ ψ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

theorem provableFrom_mono (hsub : Γ ⊆ Δ) (h : ProvableFrom Λ Γ φ) :
    ProvableFrom Λ Δ φ := by
  induction h with
  | thm hp => exact .thm hp
  | hyp hmem => exact .hyp (hsub hmem)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem provableFrom_mono_logic (hsub : Λ ⊆ Λ') (h : ProvableFrom Λ Γ φ) :
    ProvableFrom Λ' Γ φ := by
  induction h with
  | thm hp => exact .thm (provable_mono hsub hp)
  | hyp hmem => exact .hyp hmem
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem provableFrom_empty_iff : ProvableFrom Λ ∅ φ ↔ Provable Λ φ := by
  constructor
  · intro h
    induction h with
    | thm hp => exact hp
    | hyp hmem => exact False.elim hmem
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  · exact .thm

theorem provable_imp_refl (φ : ModalFormula α) : Provable Λ (φ.imp φ) :=
  .mp (.mp (.k2 φ (φ.imp φ) φ) (.k1 φ (φ.imp φ))) (.k1 φ φ)

/-- The Deduction Theorem for local modal derivability `ProvableFrom`. -/
theorem deduction_theorem :
    ProvableFrom Λ (insert φ Γ) ψ ↔ ProvableFrom Λ Γ (φ.imp ψ) := by
  constructor
  · intro h
    induction h with
    | thm hp => exact .mp (.thm (.k1 _ φ)) (.thm hp)
    | @hyp θ hmem =>
      rcases Set.mem_insert_iff.1 hmem with heq | hΓ
      · subst heq; exact .thm (provable_imp_refl θ)
      · exact .mp (.thm (.k1 θ φ)) (.hyp hΓ)
    | mp _ _ ih1 ih2 =>
      exact .mp (.mp (.thm (.k2 φ _ _)) ih1) ih2
  · intro h
    exact .mp (provableFrom_mono (Set.subset_insert φ Γ) h) (.hyp (Set.mem_insert φ Γ))

theorem provableFrom_union_list_iff (l : List (ModalFormula α)) (Δ : Set (ModalFormula α))
    (θ : ModalFormula α) :
    ProvableFrom Λ (Δ ∪ {x | x ∈ l}) θ ↔ ProvableFrom Λ Δ (l.foldr ModalFormula.imp θ) := by
  induction l generalizing Δ with
  | nil =>
    have hset : Δ ∪ {x : ModalFormula α | x ∈ ([] : List (ModalFormula α))} = Δ := by
      ext x; simp
    rw [hset]
    rfl
  | cons a as ih =>
    have hset : Δ ∪ {x : ModalFormula α | x ∈ a :: as} =
        insert a Δ ∪ {x : ModalFormula α | x ∈ as} := by
      ext x; simp [or_left_comm, or_assoc]
    rw [hset, ih (insert a Δ), deduction_theorem]
    rfl

theorem provableFrom_list_iff (l : List (ModalFormula α)) (θ : ModalFormula α) :
    ProvableFrom Λ {x | x ∈ l} θ ↔ Provable Λ (l.foldr ModalFormula.imp θ) := by
  have h := provableFrom_union_list_iff (Λ := Λ) l ∅ θ
  rw [Set.empty_union, provableFrom_empty_iff] at h
  exact h

/-- Compactness / finitary character of `ProvableFrom`: every derivation from `Γ` uses
finitely many hypotheses from `Γ`. -/
theorem provableFrom_exists_list (h : ProvableFrom Λ Γ φ) :
    ∃ l : List (ModalFormula α), (∀ θ ∈ l, θ ∈ Γ) ∧ Provable Λ (l.foldr ModalFormula.imp φ) := by
  induction h with
  | thm hp =>
    exact ⟨[], by simp, hp⟩
  | @hyp θ hmem =>
    exact ⟨[θ], by simpa using hmem, provable_imp_refl θ⟩
  | @mp ψ₁ ψ₂ _ _ ih1 ih2 =>
    rcases ih1 with ⟨l₁, hl₁, hp₁⟩
    rcases ih2 with ⟨l₂, hl₂, hp₂⟩
    refine ⟨l₁ ++ l₂, ?_, ?_⟩
    · intro θ hθ
      rcases List.mem_append.1 hθ with h1 | h2
      · exact hl₁ θ h1
      · exact hl₂ θ h2
    · rw [← provableFrom_list_iff]
      have h1 : ProvableFrom Λ {x | x ∈ l₁ ++ l₂} (ψ₁.imp ψ₂) :=
        provableFrom_mono (fun x hx => List.mem_append_left l₂ hx)
          ((provableFrom_list_iff l₁ _).2 hp₁)
      have h2 : ProvableFrom Λ {x | x ∈ l₁ ++ l₂} ψ₁ :=
        provableFrom_mono (fun x hx => List.mem_append_right l₁ hx)
          ((provableFrom_list_iff l₂ _).2 hp₂)
      exact .mp h1 h2

/-! ### Derived Propositional and Normal Modal Rules -/

theorem provable_of_provableFrom_empty (h : ProvableFrom Λ ∅ φ) : Provable Λ φ :=
  provableFrom_empty_iff.1 h

theorem provable_imp_trans (h1 : Provable Λ (φ.imp ψ)) (h2 : Provable Λ (ψ.imp χ)) :
    Provable Λ (φ.imp χ) := by
  apply provable_of_provableFrom_empty
  rw [← deduction_theorem]
  exact .mp (.thm h2) (.mp (.thm h1) (.hyp (by simp)))

theorem provable_efq (φ : ModalFormula α) : Provable Λ (ModalFormula.bot.imp φ) := by
  apply provable_of_provableFrom_empty
  rw [← deduction_theorem]
  have hnn : ProvableFrom Λ (insert ModalFormula.bot ∅) φ.neg.neg := by
    dsimp [ModalFormula.neg]
    rw [← deduction_theorem]
    exact .hyp (by simp)
  exact .mp (.thm (.dne φ)) hnn

theorem provable_neg_neg_intro (φ : ModalFormula α) : Provable Λ (φ.imp φ.neg.neg) := by
  apply provable_of_provableFrom_empty
  rw [← deduction_theorem]
  dsimp [ModalFormula.neg]
  rw [← deduction_theorem]
  exact .mp (φ := φ) (.hyp (by simp)) (.hyp (by simp))

theorem provable_contrapose (h : Provable Λ (φ.imp ψ)) : Provable Λ (ψ.neg.imp φ.neg) := by
  apply provable_of_provableFrom_empty
  rw [← deduction_theorem]
  dsimp [ModalFormula.neg]
  rw [← deduction_theorem]
  have hψ : ProvableFrom Λ (insert φ (insert (ψ.imp .bot) ∅)) ψ :=
    .mp (.thm h) (.hyp (by simp))
  exact .mp (φ := ψ) (.hyp (by simp)) hψ

theorem provable_contrapose_rev (h : Provable Λ (ψ.neg.imp φ.neg)) : Provable Λ (φ.imp ψ) := by
  apply provable_of_provableFrom_empty
  rw [← deduction_theorem]
  have hnn : ProvableFrom Λ (insert φ ∅) ψ.neg.neg := by
    dsimp [ModalFormula.neg]
    rw [← deduction_theorem]
    have hφneg : ProvableFrom Λ (insert (ψ.imp .bot) (insert φ ∅)) φ.neg :=
      .mp (.thm h) (.hyp (by simp [ModalFormula.neg]))
    exact .mp (φ := φ) hφneg (.hyp (by simp))
  exact .mp (.thm (.dne ψ)) hnn

theorem provable_and_intro (φ ψ : ModalFormula α) :
    Provable Λ (φ.imp (ψ.imp (φ.and ψ))) := by
  apply provable_of_provableFrom_empty
  rw [← deduction_theorem, ← deduction_theorem]
  dsimp [ModalFormula.and, ModalFormula.neg]
  rw [← deduction_theorem]
  have hψneg : ProvableFrom Λ (insert (φ.imp (ψ.imp .bot)) (insert ψ (insert φ ∅))) (ψ.imp .bot) :=
    .mp (φ := φ) (.hyp (by simp)) (.hyp (by simp))
  exact .mp (φ := ψ) hψneg (.hyp (by simp))

theorem provable_and_left (φ ψ : ModalFormula α) : Provable Λ ((φ.and ψ).imp φ) := by
  apply provable_of_provableFrom_empty
  rw [← deduction_theorem]
  have hnn : ProvableFrom Λ (insert (φ.and ψ) ∅) φ.neg.neg := by
    dsimp [ModalFormula.neg]
    rw [← deduction_theorem]
    have himp : ProvableFrom Λ (insert (φ.imp .bot) (insert (φ.and ψ) ∅)) (φ.imp ψ.neg) := by
      rw [← deduction_theorem]
      have hbot : ProvableFrom Λ (insert φ (insert (φ.imp .bot) (insert (φ.and ψ) ∅))) .bot :=
        .mp (φ := φ) (.hyp (by simp)) (.hyp (by simp))
      exact .mp (.thm (provable_efq ψ.neg)) hbot
    exact .mp (φ := φ.imp ψ.neg) (.hyp (by simp [ModalFormula.and, ModalFormula.neg])) himp
  exact .mp (.thm (.dne φ)) hnn

theorem provable_and_right (φ ψ : ModalFormula α) : Provable Λ ((φ.and ψ).imp ψ) := by
  apply provable_of_provableFrom_empty
  rw [← deduction_theorem]
  have hnn : ProvableFrom Λ (insert (φ.and ψ) ∅) ψ.neg.neg := by
    dsimp [ModalFormula.neg]
    rw [← deduction_theorem]
    have himp : ProvableFrom Λ (insert (ψ.imp .bot) (insert (φ.and ψ) ∅)) (φ.imp ψ.neg) :=
      .mp (.thm (.k1 ψ.neg φ)) (.hyp (by simp [ModalFormula.neg]))
    exact .mp (φ := φ.imp ψ.neg) (.hyp (by simp [ModalFormula.and, ModalFormula.neg])) himp
  exact .mp (.thm (.dne ψ)) hnn

theorem provable_box_mono (h : Provable Λ (φ.imp ψ)) : Provable Λ (φ.box.imp ψ.box) :=
  .mp (.kAx φ ψ) (.nec h)

/-- Modal K-distribution over iterated implications:
if `⊢_Λ φ₁ → ⋯ → φₙ → ψ`, then `⊢_Λ □φ₁ → ⋯ → □φₙ → □ψ`. -/
theorem provable_box_conj_imp (l : List (ModalFormula α)) (ψ : ModalFormula α)
    (h : Provable Λ (l.foldr ModalFormula.imp ψ)) :
    Provable Λ ((l.map ModalFormula.box).foldr ModalFormula.imp ψ.box) := by
  induction l with
  | nil => exact .nec h
  | cons a as ih =>
    have h1 : Provable Λ (a.box.imp (as.foldr ModalFormula.imp ψ).box) :=
      provable_box_mono h
    have h2 : Provable Λ ((as.foldr ModalFormula.imp ψ).box.imp
        ((as.map ModalFormula.box).foldr ModalFormula.imp ψ.box)) := by
      clear h h1 ih
      induction as with
      | nil => exact provable_imp_refl ψ.box
      | cons b bs ihbs =>
        dsimp only [List.map, List.foldr]
        have hk : Provable Λ ((b.imp (bs.foldr ModalFormula.imp ψ)).box.imp
            (b.box.imp (bs.foldr ModalFormula.imp ψ).box)) := .kAx b _
        apply provable_of_provableFrom_empty
        rw [← deduction_theorem, ← deduction_theorem]
        have hstep : ProvableFrom Λ
            (insert b.box (insert (b.imp (bs.foldr ModalFormula.imp ψ)).box ∅))
            (bs.foldr ModalFormula.imp ψ).box :=
          .mp (.mp (.thm hk) (.hyp (by simp))) (.hyp (by simp))
        exact .mp (.thm ihbs) hstep
    exact provable_imp_trans h1 h2

end ProofSystem

/-! ## 5. Standard Normal Modal Logics and Derivation of `4` in `GL` -/

section StandardLogics

variable {α : Type u}

/-- Axiom schema `T`: `□φ → φ`. -/
def AxiomT : Set (ModalFormula α) := {χ | ∃ φ : ModalFormula α, χ = φ.box.imp φ}

/-- Axiom schema `4`: `□φ → □□φ`. -/
def Axiom4 : Set (ModalFormula α) := {χ | ∃ φ : ModalFormula α, χ = φ.box.imp φ.box.box}

/-- Axiom schema `B`: `φ → □◇φ`. -/
def AxiomB : Set (ModalFormula α) := {χ | ∃ φ : ModalFormula α, χ = φ.imp φ.dia.box}

/-- Axiom schema `5`: `◇φ → □◇φ`. -/
def Axiom5 : Set (ModalFormula α) := {χ | ∃ φ : ModalFormula α, χ = φ.dia.imp φ.dia.box}

/-- Löb's axiom schema `GL`: `□(□φ → φ) → □φ`. -/
def AxiomLob : Set (ModalFormula α) :=
  {χ | ∃ φ : ModalFormula α, χ = (φ.box.imp φ).box.imp φ.box}

def LogicK : Set (ModalFormula α) := ∅
def LogicT : Set (ModalFormula α) := AxiomT
def LogicK4 : Set (ModalFormula α) := Axiom4
def LogicS4 : Set (ModalFormula α) := AxiomT ∪ Axiom4
def LogicS5 : Set (ModalFormula α) := AxiomT ∪ Axiom5
def LogicGL : Set (ModalFormula α) := AxiomLob

/-- Axiom `4` (`□φ → □□φ`) is a theorem of Gödel–Löb provability logic `GL`. -/
theorem provable_GL_four (φ : ModalFormula α) :
    Provable LogicGL (φ.box.imp φ.box.box) := by
  let ψ : ModalFormula α := φ.and φ.box
  have h1 : Provable LogicGL (φ.imp (ψ.box.imp ψ)) := by
    apply provable_of_provableFrom_empty
    rw [← deduction_theorem, ← deduction_theorem]
    have hψbox_φ : Provable LogicGL (ψ.box.imp φ.box) :=
      provable_box_mono (provable_and_left φ φ.box)
    have hφbox : ProvableFrom LogicGL (insert ψ.box (insert φ ∅)) φ.box :=
      .mp (.thm hψbox_φ) (.hyp (by simp))
    exact .mp (.mp (.thm (provable_and_intro φ φ.box)) (.hyp (by simp))) hφbox
  have h2 : Provable LogicGL (φ.box.imp (ψ.box.imp ψ).box) :=
    provable_box_mono h1
  have h3 : Provable LogicGL ((ψ.box.imp ψ).box.imp ψ.box) :=
    .ax ⟨ψ, rfl⟩
  have h4 : Provable LogicGL (ψ.box.imp φ.box.box) :=
    provable_box_mono (provable_and_right φ φ.box)
  exact provable_imp_trans h2 (provable_imp_trans h3 h4)

end StandardLogics

/-! ## 6. Soundness Theorems -/

section Soundness

variable {α : Type u}

theorem soundness_of_valid {Λ : Set (ModalFormula α)} {𝒞 : Set KripkeFrame.{v}}
    (hΛ : ∀ χ ∈ Λ, ValidOnClass 𝒞 χ) {φ : ModalFormula α} (h : Provable Λ φ) :
    ValidOnClass 𝒞 φ := by
  induction h with
  | ax hmem => exact hΛ _ hmem
  | k1 φ ψ => intro F _ val w h1 _; exact h1
  | k2 φ ψ χ => intro F _ val w h1 h2 h3; exact h1 h3 (h2 h3)
  | dne φ =>
    intro F _ val w hnn
    by_contra hnot
    exact hnn hnot
  | kAx φ ψ =>
    intro F _ val w h1 h2 v hv
    exact h1 v hv (h2 v hv)
  | mp _ _ ih1 ih2 =>
    intro F hF val w
    exact ih1 F hF val w (ih2 F hF val w)
  | nec _ ih =>
    intro F hF val w v _
    exact ih F hF val v

theorem strong_soundness_of_valid {Λ : Set (ModalFormula α)} {𝒞 : Set KripkeFrame.{v}}
    (hΛ : ∀ χ ∈ Λ, ValidOnClass 𝒞 χ) {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : ProvableFrom Λ Γ φ) : SemConseq 𝒞 Γ φ := by
  induction h with
  | thm hp =>
    intro F hF val w _
    exact soundness_of_valid hΛ hp F hF val w
  | hyp hmem =>
    intro F _ val w hΓ
    exact hΓ _ hmem
  | mp _ _ ih1 ih2 =>
    intro F hF val w hΓ
    exact ih1 F hF val w hΓ (ih2 F hF val w hΓ)

theorem validInFrame_T_of_refl {F : KripkeFrame.{v}} (h : IsReflexiveFrame F)
    (φ : ModalFormula α) : ValidInFrame F (φ.box.imp φ) :=
  fun _ w hw => hw w (h w)

theorem validInFrame_4_of_trans {F : KripkeFrame.{v}} (h : IsTransitiveFrame F)
    (φ : ModalFormula α) : ValidInFrame F (φ.box.imp φ.box.box) :=
  fun _ w hw u hwu v huv => hw v (h w u v hwu huv)

theorem validInFrame_B_of_symm {F : KripkeFrame.{v}} (h : IsSymmetricFrame F)
    (φ : ModalFormula α) : ValidInFrame F (φ.imp φ.dia.box) := by
  intro val w hw v hwv
  rw [satisfies_dia]
  exact ⟨w, h w v hwv, hw⟩

theorem validInFrame_5_of_eucl {F : KripkeFrame.{v}} (h : IsEuclideanFrame F)
    (φ : ModalFormula α) : ValidInFrame F (φ.dia.imp φ.dia.box) := by
  intro val w hw u hwu
  rw [satisfies_dia] at hw ⊢
  rcases hw with ⟨v, hwv, hv⟩
  exact ⟨v, h w u v hwu hwv, hv⟩

theorem validInFrame_Lob_of_trans_convWF {F : KripkeFrame.{v}} (h : IsTransConvWFFrame F)
    (φ : ModalFormula α) : ValidInFrame F ((φ.box.imp φ).box.imp φ.box) := by
  rcases h with ⟨htrans, hwf⟩
  intro val w hw v hwv
  refine hwf.induction v (C := fun x => F.rel w x → Satisfies ⟨F, val⟩ x φ) ?_ hwv
  intro x ih hwx
  have hx : Satisfies ⟨F, val⟩ x (φ.box.imp φ) := hw x hwx
  apply hx
  intro y hxy
  exact ih y hxy (htrans w x y hwx hxy)

theorem strong_soundness_K {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : ProvableFrom LogicK Γ φ) : SemConseq AllFrames.{v} Γ φ :=
  strong_soundness_of_valid (fun _ hmem => False.elim hmem) h

theorem soundness_K {φ : ModalFormula α} (h : Provable LogicK φ) :
    ValidOnClass AllFrames.{v} φ :=
  soundness_of_valid (fun _ hmem => False.elim hmem) h

theorem strong_soundness_T {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : ProvableFrom LogicT Γ φ) : SemConseq ReflexiveFrames.{v} Γ φ := by
  refine strong_soundness_of_valid ?_ h
  rintro _ ⟨ψ, rfl⟩ F hF
  exact validInFrame_T_of_refl hF ψ

theorem soundness_T {φ : ModalFormula α} (h : Provable LogicT φ) :
    ValidOnClass ReflexiveFrames.{v} φ :=
  (semConseq_empty_iff_validOnClass _ _).1 (strong_soundness_T (.thm h))

theorem strong_soundness_K4 {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : ProvableFrom LogicK4 Γ φ) : SemConseq TransitiveFrames.{v} Γ φ := by
  refine strong_soundness_of_valid ?_ h
  rintro _ ⟨ψ, rfl⟩ F hF
  exact validInFrame_4_of_trans hF ψ

theorem soundness_K4 {φ : ModalFormula α} (h : Provable LogicK4 φ) :
    ValidOnClass TransitiveFrames.{v} φ :=
  (semConseq_empty_iff_validOnClass _ _).1 (strong_soundness_K4 (.thm h))

theorem strong_soundness_S4 {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : ProvableFrom LogicS4 Γ φ) : SemConseq PreorderFrames.{v} Γ φ := by
  refine strong_soundness_of_valid ?_ h
  rintro _ (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩) F hF
  · exact validInFrame_T_of_refl hF.1 ψ
  · exact validInFrame_4_of_trans hF.2 ψ

theorem soundness_S4 {φ : ModalFormula α} (h : Provable LogicS4 φ) :
    ValidOnClass PreorderFrames.{v} φ :=
  (semConseq_empty_iff_validOnClass _ _).1 (strong_soundness_S4 (.thm h))

theorem strong_soundness_S5 {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : ProvableFrom LogicS5 Γ φ) : SemConseq EquivalenceFrames.{v} Γ φ := by
  refine strong_soundness_of_valid ?_ h
  rintro _ (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩) F hF
  · exact validInFrame_T_of_refl hF.1 ψ
  · exact validInFrame_5_of_eucl (isEuclideanFrame_of_equiv hF) ψ

theorem soundness_S5 {φ : ModalFormula α} (h : Provable LogicS5 φ) :
    ValidOnClass EquivalenceFrames.{v} φ :=
  (semConseq_empty_iff_validOnClass _ _).1 (strong_soundness_S5 (.thm h))

theorem strong_soundness_GL {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : ProvableFrom LogicGL Γ φ) : SemConseq TransConvWFFrames.{v} Γ φ := by
  refine strong_soundness_of_valid ?_ h
  rintro _ ⟨ψ, rfl⟩ F hF
  exact validInFrame_Lob_of_trans_convWF hF ψ

theorem soundness_GL {φ : ModalFormula α} (h : Provable LogicGL φ) :
    ValidOnClass TransConvWFFrames.{v} φ :=
  (semConseq_empty_iff_validOnClass _ _).1 (strong_soundness_GL (.thm h))

theorem strong_soundness_GL_finite {Γ : Set (ModalFormula α)} {φ : ModalFormula α}
    (h : ProvableFrom LogicGL Γ φ) : SemConseq FiniteIrreflTransFrames.{v} Γ φ :=
  fun F hF => strong_soundness_GL h F (finiteIrreflTransFrames_subset_transConvWFFrames hF)

theorem soundness_GL_finite {φ : ModalFormula α} (h : Provable LogicGL φ) :
    ValidOnClass FiniteIrreflTransFrames.{v} φ :=
  fun F hF => soundness_GL h F (finiteIrreflTransFrames_subset_transConvWFFrames hF)

end Soundness

end TruthMines.Core.Logic.ModalCompleteness
