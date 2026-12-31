/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Logic.ModalCompleteness.CanonicalModel
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Logic.ModalCompleteness

universe u v

/-!
# Filtrations, Finite Model Property, Löb Frame Correspondence, and Segerberg Completeness for `GL`

This module establishes:
1. Subformula closure (`subformulas`, `IsSubformulaClosed`).
2. The general filtration construction (`FiltrationWorld`, `filtrationModel`,
   `IsFiltrationRelation`), the finite quotient cardinality bound
   `Nat.card (FiltrationWorld M Φ) ≤ 2 ^ Φ.card`, and the **Filtration Lemma**
   (`filtration_lemma`).
3. Concrete filtrations (smallest, transitive/Lemmon, equivalence) yielding the
   **Finite Model Property (FMP)** and quantitative `≤ 2 ^ (subformulas φ).card`
   countermodel bounds for `K`, `T`, `K4`, `S4`, and `S5`.
4. **Löb Frame Correspondence** (`lob_frame_correspondence_atom`,
   `lob_frame_correspondence`): a Kripke frame validates Löb's axiom
   `□(□p → p) → □p` if and only if it is transitive and conversely well-founded.
5. **Segerberg's Completeness Theorem and Finite Model Property for Gödel–Löb
   provability logic `GL`** (`completeness_GL_finite`,
   `completeness_GL_converseWellFounded`, `exists_finite_countermodel_GL`), via the
   modified irreflexive-transitive `GL` filtration on `GL`-maximal consistent sets.

Standard references:
* Segerberg, *An Essay in Classical Modal Logic* (Uppsala, 1971).
* Boolos, *The Logic of Provability* (Cambridge, 1993), Ch. 4 and Ch. 5.
* Blackburn, de Rijke, and Venema, *Modal Logic* (Cambridge, 2001), Ch. 2 §2.3 and Ch. 4.
* Chagrov and Zakharyaschev, *Modal Logic* (Oxford, 1997), Ch. 5.
-/

/-! ## 1. Subformula Closure -/

section Subformulas

variable {α : Type u}

/-- Finite set of all subformulas of a modal formula `φ`. -/
def subformulas [DecidableEq α] : ModalFormula α → Finset (ModalFormula α)
  | .atom a => {.atom a}
  | .bot => {.bot}
  | .imp φ ψ => insert (.imp φ ψ) (subformulas φ ∪ subformulas ψ)
  | .box φ => insert (.box φ) (subformulas φ)

theorem mem_subformulas_self [DecidableEq α] (φ : ModalFormula α) :
    φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

/-- A finite set `Φ` of modal formulas is subformula-closed if it contains the immediate
subformulas of every implication and boxed formula in `Φ`. -/
def IsSubformulaClosed (Φ : Finset (ModalFormula α)) : Prop :=
  (∀ φ ψ, ModalFormula.imp φ ψ ∈ Φ → φ ∈ Φ ∧ ψ ∈ Φ) ∧
  (∀ φ, ModalFormula.box φ ∈ Φ → φ ∈ Φ)

theorem isSubformulaClosed_union [DecidableEq α] {Φ₁ Φ₂ : Finset (ModalFormula α)}
    (h1 : IsSubformulaClosed Φ₁) (h2 : IsSubformulaClosed Φ₂) :
    IsSubformulaClosed (Φ₁ ∪ Φ₂) := by
  refine ⟨fun φ ψ h => ?_, fun φ h => ?_⟩
  · rcases Finset.mem_union.1 h with h1m | h2m
    · exact ⟨Finset.mem_union_left _ (h1.1 φ ψ h1m).1, Finset.mem_union_left _ (h1.1 φ ψ h1m).2⟩
    · exact ⟨Finset.mem_union_right _ (h2.1 φ ψ h2m).1, Finset.mem_union_right _ (h2.1 φ ψ h2m).2⟩
  · rcases Finset.mem_union.1 h with h1m | h2m
    · exact Finset.mem_union_left _ (h1.2 φ h1m)
    · exact Finset.mem_union_right _ (h2.2 φ h2m)

theorem isSubformulaClosed_subformulas [DecidableEq α] (φ : ModalFormula α) :
    IsSubformulaClosed (subformulas φ) := by
  induction φ with
  | atom a =>
    refine ⟨fun ψ χ h => ?_, fun ψ h => ?_⟩ <;> simp [subformulas] at h
  | bot =>
    refine ⟨fun ψ χ h => ?_, fun ψ h => ?_⟩ <;> simp [subformulas] at h
  | imp φ₁ φ₂ ih1 ih2 =>
    have hu := isSubformulaClosed_union ih1 ih2
    refine ⟨fun ψ χ h => ?_, fun ψ h => ?_⟩
    · simp only [subformulas, Finset.mem_insert] at h
      rcases h with heq | hmem
      · cases heq
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_subformulas_self φ₁)),
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_subformulas_self φ₂))⟩
      · exact ⟨Finset.mem_insert_of_mem (hu.1 ψ χ hmem).1,
          Finset.mem_insert_of_mem (hu.1 ψ χ hmem).2⟩
    · simp only [subformulas, Finset.mem_insert] at h
      rcases h with heq | hmem
      · cases heq
      · exact Finset.mem_insert_of_mem (hu.2 ψ hmem)
  | box φ₁ ih =>
    refine ⟨fun ψ χ h => ?_, fun ψ h => ?_⟩
    · simp only [subformulas, Finset.mem_insert] at h
      rcases h with heq | hmem
      · cases heq
      · exact ⟨Finset.mem_insert_of_mem (ih.1 ψ χ hmem).1,
          Finset.mem_insert_of_mem (ih.1 ψ χ hmem).2⟩
    · simp only [subformulas, Finset.mem_insert] at h
      rcases h with heq | hmem
      · cases heq
        exact Finset.mem_insert_of_mem (mem_subformulas_self φ₁)
      · exact Finset.mem_insert_of_mem (ih.2 ψ hmem)

end Subformulas

/-! ## 2. General Filtration Construction and Filtration Lemma -/

section GeneralFiltration

variable {α : Type u}

/-- `Φ`-agreement equivalence relation between worlds of a Kripke model `M`. -/
def filtrationRel (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α))
    (w u : M.frame.W) : Prop :=
  ∀ φ ∈ Φ, Satisfies M w φ ↔ Satisfies M u φ

/-- Setoid of `Φ`-agreement on the worlds of `M`. -/
def filtrationSetoid (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α)) :
    Setoid M.frame.W where
  r := filtrationRel M Φ
  iseqv :=
    ⟨fun _ _ _ => Iff.rfl,
     fun h φ hφ => (h φ hφ).symm,
     fun h1 h2 φ hφ => (h1 φ hφ).trans (h2 φ hφ)⟩

/-- World carrier of a filtration of `M` through `Φ`. -/
abbrev FiltrationWorld (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α)) : Type v :=
  Quotient (filtrationSetoid M Φ)

/-- Canonical truth-vector encoding `FiltrationWorld M Φ → ({φ // φ ∈ Φ} → Bool)`. -/
noncomputable def filtrationCode (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α)) :
    FiltrationWorld M Φ → ({φ : ModalFormula α // φ ∈ Φ} → Bool) :=
  Quotient.lift
    (fun w (φ : {φ : ModalFormula α // φ ∈ Φ}) =>
      @decide (Satisfies M w φ.1) (Classical.propDecidable _))
    (fun w u hwu => by
      funext φ
      simp only [decide_eq_decide]
      exact hwu φ.1 φ.2)

theorem filtrationCode_injective (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α)) :
    Function.Injective (filtrationCode M Φ) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun w u heq => ?_) h
  apply Quotient.sound
  intro φ hφ
  have := congrFun heq ⟨φ, hφ⟩
  simpa [filtrationCode, decide_eq_decide] using this

theorem finite_filtrationWorld (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α)) :
    Finite (FiltrationWorld M Φ) :=
  Finite.of_injective (filtrationCode M Φ) (filtrationCode_injective M Φ)

/-- Every filtration through a finite set `Φ` has at most `2 ^ Φ.card` worlds. -/
theorem card_filtrationWorld_le (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α)) :
    Nat.card (FiltrationWorld M Φ) ≤ 2 ^ Φ.card := by
  classical
  have hle := Nat.card_le_card_of_injective (filtrationCode M Φ) (filtrationCode_injective M Φ)
  have hcard : Nat.card ({φ : ModalFormula α // φ ∈ Φ} → Bool) = 2 ^ Φ.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  exact hle.trans_eq hcard

/-- The two standard filtration conditions for a relation `R'` on `FiltrationWorld M Φ`. -/
structure IsFiltrationRelation (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α))
    (R' : FiltrationWorld M Φ → FiltrationWorld M Φ → Prop) : Prop where
  forth : ∀ w u : M.frame.W, M.frame.rel w u →
    R' (Quotient.mk (filtrationSetoid M Φ) w) (Quotient.mk (filtrationSetoid M Φ) u)
  back : ∀ w u : M.frame.W,
    R' (Quotient.mk (filtrationSetoid M Φ) w) (Quotient.mk (filtrationSetoid M Φ) u) →
    ∀ φ, φ.box ∈ Φ → Satisfies M w φ.box → Satisfies M u φ

/-- The filtered Kripke model associated with a relation `R'` on `FiltrationWorld M Φ`. -/
abbrev filtrationModel (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α))
    (R' : FiltrationWorld M Φ → FiltrationWorld M Φ → Prop) : KripkeModel.{u, v} α where
  frame := ⟨FiltrationWorld M Φ, R'⟩
  val q a :=
    Quotient.liftOn q
      (fun w => ModalFormula.atom a ∈ Φ ∧ Satisfies M w (.atom a))
      (fun _ _ hwu => propext (and_congr_right fun ha => hwu (.atom a) ha))

/-- The Filtration Lemma (Blackburn–de Rijke–Venema §2.3): for any subformula-closed
finite set `Φ` and any filtration relation `R'`, truth of every `φ ∈ Φ` is preserved
between `M` and `filtrationModel M Φ R'`. -/
theorem filtration_lemma {M : KripkeModel.{u, v} α} {Φ : Finset (ModalFormula α)}
    (hΦ : IsSubformulaClosed Φ)
    {R' : FiltrationWorld M Φ → FiltrationWorld M Φ → Prop}
    (hR : IsFiltrationRelation M Φ R') (w : M.frame.W) {φ : ModalFormula α} (hφ : φ ∈ Φ) :
    Satisfies (filtrationModel M Φ R') (Quotient.mk (filtrationSetoid M Φ) w) φ ↔
      Satisfies M w φ := by
  induction φ generalizing w with
  | atom a =>
    change (ModalFormula.atom a ∈ Φ ∧ Satisfies M w (.atom a)) ↔ Satisfies M w (.atom a)
    exact and_iff_right hφ
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
    rcases hΦ.1 φ ψ hφ with ⟨hφ', hψ'⟩
    simp only [satisfies_imp, ihφ w hφ', ihψ w hψ']
  | box φ ih =>
    have hφ' : φ ∈ Φ := hΦ.2 φ hφ
    simp only [satisfies_box]
    constructor
    · intro h u hwu
      exact (ih u hφ').1 (h (Quotient.mk (filtrationSetoid M Φ) u) (hR.forth w u hwu))
    · intro h q hq
      refine Quotient.inductionOn q (fun u hu => ?_) hq
      exact (ih u hφ').2 (hR.back w u hu φ hφ h)

end GeneralFiltration

/-! ## 3. Concrete Filtrations and Finite Model Property for `K`, `T`, `K4`, `S4`, `S5` -/

section ConcreteFiltrations

variable {α : Type u}

/-- Smallest filtration relation on `FiltrationWorld M Φ`. -/
def smallestFiltrationRel (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α))
    (q₁ q₂ : FiltrationWorld M Φ) : Prop :=
  ∃ w u : M.frame.W,
    Quotient.mk (filtrationSetoid M Φ) w = q₁ ∧
    Quotient.mk (filtrationSetoid M Φ) u = q₂ ∧
    M.frame.rel w u

theorem smallestFiltrationRel_isFiltration {M : KripkeModel.{u, v} α}
    {Φ : Finset (ModalFormula α)} (hΦ : IsSubformulaClosed Φ) :
    IsFiltrationRelation M Φ (smallestFiltrationRel M Φ) where
  forth w u hwu := ⟨w, u, rfl, rfl, hwu⟩
  back w u hR φ hφ hbox := by
    rcases hR with ⟨w', u', hw', hu', hrel⟩
    have hw_eq : filtrationRel M Φ w' w := Quotient.exact hw'
    have hu_eq : filtrationRel M Φ u' u := Quotient.exact hu'
    have hbox' : Satisfies M w' φ.box := (hw_eq φ.box hφ).2 hbox
    have hu'sat : Satisfies M u' φ := hbox' u' hrel
    exact (hu_eq φ (hΦ.2 φ hφ)).1 hu'sat

theorem smallestFiltrationRel_refl {M : KripkeModel.{u, v} α}
    (Φ : Finset (ModalFormula α)) (hrefl : IsReflexiveFrame M.frame) :
    IsReflexiveFrame (filtrationModel M Φ (smallestFiltrationRel M Φ)).frame := by
  intro q
  refine Quotient.inductionOn q (fun w => ⟨w, w, rfl, rfl, hrefl w⟩)

/-- Transitive (Lemmon) filtration relation on `FiltrationWorld M Φ`, for transitive `M.frame`. -/
def transFiltrationRel (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α))
    (hΦ : IsSubformulaClosed Φ) :
    FiltrationWorld M Φ → FiltrationWorld M Φ → Prop :=
  Quotient.lift₂
    (fun w u => ∀ φ, φ.box ∈ Φ → Satisfies M w φ.box → Satisfies M u φ ∧ Satisfies M u φ.box)
    (fun w₁ u₁ w₂ u₂ hw hu => propext <| by
      constructor
      · intro h φ hφ hbox2
        have h1 := h φ hφ ((hw φ.box hφ).2 hbox2)
        exact ⟨(hu φ (hΦ.2 φ hφ)).1 h1.1, (hu φ.box hφ).1 h1.2⟩
      · intro h φ hφ hbox1
        have h2 := h φ hφ ((hw φ.box hφ).1 hbox1)
        exact ⟨(hu φ (hΦ.2 φ hφ)).2 h2.1, (hu φ.box hφ).2 h2.2⟩)

theorem transFiltrationRel_isFiltration {M : KripkeModel.{u, v} α}
    {Φ : Finset (ModalFormula α)} (hΦ : IsSubformulaClosed Φ)
    (htrans : IsTransitiveFrame M.frame) :
    IsFiltrationRelation M Φ (transFiltrationRel M Φ hΦ) where
  forth w u hwu _ _ hbox :=
    ⟨hbox u hwu, fun x hux => hbox x (htrans w u x hwu hux)⟩
  back _ _ hR φ hφ hbox := (hR φ hφ hbox).1

theorem transFiltrationRel_trans {M : KripkeModel.{u, v} α}
    {Φ : Finset (ModalFormula α)} (hΦ : IsSubformulaClosed Φ) :
    IsTransitiveFrame (filtrationModel M Φ (transFiltrationRel M Φ hΦ)).frame := by
  intro q₁ q₂ q₃
  refine Quotient.inductionOn₃ q₁ q₂ q₃ (fun w u x hwu hux φ hφ hbox => ?_)
  exact hux φ hφ (hwu φ hφ hbox).2

theorem transFiltrationRel_refl {M : KripkeModel.{u, v} α}
    {Φ : Finset (ModalFormula α)} (hΦ : IsSubformulaClosed Φ)
    (hrefl : IsReflexiveFrame M.frame) (htrans : IsTransitiveFrame M.frame) :
    IsReflexiveFrame (filtrationModel M Φ (transFiltrationRel M Φ hΦ)).frame := by
  intro q
  refine Quotient.inductionOn q (fun w => ?_)
  exact (transFiltrationRel_isFiltration hΦ htrans).forth w w (hrefl w)

/-- Equivalence filtration relation on `FiltrationWorld M Φ`, for equivalence `M.frame` (`S5`). -/
def equivFiltrationRel (M : KripkeModel.{u, v} α) (Φ : Finset (ModalFormula α)) :
    FiltrationWorld M Φ → FiltrationWorld M Φ → Prop :=
  Quotient.lift₂
    (fun w u => ∀ φ : ModalFormula α, φ.box ∈ Φ → (Satisfies M w φ.box ↔ Satisfies M u φ.box))
    (fun w₁ u₁ w₂ u₂ hw hu => propext <| by
      constructor
      · intro h φ hφ
        exact (hw φ.box hφ).symm.trans ((h φ hφ).trans (hu φ.box hφ))
      · intro h φ hφ
        exact (hw φ.box hφ).trans ((h φ hφ).trans (hu φ.box hφ).symm))

theorem equivFiltrationRel_isFiltration {M : KripkeModel.{u, v} α}
    (Φ : Finset (ModalFormula α)) (heq : IsEquivalenceFrame M.frame) :
    IsFiltrationRelation M Φ (equivFiltrationRel M Φ) where
  forth w u hwu φ _ := by
    constructor
    · intro hbox x hux
      exact hbox x (heq.2.2 w u x hwu hux)
    · intro hbox x hwx
      exact hbox x (heq.2.2 u w x (heq.2.1 w u hwu) hwx)
  back w u hR φ hφ hbox :=
    ((hR φ hφ).1 hbox) u (heq.1 u)

theorem equivFiltrationRel_equiv {M : KripkeModel.{u, v} α}
    (Φ : Finset (ModalFormula α)) :
    IsEquivalenceFrame (filtrationModel M Φ (equivFiltrationRel M Φ)).frame := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    exact Quotient.inductionOn q (fun w φ _ => Iff.rfl)
  · intro q₁ q₂
    exact Quotient.inductionOn₂ q₁ q₂ (fun w u h φ hφ => (h φ hφ).symm)
  · intro q₁ q₂ q₃
    exact Quotient.inductionOn₃ q₁ q₂ q₃ (fun w u x h1 h2 φ hφ => (h1 φ hφ).trans (h2 φ hφ))

/-- Transfer a finite Kripke frame `F : KripkeFrame.{u}` to an isomorphic finite frame in
any target universe `v`, preserving cardinality and all accessibility properties. -/
noncomputable def transferFiniteFrame (F : KripkeFrame.{u}) [Finite F.W] :
    KripkeFrame.{v} where
  W := ULift.{v} (Fin (Nat.card F.W))
  rel x y := F.rel ((Finite.equivFin F.W).symm x.down) ((Finite.equivFin F.W).symm y.down)

noncomputable def transferFiniteFrameEquiv (F : KripkeFrame.{u}) [Finite F.W] :
    (transferFiniteFrame.{u, v} F).W ≃ F.W :=
  Equiv.ulift.trans (Finite.equivFin F.W).symm

theorem transferFiniteFrame_rel_iff (F : KripkeFrame.{u}) [Finite F.W]
    (x y : (transferFiniteFrame.{u, v} F).W) :
    (transferFiniteFrame.{u, v} F).rel x y ↔
      F.rel (transferFiniteFrameEquiv.{u, v} F x) (transferFiniteFrameEquiv.{u, v} F y) :=
  Iff.rfl

theorem transferFiniteFrame_finite (F : KripkeFrame.{u}) [Finite F.W] :
    Finite (transferFiniteFrame.{u, v} F).W :=
  Finite.of_equiv F.W (transferFiniteFrameEquiv.{u, v} F).symm

theorem transferFiniteFrame_card (F : KripkeFrame.{u}) [Finite F.W] :
    Nat.card (transferFiniteFrame.{u, v} F).W = Nat.card F.W :=
  Nat.card_congr (transferFiniteFrameEquiv.{u, v} F)

theorem transferFiniteFrame_valid_iff {F : KripkeFrame.{u}} [Finite F.W] (φ : ModalFormula α) :
    ValidInFrame (transferFiniteFrame.{u, v} F) φ ↔ ValidInFrame F φ :=
  validInFrame_iff_of_equiv (transferFiniteFrameEquiv.{u, v} F)
    (transferFiniteFrame_rel_iff.{u, v} F) φ

theorem transferFiniteFrame_refl {F : KripkeFrame.{u}} [Finite F.W]
    (h : IsReflexiveFrame F) : IsReflexiveFrame (transferFiniteFrame.{u, v} F) :=
  fun _ => h _

theorem transferFiniteFrame_irrefl {F : KripkeFrame.{u}} [Finite F.W]
    (h : IsIrreflexiveFrame F) : IsIrreflexiveFrame (transferFiniteFrame.{u, v} F) :=
  fun _ => h _

theorem transferFiniteFrame_symm {F : KripkeFrame.{u}} [Finite F.W]
    (h : IsSymmetricFrame F) : IsSymmetricFrame (transferFiniteFrame.{u, v} F) :=
  fun _ _ hxy => h _ _ hxy

theorem transferFiniteFrame_trans {F : KripkeFrame.{u}} [Finite F.W]
    (h : IsTransitiveFrame F) : IsTransitiveFrame (transferFiniteFrame.{u, v} F) :=
  fun _ _ _ hxy hyz => h _ _ _ hxy hyz

theorem transferFiniteFrame_equiv {F : KripkeFrame.{u}} [Finite F.W]
    (h : IsEquivalenceFrame F) : IsEquivalenceFrame (transferFiniteFrame.{u, v} F) :=
  ⟨transferFiniteFrame_refl h.1, transferFiniteFrame_symm h.2.1, transferFiniteFrame_trans h.2.2⟩

/-- Classes of finite Kripke frames in universe `v`. -/
def FiniteAllFrames : Set KripkeFrame.{v} := {F | Finite F.W}
def FiniteReflexiveFrames : Set KripkeFrame.{v} := {F | Finite F.W ∧ IsReflexiveFrame F}
def FiniteTransitiveFrames : Set KripkeFrame.{v} := {F | Finite F.W ∧ IsTransitiveFrame F}
def FinitePreorderFrames : Set KripkeFrame.{v} :=
  {F | Finite F.W ∧ IsReflexiveFrame F ∧ IsTransitiveFrame F}
def FiniteEquivalenceFrames : Set KripkeFrame.{v} := {F | Finite F.W ∧ IsEquivalenceFrame F}

private theorem exists_filtration_countermodel {Λ : Set (ModalFormula α)} [DecidableEq α]
    {φ : ModalFormula α} (hnot : ¬ Provable Λ φ)
    (R' : FiltrationWorld (canonicalModel Λ) (subformulas φ) →
          FiltrationWorld (canonicalModel Λ) (subformulas φ) → Prop)
    (hR : IsFiltrationRelation (canonicalModel Λ) (subformulas φ) R') :
    ¬ ValidInFrame (filtrationModel (canonicalModel Λ) (subformulas φ) R').frame φ := by
  have hcons : Consistent Λ (insert φ.neg ∅) := by
    rw [consistent_insert_neg_iff, provableFrom_empty_iff]
    exact hnot
  rcases exists_mcs_superset hcons with ⟨Δ, hsub, hΔ⟩
  let w : CanonicalWorld Λ := ⟨Δ, hΔ⟩
  have hw_not_φ : ¬ Satisfies (canonicalModel Λ) w φ := by
    intro hsat
    have hφ : φ ∈ w.1 := (mem_iff_satisfies_canonical Λ w φ).2 hsat
    have hneg : φ.neg ∈ w.1 := hsub (Set.mem_insert _ _)
    exact (mcs_neg_iff w.2).1 hneg hφ
  intro hvalid
  have hsat_filt := hvalid
    (filtrationModel (canonicalModel Λ) (subformulas φ) R').val
    (Quotient.mk (filtrationSetoid (canonicalModel Λ) (subformulas φ)) w)
  have hsat_orig :=
    (filtration_lemma (isSubformulaClosed_subformulas φ) hR w (mem_subformulas_self φ)).1 hsat_filt
  exact hw_not_φ hsat_orig

/-- Quantitative finite countermodel theorem for `K`: every unprovable formula `φ` fails in
a finite frame of cardinality at most `2 ^ (subformulas φ).card`. -/
theorem exists_finite_countermodel_K [DecidableEq α] {φ : ModalFormula α}
    (hnot : ¬ Provable LogicK φ) :
    ∃ F : KripkeFrame.{v},
      F ∈ FiniteAllFrames.{v} ∧ Nat.card F.W ≤ 2 ^ (subformulas φ).card ∧ ¬ ValidInFrame F φ := by
  let M := canonicalModel (α := α) LogicK
  let Φ := subformulas φ
  let F₀ := (filtrationModel M Φ (smallestFiltrationRel M Φ)).frame
  have : Finite F₀.W := finite_filtrationWorld M Φ
  refine ⟨transferFiniteFrame.{u, v} F₀, transferFiniteFrame_finite F₀, ?_, ?_⟩
  · rw [transferFiniteFrame_card]
    exact card_filtrationWorld_le M Φ
  · rw [transferFiniteFrame_valid_iff]
    exact exists_filtration_countermodel hnot _
      (smallestFiltrationRel_isFiltration (isSubformulaClosed_subformulas φ))

/-- Quantitative finite countermodel theorem for `T`. -/
theorem exists_finite_countermodel_T [DecidableEq α] {φ : ModalFormula α}
    (hnot : ¬ Provable LogicT φ) :
    ∃ F : KripkeFrame.{v},
      F ∈ FiniteReflexiveFrames.{v} ∧ Nat.card F.W ≤ 2 ^ (subformulas φ).card ∧
      ¬ ValidInFrame F φ := by
  let M := canonicalModel (α := α) LogicT
  let Φ := subformulas φ
  let F₀ := (filtrationModel M Φ (smallestFiltrationRel M Φ)).frame
  have : Finite F₀.W := finite_filtrationWorld M Φ
  have hrefl₀ : IsReflexiveFrame F₀ :=
    smallestFiltrationRel_refl Φ (canonicalFrame_refl_of_T Set.Subset.rfl)
  refine ⟨transferFiniteFrame.{u, v} F₀,
    ⟨transferFiniteFrame_finite F₀, transferFiniteFrame_refl hrefl₀⟩, ?_, ?_⟩
  · rw [transferFiniteFrame_card]
    exact card_filtrationWorld_le M Φ
  · rw [transferFiniteFrame_valid_iff]
    exact exists_filtration_countermodel hnot _
      (smallestFiltrationRel_isFiltration (isSubformulaClosed_subformulas φ))

/-- Quantitative finite countermodel theorem for `K4`. -/
theorem exists_finite_countermodel_K4 [DecidableEq α] {φ : ModalFormula α}
    (hnot : ¬ Provable LogicK4 φ) :
    ∃ F : KripkeFrame.{v},
      F ∈ FiniteTransitiveFrames.{v} ∧ Nat.card F.W ≤ 2 ^ (subformulas φ).card ∧
      ¬ ValidInFrame F φ := by
  let M := canonicalModel (α := α) LogicK4
  let Φ := subformulas φ
  have hΦ := isSubformulaClosed_subformulas φ
  let F₀ := (filtrationModel M Φ (transFiltrationRel M Φ hΦ)).frame
  have : Finite F₀.W := finite_filtrationWorld M Φ
  have htrans₀ : IsTransitiveFrame F₀ := transFiltrationRel_trans hΦ
  refine ⟨transferFiniteFrame.{u, v} F₀,
    ⟨transferFiniteFrame_finite F₀, transferFiniteFrame_trans htrans₀⟩, ?_, ?_⟩
  · rw [transferFiniteFrame_card]
    exact card_filtrationWorld_le M Φ
  · rw [transferFiniteFrame_valid_iff]
    exact exists_filtration_countermodel hnot _
      (transFiltrationRel_isFiltration hΦ (canonicalFrame_trans_of_4 Set.Subset.rfl))

/-- Quantitative finite countermodel theorem for `S4`. -/
theorem exists_finite_countermodel_S4 [DecidableEq α] {φ : ModalFormula α}
    (hnot : ¬ Provable LogicS4 φ) :
    ∃ F : KripkeFrame.{v},
      F ∈ FinitePreorderFrames.{v} ∧ Nat.card F.W ≤ 2 ^ (subformulas φ).card ∧
      ¬ ValidInFrame F φ := by
  let M := canonicalModel (α := α) LogicS4
  let Φ := subformulas φ
  have hΦ := isSubformulaClosed_subformulas φ
  let F₀ := (filtrationModel M Φ (transFiltrationRel M Φ hΦ)).frame
  have : Finite F₀.W := finite_filtrationWorld M Φ
  have hrefl₀ : IsReflexiveFrame F₀ :=
    transFiltrationRel_refl hΦ
      (canonicalFrame_refl_of_T Set.subset_union_left)
      (canonicalFrame_trans_of_4 Set.subset_union_right)
  have htrans₀ : IsTransitiveFrame F₀ := transFiltrationRel_trans hΦ
  refine ⟨transferFiniteFrame.{u, v} F₀,
    ⟨transferFiniteFrame_finite F₀, transferFiniteFrame_refl hrefl₀,
      transferFiniteFrame_trans htrans₀⟩, ?_, ?_⟩
  · rw [transferFiniteFrame_card]
    exact card_filtrationWorld_le M Φ
  · rw [transferFiniteFrame_valid_iff]
    exact exists_filtration_countermodel hnot _
      (transFiltrationRel_isFiltration hΦ (canonicalFrame_trans_of_4 Set.subset_union_right))

/-- Quantitative finite countermodel theorem for `S5`. -/
theorem exists_finite_countermodel_S5 [DecidableEq α] {φ : ModalFormula α}
    (hnot : ¬ Provable LogicS5 φ) :
    ∃ F : KripkeFrame.{v},
      F ∈ FiniteEquivalenceFrames.{v} ∧ Nat.card F.W ≤ 2 ^ (subformulas φ).card ∧
      ¬ ValidInFrame F φ := by
  let M := canonicalModel (α := α) LogicS5
  let Φ := subformulas φ
  let F₀ := (filtrationModel M Φ (equivFiltrationRel M Φ)).frame
  have : Finite F₀.W := finite_filtrationWorld M Φ
  have heq₀ : IsEquivalenceFrame F₀ := equivFiltrationRel_equiv Φ
  refine ⟨transferFiniteFrame.{u, v} F₀,
    ⟨transferFiniteFrame_finite F₀, transferFiniteFrame_equiv heq₀⟩, ?_, ?_⟩
  · rw [transferFiniteFrame_card]
    exact card_filtrationWorld_le M Φ
  · rw [transferFiniteFrame_valid_iff]
    exact exists_filtration_countermodel hnot _
      (equivFiltrationRel_isFiltration Φ (canonicalFrame_equiv_of_S5 Set.Subset.rfl))

/-- Finite Model Property for `K`. -/
theorem fmp_K {φ : ModalFormula α} :
    Provable LogicK φ ↔ ValidOnClass FiniteAllFrames.{v} φ := by
  constructor
  · intro h F _
    exact soundness_K h F (Set.mem_univ F)
  · intro hvalid
    classical
    by_contra hnot
    rcases exists_finite_countermodel_K.{u, v} hnot with ⟨F, hF, _, hnval⟩
    exact hnval (hvalid F hF)

/-- Finite Model Property for `T`. -/
theorem fmp_T {φ : ModalFormula α} :
    Provable LogicT φ ↔ ValidOnClass FiniteReflexiveFrames.{v} φ := by
  constructor
  · intro h F hF
    exact soundness_T h F hF.2
  · intro hvalid
    classical
    by_contra hnot
    rcases exists_finite_countermodel_T.{u, v} hnot with ⟨F, hF, _, hnval⟩
    exact hnval (hvalid F hF)

/-- Finite Model Property for `K4`. -/
theorem fmp_K4 {φ : ModalFormula α} :
    Provable LogicK4 φ ↔ ValidOnClass FiniteTransitiveFrames.{v} φ := by
  constructor
  · intro h F hF
    exact soundness_K4 h F hF.2
  · intro hvalid
    classical
    by_contra hnot
    rcases exists_finite_countermodel_K4.{u, v} hnot with ⟨F, hF, _, hnval⟩
    exact hnval (hvalid F hF)

/-- Finite Model Property for `S4`. -/
theorem fmp_S4 {φ : ModalFormula α} :
    Provable LogicS4 φ ↔ ValidOnClass FinitePreorderFrames.{v} φ := by
  constructor
  · intro h F hF
    exact soundness_S4 h F hF.2
  · intro hvalid
    classical
    by_contra hnot
    rcases exists_finite_countermodel_S4.{u, v} hnot with ⟨F, hF, _, hnval⟩
    exact hnval (hvalid F hF)

/-- Finite Model Property for `S5`. -/
theorem fmp_S5 {φ : ModalFormula α} :
    Provable LogicS5 φ ↔ ValidOnClass FiniteEquivalenceFrames.{v} φ := by
  constructor
  · intro h F hF
    exact soundness_S5 h F hF.2
  · intro hvalid
    classical
    by_contra hnot
    rcases exists_finite_countermodel_S5.{u, v} hnot with ⟨F, hF, _, hnval⟩
    exact hnval (hvalid F hF)

end ConcreteFiltrations

/-! ## 4. Löb Frame Correspondence Theorem -/

section LobCorrespondence

variable {α : Type u}

/-- Atomic Löb Frame Correspondence: a Kripke frame `F` validates `□(□p → p) → □p` for a
propositional atom `p` if and only if `F` is transitive and conversely well-founded. -/
theorem lob_frame_correspondence_atom (p : α) (F : KripkeFrame.{v}) :
    ValidInFrame F
      (((ModalFormula.atom p).box.imp (ModalFormula.atom p)).box.imp (ModalFormula.atom p).box) ↔
      IsTransConvWFFrame F := by
  constructor
  · intro hLob
    refine ⟨?_, ?_⟩
    · -- Transitivity
      intro w u x hwu hux
      by_contra hnot
      let val : F.W → α → Prop := fun y _ => y ≠ u ∧ y ≠ x
      have hprem : Satisfies ⟨F, val⟩ w ((ModalFormula.atom p).box.imp (ModalFormula.atom p)).box := by
        intro y hwy hybox
        refine ⟨?_, ?_⟩
        · intro heq
          rw [heq] at hybox
          exact (hybox x hux).2 rfl
        · intro heq
          rw [heq] at hwy
          exact hnot hwy
      have hbox : Satisfies ⟨F, val⟩ w (ModalFormula.atom p).box := hLob val w hprem
      exact (hbox u hwu).1 rfl
    · -- Converse well-foundedness
      rw [IsConverseWellFoundedFrame, WellFounded.wellFounded_iff_has_min]
      intro S hSne
      by_contra hno
      push Not at hno
      let val : F.W → α → Prop := fun y _ => y ∉ S
      rcases hSne with ⟨x₀, hx₀⟩
      rcases hno x₀ hx₀ with ⟨y₀, hy₀, hrel₀⟩
      have hprem : Satisfies ⟨F, val⟩ x₀ ((ModalFormula.atom p).box.imp (ModalFormula.atom p)).box := by
        intro y _ hybox hyS
        rcases hno y hyS with ⟨z, hzS, hyz⟩
        exact hybox z hyz hzS
      have hbox : Satisfies ⟨F, val⟩ x₀ (ModalFormula.atom p).box := hLob val x₀ hprem
      exact hbox y₀ hrel₀ hy₀
  · intro hF
    exact validInFrame_Lob_of_trans_convWF hF (.atom p)

/-- Schematic Löb Frame Correspondence (Boolos Ch. 4; Blackburn–de Rijke–Venema Ch. 3):
over any nonempty set of propositional atoms, a Kripke frame validates every instance of
Löb's axiom `□(□φ → φ) → □φ` if and only if it is transitive and conversely well-founded. -/
theorem lob_frame_correspondence [Nonempty α] (F : KripkeFrame.{v}) :
    (∀ φ : ModalFormula α, ValidInFrame F ((φ.box.imp φ).box.imp φ.box)) ↔
      IsTransConvWFFrame F := by
  constructor
  · intro h
    obtain ⟨p⟩ := ‹Nonempty α›
    exact (lob_frame_correspondence_atom p F).1 (h (.atom p))
  · intro hF φ
    exact validInFrame_Lob_of_trans_convWF hF φ

end LobCorrespondence

/-! ## 5. Segerberg's Completeness Theorem and Finite Model Property for `GL` -/

section GLCompleteness

variable {α : Type u}

/-- The modified Segerberg accessibility relation on `GL`-maximal consistent sets relative
to a finite subformula-closed set `Φ`. -/
def glRel (Φ : Finset (ModalFormula α)) (w u : CanonicalWorld (α := α) LogicGL) : Prop :=
  (∀ ψ : ModalFormula α, ψ.box ∈ Φ → ψ.box ∈ w.1 → ψ ∈ u.1 ∧ ψ.box ∈ u.1) ∧
  (∃ χ : ModalFormula α, χ.box ∈ Φ ∧ χ.box ∉ w.1 ∧ χ.box ∈ u.1)

/-- Quotient-lifted Segerberg `GL` filtration relation on
`FiltrationWorld (canonicalModel LogicGL) Φ`. -/
def glFiltrationRel (Φ : Finset (ModalFormula α)) (hΦ : IsSubformulaClosed Φ) :
    FiltrationWorld (canonicalModel LogicGL) Φ →
    FiltrationWorld (canonicalModel LogicGL) Φ → Prop :=
  Quotient.lift₂ (glRel Φ) (fun w₁ u₁ w₂ u₂ hw hu => propext <| by
    have hmem_w : ∀ θ ∈ Φ, θ ∈ w₁.1 ↔ θ ∈ w₂.1 := fun θ hθ =>
      (mem_iff_satisfies_canonical LogicGL w₁ θ).trans
        ((hw θ hθ).trans (mem_iff_satisfies_canonical LogicGL w₂ θ).symm)
    have hmem_u : ∀ θ ∈ Φ, θ ∈ u₁.1 ↔ θ ∈ u₂.1 := fun θ hθ =>
      (mem_iff_satisfies_canonical LogicGL u₁ θ).trans
        ((hu θ hθ).trans (mem_iff_satisfies_canonical LogicGL u₂ θ).symm)
    constructor
    · rintro ⟨h1, ⟨χ, hχΦ, hχw, hχu⟩⟩
      refine ⟨fun ψ hψΦ hψw => ?_, ⟨χ, hχΦ, ?_, (hmem_u χ.box hχΦ).1 hχu⟩⟩
      · have hpair := h1 ψ hψΦ ((hmem_w ψ.box hψΦ).2 hψw)
        exact ⟨(hmem_u ψ (hΦ.2 ψ hψΦ)).1 hpair.1, (hmem_u ψ.box hψΦ).1 hpair.2⟩
      · intro h2
        exact hχw ((hmem_w χ.box hχΦ).2 h2)
    · rintro ⟨h1, ⟨χ, hχΦ, hχw, hχu⟩⟩
      refine ⟨fun ψ hψΦ hψw => ?_, ⟨χ, hχΦ, ?_, (hmem_u χ.box hχΦ).2 hχu⟩⟩
      · have hpair := h1 ψ hψΦ ((hmem_w ψ.box hψΦ).1 hψw)
        exact ⟨(hmem_u ψ (hΦ.2 ψ hψΦ)).2 hpair.1, (hmem_u ψ.box hψΦ).2 hpair.2⟩
      · intro h1w
        exact hχw ((hmem_w χ.box hχΦ).1 h1w))

/-- The `GL` filtration relation is irreflexive. -/
theorem glFiltrationRel_irrefl (Φ : Finset (ModalFormula α)) (hΦ : IsSubformulaClosed Φ) :
    IsIrreflexiveFrame
      (filtrationModel (canonicalModel LogicGL) Φ (glFiltrationRel Φ hΦ)).frame := by
  intro q
  refine Quotient.inductionOn q (fun w hrel => ?_)
  rcases hrel.2 with ⟨χ, _, hnot, hmem⟩
  exact hnot hmem

/-- The `GL` filtration relation is transitive. -/
theorem glFiltrationRel_trans (Φ : Finset (ModalFormula α)) (hΦ : IsSubformulaClosed Φ) :
    IsTransitiveFrame
      (filtrationModel (canonicalModel LogicGL) Φ (glFiltrationRel Φ hΦ)).frame := by
  intro q₁ q₂ q₃
  refine Quotient.inductionOn₃ q₁ q₂ q₃ (fun w u x hwu hux => ?_)
  refine ⟨fun ψ hψΦ hψw => hux.1 ψ hψΦ (hwu.1 ψ hψΦ hψw).2, ?_⟩
  rcases hwu.2 with ⟨χ, hχΦ, hχw, hχu⟩
  exact ⟨χ, hχΦ, hχw, (hux.1 χ hχΦ hχu).2⟩

/-- The `GL` Existence Lemma: if `□ψ ∈ Φ` and `□ψ ∉ w`, then using Löb's axiom and
`provable_GL_four`, there exists a `GL`-MCS `u` with `glRel Φ w u` and `ψ ∉ u`. -/
theorem exists_gl_succ {Φ : Finset (ModalFormula α)} (w : CanonicalWorld LogicGL)
    {ψ : ModalFormula α} (hψΦ : ψ.box ∈ Φ) (hnot : ψ.box ∉ w.1) :
    ∃ u : CanonicalWorld LogicGL, glRel Φ w u ∧ ψ ∉ u.1 := by
  have hcons : Consistent LogicGL (insert ψ.neg (insert ψ.box (boxPreimage w.1))) := by
    rw [consistent_insert_neg_iff]
    intro hprov
    have himp : ProvableFrom LogicGL (boxPreimage w.1) (ψ.box.imp ψ) :=
      deduction_theorem.1 hprov
    rcases provableFrom_exists_list himp with ⟨l, hl, hlist⟩
    have hbox_list := provable_box_conj_imp l (ψ.box.imp ψ) hlist
    have hmem_map : ∀ θ ∈ l.map ModalFormula.box, θ ∈ w.1 := by
      intro θ hθ
      rcases List.mem_map.1 hθ with ⟨χ, hχ, rfl⟩
      exact hl χ hχ
    have hboximp : (ψ.box.imp ψ).box ∈ w.1 := mcs_mem_of_list_imp w.2 hbox_list hmem_map
    have hlob : Provable LogicGL ((ψ.box.imp ψ).box.imp ψ.box) := .ax ⟨ψ, rfl⟩
    exact hnot (mcs_mp w.2 (mcs_mem_of_provable w.2 hlob) hboximp)
  rcases exists_mcs_superset hcons with ⟨Δ, hsub, hΔ⟩
  refine ⟨⟨Δ, hΔ⟩, ?_, (mcs_neg_iff hΔ).1 (hsub (Set.mem_insert _ _))⟩
  refine ⟨?_, ⟨ψ, hψΦ, hnot, hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩⟩
  intro χ _ hχbox
  have hχ : χ ∈ Δ := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hχbox))
  have hχboxbox : χ.box.box ∈ w.1 :=
    mcs_mp w.2 (mcs_mem_of_provable w.2 (provable_GL_four χ)) hχbox
  have hχbox' : χ.box ∈ Δ := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hχboxbox))
  exact ⟨hχ, hχbox'⟩

/-- The `GL` Filtration Truth Lemma: in the finite irreflexive-transitive `GL` filtration
model over a subformula-closed `Φ`, every formula `ψ ∈ Φ` holds at `⟦w⟧` iff `ψ ∈ w`. -/
theorem gl_truth_lemma {Φ : Finset (ModalFormula α)} (hΦ : IsSubformulaClosed Φ)
    (w : CanonicalWorld LogicGL) {ψ : ModalFormula α} (hψ : ψ ∈ Φ) :
    Satisfies (filtrationModel (canonicalModel LogicGL) Φ (glFiltrationRel Φ hΦ))
      (Quotient.mk (filtrationSetoid (canonicalModel LogicGL) Φ) w) ψ ↔ ψ ∈ w.1 := by
  induction ψ generalizing w with
  | atom a =>
    change (ModalFormula.atom a ∈ Φ ∧ ModalFormula.atom a ∈ w.1) ↔ ModalFormula.atom a ∈ w.1
    exact and_iff_right hψ
  | bot =>
    simp only [satisfies_bot, false_iff]
    exact mcs_not_bot w.2
  | imp ψ₁ ψ₂ ih1 ih2 =>
    rcases hΦ.1 ψ₁ ψ₂ hψ with ⟨h1, h2⟩
    rw [satisfies_imp, ih1 w h1, ih2 w h2, mcs_imp_iff w.2]
  | box ψ₁ ih =>
    have h1 : ψ₁ ∈ Φ := hΦ.2 ψ₁ hψ
    rw [satisfies_box]
    constructor
    · intro hsat
      by_contra hnot
      rcases exists_gl_succ w hψ hnot with ⟨u, hwu, hu⟩
      have hsat_u := hsat (Quotient.mk (filtrationSetoid (canonicalModel LogicGL) Φ) u) hwu
      exact hu ((ih u h1).1 hsat_u)
    · intro hbox q hq
      refine Quotient.inductionOn q (fun u hu => ?_) hq
      exact (ih u h1).2 (hu.1 ψ₁ hψ hbox).1

/-- Quantitative finite countermodel theorem for `GL`: every `GL`-unprovable formula `φ`
is refuted in a finite irreflexive transitive frame of cardinality at most
`2 ^ (subformulas φ).card`. -/
theorem exists_finite_countermodel_GL [DecidableEq α] {φ : ModalFormula α}
    (hnot : ¬ Provable LogicGL φ) :
    ∃ F : KripkeFrame.{v},
      F ∈ FiniteIrreflTransFrames.{v} ∧ Nat.card F.W ≤ 2 ^ (subformulas φ).card ∧
      ¬ ValidInFrame F φ := by
  let M := canonicalModel (α := α) LogicGL
  let Φ := subformulas φ
  have hΦ := isSubformulaClosed_subformulas φ
  let M_GL := filtrationModel M Φ (glFiltrationRel Φ hΦ)
  let F₀ := M_GL.frame
  have : Finite F₀.W := finite_filtrationWorld M Φ
  have hirrefl₀ : IsIrreflexiveFrame F₀ := glFiltrationRel_irrefl Φ hΦ
  have htrans₀ : IsTransitiveFrame F₀ := glFiltrationRel_trans Φ hΦ
  have hnot_valid₀ : ¬ ValidInFrame F₀ φ := by
    have hcons : Consistent LogicGL (insert φ.neg ∅) := by
      rw [consistent_insert_neg_iff, provableFrom_empty_iff]
      exact hnot
    rcases exists_mcs_superset hcons with ⟨Δ, hsub, hΔ⟩
    let w : CanonicalWorld LogicGL := ⟨Δ, hΔ⟩
    intro hvalid
    have hsat := hvalid M_GL.val (Quotient.mk (filtrationSetoid M Φ) w)
    have hmem : φ ∈ w.1 := (gl_truth_lemma hΦ w (mem_subformulas_self φ)).1 hsat
    have hneg : φ.neg ∈ w.1 := hsub (Set.mem_insert _ _)
    exact (mcs_neg_iff w.2).1 hneg hmem
  refine ⟨transferFiniteFrame.{u, v} F₀,
    ⟨transferFiniteFrame_finite F₀, transferFiniteFrame_irrefl hirrefl₀,
      transferFiniteFrame_trans htrans₀⟩, ?_, ?_⟩
  · rw [transferFiniteFrame_card]
    exact card_filtrationWorld_le M Φ
  · rw [transferFiniteFrame_valid_iff]
    exact hnot_valid₀

/-- Segerberg's Completeness Theorem and Finite Model Property for Gödel–Löb provability
logic `GL` (Segerberg 1971; Boolos *The Logic of Provability* Ch. 5):
`⊢_GL φ` if and only if `φ` is valid on all finite irreflexive transitive Kripke frames. -/
theorem completeness_GL_finite {φ : ModalFormula α} :
    Provable LogicGL φ ↔ ValidOnClass FiniteIrreflTransFrames.{v} φ := by
  constructor
  · exact soundness_GL_finite
  · intro hvalid
    classical
    by_contra hnot
    rcases exists_finite_countermodel_GL.{u, v} hnot with ⟨F, hF, _, hnval⟩
    exact hnval (hvalid F hF)

/-- Segerberg's Completeness Theorem for `GL` over transitive, conversely well-founded
Kripke frames: `⊢_GL φ` if and only if `φ` is valid on all transitive, conversely
well-founded Kripke frames. -/
theorem completeness_GL_converseWellFounded {φ : ModalFormula α} :
    Provable LogicGL φ ↔ ValidOnClass TransConvWFFrames.{v} φ := by
  constructor
  · exact soundness_GL
  · intro hvalid
    exact completeness_GL_finite.{u, v}.2
      (fun F hF => hvalid F (finiteIrreflTransFrames_subset_transConvWFFrames hF))

end GLCompleteness

end TruthMines.Core.Logic.ModalCompleteness
