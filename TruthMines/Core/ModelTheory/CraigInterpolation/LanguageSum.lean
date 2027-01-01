/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Satisfiability

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.CraigInterpolation

open FirstOrder FirstOrder.Language

universe u₀ v₀ u₁ v₁ u₂ v₂ u' v' w w₁ w₂

/-!
# Amalgamated Language Pushouts and Constant-Elimination Helpers

This module provides the universe-polymorphic pushout (amalgamated union) `PushoutLang ι₁ ι₂`
of two first-order languages `L₁, L₂` along language homomorphisms `ι₁ : L₀ →ᴸ L₁` and
`ι₂ : L₀ →ᴸ L₂`, together with:

1. Canonical inclusions `pushoutInl : L₁ →ᴸ PushoutLang ι₁ ι₂` and
   `pushoutInr : L₂ →ᴸ PushoutLang ι₁ ι₂` satisfying `pushoutInl.comp ι₁ = pushoutInr.comp ι₂`,
   the universal elimination map `pushoutElim`, and injectivity of `pushoutInl` and `pushoutInr`
   when `ι₁` and `ι₂` are injective.
2. Exact structure amalgamation `amalgamateStructure`: two structures on a carrier `M` for `L₁`
   and `L₂` whose `L₀`-reducts coincide determine a unique `(PushoutLang ι₁ ι₂)`-structure on `M`
   expanding both.
3. Associativity equivalence `withConstantsSumEquiv : L[[C ⊕ α]] ≃ᴸ (L[[C]])[[α]]`, universal and
   existential closure lemmas for fresh-constant elimination, and bound-variable constant
   instantiation `instConstants`.
-/

section PushoutType

variable {γ : Type u₀} {α : Type u₁} {β : Type u₂}

/-- The generating relation identifying `f c` in `α` with `g c` in `β`. -/
def PushoutRel (f : γ → α) (g : γ → β) : α ⊕ β → α ⊕ β → Prop :=
  fun x y => ∃ c, x = Sum.inl (f c) ∧ y = Sum.inr (g c)

/-- The set-theoretic pushout of `f : γ → α` and `g : γ → β`. -/
def PushoutType (f : γ → α) (g : γ → β) : Type max u₁ u₂ :=
  Quot (PushoutRel f g)

namespace PushoutType

variable {f : γ → α} {g : γ → β}

/-- Left inclusion into `PushoutType f g`. -/
def inl (a : α) : PushoutType f g :=
  Quot.mk (PushoutRel f g) (Sum.inl a)

/-- Right inclusion into `PushoutType f g`. -/
def inr (b : β) : PushoutType f g :=
  Quot.mk (PushoutRel f g) (Sum.inr b)

/-- The pushout square commutes on every `c : γ`. -/
theorem inl_comp_eq_inr_comp (c : γ) : (inl (f c) : PushoutType f g) = inr (g c) :=
  Quot.sound ⟨c, rfl, rfl⟩

/-- Universal elimination from `PushoutType f g`. -/
def lift {R : Sort*} (Φ₁ : α → R) (Φ₂ : β → R) (h : ∀ c, Φ₁ (f c) = Φ₂ (g c)) :
    PushoutType f g → R :=
  Quot.lift (Sum.elim Φ₁ Φ₂) fun _ _ ⟨c, hx, hy⟩ => by
    subst hx; subst hy; exact h c

@[simp]
theorem lift_inl {R : Sort*} (Φ₁ : α → R) (Φ₂ : β → R) (h : ∀ c, Φ₁ (f c) = Φ₂ (g c)) (a : α) :
    lift Φ₁ Φ₂ h (inl a) = Φ₁ a :=
  rfl

@[simp]
theorem lift_inr {R : Sort*} (Φ₁ : α → R) (Φ₂ : β → R) (h : ∀ c, Φ₁ (f c) = Φ₂ (g c)) (b : β) :
    lift Φ₁ Φ₂ h (inr b) = Φ₂ b :=
  rfl

theorem ext {R : Sort*} {Ψ₁ Ψ₂ : PushoutType f g → R}
    (h₁ : ∀ a, Ψ₁ (inl a) = Ψ₂ (inl a)) (h₂ : ∀ b, Ψ₁ (inr b) = Ψ₂ (inr b)) :
    Ψ₁ = Ψ₂ := by
  funext x
  induction x using Quot.ind with
  | _ y =>
      cases y with
      | inl a => exact h₁ a
      | inr b => exact h₂ b

/-- Explicit equivalence relation characterizing `PushoutType f g` when `f` and `g` are injective. -/
private def pushoutEqv (f : γ → α) (g : γ → β) : α ⊕ β → α ⊕ β → Prop
  | Sum.inl a₁, Sum.inl a₂ => a₁ = a₂
  | Sum.inr b₁, Sum.inr b₂ => b₁ = b₂
  | Sum.inl a, Sum.inr b => ∃ c, f c = a ∧ g c = b
  | Sum.inr b, Sum.inl a => ∃ c, f c = a ∧ g c = b

private theorem pushoutEqv_of_eqvGen (hf : Function.Injective f) (hg : Function.Injective g)
    {x y : α ⊕ β} (hgen : Relation.EqvGen (PushoutRel f g) x y) :
    pushoutEqv f g x y := by
  induction hgen with
  | rel x y hrel =>
      rcases hrel with ⟨c, rfl, rfl⟩
      exact ⟨c, rfl, rfl⟩
  | refl x =>
      cases x <;> rfl
  | symm x y _ ih =>
      cases x <;> cases y <;> simp only [pushoutEqv] at ih ⊢
      · exact ih.symm
      · exact ih
      · exact ih
      · exact ih.symm
  | trans x y z _ _ ih₁ ih₂ =>
      cases x <;> cases y <;> cases z <;> simp only [pushoutEqv] at ih₁ ih₂ ⊢
      · exact ih₁.trans ih₂
      · subst ih₁; exact ih₂
      · rcases ih₁ with ⟨c₁, rfl, hc₁⟩
        rcases ih₂ with ⟨c₂, rfl, hc₂⟩
        exact congrArg f (hg (hc₁.trans hc₂.symm))
      · rcases ih₁ with ⟨c₁, rfl, rfl⟩
        subst ih₂
        exact ⟨c₁, rfl, rfl⟩
      · rcases ih₁ with ⟨c₁, rfl, rfl⟩
        subst ih₂
        exact ⟨c₁, rfl, rfl⟩
      · rcases ih₁ with ⟨c₁, hc₁, rfl⟩
        rcases ih₂ with ⟨c₂, hc₂, rfl⟩
        exact congrArg g (hf (hc₁.trans hc₂.symm))
      · subst ih₁; exact ih₂
      · exact ih₁.trans ih₂

private theorem pushoutEqv_of_eq (hf : Function.Injective f) (hg : Function.Injective g)
    {x y : α ⊕ β} (h : Quot.mk (PushoutRel f g) x = Quot.mk (PushoutRel f g) y) :
    pushoutEqv f g x y :=
  pushoutEqv_of_eqvGen hf hg (Quot.eq.mp h)

theorem inl_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (inl : α → PushoutType f g) := fun _ _ h =>
  pushoutEqv_of_eq hf hg h

theorem inr_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (inr : β → PushoutType f g) := fun _ _ h =>
  pushoutEqv_of_eq hf hg h

theorem inl_eq_inr_iff (hf : Function.Injective f) (hg : Function.Injective g) {a : α} {b : β} :
    (inl a : PushoutType f g) = inr b ↔ ∃ c, f c = a ∧ g c = b :=
  ⟨pushoutEqv_of_eq hf hg, fun ⟨c, ha, hb⟩ => by subst ha; subst hb; exact inl_comp_eq_inr_comp c⟩

end PushoutType

end PushoutType

section PushoutLang

variable {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {L' : Language.{u', v'}}

/-- The amalgamated union (pushout) of two first-order languages `L₁` and `L₂` sharing a common
language `L₀` along `ι₁ : L₀ →ᴸ L₁` and `ι₂ : L₀ →ᴸ L₂`. -/
def PushoutLang (ι₁ : L₀ →ᴸ L₁) (ι₂ : L₀ →ᴸ L₂) : Language.{max u₁ u₂, max v₁ v₂} where
  Functions n := PushoutType (ι₁.onFunction (n := n)) (ι₂.onFunction (n := n))
  Relations n := PushoutType (ι₁.onRelation (n := n)) (ι₂.onRelation (n := n))

/-- The canonical inclusion `L₁ →ᴸ PushoutLang ι₁ ι₂`. -/
def pushoutInl (ι₁ : L₀ →ᴸ L₁) (ι₂ : L₀ →ᴸ L₂) : L₁ →ᴸ PushoutLang ι₁ ι₂ where
  onFunction _ := PushoutType.inl
  onRelation _ := PushoutType.inl

/-- The canonical inclusion `L₂ →ᴸ PushoutLang ι₁ ι₂`. -/
def pushoutInr (ι₁ : L₀ →ᴸ L₁) (ι₂ : L₀ →ᴸ L₂) : L₂ →ᴸ PushoutLang ι₁ ι₂ where
  onFunction _ := PushoutType.inr
  onRelation _ := PushoutType.inr

theorem pushoutInl_comp_eq_pushoutInr_comp (ι₁ : L₀ →ᴸ L₁) (ι₂ : L₀ →ᴸ L₂) :
    (pushoutInl ι₁ ι₂).comp ι₁ = (pushoutInr ι₁ ι₂).comp ι₂ := by
  ext n f
  · exact PushoutType.inl_comp_eq_inr_comp f
  · exact PushoutType.inl_comp_eq_inr_comp f

theorem pushoutInl_injective {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    (h₁ : ι₁.Injective) (h₂ : ι₂.Injective) : (pushoutInl ι₁ ι₂).Injective :=
  ⟨fun {_} => PushoutType.inl_injective h₁.onFunction h₂.onFunction,
   fun {_} => PushoutType.inl_injective h₁.onRelation h₂.onRelation⟩

theorem pushoutInr_injective {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    (h₁ : ι₁.Injective) (h₂ : ι₂.Injective) : (pushoutInr ι₁ ι₂).Injective :=
  ⟨fun {_} => PushoutType.inr_injective h₁.onFunction h₂.onFunction,
   fun {_} => PushoutType.inr_injective h₁.onRelation h₂.onRelation⟩

/-- Universal elimination from `PushoutLang ι₁ ι₂` into a language `L'`. -/
def pushoutElim {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    (φ₁ : L₁ →ᴸ L') (φ₂ : L₂ →ᴸ L') (h : φ₁.comp ι₁ = φ₂.comp ι₂) :
    PushoutLang ι₁ ι₂ →ᴸ L' where
  onFunction n := PushoutType.lift (φ₁.onFunction (n := n)) (φ₂.onFunction (n := n)) fun f =>
    congrArg (fun ψ : L₀ →ᴸ L' => ψ.onFunction f) h
  onRelation n := PushoutType.lift (φ₁.onRelation (n := n)) (φ₂.onRelation (n := n)) fun r =>
    congrArg (fun ψ : L₀ →ᴸ L' => ψ.onRelation r) h

@[simp]
theorem pushoutElim_comp_inl {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    (φ₁ : L₁ →ᴸ L') (φ₂ : L₂ →ᴸ L') (h : φ₁.comp ι₁ = φ₂.comp ι₂) :
    (pushoutElim φ₁ φ₂ h).comp (pushoutInl ι₁ ι₂) = φ₁ :=
  LHom.funext rfl rfl

@[simp]
theorem pushoutElim_comp_inr {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂}
    (φ₁ : L₁ →ᴸ L') (φ₂ : L₂ →ᴸ L') (h : φ₁.comp ι₁ = φ₂.comp ι₂) :
    (pushoutElim φ₁ φ₂ h).comp (pushoutInr ι₁ ι₂) = φ₂ :=
  LHom.funext rfl rfl

/-- Given an `L₁`-structure and an `L₂`-structure on `M` whose `L₀`-reducts agree, build the
amalgamated `(PushoutLang ι₁ ι₂)`-structure on `M`. -/
@[instance_reducible]
def amalgamateStructure {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂} {M : Type w}
    (s₁ : L₁.Structure M) (s₂ : L₂.Structure M)
    (hfun : ∀ {n} (f : L₀.Functions n) (xs : Fin n → M),
      @Structure.funMap L₁ M s₁ n (ι₁.onFunction f) xs =
        @Structure.funMap L₂ M s₂ n (ι₂.onFunction f) xs)
    (hrel : ∀ {n} (r : L₀.Relations n) (xs : Fin n → M),
      @Structure.RelMap L₁ M s₁ n (ι₁.onRelation r) xs ↔
        @Structure.RelMap L₂ M s₂ n (ι₂.onRelation r) xs) :
    (PushoutLang ι₁ ι₂).Structure M where
  funMap {n} f xs :=
    PushoutType.lift
      (fun f₁ => @Structure.funMap L₁ M s₁ n f₁ xs)
      (fun f₂ => @Structure.funMap L₂ M s₂ n f₂ xs)
      (fun f₀ => hfun f₀ xs) f
  RelMap {n} r xs :=
    PushoutType.lift
      (fun r₁ => @Structure.RelMap L₁ M s₁ n r₁ xs)
      (fun r₂ => @Structure.RelMap L₂ M s₂ n r₂ xs)
      (fun r₀ => propext (hrel r₀ xs)) r

theorem amalgamateStructure_isExpansionOn_inl {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂} {M : Type w}
    (s₁ : L₁.Structure M) (s₂ : L₂.Structure M)
    (hfun : ∀ {n} (f : L₀.Functions n) (xs : Fin n → M),
      @Structure.funMap L₁ M s₁ n (ι₁.onFunction f) xs =
        @Structure.funMap L₂ M s₂ n (ι₂.onFunction f) xs)
    (hrel : ∀ {n} (r : L₀.Relations n) (xs : Fin n → M),
      @Structure.RelMap L₁ M s₁ n (ι₁.onRelation r) xs ↔
        @Structure.RelMap L₂ M s₂ n (ι₂.onRelation r) xs) :
    @LHom.IsExpansionOn L₁ (PushoutLang ι₁ ι₂) (pushoutInl ι₁ ι₂) M s₁
      (amalgamateStructure s₁ s₂ hfun hrel) :=
  @LHom.IsExpansionOn.mk _ _ _ _ s₁ (amalgamateStructure s₁ s₂ hfun hrel)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem amalgamateStructure_isExpansionOn_inr {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂} {M : Type w}
    (s₁ : L₁.Structure M) (s₂ : L₂.Structure M)
    (hfun : ∀ {n} (f : L₀.Functions n) (xs : Fin n → M),
      @Structure.funMap L₁ M s₁ n (ι₁.onFunction f) xs =
        @Structure.funMap L₂ M s₂ n (ι₂.onFunction f) xs)
    (hrel : ∀ {n} (r : L₀.Relations n) (xs : Fin n → M),
      @Structure.RelMap L₁ M s₁ n (ι₁.onRelation r) xs ↔
        @Structure.RelMap L₂ M s₂ n (ι₂.onRelation r) xs) :
    @LHom.IsExpansionOn L₂ (PushoutLang ι₁ ι₂) (pushoutInr ι₁ ι₂) M s₂
      (amalgamateStructure s₁ s₂ hfun hrel) :=
  @LHom.IsExpansionOn.mk _ _ _ _ s₂ (amalgamateStructure s₁ s₂ hfun hrel)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem amalgamateStructure_unique {ι₁ : L₀ →ᴸ L₁} {ι₂ : L₀ →ᴸ L₂} {M : Type w}
    (s₁ : L₁.Structure M) (s₂ : L₂.Structure M)
    (hfun : ∀ {n} (f : L₀.Functions n) (xs : Fin n → M),
      @Structure.funMap L₁ M s₁ n (ι₁.onFunction f) xs =
        @Structure.funMap L₂ M s₂ n (ι₂.onFunction f) xs)
    (hrel : ∀ {n} (r : L₀.Relations n) (xs : Fin n → M),
      @Structure.RelMap L₁ M s₁ n (ι₁.onRelation r) xs ↔
        @Structure.RelMap L₂ M s₂ n (ι₂.onRelation r) xs)
    (s : (PushoutLang ι₁ ι₂).Structure M)
    (h₁ : @LHom.IsExpansionOn L₁ (PushoutLang ι₁ ι₂) (pushoutInl ι₁ ι₂) M s₁ s)
    (h₂ : @LHom.IsExpansionOn L₂ (PushoutLang ι₁ ι₂) (pushoutInr ι₁ ι₂) M s₂ s) :
    s = amalgamateStructure s₁ s₂ hfun hrel := by
  cases s with
  | mk funM relM =>
    congr 1
    · funext n f xs
      induction f using Quot.ind with
      | _ y =>
          cases y with
          | inl f₁ =>
              exact @LHom.map_onFunction _ _ (pushoutInl ι₁ ι₂) M s₁ ⟨funM, relM⟩ h₁ n f₁ xs
          | inr f₂ =>
              exact @LHom.map_onFunction _ _ (pushoutInr ι₁ ι₂) M s₂ ⟨funM, relM⟩ h₂ n f₂ xs
    · funext n r xs
      induction r using Quot.ind with
      | _ y =>
          cases y with
          | inl r₁ =>
              exact @LHom.map_onRelation _ _ (pushoutInl ι₁ ι₂) M s₁ ⟨funM, relM⟩ h₁ n r₁ xs
          | inr r₂ =>
              exact @LHom.map_onRelation _ _ (pushoutInr ι₁ ι₂) M s₂ ⟨funM, relM⟩ h₂ n r₂ xs

end PushoutLang

section WithConstantsHelpers

variable {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}

/-- Reassociating constants: `L[[C ⊕ α]] ≃ᴸ (L[[C]])[[α]]`. -/
def withConstantsSumEquiv (L : Language.{u₁, v₁}) (C : Type w₁) (α : Type w₂) :
    L[[C ⊕ α]] ≃ᴸ (L[[C]])[[α]] where
  toLHom :=
    { onFunction := fun {n} f =>
        match n, f with
        | 0, Sum.inl f => Sum.inl (Sum.inl f)
        | 0, Sum.inr (Sum.inl c) => Sum.inl (Sum.inr c)
        | 0, Sum.inr (Sum.inr a) => Sum.inr a
        | _ + 1, Sum.inl f => Sum.inl (Sum.inl f)
        | _ + 1, Sum.inr e => PEmpty.elim e
      onRelation := fun {_n} r =>
        match r with
        | Sum.inl r => Sum.inl (Sum.inl r)
        | Sum.inr e => Empty.elim e }
  invLHom :=
    { onFunction := fun {n} f =>
        match n, f with
        | 0, Sum.inl (Sum.inl f) => Sum.inl f
        | 0, Sum.inl (Sum.inr c) => Sum.inr (Sum.inl c)
        | 0, Sum.inr a => Sum.inr (Sum.inr a)
        | _ + 1, Sum.inl (Sum.inl f) => Sum.inl f
        | _ + 1, Sum.inl (Sum.inr e) => PEmpty.elim e
        | _ + 1, Sum.inr e => PEmpty.elim e
      onRelation := fun {_n} r =>
        match r with
        | Sum.inl (Sum.inl r) => Sum.inl r
        | Sum.inl (Sum.inr e) => Empty.elim e
        | Sum.inr e => Empty.elim e }
  left_inv := by
    ext n f
    · cases n with
      | zero => rcases f with f | (c | a) <;> rfl
      | succ n =>
          rcases f with f | e
          · rfl
          · exact PEmpty.elim e
    · rcases f with r | e
      · rfl
      · exact Empty.elim e
  right_inv := by
    ext n f
    · cases n with
      | zero => rcases f with (f | c) | a <;> rfl
      | succ n =>
          rcases f with (f | e) | e
          · rfl
          · exact PEmpty.elim e
          · exact PEmpty.elim e
    · rcases f with (r | e) | e
      · rfl
      · exact Empty.elim e
      · exact Empty.elim e

theorem withConstantsSumEquiv_comp_map_inl (L : Language.{u₁, v₁}) (C : Type w₁) (α : Type w₂) :
    (withConstantsSumEquiv L C α).toLHom.comp (L.lhomWithConstantsMap (Sum.inl : C → C ⊕ α)) =
      (L[[C]]).lhomWithConstants α := by
  ext n f
  · cases n with
    | zero => rcases f with f | c <;> rfl
    | succ n =>
        rcases f with f | e
        · rfl
        · exact PEmpty.elim e
  · rcases f with r | e
    · rfl
    · exact Empty.elim e

theorem withConstantsSumEquiv_natural (φ : L →ᴸ L') (C : Type w₁) (α : Type w₂) :
    (withConstantsSumEquiv L' C α).toLHom.comp (φ.addConstants (C ⊕ α)) =
      ((φ.addConstants C).addConstants α).comp (withConstantsSumEquiv L C α).toLHom := by
  ext n f
  · cases n with
    | zero => rcases f with f | (c | a) <;> rfl
    | succ n =>
        rcases f with f | e
        · rfl
        · exact PEmpty.elim e
  · rcases f with r | e
    · rfl
    · exact Empty.elim e

theorem lhomWithConstantsMap_injective {α : Type w₁} {β : Type w₂} {f : α → β}
    (hf : Function.Injective f) : (L.lhomWithConstantsMap f).Injective := by
  constructor
  · intro n x y hxy
    cases n with
    | zero =>
        rcases x with x | x <;> rcases y with y | y
        · exact congrArg Sum.inl (Sum.inl.inj hxy)
        · exact absurd hxy Sum.inl_ne_inr
        · exact absurd hxy Sum.inr_ne_inl
        · exact congrArg Sum.inr (hf (Sum.inr.inj hxy))
    | succ n =>
        rcases x with x | e
        · rcases y with y | e'
          · exact congrArg Sum.inl (Sum.inl.inj hxy)
          · exact PEmpty.elim e'
        · exact PEmpty.elim e
  · intro n x y hxy
    rcases x with x | e
    · rcases y with y | e'
      · exact congrArg Sum.inl (Sum.inl.inj hxy)
      · exact Empty.elim e'
    · exact Empty.elim e

theorem addConstants_comp_lhomWithConstantsMap {α : Type w₁} {β : Type w₂}
    (φ : L →ᴸ L') (f : α → β) :
    (φ.addConstants β).comp (L.lhomWithConstantsMap f) =
      (L'.lhomWithConstantsMap f).comp (φ.addConstants α) := by
  ext n x
  · cases n with
    | zero => rcases x with x | a <;> rfl
    | succ n =>
        rcases x with x | e
        · rfl
        · exact PEmpty.elim e
  · rcases x with r | e
    · rfl
    · exact Empty.elim e

theorem lequiv_toLHom_injective (e : L ≃ᴸ L') : e.toLHom.Injective := by
  constructor
  · intro n x y hxy
    dsimp only at hxy
    have hx := congrArg (fun ψ : L →ᴸ L => ψ.onFunction x) e.left_inv
    have hy := congrArg (fun ψ : L →ᴸ L => ψ.onFunction y) e.left_inv
    simp only [LHom.comp_onFunction, LHom.id_onFunction, id_eq] at hx hy
    rw [← hx, ← hy, hxy]
  · intro n x y hxy
    dsimp only at hxy
    have hx := congrArg (fun ψ : L →ᴸ L => ψ.onRelation x) e.left_inv
    have hy := congrArg (fun ψ : L →ᴸ L => ψ.onRelation y) e.left_inv
    simp only [LHom.comp_onRelation, LHom.id_onRelation, id_eq] at hx hy
    rw [← hx, ← hy, hxy]

/-- Universal closure of a formula over its finitely many free variables, defined via
`Formula.exClosure`. -/
noncomputable def allClosure {α : Type w} [DecidableEq α] (φ : L.Formula α) : L.Sentence :=
  φ.not.exClosure.not

theorem realize_exClosure_iff {α : Type w₁} [DecidableEq α] {M : Type w₂}
    [L.Structure M] [Nonempty M] (φ : L.Formula α) :
    M ⊨ φ.exClosure ↔ ∃ v : α → M, φ.Realize v := by
  rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure]
  refine exists_congr fun v => ?_
  let _ : (constantsOn α).Structure M := constantsOn.structure v
  rw [Formula.realize_equivSentence]
  rfl

theorem realize_allClosure_iff {α : Type w₁} [DecidableEq α] {M : Type w₂}
    [L.Structure M] [Nonempty M] (φ : L.Formula α) :
    M ⊨ allClosure φ ↔ ∀ v : α → M, φ.Realize v := by
  rw [allClosure, Sentence.realize_not, realize_exClosure_iff, not_exists]
  exact forall_congr' fun v => by simp [Formula.realize_not]

/-- Instantiate all `k` bound variables of `φ : L[[C]].BoundedFormula Empty k` with constant
terms indexed by `cs : Fin k → C`. -/
def instConstants {C : Type w} {k : ℕ} (φ : L[[C]].BoundedFormula Empty k)
    (cs : Fin k → C) : L[[C]].Sentence :=
  φ.toFormula.subst (Sum.elim Empty.elim fun i => (L.con (cs i)).term)

theorem realize_instConstants {C : Type w₁} {M : Type w₂} [L[[C]].Structure M]
    {k : ℕ} (φ : L[[C]].BoundedFormula Empty k) (cs : Fin k → C) :
    M ⊨ instConstants φ cs ↔ φ.Realize Empty.elim (fun i => (L.con (cs i) : M)) := by
  rw [instConstants, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst]
  change Formula.Realize φ.toFormula _ ↔ _
  rw [BoundedFormula.realize_toFormula]
  have hL : ((fun a => (Sum.elim Empty.elim (fun i => (L.con (cs i)).term) a).realize
      (default : Empty → M)) ∘ Sum.inl) = Empty.elim := by
    funext x; exact x.elim
  have hR : ((fun a => (Sum.elim Empty.elim (fun i => (L.con (cs i)).term) a).realize
      (default : Empty → M)) ∘ Sum.inr) = fun i => (L.con (cs i) : M) := by
    funext i
    simp [Term.realize_constants]
  rw [hL, hR]

theorem onTheory_models_onSentence_of_models (φ : L →ᴸ L') {T : L.Theory} {σ : L.Sentence}
    (h : T ⊨ᵇ σ) : φ.onTheory T ⊨ᵇ φ.onSentence σ := by
  rw [Theory.models_sentence_iff]
  intro M
  let _ : L.Structure M := φ.reduct M
  have hMT : M ⊨ T := (LHom.onTheory_model φ T).1 M.is_model
  exact (LHom.realize_onSentence (M := M) φ σ).2 (h.realize_sentence M)

theorem models_of_onTheory_models_onSentence {φ : L →ᴸ L'} (hφ : φ.Injective)
    {T : L.Theory} {σ : L.Sentence} (h : φ.onTheory T ⊨ᵇ φ.onSentence σ) : T ⊨ᵇ σ := by
  rw [Theory.models_iff_not_satisfiable] at h ⊢
  intro hsat
  apply h
  have hsat' : (φ.onTheory (T ∪ {σ.not})).IsSatisfiable :=
    (Theory.isSatisfiable_onTheory_iff hφ).2 hsat
  refine hsat'.mono ?_
  intro ψ hψ
  rcases hψ with ⟨τ, hτ, rfl⟩ | hψ
  · exact ⟨τ, Or.inl hτ, rfl⟩
  · simp only [Set.mem_singleton_iff] at hψ
    subst hψ
    exact ⟨σ.not, Or.inr rfl, rfl⟩

theorem onTheory_models_iff_of_lequiv (e : L ≃ᴸ L') {T : L.Theory} {σ : L.Sentence} :
    e.toLHom.onTheory T ⊨ᵇ e.toLHom.onSentence σ ↔ T ⊨ᵇ σ :=
  ⟨models_of_onTheory_models_onSentence (lequiv_toLHom_injective e),
   onTheory_models_onSentence_of_models e.toLHom⟩

end WithConstantsHelpers

end TruthMines.Core.ModelTheory.CraigInterpolation
