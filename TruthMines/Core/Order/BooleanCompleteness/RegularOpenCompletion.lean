/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Completion
public import Mathlib.Order.Hom.BoundedLattice
public import TruthMines.Core.Order.PriestleyStoneDuality.StoneDuality

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Order.BooleanCompleteness

/-!
# Regular Open Complete Boolean Algebras and the Completion of a Boolean Algebra

This module constructs the complete Boolean algebra of regular open subsets of any topological
space and establishes the existence, canonical Stone-space representation, universal property, and
uniqueness of the completion (Dedekind–MacNeille / regular-open completion) of an arbitrary Boolean
algebra (Koppelberg, *Handbook of Boolean Algebras*, Vol. 1, Ch. 1 §1 Ex. 1.24 and §4 Thm. 4.17 &
4.21; Sikorski, *Boolean Algebras*, §35):

- `IsRegularOpen`, `RegularOpen X`: regular open subsets `interior (closure U) = U` of a
  topological space `X`, equipped with their `CompleteBooleanAlgebra` instance.
- `IsDenseMap`: order-density of a map `f : B → C` between orders with `⊥`; proved to imply
  preservation of all existing suprema and infima for injective Boolean homomorphisms
  (`IsDenseMap.isLUB_image`, `IsDenseMap.isGLB_image`).
- `BooleanCompletion B := RegularOpen (StoneSpec B)` and
  `toCompletion B : BoundedLatticeHom B (BooleanCompletion B)`: canonical dense Boolean embedding
  via Stone duality (`TruthMines.Core.Order.PriestleyStoneDuality.StoneDuality`), preserving all
  existing suprema and infima (`toCompletion_isLUB`, `toCompletion_isGLB`).
- `completionExtend`, `completionExtend_unique`: universal property of any completion for complete
  Boolean homomorphisms into a complete Boolean algebra.
- `completionIso`, `completionIso_unique`: uniqueness of the completion of a Boolean algebra up to
  unique order (and complete Boolean algebra) isomorphism fixing `B`.
- `completionEquivDedekindCut`: canonical order isomorphism between `BooleanCompletion B` and
  Mathlib's `DedekindCut B`.
-/

open Set TopologicalSpace TruthMines.Core.Order.PriestleyStoneDuality

universe u v w

/-- Convert an order isomorphism between bounded lattices into a `BoundedLatticeHom`. -/
def orderIsoToBoundedLatticeHom {α : Type u} {β : Type v}
    [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β] (e : α ≃o β) :
    BoundedLatticeHom α β where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e

section RegularOpen

variable {X : Type u} [TopologicalSpace X]

/-- A subset `U` of a topological space `X` is **regular open** if `interior (closure U) = U`. -/
def IsRegularOpen (U : Set X) : Prop :=
  interior (closure U) = U

theorem IsRegularOpen.isOpen {U : Set X} (h : IsRegularOpen U) : IsOpen U := by
  rw [← h]
  exact isOpen_interior

theorem isRegularOpen_empty : IsRegularOpen (∅ : Set X) := by
  simp [IsRegularOpen]

theorem isRegularOpen_univ : IsRegularOpen (Set.univ : Set X) := by
  simp [IsRegularOpen]

theorem isRegularOpen_interior_closure (s : Set X) : IsRegularOpen (interior (closure s)) := by
  apply Set.Subset.antisymm
  · exact interior_mono (closure_minimal interior_subset isClosed_closure)
  · exact interior_maximal subset_closure isOpen_interior

theorem isRegularOpen_of_isClosed_interior {F : Set X} (hF : IsClosed F) :
    IsRegularOpen (interior F) := by
  apply Set.Subset.antisymm
  · exact interior_mono (closure_minimal interior_subset hF)
  · exact interior_maximal subset_closure isOpen_interior

theorem isRegularOpen_of_isClopen {U : Set X} (h : IsClopen U) : IsRegularOpen U := by
  rw [IsRegularOpen, h.isClosed.closure_eq, h.isOpen.interior_eq]

theorem IsRegularOpen.inter {U V : Set X} (hU : IsRegularOpen U) (hV : IsRegularOpen V) :
    IsRegularOpen (U ∩ V) := by
  apply Set.Subset.antisymm
  · calc
      interior (closure (U ∩ V)) ⊆ interior (closure U ∩ closure V) :=
        interior_mono closure_inter_subset
      _ = interior (closure U) ∩ interior (closure V) := interior_inter
      _ = U ∩ V := by rw [hU, hV]
  · exact interior_maximal subset_closure (hU.isOpen.inter hV.isOpen)

theorem isRegularOpen_interior_sInter {S : Set (Set X)} (hS : ∀ U ∈ S, IsRegularOpen U) :
    IsRegularOpen (interior (⋂₀ S)) := by
  apply Set.Subset.antisymm
  · apply interior_maximal _ isOpen_interior
    intro x hx U hUS
    have hsub : interior (⋂₀ S) ⊆ U := interior_subset.trans (Set.sInter_subset_of_mem hUS)
    have hx' : x ∈ interior (closure U) := interior_mono (closure_mono hsub) hx
    rwa [hS U hUS] at hx'
  · exact interior_maximal subset_closure isOpen_interior

/-- The complete Boolean algebra of regular open subsets of a topological space `X`
(Koppelberg, *Handbook of Boolean Algebras*, Vol. 1, Ch. 1 §1, Ex. 1.24). -/
structure RegularOpen (X : Type u) [TopologicalSpace X] where
  /-- The underlying set of a regular open subset. -/
  carrier : Set X
  /-- Regularity witness: `interior (closure carrier) = carrier`. -/
  isRegularOpen' : IsRegularOpen carrier

namespace RegularOpen

instance : SetLike (RegularOpen X) X where
  coe := RegularOpen.carrier
  coe_injective U V h := by
    cases U
    cases V
    congr

@[ext]
theorem ext {U V : RegularOpen X} (h : (U : Set X) = V) : U = V :=
  SetLike.coe_injective h

theorem isRegularOpen (U : RegularOpen X) : IsRegularOpen (U : Set X) :=
  U.isRegularOpen'

theorem isOpen (U : RegularOpen X) : IsOpen (U : Set X) :=
  U.isRegularOpen.isOpen

/-- Regularization `s ↦ interior (closure s)` taking any subset of `X` to a regular open set. -/
def reg (s : Set X) : RegularOpen X :=
  ⟨interior (closure s), isRegularOpen_interior_closure s⟩

@[simp]
theorem coe_reg (s : Set X) : (reg s : Set X) = interior (closure s) :=
  rfl

theorem subset_reg_of_isOpen {s : Set X} (hs : IsOpen s) : s ⊆ (reg s : Set X) :=
  interior_maximal subset_closure hs

theorem reg_subset_of_subset {s : Set X} {V : RegularOpen X} (h : s ⊆ V) :
    (reg s : Set X) ⊆ V := by
  calc
    interior (closure s) ⊆ interior (closure (V : Set X)) := interior_mono (closure_mono h)
    _ = V := V.isRegularOpen

instance : CompleteLattice (RegularOpen X) where
  le U V := (U : Set X) ⊆ V
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  sup U V := reg ((U : Set X) ∪ V)
  le_sup_left U V :=
    Set.subset_union_left.trans (subset_reg_of_isOpen (U.isOpen.union V.isOpen))
  le_sup_right U V :=
    Set.subset_union_right.trans (subset_reg_of_isOpen (U.isOpen.union V.isOpen))
  sup_le _ _ _ hUW hVW := reg_subset_of_subset (Set.union_subset hUW hVW)
  inf U V := ⟨(U : Set X) ∩ V, U.isRegularOpen.inter V.isRegularOpen⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hWU hWV := Set.subset_inter hWU hWV
  top := ⟨Set.univ, isRegularOpen_univ⟩
  le_top _ := Set.subset_univ _
  bot := ⟨∅, isRegularOpen_empty⟩
  bot_le _ := Set.empty_subset _
  sSup S := reg (⋃ U ∈ S, (U : Set X))
  isLUB_sSup S :=
    ⟨fun U hU =>
        (Set.subset_biUnion_of_mem hU).trans
          (subset_reg_of_isOpen (isOpen_biUnion fun V _ => V.isOpen)),
      fun _ hW => reg_subset_of_subset (Set.iUnion₂_subset hW)⟩
  sInf S :=
    ⟨interior (⋂₀ ((fun U : RegularOpen X => (U : Set X)) '' S)),
      isRegularOpen_interior_sInter (by rintro _ ⟨U, _, rfl⟩; exact U.isRegularOpen)⟩
  isGLB_sInf S :=
    ⟨fun U hU x hx => (interior_subset hx) _ ⟨U, hU, rfl⟩,
      fun W hW => by
        apply interior_maximal _ W.isOpen
        rintro x hx _ ⟨U, hU, rfl⟩
        exact hW hU hx⟩

@[simp]
theorem coe_le_coe {U V : RegularOpen X} : (U : Set X) ⊆ V ↔ U ≤ V :=
  Iff.rfl

@[simp]
theorem coe_bot : ((⊥ : RegularOpen X) : Set X) = ∅ :=
  rfl

@[simp]
theorem coe_top : ((⊤ : RegularOpen X) : Set X) = Set.univ :=
  rfl

@[simp]
theorem coe_inf (U V : RegularOpen X) : ((U ⊓ V : RegularOpen X) : Set X) = (U : Set X) ∩ V :=
  rfl

@[simp]
theorem coe_sup (U V : RegularOpen X) :
    ((U ⊔ V : RegularOpen X) : Set X) = interior (closure ((U : Set X) ∪ V)) :=
  rfl

@[simp]
theorem coe_sSup (S : Set (RegularOpen X)) :
    ((sSup S : RegularOpen X) : Set X) = interior (closure (⋃ U ∈ S, (U : Set X))) :=
  rfl

@[simp]
theorem coe_sInf (S : Set (RegularOpen X)) :
    ((sInf S : RegularOpen X) : Set X) = interior (⋂ U ∈ S, (U : Set X)) := by
  change interior (⋂₀ ((fun U : RegularOpen X => (U : Set X)) '' S)) = _
  rw [Set.sInter_image]

instance : Compl (RegularOpen X) where
  compl U := ⟨interior (U : Set X)ᶜ, isRegularOpen_of_isClosed_interior U.isOpen.isClosed_compl⟩

@[simp]
theorem coe_compl (U : RegularOpen X) :
    ((Uᶜ : RegularOpen X) : Set X) = interior (U : Set X)ᶜ :=
  rfl

private theorem compl_compl_eq (U : RegularOpen X) : Uᶜᶜ = U := by
  apply ext
  change interior (interior (U : Set X)ᶜ)ᶜ = (U : Set X)
  rw [interior_compl (s := (U : Set X)), compl_compl]
  exact U.isRegularOpen

private theorem inf_eq_bot_iff_le_compl (U V : RegularOpen X) : U ⊓ V = ⊥ ↔ V ≤ Uᶜ := by
  constructor
  · intro h
    have hdisj : (U : Set X) ∩ V = ∅ := congrArg SetLike.coe h
    have hsub : (V : Set X) ⊆ (U : Set X)ᶜ := by
      intro x hxV hxU
      have : x ∈ (∅ : Set X) := hdisj ▸ ⟨hxU, hxV⟩
      exact this
    exact interior_maximal hsub V.isOpen
  · intro h
    apply ext
    ext x
    simp only [coe_inf, coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxU hxV
    exact interior_subset (h hxV) hxU

private theorem le_iff_inf_compl_eq_bot (U V : RegularOpen X) : U ≤ V ↔ U ⊓ Vᶜ = ⊥ := by
  rw [inf_comm, inf_eq_bot_iff_le_compl, compl_compl_eq]

private theorem inf_sup_distrib_le (U V W : RegularOpen X) :
    U ⊓ (V ⊔ W) ≤ (U ⊓ V) ⊔ (U ⊓ W) := by
  have hadj : ∀ A B C : RegularOpen X, A ⊓ B ≤ C ↔ B ≤ (A ⊓ Cᶜ)ᶜ := by
    intro A B C
    rw [le_iff_inf_compl_eq_bot]
    have hassoc : A ⊓ B ⊓ Cᶜ = (A ⊓ Cᶜ) ⊓ B := by
      rw [inf_assoc, inf_comm B Cᶜ, ← inf_assoc]
    rw [hassoc, inf_eq_bot_iff_le_compl]
  rw [hadj]
  apply sup_le
  · rw [← hadj]
    exact le_sup_left
  · rw [← hadj]
    exact le_sup_right

instance : CompleteBooleanAlgebra (RegularOpen X) where
  __ := (inferInstance : CompleteLattice (RegularOpen X))
  compl := Compl.compl
  sdiff U V := U ⊓ Vᶜ
  himp U V := V ⊔ Uᶜ
  le_sup_inf U V W := by
    have h1 : (U ⊔ V) ⊓ (U ⊔ W) ≤ ((U ⊔ V) ⊓ U) ⊔ ((U ⊔ V) ⊓ W) :=
      inf_sup_distrib_le (U ⊔ V) U W
    have h2 : (U ⊔ V) ⊓ U = U := inf_eq_right.mpr le_sup_left
    have h3 : (U ⊔ V) ⊓ W ≤ (W ⊓ U) ⊔ (W ⊓ V) := by
      rw [inf_comm]
      exact inf_sup_distrib_le W U V
    calc
      (U ⊔ V) ⊓ (U ⊔ W) ≤ ((U ⊔ V) ⊓ U) ⊔ ((U ⊔ V) ⊓ W) := h1
      _ ≤ U ⊔ ((W ⊓ U) ⊔ (W ⊓ V)) := by
        rw [h2]
        exact sup_le_sup_left h3 U
      _ ≤ U ⊔ (V ⊓ W) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact inf_le_right.trans le_sup_left
        · rw [inf_comm]
          exact le_sup_right
  inf_compl_le_bot U := by
    rw [(inf_eq_bot_iff_le_compl U Uᶜ).mpr le_rfl]
  top_le_sup_compl U := by
    rw [le_iff_inf_compl_eq_bot, top_inf_eq]
    have hle : (U ⊔ Uᶜ)ᶜ ≤ Uᶜ := by
      rw [← inf_eq_bot_iff_le_compl]
      have hsub : U ⊓ (U ⊔ Uᶜ)ᶜ ≤ (U ⊔ Uᶜ) ⊓ (U ⊔ Uᶜ)ᶜ := inf_le_inf_right _ le_sup_left
      exact le_bot_iff.mp (hsub.trans (by rw [(inf_eq_bot_iff_le_compl _ _).mpr le_rfl]))
    have hle2 : (U ⊔ Uᶜ)ᶜ ≤ Uᶜᶜ := by
      rw [← inf_eq_bot_iff_le_compl]
      have hsub : Uᶜ ⊓ (U ⊔ Uᶜ)ᶜ ≤ (U ⊔ Uᶜ) ⊓ (U ⊔ Uᶜ)ᶜ := inf_le_inf_right _ le_sup_right
      exact le_bot_iff.mp (hsub.trans (by rw [(inf_eq_bot_iff_le_compl _ _).mpr le_rfl]))
    have hboth : (U ⊔ Uᶜ)ᶜ ≤ U ⊓ Uᶜ := by
      rw [compl_compl_eq] at hle2
      exact le_inf hle2 hle
    exact le_bot_iff.mp (hboth.trans (by rw [(inf_eq_bot_iff_le_compl U Uᶜ).mpr le_rfl]))
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

end RegularOpen

/-- Canonical Boolean embedding of `Clopens X` into `RegularOpen X`. -/
def clopensToRegularOpen (X : Type u) [TopologicalSpace X] :
    BoundedLatticeHom (Clopens X) (RegularOpen X) where
  toFun U := ⟨U, isRegularOpen_of_isClopen U.isClopen⟩
  map_sup' U V := by
    apply RegularOpen.ext
    change ((U : Set X) ∪ V) = interior (closure ((U : Set X) ∪ V))
    exact (isRegularOpen_of_isClopen (U.isClopen.union V.isClopen)).symm
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp]
theorem coe_clopensToRegularOpen (U : Clopens X) :
    ((clopensToRegularOpen X U : RegularOpen X) : Set X) = U :=
  rfl

theorem clopensToRegularOpen_le_iff {U V : Clopens X} :
    clopensToRegularOpen X U ≤ clopensToRegularOpen X V ↔ U ≤ V :=
  Iff.rfl

theorem clopensToRegularOpen_injective : Function.Injective (clopensToRegularOpen X) := by
  intro U V h
  apply SetLike.coe_injective
  exact congrArg (fun W : RegularOpen X => (W : Set X)) h

end RegularOpen

section DenseEmbeddings

/-- A map `f : B → C` between orders with `⊥` is **order-dense** (dense in the Boolean algebra
sense) if every nonzero element of `C` dominates a nonzero element `f b` of the image
(Koppelberg, *Handbook of Boolean Algebras*, Vol. 1, Ch. 1 §1, Def. 1.33). -/
def IsDenseMap {B : Type u} {C : Type v} [PartialOrder B] [Bot B] [PartialOrder C] [Bot C]
    (f : B → C) : Prop :=
  ∀ c : C, c ≠ ⊥ → ∃ b : B, f b ≠ ⊥ ∧ f b ≤ c

/-- An injective Boolean homomorphism is order-reflecting (`f a ≤ f b ↔ a ≤ b`). -/
theorem BoundedLatticeHom.le_iff_of_injective {B : Type u} {C : Type v}
    [BooleanAlgebra B] [BooleanAlgebra C] {f : BoundedLatticeHom B C}
    (hf : Function.Injective f) {a b : B} :
    f a ≤ f b ↔ a ≤ b := by
  constructor
  · intro h
    have hinf : f (a ⊓ b) = f a := by
      rw [map_inf, inf_eq_left.mpr h]
    exact inf_eq_left.mp (hf hinf)
  · intro h
    exact OrderHomClass.mono f h

/-- A dense Boolean embedding preserves all existing suprema (`IsLUB`)
(Koppelberg, *Handbook of Boolean Algebras*, Vol. 1, Ch. 1 §1, Prop. 1.35). -/
theorem IsDenseMap.isLUB_image {B : Type u} {C : Type v}
    [BooleanAlgebra B] [BooleanAlgebra C]
    {f : BoundedLatticeHom B C} (hf : Function.Injective f) (hd : IsDenseMap f)
    {s : Set B} {a : B} (h : IsLUB s a) :
    IsLUB (f '' s) (f a) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact OrderHomClass.mono f (h.1 hx)
  · intro c hc
    rw [← sdiff_eq_bot_iff]
    by_contra hne
    obtain ⟨b, hfbne, hble⟩ := hd (f a \ c) hne
    have hbfa : f b ≤ f a := hble.trans sdiff_le
    have hba : b ≤ a := (BoundedLatticeHom.le_iff_of_injective hf).mp hbfa
    have hbc : f b ⊓ c = ⊥ := by
      rw [← le_bot_iff]
      have h1 : f b ≤ cᶜ := hble.trans (by rw [_root_.sdiff_eq]; exact inf_le_right)
      exact (inf_le_inf_right c h1).trans (by rw [inf_comm, inf_compl_eq_bot])
    have hub : a \ b ∈ upperBounds s := by
      intro x hx
      have hxle : x ≤ a := h.1 hx
      have hfxle : f x ≤ c := hc ⟨x, hx, rfl⟩
      have hinfbot : f (x ⊓ b) = ⊥ := by
        rw [map_inf, ← le_bot_iff]
        calc
          f x ⊓ f b ≤ c ⊓ f b := inf_le_inf_right _ hfxle
          _ = ⊥ := by rw [inf_comm, hbc]
      have hxb : x ⊓ b = ⊥ := hf (by rw [hinfbot, map_bot])
      rw [_root_.sdiff_eq]
      exact le_inf hxle (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hxb))
    have hab : a ≤ a \ b := h.2 hub
    have hb_le_compl : b ≤ bᶜ := by
      calc
        b ≤ a := hba
        _ ≤ a \ b := hab
        _ ≤ bᶜ := by rw [_root_.sdiff_eq]; exact inf_le_right
    have hb : b = ⊥ := le_bot_iff.mp ((le_inf le_rfl hb_le_compl).trans inf_compl_eq_bot.le)
    exact hfbne (by rw [hb, map_bot])

/-- A dense Boolean embedding preserves all existing infima (`IsGLB`). -/
theorem IsDenseMap.isGLB_image {B : Type u} {C : Type v}
    [BooleanAlgebra B] [BooleanAlgebra C]
    {f : BoundedLatticeHom B C} (hf : Function.Injective f) (hd : IsDenseMap f)
    {s : Set B} {a : B} (h : IsGLB s a) :
    IsGLB (f '' s) (f a) := by
  have hcompl : IsLUB (Compl.compl '' s) aᶜ := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact compl_le_compl (h.1 hx)
    · intro u hu
      rw [compl_le_iff_compl_le]
      apply h.2
      intro x hx
      rw [← compl_le_compl_iff_le, compl_compl]
      exact hu ⟨x, hx, rfl⟩
  have hlub : IsLUB (f '' (Compl.compl '' s)) (f aᶜ) := hd.isLUB_image hf hcompl
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact OrderHomClass.mono f (h.1 hx)
  · intro c hc
    rw [← compl_le_compl_iff_le, ← map_compl']
    apply hlub.2
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [map_compl']
    exact compl_le_compl (hc ⟨x, hx, rfl⟩)

/-- Every element `x` of a complete Boolean algebra `C` containing a dense image `f '' B` is the
supremum of `{ f b | f b ≤ x }`. -/
theorem eq_sSup_of_isDenseMap {B : Type u} {C : Type v}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    {f : BoundedLatticeHom B C} (hd : IsDenseMap f) (x : C) :
    x = sSup { c : C | ∃ b : B, f b ≤ x ∧ c = f b } := by
  apply le_antisymm
  · rw [← sdiff_eq_bot_iff]
    by_contra hne
    obtain ⟨b, hfbne, hble⟩ := hd (x \ sSup { c : C | ∃ b : B, f b ≤ x ∧ c = f b }) hne
    have hbx : f b ≤ x := hble.trans sdiff_le
    have hbs : f b ≤ sSup { c : C | ∃ b : B, f b ≤ x ∧ c = f b } :=
      le_sSup ⟨b, hbx, rfl⟩
    have h1 : f b ≤ (sSup { c : C | ∃ b : B, f b ≤ x ∧ c = f b })ᶜ :=
      hble.trans (by rw [_root_.sdiff_eq]; exact inf_le_right)
    exact hfbne (le_bot_iff.mp ((le_inf hbs h1).trans inf_compl_eq_bot.le))
  · exact sSup_le (by rintro _ ⟨b, hbx, rfl⟩; exact hbx)

end DenseEmbeddings

section StoneBasis

/-- The clopen sets `stoneRepIso B b` form a basis for the topology of `StoneSpec B`: every open
neighborhood of a point `p ∈ StoneSpec B` contains `stoneRepIso B b` for some `b : B` with
`p ∈ stoneRepIso B b`. -/
theorem exists_mem_stoneRepIso_subset_of_isOpen {B : Type u} [BooleanAlgebra B]
    {U : Set (StoneSpec B)} (hU : IsOpen U) {p : StoneSpec B} (hp : p ∈ U) :
    ∃ b : B, p ∈ stoneRepIso B b ∧ (stoneRepIso B b : Set (StoneSpec B)) ⊆ U := by
  rw [PriestleySpec.isInducing_toFun.isOpen_iff] at hU
  obtain ⟨W, hWopen, hWpre⟩ := hU
  have hpW : PriestleySpec.toFun p ∈ W := by
    change p ∈ PriestleySpec.toFun ⁻¹' W
    rwa [hWpre]
  rw [isOpen_pi_iff] at hWopen
  obtain ⟨I, t, ht, hsub⟩ := hWopen (PriestleySpec.toFun p) hpW
  classical
  let g : B → B := fun a => if p.toHom a = true then a else aᶜ
  have hmem_inf : ∀ (J : Finset B) (q : StoneSpec B),
      q.toHom (J.inf g) = true ↔ ∀ a ∈ J, q.toHom (g a) = true := by
    intro J q
    induction J using Finset.induction_on with
    | empty =>
      simp
    | @insert a s _ ih =>
      simp only [Finset.inf_insert, map_inf, Finset.mem_insert, forall_eq_or_imp]
      constructor
      · intro h
        have h1 : q.toHom (g a) = true ∧ q.toHom (s.inf g) = true := by
          cases ha : q.toHom (g a) <;> cases hs : q.toHom (s.inf g) <;> simp_all
        exact ⟨h1.1, ih.mp h1.2⟩
      · rintro ⟨ha, hs⟩
        rw [ha, ih.mpr hs]
        rfl
  let b : B := I.inf g
  refine ⟨b, ?_, ?_⟩
  · rw [mem_stoneRepIso, hmem_inf I p]
    intro a _
    dsimp only [g]
    split_ifs with hpa
    · exact hpa
    · rw [map_compl']
      cases hq : p.toHom a
      · rfl
      · exact absurd hq hpa
  · intro q hqb
    rw [← hWpre]
    apply hsub
    intro a haI
    have hqga : q.toHom (g a) = true := (hmem_inf I q).mp hqb a haI
    have hqa : q.toHom a = p.toHom a := by
      dsimp only [g] at hqga
      split_ifs at hqga with hpa
      · rw [hqga, hpa]
      · rw [map_compl'] at hqga
        cases hp' : p.toHom a
        · cases hq' : q.toHom a
          · rfl
          · rw [hq'] at hqga
            exact absurd hqga (by decide)
        · exact absurd hp' hpa
    change q.toHom a ∈ t a
    rw [hqa]
    exact (ht a haI).2

end StoneBasis

section BooleanCompletion

variable (B : Type u) [BooleanAlgebra B]

/-- The **regular-open completion** (Dedekind–MacNeille completion) of a Boolean algebra `B`,
realized as the complete Boolean algebra `RegularOpen (StoneSpec B)` of regular open subsets of
the Stone space of `B` (Koppelberg, *Handbook of Boolean Algebras*, Vol. 1, Ch. 1 §4, Thm. 4.17;
Sikorski, *Boolean Algebras*, §35). -/
abbrev BooleanCompletion := RegularOpen (StoneSpec B)

/-- The canonical Boolean homomorphism `B → BooleanCompletion B` embedding `B` into the regular
open subsets of its Stone space `StoneSpec B`. -/
noncomputable def toCompletion : BoundedLatticeHom B (BooleanCompletion B) :=
  (clopensToRegularOpen (StoneSpec B)).comp (orderIsoToBoundedLatticeHom (stoneRepIso B))

theorem toCompletion_apply (a : B) :
    toCompletion B a = clopensToRegularOpen (StoneSpec B) (stoneRepIso B a) :=
  rfl

@[simp]
theorem mem_toCompletion (a : B) (p : StoneSpec B) :
    p ∈ toCompletion B a ↔ p.toHom a = true :=
  Iff.rfl

theorem toCompletion_le_iff {a b : B} :
    toCompletion B a ≤ toCompletion B b ↔ a ≤ b := by
  change stoneRepIso B a ≤ stoneRepIso B b ↔ a ≤ b
  exact (stoneRepIso B).le_iff_le

theorem toCompletion_injective : Function.Injective (toCompletion B) :=
  clopensToRegularOpen_injective.comp (stoneRepIso B).injective

/-- Bundled order embedding `B ↪o BooleanCompletion B`. -/
noncomputable def toCompletionOrderEmbedding : B ↪o BooleanCompletion B where
  toFun := toCompletion B
  inj' := toCompletion_injective B
  map_rel_iff' := toCompletion_le_iff B

/-- The canonical embedding `toCompletion B : B → BooleanCompletion B` is order-dense in
`BooleanCompletion B`. -/
theorem toCompletion_isDenseMap : IsDenseMap (toCompletion B) := by
  intro u hu
  have hne : (u : Set (StoneSpec B)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hu (RegularOpen.ext hemp)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, hxb, hbu⟩ := exists_mem_stoneRepIso_subset_of_isOpen u.isOpen hx
  refine ⟨b, ?_, hbu⟩
  intro hbot
  have h0 : ((toCompletion B b : RegularOpen (StoneSpec B)) : Set (StoneSpec B)) = ∅ :=
    congrArg SetLike.coe hbot
  have hx' : x ∈ (∅ : Set (StoneSpec B)) := h0 ▸ hxb
  exact hx'

/-- `toCompletion B` preserves all existing suprema in `B`. -/
theorem toCompletion_isLUB {s : Set B} {a : B} (h : IsLUB s a) :
    IsLUB (toCompletion B '' s) (toCompletion B a) :=
  (toCompletion_isDenseMap B).isLUB_image (toCompletion_injective B) h

/-- `toCompletion B` preserves all existing infima in `B`. -/
theorem toCompletion_isGLB {s : Set B} {a : B} (h : IsGLB s a) :
    IsGLB (toCompletion B '' s) (toCompletion B a) :=
  (toCompletion_isDenseMap B).isGLB_image (toCompletion_injective B) h

/-- Every element `u` of `BooleanCompletion B` is the supremum of the images of elements `b : B`
below `u`. -/
theorem eq_sSup_toCompletion_le (u : BooleanCompletion B) :
    u = sSup { c : BooleanCompletion B | ∃ b : B, toCompletion B b ≤ u ∧ c = toCompletion B b } :=
  eq_sSup_of_isDenseMap (toCompletion_isDenseMap B) u

end BooleanCompletion

section UniversalPropertyAndUniqueness

/-- A Boolean homomorphism `f : B → D` is **complete** (preserves all existing suprema) if
`IsLUB s a → IsLUB (f '' s) (f a)` for every `s : Set B` and `a : B`. -/
def IsCompleteHom {B : Type u} {D : Type v} [BooleanAlgebra B] [BooleanAlgebra D]
    (f : BoundedLatticeHom B D) : Prop :=
  ∀ (s : Set B) (a : B), IsLUB s a → IsLUB (f '' s) (f a)

/-- Extension map `x ↦ sSup { f b | e b ≤ x }` from a completion `(C, e)` of `B` into a complete
Boolean algebra `D`. -/
noncomputable def completionExtendFun {B : Type u} {C : Type v} {D : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    (e : BoundedLatticeHom B C) (f : BoundedLatticeHom B D) (x : C) : D :=
  sSup { d : D | ∃ b : B, e b ≤ x ∧ d = f b }

theorem completionExtendFun_apply_embed {B : Type u} {C : Type v} {D : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {e : BoundedLatticeHom B C} (he : Function.Injective e) (f : BoundedLatticeHom B D) (b : B) :
    completionExtendFun e f (e b) = f b := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a, ha, rfl⟩
    exact OrderHomClass.mono f ((BoundedLatticeHom.le_iff_of_injective he).mp ha)
  · exact le_sSup ⟨b, le_rfl, rfl⟩

theorem completionExtendFun_map_sSup {B : Type u} {C : Type v} {D : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {e : BoundedLatticeHom B C} (he : Function.Injective e) (hd : IsDenseMap e)
    {f : BoundedLatticeHom B D} (hf : IsCompleteHom f) (S : Set C) :
    completionExtendFun e f (sSup S) = sSup (completionExtendFun e f '' S) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a, haS, rfl⟩
    let T : Set B := { y : B | ∃ b : B, (∃ x ∈ S, e b ≤ x) ∧ y = a ⊓ b }
    have hTa : IsLUB T a := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨b, _, rfl⟩
        exact inf_le_left
      · intro u hu
        rw [← sdiff_eq_bot_iff]
        by_contra hne
        have hene : e (a \ u) ≠ ⊥ := fun h0 => hne (he (by rw [h0, map_bot]))
        have hleS : e (a \ u) ≤ sSup S := (OrderHomClass.mono e sdiff_le).trans haS
        have hinfS : e (a \ u) ⊓ sSup S ≠ ⊥ := by
          rwa [inf_eq_left.mpr hleS]
        rw [inf_sSup_eq] at hinfS
        have hex : ∃ x ∈ S, e (a \ u) ⊓ x ≠ ⊥ := by
          by_contra hall
          push Not at hall
          apply hinfS
          rw [← le_bot_iff]
          exact iSup₂_le fun x hx => le_of_eq (hall x hx)
        obtain ⟨x, hxS, hne_x⟩ := hex
        obtain ⟨b, hfbne, hble⟩ := hd (e (a \ u) ⊓ x) hne_x
        have hbx : e b ≤ x := hble.trans inf_le_right
        have hbau : b ≤ a \ u :=
          (BoundedLatticeHom.le_iff_of_injective he).mp (hble.trans inf_le_left)
        have hba : b ≤ a := hbau.trans sdiff_le
        have hbu : b ≤ u := by
          have hmem : a ⊓ b ∈ T := ⟨b, ⟨x, hxS, hbx⟩, rfl⟩
          have : a ⊓ b ≤ u := hu hmem
          rwa [inf_eq_right.mpr hba] at this
        have hbuc : b ≤ uᶜ := hbau.trans (by rw [_root_.sdiff_eq]; exact inf_le_right)
        have hb0 : b = ⊥ := le_bot_iff.mp ((le_inf hbu hbuc).trans inf_compl_eq_bot.le)
        exact hfbne (by rw [hb0, map_bot])
    have hfTa : IsLUB (f '' T) (f a) := hf T a hTa
    apply hfTa.2
    rintro _ ⟨_, ⟨b, ⟨x, hxS, hbx⟩, rfl⟩, rfl⟩
    calc
      f (a ⊓ b) ≤ f b := OrderHomClass.mono f inf_le_right
      _ ≤ completionExtendFun e f x := le_sSup ⟨b, hbx, rfl⟩
      _ ≤ sSup (completionExtendFun e f '' S) := le_sSup ⟨x, hxS, rfl⟩
  · apply sSup_le
    rintro _ ⟨x, hxS, rfl⟩
    apply sSup_le
    rintro _ ⟨b, hbx, rfl⟩
    exact le_sSup ⟨b, hbx.trans (le_sSup hxS), rfl⟩

/-- **Universal Property of the Completion** (Koppelberg, *Handbook of Boolean Algebras*, Vol. 1,
Ch. 1 §4, Thm. 4.17 & 4.21; Sikorski, *Boolean Algebras*, §35): every complete Boolean homomorphism
`f : B → D` into a complete Boolean algebra `D` extends uniquely along any dense embedding
`e : B → C` into a complete Boolean algebra `C` to a complete Boolean homomorphism `F : C → D`. -/
noncomputable def completionExtend {B : Type u} {C : Type v} {D : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {e : BoundedLatticeHom B C} (he : Function.Injective e) (hd : IsDenseMap e)
    {f : BoundedLatticeHom B D} (hf : IsCompleteHom f) :
    BoundedLatticeHom C D where
  toFun := completionExtendFun e f
  map_sup' x y := by
    have hs := completionExtendFun_map_sSup he hd hf ({x, y} : Set C)
    simpa [sSup_pair] using hs
  map_inf' x y := by
    have htop : completionExtendFun e f ⊤ = ⊤ := by
      rw [← map_top e, completionExtendFun_apply_embed he f, map_top]
    have hcompl : ∀ z : C, completionExtendFun e f zᶜ = (completionExtendFun e f z)ᶜ := by
      intro z
      symm
      apply IsCompl.compl_eq
      constructor
      · rw [disjoint_iff]
        rw [completionExtendFun, completionExtendFun, sSup_inf_sSup, ← le_bot_iff]
        refine iSup₂_le fun ⟨d₁, d₂⟩ hp => ?_
        rcases hp with ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
        have hab : e (a ⊓ b) = ⊥ := by
          rw [map_inf, ← le_bot_iff]
          exact (inf_le_inf ha hb).trans inf_compl_eq_bot.le
        have hab' : a ⊓ b = ⊥ := he (by rw [hab, map_bot])
        rw [← map_inf, hab', map_bot]
      · rw [codisjoint_iff]
        have hsup := completionExtendFun_map_sSup he hd hf ({z, zᶜ} : Set C)
        simp only [sSup_pair, Set.image_pair, sup_compl_eq_top] at hsup
        rw [← hsup, htop]
    apply compl_injective
    rw [← hcompl, compl_inf]
    have hsup := completionExtendFun_map_sSup he hd hf ({xᶜ, yᶜ} : Set C)
    simp only [sSup_pair, Set.image_pair] at hsup
    rw [hsup, hcompl, hcompl, ← compl_inf]
  map_top' := by
    rw [← map_top e, completionExtendFun_apply_embed he f, map_top]
  map_bot' := by
    have hs := completionExtendFun_map_sSup he hd hf (∅ : Set C)
    simpa using hs

theorem completionExtend_apply_embed {B : Type u} {C : Type v} {D : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {e : BoundedLatticeHom B C} (he : Function.Injective e) (hd : IsDenseMap e)
    {f : BoundedLatticeHom B D} (hf : IsCompleteHom f) (b : B) :
    completionExtend he hd hf (e b) = f b :=
  completionExtendFun_apply_embed he f b

theorem completionExtend_map_sSup {B : Type u} {C : Type v} {D : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {e : BoundedLatticeHom B C} (he : Function.Injective e) (hd : IsDenseMap e)
    {f : BoundedLatticeHom B D} (hf : IsCompleteHom f) (S : Set C) :
    completionExtend he hd hf (sSup S) = sSup (completionExtend he hd hf '' S) :=
  completionExtendFun_map_sSup he hd hf S

theorem completionExtend_unique {B : Type u} {C : Type v} {D : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    {e : BoundedLatticeHom B C} (he : Function.Injective e) (hd : IsDenseMap e)
    {f : BoundedLatticeHom B D} (hf : IsCompleteHom f)
    {G : BoundedLatticeHom C D}
    (hG_sSup : ∀ S : Set C, G (sSup S) = sSup (G '' S))
    (hG_eq : ∀ b : B, G (e b) = f b) :
    G = completionExtend he hd hf := by
  ext x
  conv_lhs => rw [eq_sSup_of_isDenseMap hd x]
  rw [hG_sSup]
  change sSup (G '' { c : C | ∃ b : B, e b ≤ x ∧ c = e b }) =
    sSup { d : D | ∃ b : B, e b ≤ x ∧ d = f b }
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, hG_eq b⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨e b, ⟨b, hb, rfl⟩, hG_eq b⟩

/-- **Uniqueness of the Completion of a Boolean Algebra** (Koppelberg, *Handbook of Boolean
Algebras*, Vol. 1, Ch. 1 §4, Thm. 4.17; Sikorski, *Boolean Algebras*, §35): any two completions
`(C₁, e₁)` and `(C₂, e₂)` of a Boolean algebra `B` are canonically order-isomorphic (hence
isomorphic as complete Boolean algebras) via an isomorphism fixing `B`. -/
noncomputable def completionIso {B : Type u} {C₁ : Type v} {C₂ : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C₁] [CompleteBooleanAlgebra C₂]
    {e₁ : BoundedLatticeHom B C₁} (he₁ : Function.Injective e₁) (hd₁ : IsDenseMap e₁)
    {e₂ : BoundedLatticeHom B C₂} (he₂ : Function.Injective e₂) (hd₂ : IsDenseMap e₂) :
    C₁ ≃o C₂ := by
  have hcomplete₁ : IsCompleteHom e₁ := fun _ _ h => hd₁.isLUB_image he₁ h
  have hcomplete₂ : IsCompleteHom e₂ := fun _ _ h => hd₂.isLUB_image he₂ h
  let φ : BoundedLatticeHom C₁ C₂ := completionExtend he₁ hd₁ hcomplete₂
  let ψ : BoundedLatticeHom C₂ C₁ := completionExtend he₂ hd₂ hcomplete₁
  have hψφ : ψ.comp φ = BoundedLatticeHom.id C₁ := by
    have hcomp_sSup : ∀ S : Set C₁, (ψ.comp φ) (sSup S) = sSup ((ψ.comp φ) '' S) := by
      intro S
      change ψ (φ (sSup S)) = _
      rw [completionExtend_map_sSup he₁ hd₁ hcomplete₂ S,
        completionExtend_map_sSup he₂ hd₂ hcomplete₁ (φ '' S), ← Set.image_comp]
      rfl
    have hid_sSup : ∀ S : Set C₁, BoundedLatticeHom.id C₁ (sSup S) =
        sSup (BoundedLatticeHom.id C₁ '' S) := by
      intro S
      simp
    have h1 := completionExtend_unique he₁ hd₁ hcomplete₁ hcomp_sSup (fun b => by
      change ψ (φ (e₁ b)) = e₁ b
      rw [completionExtend_apply_embed he₁ hd₁ hcomplete₂,
        completionExtend_apply_embed he₂ hd₂ hcomplete₁])
    have h2 := completionExtend_unique he₁ hd₁ hcomplete₁ hid_sSup (fun _ => rfl)
    exact h1.trans h2.symm
  have hφψ : φ.comp ψ = BoundedLatticeHom.id C₂ := by
    have hcomp_sSup : ∀ S : Set C₂, (φ.comp ψ) (sSup S) = sSup ((φ.comp ψ) '' S) := by
      intro S
      change φ (ψ (sSup S)) = _
      rw [completionExtend_map_sSup he₂ hd₂ hcomplete₁ S,
        completionExtend_map_sSup he₁ hd₁ hcomplete₂ (ψ '' S), ← Set.image_comp]
      rfl
    have hid_sSup : ∀ S : Set C₂, BoundedLatticeHom.id C₂ (sSup S) =
        sSup (BoundedLatticeHom.id C₂ '' S) := by
      intro S
      simp
    have h1 := completionExtend_unique he₂ hd₂ hcomplete₂ hcomp_sSup (fun b => by
      change φ (ψ (e₂ b)) = e₂ b
      rw [completionExtend_apply_embed he₂ hd₂ hcomplete₁,
        completionExtend_apply_embed he₁ hd₁ hcomplete₂])
    have h2 := completionExtend_unique he₂ hd₂ hcomplete₂ hid_sSup (fun _ => rfl)
    exact h1.trans h2.symm
  exact
    { toFun := φ
      invFun := ψ
      left_inv := fun x => congrFun (congrArg DFunLike.coe hψφ) x
      right_inv := fun y => congrFun (congrArg DFunLike.coe hφψ) y
      map_rel_iff' := fun {x y} => by
        constructor
        · intro h
          change φ x ≤ φ y at h
          have h1 := OrderHomClass.mono ψ h
          have hx : ψ (φ x) = x := congrFun (congrArg DFunLike.coe hψφ) x
          have hy : ψ (φ y) = y := congrFun (congrArg DFunLike.coe hψφ) y
          rwa [hx, hy] at h1
        · intro h
          exact OrderHomClass.mono φ h }

theorem completionIso_apply_embed {B : Type u} {C₁ : Type v} {C₂ : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C₁] [CompleteBooleanAlgebra C₂]
    {e₁ : BoundedLatticeHom B C₁} (he₁ : Function.Injective e₁) (hd₁ : IsDenseMap e₁)
    {e₂ : BoundedLatticeHom B C₂} (he₂ : Function.Injective e₂) (hd₂ : IsDenseMap e₂) (b : B) :
    completionIso he₁ hd₁ he₂ hd₂ (e₁ b) = e₂ b :=
  completionExtend_apply_embed he₁ hd₁ (fun _ _ h => hd₂.isLUB_image he₂ h) b

theorem completionIso_unique {B : Type u} {C₁ : Type v} {C₂ : Type w}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C₁] [CompleteBooleanAlgebra C₂]
    {e₁ : BoundedLatticeHom B C₁} (he₁ : Function.Injective e₁) (hd₁ : IsDenseMap e₁)
    {e₂ : BoundedLatticeHom B C₂} (he₂ : Function.Injective e₂) (hd₂ : IsDenseMap e₂)
    {φ : C₁ ≃o C₂} (hφ : ∀ b : B, φ (e₁ b) = e₂ b) :
    φ = completionIso he₁ hd₁ he₂ hd₂ := by
  ext x
  have hcomplete₂ : IsCompleteHom e₂ := fun _ _ h => hd₂.isLUB_image he₂ h
  have hhom : orderIsoToBoundedLatticeHom φ = completionExtend he₁ hd₁ hcomplete₂ :=
    completionExtend_unique he₁ hd₁ hcomplete₂ (fun S => by
      change φ (sSup S) = sSup (φ '' S)
      rw [φ.map_sSup S, sSup_image]) hφ
  exact congrFun (congrArg DFunLike.coe hhom) x

/-- Canonical order isomorphism identifying `BooleanCompletion B = RegularOpen (StoneSpec B)`
with Mathlib's Dedekind–MacNeille completion `DedekindCut B`. -/
noncomputable def completionEquivDedekindCut (B : Type u) [BooleanAlgebra B] :
    BooleanCompletion B ≃o DedekindCut B :=
  let f : B ↪o BooleanCompletion B := toCompletionOrderEmbedding B
  let toCut : BooleanCompletion B → DedekindCut B := fun u =>
    ⟨{ b : B | f b ≤ u }, { b : B | u ≤ f b }, by
      ext a
      constructor
      · intro ha
        change u ≤ f a
        rw [← sdiff_eq_bot_iff]
        by_contra hne
        obtain ⟨d, hfdne, hdle⟩ := (toCompletion_isDenseMap B) (u \ f a) hne
        have hdu : f d ≤ u := hdle.trans sdiff_le
        have hda : d ≤ a := ha hdu
        have h1 : f d ≤ (f a)ᶜ := hdle.trans (by rw [_root_.sdiff_eq]; exact inf_le_right)
        exact hfdne (le_bot_iff.mp ((le_inf (f.monotone hda) h1).trans inf_compl_eq_bot.le))
      · intro hau b hbu
        exact f.le_iff_le.mp (hbu.trans hau), by
      ext a
      constructor
      · intro ha
        change f a ≤ u
        rw [← sdiff_eq_bot_iff]
        by_contra hne
        obtain ⟨d, hfdne, hdle⟩ := (toCompletion_isDenseMap B) (f a \ u) hne
        have hda : d ≤ a := f.le_iff_le.mp (hdle.trans sdiff_le)
        have hdu : f d ≤ uᶜ := hdle.trans (by rw [_root_.sdiff_eq]; exact inf_le_right)
        have hudc : u ≤ f dᶜ := by
          change u ≤ toCompletion B dᶜ
          rw [map_compl']
          exact le_compl_iff_le_compl.mp hdu
        have hadc : a ≤ dᶜ := ha hudc
        have hd0 : d = ⊥ :=
          le_bot_iff.mp ((le_inf le_rfl (hda.trans hadc)).trans inf_compl_eq_bot.le)
        exact hfdne (by rw [hd0, map_bot])
      · intro hau b hub
        exact f.le_iff_le.mp (hau.trans hub)⟩
  let ofCut : DedekindCut B → BooleanCompletion B :=
    DedekindCut.factorEmbedding f
  { toFun := toCut
    invFun := ofCut
    left_inv := fun u => by
      change sSup (f '' { b : B | f b ≤ u }) = u
      conv_rhs => rw [eq_sSup_toCompletion_le B u]
      congr 1
      ext c
      simp [f, toCompletionOrderEmbedding, eq_comm]
    right_inv := fun A => by
      apply DedekindCut.ext
      ext b
      change f b ≤ sSup (f '' A.left) ↔ b ∈ A.left
      constructor
      · intro hb
        rw [← DedekindCut.lowerBounds_right A]
        intro a ha
        have ha_ub : a ∈ upperBounds A.left := by
          rwa [DedekindCut.upperBounds_left A]
        have hle : sSup (f '' A.left) ≤ f a := by
          apply sSup_le
          rintro _ ⟨x, hx, rfl⟩
          exact f.monotone (ha_ub hx)
        exact f.le_iff_le.mp (hb.trans hle)
      · intro hb
        exact le_sSup ⟨b, hb, rfl⟩
    map_rel_iff' := fun {u v} => by
      rw [← DedekindCut.left_subset_left_iff]
      constructor
      · intro h
        rw [eq_sSup_toCompletion_le B u]
        apply sSup_le
        rintro _ ⟨b, hbu, rfl⟩
        exact h hbu
      · intro h b hbu
        exact hbu.trans h }

end UniversalPropertyAndUniqueness

end TruthMines.Core.Order.BooleanCompleteness
