/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Deck transformation groups and normal coverings

This file develops the structure theory of the deck transformation group `deck p`
for a covering map `p : E → X`, extending `Mathlib.Topology.Covering.Deck` and
`Mathlib.Topology.Homotopy.Lifting`.

## Main results

* `isCancelSMul_deck`: the action of `deck p` on a preconnected covering space `E`
  is free (a deck transformation fixing any point is the identity).
* `range_mapOfEq_monodromy`: moving the basepoint along the monodromy action of
  `α ∈ π₁(X, x₀)` conjugates the image subgroup `p_* π₁(E, e₀)` by `α`.
* `deckEquivNormalizerQuotient` (Hatcher, Prop. 1.39(b)): for a path-connected,
  locally path-connected covering space `E` with `H = p_* π₁(E, e₀)`,
  `deck p ≃* (Subgroup.normalizer (H : Set _) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set _)))ᵐᵒᵖ`.
* `normal_range_iff_isPretransitive_deck` and `normal_range_iff_isQuotientCoveringMap`
  (Hatcher, Prop. 1.39(a)): `H` is normal in `π₁(X, x₀)` iff `deck p` acts transitively
  on the fiber over `x₀` iff (assuming `[PathConnectedSpace X]`) `IsQuotientCoveringMap p (deck p)`.
* `deckEquivQuotientOfNormal` and `deckEquivFundamentalGroupOp`:
  specializations to normal coverings and simply connected covering spaces.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.AlgebraicTopology.CoveringClassification

open Function Topology
open scoped Pointwise

noncomputable section

private theorem pathQuotient_map_comp_eq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {g : C(E, E)} {p : C(E, X)} (hgp : ∀ z, p (g z) = p z) {e₁ e₂ : E}
    (Γ : Path.Homotopic.Quotient e₁ e₂) :
    (Γ.map g).map p = (Γ.map p).cast (hgp e₁) (hgp e₂) := by
  refine Quotient.inductionOn Γ fun δ => ?_
  change ((Path.Homotopic.Quotient.mk δ).map g).map p =
    ((Path.Homotopic.Quotient.mk δ).map p).cast (hgp e₁) (hgp e₂)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  congr 1
  ext t
  exact hgp (δ t)

section DeckFreeness

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Two deck transformations of a covering map with preconnected total space that agree at a
single point are equal. -/
theorem deck_eq_of_smul_eq [PreconnectedSpace E] (cov : IsCoveringMap p)
    {g₁ g₂ : deck p} {e : E} (h : g₁ • e = g₂ • e) : g₁ = g₂ := by
  ext x
  exact congr_fun (cov.eq_of_comp_eq (g₁ : E ≃ₜ E).continuous (g₂ : E ≃ₜ E).continuous
    (g₁.2.trans g₂.2.symm) e h) x

/-- A deck transformation of a covering map with preconnected total space that fixes a point
is the identity. -/
theorem deck_eq_one_of_smul_eq [PreconnectedSpace E] (cov : IsCoveringMap p)
    {g : deck p} {e : E} (h : g • e = e) : g = 1 :=
  deck_eq_of_smul_eq cov (h.trans (one_smul _ e).symm)

/-- The action of `deck p` on a preconnected covering space is free (`IsCancelSMul`). -/
theorem isCancelSMul_deck [PreconnectedSpace E] (cov : IsCoveringMap p) :
    IsCancelSMul (deck p) E where
  right_cancel' _ _ _ h := deck_eq_of_smul_eq cov h

/-- The canonical left action of `deck p` on any fiber `p ⁻¹' {x}`. -/
@[instance_reducible]
def deckFiberAction (p : E → X) (x : X) : MulAction (deck p) (p ⁻¹' {x}) where
  smul g e := ⟨g • e.1, (deck.proj_smul g e.1).trans e.2⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

end DeckFreeness

section MonodromyConjugation

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Deck transformations commute with the monodromy action of paths. -/
theorem monodromy_deck_smul (cov : IsCoveringMap p) (g : deck p)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    cov.monodromy γ ⟨g • e.1, (deck.proj_smul g e.1).trans e.2⟩ =
      ⟨g • (cov.monodromy γ e).1, (deck.proj_smul g _).trans (cov.monodromy γ e).2⟩ := by
  let Γ := cov.liftPathQuotient γ e
  let gC : C(E, E) := ⟨fun z => g • z, (g : E ≃ₜ E).continuous⟩
  let pC : C(E, X) := ⟨p, cov.continuous⟩
  have hgp : ∀ z, pC (gC z) = pC z := fun z => deck.proj_smul g z
  refine cov.monodromy_eq_of_map_eq (Γ.map gC) ?_
  change (Γ.map gC).map pC = γ.cast ((deck.proj_smul g e.1).trans e.2)
    ((deck.proj_smul g (cov.monodromy γ e).1).trans (cov.monodromy γ e).2)
  rw [pathQuotient_map_comp_eq hgp Γ, cov.map_liftPathQuotient γ e]
  exact Path.Homotopic.Quotient.cast_cast γ e.2 (cov.monodromy γ e).2 (hgp e.1)
    (hgp (cov.monodromy γ e).1)

/-- A loop `γ ∈ π₁(X, x₀)` lies in `p_* π₁(E, e₀)` if and only if its monodromy action fixes `e₀`. -/
theorem mem_range_mapOfEq_iff_monodromy_eq (cov : IsCoveringMap p)
    {e₀ : E} {x₀ : X} (he : p e₀ = x₀) (γ : FundamentalGroup X x₀) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range ↔
      cov.monodromy γ.asHom ⟨e₀, he⟩ = ⟨e₀, he⟩ := by
  constructor
  · rintro ⟨η, rfl⟩
    refine cov.monodromy_eq_of_map_eq η.asHom ?_
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.map η.asHom ⟨p, cov.continuous⟩ =
      ((Path.Homotopic.Quotient.map η.asHom ⟨p, cov.continuous⟩).cast he.symm he.symm).cast he he
    rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
  · intro h
    refine ⟨FundamentalGroup.fromPath ((cov.liftPathQuotient γ.asHom ⟨e₀, he⟩).cast rfl
      (congrArg Subtype.val h).symm), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast, cov.map_liftPathQuotient]
    ext
    exact ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_cast _ _ _ _ _)).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)

/-- Moving the basepoint along the monodromy of `α ∈ π₁(X, x₀)` conjugates the image subgroup
`p_* π₁(E, e₀)` by `ConjAct.toConjAct α`. -/
theorem range_mapOfEq_monodromy (cov : IsCoveringMap p)
    {e₀ : E} {x₀ : X} (he : p e₀ = x₀) (α : FundamentalGroup X x₀) :
    (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ (cov.monodromy α.asHom ⟨e₀, he⟩).2).range =
      ConjAct.toConjAct α • (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range := by
  let _ := cov.fundamentalGroupMulAction x₀
  ext β
  have h1 : β ∈ (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩
      (cov.monodromy α.asHom ⟨e₀, he⟩).2).range ↔
      cov.monodromy β.asHom (cov.monodromy α.asHom ⟨e₀, he⟩) = cov.monodromy α.asHom ⟨e₀, he⟩ :=
    mem_range_mapOfEq_iff_monodromy_eq cov (cov.monodromy α.asHom ⟨e₀, he⟩).2 β
  rw [h1, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv,
    mem_range_mapOfEq_iff_monodromy_eq cov he]
  change β • (α • (⟨e₀, he⟩ : p ⁻¹' {x₀})) = α • ⟨e₀, he⟩ ↔
    (α⁻¹ * β * α) • (⟨e₀, he⟩ : p ⁻¹' {x₀}) = ⟨e₀, he⟩
  rw [mul_assoc, mul_smul, mul_smul, inv_smul_eq_iff]

/-- Conjugating a subgroup along any path in `E` between two points in the fiber `p ⁻¹' {x₀}`. -/
theorem range_mapOfEq_eq_conj_of_path (cov : IsCoveringMap p)
    {e₁ e₂ : E} {x₀ : X} (h₁ : p e₁ = x₀) (h₂ : p e₂ = x₀) (Γ : Path e₁ e₂) :
    let α : FundamentalGroup X x₀ :=
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((Γ.map cov.continuous).cast h₁.symm h₂.symm))
    (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ h₂).range =
      ConjAct.toConjAct α • (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ h₁).range := by
  intro α
  have hmono : cov.monodromy α.asHom ⟨e₁, h₁⟩ = ⟨e₂, h₂⟩ := by
    refine cov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ) ?_
    change (Path.Homotopic.Quotient.mk Γ).map ⟨p, cov.continuous⟩ =
      (Path.Homotopic.Quotient.mk ((Γ.map cov.continuous).cast h₁.symm h₂.symm)).cast h₁ h₂
    rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
  have h := range_mapOfEq_monodromy cov h₁ α
  have hsub : ∀ {e' : p ⁻¹' {x₀}}, e' = ⟨e₂, h₂⟩ →
      (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ e'.2).range =
        (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ h₂).range := by
    rintro _ rfl; rfl
  exact (hsub hmono).symm.trans h

/-- Any continuous map over `X` induces an inclusion of image subgroups in `π₁(X, x₀)`. -/
theorem range_mapOfEq_le_of_comp {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {p₁ : C(E₁, X)} {p₂ : C(E₂, X)} {f : C(E₁, E₂)}
    (hcomp : p₂.comp f = p₁) {e₁ : E₁} {e₂ : E₂} {x₀ : X}
    (hf : f e₁ = e₂) (h₁ : p₁ e₁ = x₀) (h₂ : p₂ e₂ = x₀) :
    (FundamentalGroup.mapOfEq p₁ h₁).range ≤ (FundamentalGroup.mapOfEq p₂ h₂).range := by
  rintro _ ⟨η, rfl⟩
  refine ⟨FundamentalGroup.mapOfEq f hf η, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    FundamentalGroup.mapOfEq_apply]
  ext
  change (((η.asHom.map f).cast hf.symm hf.symm).map p₂).cast h₂.symm h₂.symm =
    (η.asHom.map p₁).cast h₁.symm h₁.symm
  rw [Path.Homotopic.Quotient.map_cast, ← Path.Homotopic.Quotient.map_comp,
    Path.Homotopic.Quotient.cast_cast]
  subst hcomp
  rfl

/-- A homeomorphism of covering spaces over `X` preserves the image subgroup in `π₁(X, x₀)`. -/
theorem range_mapOfEq_eq_of_homeomorph {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {p₁ : C(E₁, X)} {p₂ : C(E₂, X)}
    (e : E₁ ≃ₜ E₂) (hcomp : p₂.comp ⟨e, e.continuous⟩ = p₁)
    {e₁ : E₁} {e₂ : E₂} {x₀ : X}
    (he : e e₁ = e₂) (h₁ : p₁ e₁ = x₀) (h₂ : p₂ e₂ = x₀) :
    (FundamentalGroup.mapOfEq p₁ h₁).range = (FundamentalGroup.mapOfEq p₂ h₂).range := by
  refine le_antisymm (range_mapOfEq_le_of_comp hcomp he h₁ h₂) ?_
  have hcomp' : p₁.comp ⟨e.symm, e.symm.continuous⟩ = p₂ := by
    ext y
    have := congr_fun (congrArg DFunLike.coe hcomp) (e.symm y)
    simpa using this.symm
  exact range_mapOfEq_le_of_comp hcomp' (by simp [← he]) h₂ h₁

end MonodromyConjugation

section DeckStructure

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A deck transformation mapping `e₀` to `e₁` exists (uniquely) if and only if the induced
fundamental group images at `e₀` and `e₁` coincide. -/
theorem existsUnique_deck_smul_eq_iff
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) (e₁ : p ⁻¹' {x₀}) :
    (∃! g : deck p, g • e₀ = e₁.1) ↔
      (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ e₁.2).range =
        (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range := by
  subst he
  let pC : C(E, X) := ⟨p, cov.continuous⟩
  have he₁ : p e₁.1 = p e₀ := e₁.2
  have hmap₀ : FundamentalGroup.mapOfEq pC (rfl : p e₀ = p e₀) = FundamentalGroup.map pC e₀ := by
    ext γ
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  constructor
  · rintro ⟨g, hg, -⟩
    have hcomp : pC.comp ⟨(g : E ≃ₜ E), (g : E ≃ₜ E).continuous⟩ = pC := by
      ext z; exact deck.proj_smul g z
    exact (range_mapOfEq_eq_of_homeomorph (g : E ≃ₜ E) hcomp hg rfl he₁).symm
  · intro hrange
    have hle₁ : (FundamentalGroup.map pC e₀).range ≤ (FundamentalGroup.mapOfEq pC he₁).range := by
      rw [← hmap₀, hrange]
    obtain ⟨f, ⟨hf₀, hpf⟩, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le he₁ hle₁
    have hle₂ : (FundamentalGroup.map pC e₁.1).range ≤
        (FundamentalGroup.mapOfEq pC he₁.symm).range := by
      rintro _ ⟨η, rfl⟩
      have hmem : FundamentalGroup.mapOfEq pC he₁ η ∈ (FundamentalGroup.mapOfEq pC rfl).range := by
        rw [← hrange]
        exact ⟨η, rfl⟩
      obtain ⟨ζ, hζ⟩ := hmem
      refine ⟨ζ, ?_⟩
      ext
      have hζ' := congrArg
        (fun a : FundamentalGroup X (p e₀) => Path.Homotopic.Quotient.cast a.asHom he₁ he₁) hζ
      simp only [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply_asHom] at hζ' ⊢
      rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast,
        Path.Homotopic.Quotient.cast_rfl_rfl] at hζ'
      exact hζ'
    obtain ⟨f', ⟨hf'₁, hpf'⟩, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le he₁.symm hle₂
    have hff' : f'.comp f = ContinuousMap.id E := by
      ext z
      exact congr_fun (cov.eq_of_comp_eq (f'.comp f).continuous continuous_id
        (by ext y; exact (congr_fun hpf' (f y)).trans (congr_fun hpf y)) e₀
        (by simp [hf₀, hf'₁])) z
    have hf'f : f.comp f' = ContinuousMap.id E := by
      ext z
      exact congr_fun (cov.eq_of_comp_eq (f.comp f').continuous continuous_id
        (by ext y; exact (congr_fun hpf (f' y)).trans (congr_fun hpf' y)) e₁.1
        (by simp [hf'₁, hf₀])) z
    let gH : E ≃ₜ E :=
      { toFun := f
        invFun := f'
        left_inv := fun z => congr_fun (congrArg DFunLike.coe hff') z
        right_inv := fun z => congr_fun (congrArg DFunLike.coe hf'f) z
        continuous_toFun := f.continuous
        continuous_invFun := f'.continuous }
    refine ⟨⟨gH, hpf⟩, hf₀, fun g' hg' => deck_eq_of_smul_eq cov (hg'.trans hf₀.symm)⟩

/-- A deck transformation mapping `e₀` to `cov.monodromy α e₀` exists (uniquely) if and only if
`α` belongs to the normalizer of `p_* π₁(E, e₀)`. -/
theorem existsUnique_deck_smul_eq_monodromy_iff
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) (α : FundamentalGroup X x₀) :
    (∃! g : deck p, g • e₀ = (cov.monodromy α.asHom ⟨e₀, he⟩).1) ↔
      α ∈ Subgroup.normalizer
        ((FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range : Set (FundamentalGroup X x₀)) := by
  rw [existsUnique_deck_smul_eq_iff cov he (cov.monodromy α.asHom ⟨e₀, he⟩),
    range_mapOfEq_monodromy cov he α, Subgroup.conjAct_pointwise_smul_iff]

/-- The canonical surjective homomorphism from the normalizer of `p_* π₁(E, e₀)` to `(deck p)ᵐᵒᵖ`,
sending `α` to the unique deck transformation taking `e₀` to `cov.monodromy α e₀`. -/
def normalizerToDeckOp
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) :
    Subgroup.normalizer
        ((FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range : Set (FundamentalGroup X x₀)) →*
      (deck p)ᵐᵒᵖ where
  toFun α := MulOpposite.op
    ((existsUnique_deck_smul_eq_monodromy_iff cov he α.1).mpr α.2).choose
  map_one' := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_one]
    apply deck_eq_one_of_smul_eq cov
    have h := ((existsUnique_deck_smul_eq_monodromy_iff cov he (1 : FundamentalGroup X x₀)).mpr
      (one_mem _)).choose_spec.1
    simpa [FundamentalGroup.one_def, cov.monodromy_refl] using h
  map_mul' α β := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul]
    set gα := ((existsUnique_deck_smul_eq_monodromy_iff cov he α.1).mpr α.2).choose
    set gβ := ((existsUnique_deck_smul_eq_monodromy_iff cov he β.1).mpr β.2).choose
    set gαβ := ((existsUnique_deck_smul_eq_monodromy_iff cov he (α * β).1).mpr (α * β).2).choose
    have hgα : gα • e₀ = (cov.monodromy α.1.asHom ⟨e₀, he⟩).1 :=
      ((existsUnique_deck_smul_eq_monodromy_iff cov he α.1).mpr α.2).choose_spec.1
    have hgβ : gβ • e₀ = (cov.monodromy β.1.asHom ⟨e₀, he⟩).1 :=
      ((existsUnique_deck_smul_eq_monodromy_iff cov he β.1).mpr β.2).choose_spec.1
    have hgαβ : gαβ • e₀ = (cov.monodromy (α.1 * β.1).asHom ⟨e₀, he⟩).1 :=
      ((existsUnique_deck_smul_eq_monodromy_iff cov he (α * β).1).mpr (α * β).2).choose_spec.1
    apply deck_eq_of_smul_eq cov (e := e₀)
    rw [hgαβ, mul_smul, hgα]
    have hcomm := monodromy_deck_smul cov gβ α.1.asHom ⟨e₀, he⟩
    have hsub : (⟨gβ • e₀, (deck.proj_smul gβ e₀).trans he⟩ : p ⁻¹' {x₀}) =
        cov.monodromy β.1.asHom ⟨e₀, he⟩ := Subtype.ext hgβ
    have h1 : gβ • (cov.monodromy α.1.asHom ⟨e₀, he⟩).1 =
        (cov.monodromy α.1.asHom (cov.monodromy β.1.asHom ⟨e₀, he⟩)).1 := by
      rw [← hsub]
      exact (congrArg Subtype.val hcomm).symm
    rw [h1, ← cov.monodromy_trans_apply]
    rfl

theorem ker_normalizerToDeckOp
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) :
    (normalizerToDeckOp cov he).ker =
      (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range.subgroupOf
        (Subgroup.normalizer
          ((FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range : Set (FundamentalGroup X x₀))) := by
  ext α
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, normalizerToDeckOp,
    MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.op_eq_one_iff]
  set gα := ((existsUnique_deck_smul_eq_monodromy_iff cov he α.1).mpr α.2).choose
  have hgα : gα • e₀ = (cov.monodromy α.1.asHom ⟨e₀, he⟩).1 :=
    ((existsUnique_deck_smul_eq_monodromy_iff cov he α.1).mpr α.2).choose_spec.1
  rw [mem_range_mapOfEq_iff_monodromy_eq cov he]
  constructor
  · intro hg1
    apply Subtype.ext
    rw [← hgα, hg1, one_smul]
  · intro hfix
    apply deck_eq_one_of_smul_eq cov (e := e₀)
    rw [hgα, hfix]

theorem surjective_normalizerToDeckOp
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) :
    Surjective (normalizerToDeckOp cov he) := by
  intro gop
  obtain ⟨g⟩ := gop
  let Γ : Path e₀ (g • e₀) := PathConnectedSpace.somePath e₀ (g • e₀)
  let hge : p (g • e₀) = x₀ := (deck.proj_smul g e₀).trans he
  let α : FundamentalGroup X x₀ :=
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((Γ.map cov.continuous).cast he.symm hge.symm))
  have hmono : cov.monodromy α.asHom ⟨e₀, he⟩ = ⟨g • e₀, hge⟩ := by
    refine cov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ) ?_
    change (Path.Homotopic.Quotient.mk Γ).map ⟨p, cov.continuous⟩ =
      (Path.Homotopic.Quotient.mk ((Γ.map cov.continuous).cast he.symm hge.symm)).cast he hge
    rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
  have hα : α ∈ Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range : Set (FundamentalGroup X x₀)) := by
    rw [← existsUnique_deck_smul_eq_monodromy_iff cov he α]
    exact ⟨g, congrArg Subtype.val hmono.symm, fun g' hg' =>
      deck_eq_of_smul_eq cov (hg'.trans (congrArg Subtype.val hmono))⟩
  refine ⟨⟨α, hα⟩, ?_⟩
  apply MulOpposite.unop_injective
  simp only [normalizerToDeckOp, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op]
  apply deck_eq_of_smul_eq cov (e := e₀)
  have hspec := ((existsUnique_deck_smul_eq_monodromy_iff cov he α).mpr hα).choose_spec.1
  exact hspec.trans (congrArg Subtype.val hmono)

/-- **Structure theorem for the deck transformation group** (Hatcher, Prop. 1.39(b)):
For a covering map `p : E → X` with `E` path-connected and locally path-connected,
`deck p ≃* (Subgroup.normalizer (H : Set _) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set _)))ᵐᵒᵖ`,
where `H = p_* π₁(E, e₀)`. -/
def deckEquivNormalizerQuotient
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) :
    let H := (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range
    deck p ≃*
      (Subgroup.normalizer (H : Set (FundamentalGroup X x₀)) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set (FundamentalGroup X x₀))))ᵐᵒᵖ := by
  intro H
  let N := Subgroup.normalizer (H : Set (FundamentalGroup X x₀))
  let e₁ : (N ⧸ (normalizerToDeckOp cov he).ker) ≃* (deck p)ᵐᵒᵖ :=
    QuotientGroup.quotientKerEquivOfSurjective (normalizerToDeckOp cov he)
      (surjective_normalizerToDeckOp cov he)
  let e₂ : (N ⧸ H.subgroupOf N) ≃* (N ⧸ (normalizerToDeckOp cov he).ker) :=
    QuotientGroup.quotientMulEquivOfEq (ker_normalizerToDeckOp cov he).symm
  let e₃ : (N ⧸ H.subgroupOf N) ≃* (deck p)ᵐᵒᵖ := e₂.trans e₁
  exact
    { toFun := fun g => MulOpposite.op (e₃.symm (MulOpposite.op g))
      invFun := fun q => MulOpposite.unop (e₃ (MulOpposite.unop q))
      left_inv := fun g => by simp
      right_inv := fun q => by simp
      map_mul' := fun g₁ g₂ => by simp }

/-- Explicit action of the inverse of `deckEquivNormalizerQuotient` on the basepoint `e₀`. -/
theorem deckEquivNormalizerQuotient_symm_apply_smul
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀)
    (α : Subgroup.normalizer
      ((FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range : Set (FundamentalGroup X x₀))) :
    (deckEquivNormalizerQuotient cov he).symm (MulOpposite.op (QuotientGroup.mk α)) • e₀ =
      (cov.monodromy α.1.asHom ⟨e₀, he⟩).1 := by
  change MulOpposite.unop (normalizerToDeckOp cov he α) • e₀ = _
  exact ((existsUnique_deck_smul_eq_monodromy_iff cov he α.1).mpr α.2).choose_spec.1

/-- **Normal covering characterization, fiber transitivity** (Hatcher, Prop. 1.39(a)):
`H = p_* π₁(E, e₀)` is normal in `π₁(X, x₀)` if and only if `deck p` acts transitively
on the fiber `p ⁻¹' {x₀}`. -/
theorem normal_range_iff_isPretransitive_deck
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) :
    letI := deckFiberAction p x₀
    (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range.Normal ↔
      MulAction.IsPretransitive (deck p) (p ⁻¹' {x₀}) := by
  let _ := deckFiberAction p x₀
  set H := (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range
  constructor
  · intro hN
    refine ⟨fun e₁ e₂ => ?_⟩
    have hex : ∀ e : p ⁻¹' {x₀}, ∃ g : deck p, g • (⟨e₀, he⟩ : p ⁻¹' {x₀}) = e := by
      intro e
      have he2 : p e.1 = x₀ := e.2
      let Γ : Path e₀ e.1 := PathConnectedSpace.somePath e₀ e.1
      let α : FundamentalGroup X x₀ :=
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((Γ.map cov.continuous).cast he.symm he2.symm))
      have hmono : cov.monodromy α.asHom ⟨e₀, he⟩ = e := by
        refine cov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ) ?_
        change (Path.Homotopic.Quotient.mk Γ).map ⟨p, cov.continuous⟩ =
          (Path.Homotopic.Quotient.mk ((Γ.map cov.continuous).cast he.symm he2.symm)).cast he he2
        rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_cast,
          Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
      have hα : α ∈ Subgroup.normalizer (H : Set (FundamentalGroup X x₀)) := by
        rw [Subgroup.normalizer_eq_top_iff.mpr hN]
        trivial
      obtain ⟨g, hg, -⟩ := (existsUnique_deck_smul_eq_monodromy_iff cov he α).mpr hα
      exact ⟨g, Subtype.ext (hg.trans (congrArg Subtype.val hmono))⟩
    obtain ⟨g₁, hg₁⟩ := hex e₁
    obtain ⟨g₂, hg₂⟩ := hex e₂
    refine ⟨g₂ * g₁⁻¹, ?_⟩
    rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]
  · intro htr
    rw [← Subgroup.normalizer_eq_top_iff, Subgroup.eq_top_iff']
    intro α
    rw [← existsUnique_deck_smul_eq_monodromy_iff cov he α]
    obtain ⟨g, hg⟩ := htr.exists_smul_eq (⟨e₀, he⟩ : p ⁻¹' {x₀}) (cov.monodromy α.asHom ⟨e₀, he⟩)
    exact ⟨g, congrArg Subtype.val hg, fun g' hg' =>
      deck_eq_of_smul_eq cov (hg'.trans (congrArg Subtype.val hg).symm)⟩

/-- **Normal covering characterization, quotient covering** (Hatcher, Prop. 1.39(a)):
For path-connected base `X`, `H = p_* π₁(E, e₀)` is normal in `π₁(X, x₀)` if and only if
`p : E → X` is a quotient covering map for `deck p`. -/
theorem normal_range_iff_isQuotientCoveringMap
    [PathConnectedSpace E] [LocallyPathConnectedSpace E] [PathConnectedSpace X]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) :
    (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range.Normal ↔
      IsQuotientCoveringMap p (deck p) := by
  let _ := deckFiberAction p x₀
  rw [normal_range_iff_isPretransitive_deck cov he, isQuotientCoveringMap_iff_isCoveringMap_and]
  constructor
  · intro htr
    have hsurj : Surjective p := by
      intro x
      obtain ⟨⟨e, -⟩, rfl⟩ := cov.comp_subtypeVal_pathComponent_surjective e₀ x
      exact ⟨e, rfl⟩
    refine ⟨cov, hsurj, inferInstance, isCancelSMul_deck cov, ?_⟩
    intro e₁ e₂
    constructor
    · intro hpe
      let Γ : Path e₀ e₂ := PathConnectedSpace.somePath e₀ e₂
      let γ : Path.Homotopic.Quotient x₀ (p e₂) :=
        (Path.Homotopic.Quotient.mk (Γ.map cov.continuous)).cast he.symm rfl
      have hγe₀ : cov.monodromy γ ⟨e₀, he⟩ = ⟨e₂, rfl⟩ := by
        refine cov.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ) ?_
        change (Path.Homotopic.Quotient.mk Γ).map ⟨p, cov.continuous⟩ =
          ((Path.Homotopic.Quotient.mk (Γ.map cov.continuous)).cast he.symm rfl).cast he rfl
        rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.cast_cast,
          Path.Homotopic.Quotient.cast_rfl_rfl]
      let e₁' : p ⁻¹' {x₀} := cov.monodromy γ.symm ⟨e₁, hpe⟩
      obtain ⟨g, hg⟩ := htr.exists_smul_eq (⟨e₀, he⟩ : p ⁻¹' {x₀}) e₁'
      refine ⟨g, ?_⟩
      have h1 : cov.monodromy γ ⟨g • e₀, (deck.proj_smul g e₀).trans he⟩ =
          ⟨g • e₂, deck.proj_smul g e₂⟩ := by
        simpa [hγe₀] using monodromy_deck_smul cov g γ ⟨e₀, he⟩
      have h2 : cov.monodromy γ e₁' = ⟨e₁, hpe⟩ := by
        dsimp [e₁']
        rw [← cov.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans γ, cov.monodromy_refl]
        rfl
      have hg' : (⟨g • e₀, (deck.proj_smul g e₀).trans he⟩ : p ⁻¹' {x₀}) = e₁' := hg
      exact congrArg Subtype.val (h1.symm.trans ((congrArg (cov.monodromy γ) hg').trans h2))
    · rintro ⟨g, rfl⟩
      exact deck.proj_smul g e₂
  · rintro ⟨-, -, -, -, horb⟩
    refine ⟨fun e₁ e₂ => ?_⟩
    obtain ⟨g, hg⟩ := horb.mp (e₂.2.trans e₁.2.symm)
    exact ⟨g, Subtype.ext hg⟩

/-- For a normal covering, `deck p ≃* (π₁(X, x₀) ⧸ H)ᵐᵒᵖ`. -/
def deckEquivQuotientOfNormal
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀)
    [(FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range.Normal] :
    deck p ≃*
      (FundamentalGroup X x₀ ⧸ (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range)ᵐᵒᵖ := by
  set H := (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range
  have htop : Subgroup.normalizer (H : Set (FundamentalGroup X x₀)) = ⊤ :=
    Subgroup.normalizer_eq_top_iff.mpr inferInstance
  let eTop : Subgroup.normalizer (H : Set (FundamentalGroup X x₀)) ≃* FundamentalGroup X x₀ :=
    (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  have hmap : Subgroup.map eTop.toMonoidHom
      (H.subgroupOf (Subgroup.normalizer (H : Set (FundamentalGroup X x₀)))) = H := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, eTop, MulEquiv.coe_toMonoidHom,
      MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, Subgroup.topEquiv_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, htop.symm ▸ trivial⟩, hx, rfl⟩
  let eQ : (Subgroup.normalizer (H : Set (FundamentalGroup X x₀)) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set (FundamentalGroup X x₀)))) ≃*
      (FundamentalGroup X x₀ ⧸ H) :=
    QuotientGroup.congr (H.subgroupOf (Subgroup.normalizer (H : Set (FundamentalGroup X x₀)))) H
      eTop hmap
  exact (deckEquivNormalizerQuotient cov he).trans eQ.op

/-- For a simply connected, locally path-connected covering space `E`,
`deck p ≃* (π₁(X, x₀))ᵐᵒᵖ`. -/
def deckEquivFundamentalGroupOp
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (cov : IsCoveringMap p) {e₀ : E} {x₀ : X} (he : p e₀ = x₀) :
    deck p ≃* (FundamentalGroup X x₀)ᵐᵒᵖ := by
  set H := (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range
  have hbot : H = ⊥ := by
    have : Subsingleton H :=
      (Set.subsingleton_coe _).mpr
        (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).subsingleton_coe_range
    exact Subgroup.eq_bot_of_subsingleton _
  haveI : H.Normal := hbot.symm ▸ Subgroup.normal_bot
  let eQ : (FundamentalGroup X x₀ ⧸ H) ≃* FundamentalGroup X x₀ :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  exact (deckEquivQuotientOfNormal cov he).trans eQ.op

end DeckStructure

end

end TruthMines.Core.AlgebraicTopology.CoveringClassification
