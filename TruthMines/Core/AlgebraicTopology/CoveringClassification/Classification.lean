/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import TruthMines.Core.AlgebraicTopology.CoveringClassification.DeckGroup
public import TruthMines.Core.AlgebraicTopology.CoveringClassification.SubgroupCovering

/-!
# Classification of Covering Spaces (Galois Correspondence)

This module proves the classification theorems for connected covering spaces of a base space `X`
(Hatcher, *Algebraic Topology*, Prop. 1.37 and Thm. 1.38; Munkres, *Topology*, Thms. 79.2–79.4).

## Main Definitions and Results

* `PointedCovering X x₀` and `ConnectedCovering X`: universe-aligned bundles of path-connected,
  locally path-connected covering spaces over `X` (with and without a chosen basepoint over `x₀`),
  together with their isomorphism setoids `PointedCovering.setoid` and `ConnectedCovering.setoid`.
* `PointedCovering.existsUnique_hom_iff`: a continuous lift between pointed coverings exists
  (uniquely) if and only if the induced fundamental-group image of the domain is contained in that
  of the codomain.
* `PointedCovering.existsUnique_iso_iff` / `PointedCovering.isIso_iff_subgroup_eq`
  (**Hatcher Prop. 1.37, pointed**): two pointed connected coverings over `(X, x₀)` are isomorphic
  (uniquely) if and only if their image subgroups in `π₁(X, x₀)` are equal.
* `ConnectedCovering.isIso_iff_conjugate` / `ConnectedCovering.isIso_iff_orbitRel`
  (**Hatcher Prop. 1.37, unpointed**): for path-connected `X`, two unpointed connected coverings
  over `X` are isomorphic if and only if their image subgroups in `π₁(X, x₀)` are conjugate.
* `pointedClassificationEquiv` (**Hatcher Thm. 1.38, pointed Galois correspondence**):
  for locally path-connected, semilocally simply connected `X`, an explicit bijection between
  isomorphism classes of pointed connected coverings over `(X, x₀)` and `Subgroup (π₁(X, x₀))`.
* `unpointedClassificationEquiv` (**Hatcher Thm. 1.38, unpointed Galois correspondence**):
  for path-connected, locally path-connected, semilocally simply connected `X`, an explicit
  bijection between isomorphism classes of connected coverings over `X` and conjugacy classes of
  subgroups of `π₁(X, x₀)`.
* `universalCover_unique`: any two simply connected, locally path-connected covering spaces over
  a path-connected base `X` are isomorphic over `X`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicTopology.CoveringClassification

open scoped unitInterval Topology Pointwise

section PointedCoverings

universe u

/-- A pointed, path-connected, locally path-connected covering space over `(X, x₀)` in the same
universe as `X`. -/
structure PointedCovering (X : Type u) [TopologicalSpace X] (x₀ : X) : Type (u + 1) where
  /-- The total space of the covering. -/
  E : Type u
  /-- Topology on the total space. -/
  instTopologicalSpace : TopologicalSpace E
  /-- The total space is path-connected. -/
  instPathConnectedSpace : PathConnectedSpace E
  /-- The total space is locally path-connected. -/
  instLocallyPathConnectedSpace : LocallyPathConnectedSpace E
  /-- The covering projection. -/
  proj : E → X
  /-- Proof that `proj` is a covering map. -/
  isCoveringMap : IsCoveringMap proj
  /-- The distinguished basepoint in the total space. -/
  basepoint : E
  /-- The basepoint lies in the fiber over `x₀`. -/
  proj_basepoint : proj basepoint = x₀

attribute [instance] PointedCovering.instTopologicalSpace
  PointedCovering.instPathConnectedSpace
  PointedCovering.instLocallyPathConnectedSpace

namespace PointedCovering

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The covering projection of `C` bundled as a `ContinuousMap`. -/
def projMap (C : PointedCovering X x₀) : C(C.E, X) :=
  ⟨C.proj, C.isCoveringMap.continuous⟩

@[simp]
theorem projMap_apply (C : PointedCovering X x₀) (y : C.E) : C.projMap y = C.proj y := rfl

/-- The characteristic subgroup `p_*(π₁(E, e₀)) ≤ π₁(X, x₀)` of a pointed covering. -/
noncomputable def subgroup (C : PointedCovering X x₀) : Subgroup (FundamentalGroup X x₀) :=
  (FundamentalGroup.mapOfEq C.projMap C.proj_basepoint).range

/-- Two pointed coverings over `(X, x₀)` are isomorphic if there is a homeomorphism of total
spaces commuting with the covering projections and preserving basepoints. -/
def IsIso (C₁ C₂ : PointedCovering X x₀) : Prop :=
  ∃ e : C₁.E ≃ₜ C₂.E, (∀ y, C₂.proj (e y) = C₁.proj y) ∧ e C₁.basepoint = C₂.basepoint

theorem IsIso.refl (C : PointedCovering X x₀) : C.IsIso C :=
  ⟨Homeomorph.refl C.E, fun _ => rfl, rfl⟩

theorem IsIso.symm {C₁ C₂ : PointedCovering X x₀} (h : C₁.IsIso C₂) : C₂.IsIso C₁ := by
  rcases h with ⟨e, hproj, hbase⟩
  refine ⟨e.symm, fun y => ?_, ?_⟩
  · simpa using (hproj (e.symm y)).symm
  · exact e.injective (by simp [hbase])

theorem IsIso.trans {C₁ C₂ C₃ : PointedCovering X x₀}
    (h₁₂ : C₁.IsIso C₂) (h₂₃ : C₂.IsIso C₃) : C₁.IsIso C₃ := by
  rcases h₁₂ with ⟨e₁₂, hp₁₂, hb₁₂⟩
  rcases h₂₃ with ⟨e₂₃, hp₂₃, hb₂₃⟩
  refine ⟨e₁₂.trans e₂₃, fun y => ?_, ?_⟩
  · simp [hp₂₃, hp₁₂]
  · simp [hb₁₂, hb₂₃]

/-- The isomorphism setoid on `PointedCovering X x₀`. -/
def setoid (X : Type u) [TopologicalSpace X] (x₀ : X) : Setoid (PointedCovering X x₀) where
  r := IsIso
  iseqv := ⟨IsIso.refl, IsIso.symm, IsIso.trans⟩

/-- A continuous basepoint-preserving morphism between pointed coverings exists (and is unique)
if and only if `C₁.subgroup ≤ C₂.subgroup`. -/
theorem existsUnique_hom_iff (C₁ C₂ : PointedCovering X x₀) :
    (∃! f : C(C₁.E, C₂.E), C₂.proj ∘ f = C₁.proj ∧ f C₁.basepoint = C₂.basepoint) ↔
      C₁.subgroup ≤ C₂.subgroup := by
  constructor
  · rintro ⟨f, ⟨hcomp, hbase⟩, -⟩
    have hcompC : C₂.projMap.comp f = C₁.projMap := by
      ext y
      exact congr_fun hcomp y
    exact range_mapOfEq_le_of_comp hcompC hbase C₁.proj_basepoint C₂.proj_basepoint
  · intro hle
    have h1 : C₁.projMap C₁.basepoint = x₀ := C₁.proj_basepoint
    have h2 : C₂.projMap C₂.basepoint = x₀ := C₂.proj_basepoint
    have h21 : C₂.projMap C₂.basepoint = C₁.projMap C₁.basepoint := h2.trans h1.symm
    have hle' : (FundamentalGroup.map C₁.projMap C₁.basepoint).range ≤
        (FundamentalGroup.mapOfEq C₂.projMap h21).range := by
      rintro _ ⟨η, rfl⟩
      have hmem : FundamentalGroup.mapOfEq C₁.projMap h1 η ∈ C₂.subgroup :=
        hle ⟨η, rfl⟩
      rcases hmem with ⟨ξ, hξ⟩
      refine ⟨ξ, ?_⟩
      have hξ2 : FundamentalGroup.mapOfEq C₂.projMap h2 ξ =
          FundamentalGroup.mapOfEq C₁.projMap h1 η := hξ
      have hξ' := congrArg CategoryTheory.End.asHom hξ2
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at hξ'
      have hcast : ((ξ.asHom.map C₂.projMap).cast h2.symm h2.symm).cast h1 h1 =
          ((η.asHom.map C₁.projMap).cast h1.symm h1.symm).cast h1 h1 :=
        congrArg (fun q : Path.Homotopic.Quotient x₀ x₀ => q.cast h1 h1) hξ'
      rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast,
        Path.Homotopic.Quotient.cast_rfl_rfl] at hcast
      ext
      rw [FundamentalGroup.mapOfEq_apply]
      exact hcast
    obtain ⟨f, ⟨hbase, hcomp⟩, huniq⟩ :=
      C₂.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
        (C₂.proj_basepoint.trans C₁.proj_basepoint.symm) hle'
    refine ⟨f, ⟨hcomp, hbase⟩, ?_⟩
    rintro g ⟨hgcomp, hgbase⟩
    exact huniq g ⟨hgbase, hgcomp⟩

/-- **Pointed covering isomorphism criterion** (Hatcher, Prop. 1.37):
there is a (unique) pointed covering isomorphism `C₁ ≃ C₂` if and only if
`C₁.subgroup = C₂.subgroup`. -/
theorem existsUnique_iso_iff (C₁ C₂ : PointedCovering X x₀) :
    (∃! e : C₁.E ≃ₜ C₂.E, (∀ y, C₂.proj (e y) = C₁.proj y) ∧ e C₁.basepoint = C₂.basepoint) ↔
      C₁.subgroup = C₂.subgroup := by
  constructor
  · rintro ⟨e, ⟨hproj, hbase⟩, -⟩
    have hcompC : C₂.projMap.comp ⟨e, e.continuous⟩ = C₁.projMap := by
      ext y; exact hproj y
    exact range_mapOfEq_eq_of_homeomorph e hcompC hbase C₁.proj_basepoint C₂.proj_basepoint
  · intro heq
    obtain ⟨f, ⟨hfcomp, hfbase⟩, -⟩ := (existsUnique_hom_iff C₁ C₂).mpr heq.le
    obtain ⟨g, ⟨hgcomp, hgbase⟩, -⟩ := (existsUnique_hom_iff C₂ C₁).mpr heq.ge
    have hgf : g.comp f = ContinuousMap.id C₁.E := by
      ext y
      have hcomp_eq : C₁.proj ∘ (g.comp f) = C₁.proj ∘ ContinuousMap.id C₁.E := by
        ext z
        exact (congr_fun hgcomp (f z)).trans (congr_fun hfcomp z)
      have hpt : (g.comp f) C₁.basepoint = (ContinuousMap.id C₁.E) C₁.basepoint := by
        simp [hfbase, hgbase]
      exact congr_fun
        (C₁.isCoveringMap.eq_of_comp_eq (g.comp f).continuous continuous_id hcomp_eq
          C₁.basepoint hpt) y
    have hfg : f.comp g = ContinuousMap.id C₂.E := by
      ext z
      have hcomp_eq : C₂.proj ∘ (f.comp g) = C₂.proj ∘ ContinuousMap.id C₂.E := by
        ext w
        exact (congr_fun hfcomp (g w)).trans (congr_fun hgcomp w)
      have hpt : (f.comp g) C₂.basepoint = (ContinuousMap.id C₂.E) C₂.basepoint := by
        simp [hgbase, hfbase]
      exact congr_fun
        (C₂.isCoveringMap.eq_of_comp_eq (f.comp g).continuous continuous_id hcomp_eq
          C₂.basepoint hpt) z
    let e : C₁.E ≃ₜ C₂.E :=
      { toFun := f
        invFun := g
        left_inv := fun y => congr_fun (congrArg DFunLike.coe hgf) y
        right_inv := fun z => congr_fun (congrArg DFunLike.coe hfg) z
        continuous_toFun := f.continuous
        continuous_invFun := g.continuous }
    refine ⟨e, ⟨fun y => congr_fun hfcomp y, hfbase⟩, ?_⟩
    rintro e' ⟨he'proj, he'base⟩
    ext y
    have hcomp_eq : C₂.proj ∘ e' = C₂.proj ∘ e := by
      ext z; exact (he'proj z).trans (congr_fun hfcomp z).symm
    exact congr_fun
      (C₂.isCoveringMap.eq_of_comp_eq e'.continuous e.continuous hcomp_eq
        C₁.basepoint (he'base.trans hfbase.symm)) y

/-- **Pointed isomorphism equivalence** (Hatcher, Prop. 1.37):
`C₁` and `C₂` are isomorphic as pointed coverings if and only if `C₁.subgroup = C₂.subgroup`. -/
theorem isIso_iff_subgroup_eq (C₁ C₂ : PointedCovering X x₀) :
    C₁.IsIso C₂ ↔ C₁.subgroup = C₂.subgroup := by
  constructor
  · rintro ⟨e, hproj, hbase⟩
    have hcompC : C₂.projMap.comp ⟨e, e.continuous⟩ = C₁.projMap := by
      ext y; exact hproj y
    exact range_mapOfEq_eq_of_homeomorph e hcompC hbase C₁.proj_basepoint C₂.proj_basepoint
  · intro heq
    obtain ⟨e, he, -⟩ := (existsUnique_iso_iff C₁ C₂).mpr heq
    exact ⟨e, he⟩

/-- The canonical pointed covering associated to a subgroup `H ≤ π₁(X, x₀)`. -/
def ofSubgroup [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : PointedCovering X x₀ where
  E := SubgroupCover X x₀ H
  instTopologicalSpace := inferInstance
  instPathConnectedSpace := inferInstance
  instLocallyPathConnectedSpace := inferInstance
  proj := SubgroupCover.proj X x₀ H
  isCoveringMap := SubgroupCover.isCoveringMap_proj
  basepoint := SubgroupCover.basepoint X x₀ H
  proj_basepoint := SubgroupCover.proj_basepoint

@[simp]
theorem subgroup_ofSubgroup [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    (ofSubgroup x₀ H).subgroup = H :=
  SubgroupCover.range_mapOfEq_proj

end PointedCovering

/-- **Pointed Galois Correspondence for Covering Spaces** (Hatcher, Thm. 1.38):
for a locally path-connected, semilocally simply connected space `X` with basepoint `x₀`,
isomorphism classes of pointed connected covering spaces over `(X, x₀)` are in canonical bijection
with subgroups of `π₁(X, x₀)`. -/
noncomputable def pointedClassificationEquiv (X : Type u) [TopologicalSpace X] (x₀ : X)
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    Quotient (PointedCovering.setoid X x₀) ≃ Subgroup (FundamentalGroup X x₀) where
  toFun := Quotient.lift PointedCovering.subgroup fun _ _ h =>
    (PointedCovering.isIso_iff_subgroup_eq _ _).mp h
  invFun H := Quotient.mk (PointedCovering.setoid X x₀) (PointedCovering.ofSubgroup x₀ H)
  left_inv q := by
    refine Quotient.inductionOn q fun C => ?_
    change Quotient.mk (PointedCovering.setoid X x₀) (PointedCovering.ofSubgroup x₀ C.subgroup) =
      Quotient.mk (PointedCovering.setoid X x₀) C
    rw [Quotient.eq (r := PointedCovering.setoid X x₀)]
    exact (PointedCovering.isIso_iff_subgroup_eq _ _).mpr (PointedCovering.subgroup_ofSubgroup x₀ _)
  right_inv H := PointedCovering.subgroup_ofSubgroup x₀ H

@[simp]
theorem pointedClassificationEquiv_mk (X : Type u) [TopologicalSpace X] (x₀ : X)
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (C : PointedCovering X x₀) :
    pointedClassificationEquiv X x₀ (Quotient.mk (PointedCovering.setoid X x₀) C) = C.subgroup :=
  rfl

@[simp]
theorem pointedClassificationEquiv_symm_apply (X : Type u) [TopologicalSpace X] (x₀ : X)
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (H : Subgroup (FundamentalGroup X x₀)) :
    (pointedClassificationEquiv X x₀).symm H =
      Quotient.mk (PointedCovering.setoid X x₀) (PointedCovering.ofSubgroup x₀ H) :=
  rfl

end PointedCoverings

section ConnectedCoverings

universe u

/-- An unpointed path-connected, locally path-connected covering space over `X` in the same
universe as `X`. -/
structure ConnectedCovering (X : Type u) [TopologicalSpace X] : Type (u + 1) where
  /-- The total space of the covering. -/
  E : Type u
  /-- Topology on the total space. -/
  instTopologicalSpace : TopologicalSpace E
  /-- The total space is path-connected. -/
  instPathConnectedSpace : PathConnectedSpace E
  /-- The total space is locally path-connected. -/
  instLocallyPathConnectedSpace : LocallyPathConnectedSpace E
  /-- The covering projection. -/
  proj : E → X
  /-- Proof that `proj` is a covering map. -/
  isCoveringMap : IsCoveringMap proj

attribute [instance] ConnectedCovering.instTopologicalSpace
  ConnectedCovering.instPathConnectedSpace
  ConnectedCovering.instLocallyPathConnectedSpace

namespace ConnectedCovering

variable {X : Type u} [TopologicalSpace X]

/-- The covering projection of `C` bundled as a `ContinuousMap`. -/
def projMap (C : ConnectedCovering X) : C(C.E, X) :=
  ⟨C.proj, C.isCoveringMap.continuous⟩

/-- Forget the basepoint of a `PointedCovering` to obtain a `ConnectedCovering`. -/
def ofPointed {x₀ : X} (C : PointedCovering X x₀) : ConnectedCovering X where
  E := C.E
  instTopologicalSpace := C.instTopologicalSpace
  instPathConnectedSpace := C.instPathConnectedSpace
  instLocallyPathConnectedSpace := C.instLocallyPathConnectedSpace
  proj := C.proj
  isCoveringMap := C.isCoveringMap

/-- Two unpointed connected coverings over `X` are isomorphic if there is a homeomorphism of total
spaces commuting with the projections. -/
def IsIso (C₁ C₂ : ConnectedCovering X) : Prop :=
  ∃ e : C₁.E ≃ₜ C₂.E, ∀ y, C₂.proj (e y) = C₁.proj y

theorem IsIso.refl (C : ConnectedCovering X) : C.IsIso C :=
  ⟨Homeomorph.refl C.E, fun _ => rfl⟩

theorem IsIso.symm {C₁ C₂ : ConnectedCovering X} (h : C₁.IsIso C₂) : C₂.IsIso C₁ := by
  rcases h with ⟨e, hproj⟩
  exact ⟨e.symm, fun y => by simpa using (hproj (e.symm y)).symm⟩

theorem IsIso.trans {C₁ C₂ C₃ : ConnectedCovering X}
    (h₁₂ : C₁.IsIso C₂) (h₂₃ : C₂.IsIso C₃) : C₁.IsIso C₃ := by
  rcases h₁₂ with ⟨e₁₂, hp₁₂⟩
  rcases h₂₃ with ⟨e₂₃, hp₂₃⟩
  exact ⟨e₁₂.trans e₂₃, fun y => by simp [hp₂₃, hp₁₂]⟩

/-- The isomorphism setoid on `ConnectedCovering X`. -/
def setoid (X : Type u) [TopologicalSpace X] : Setoid (ConnectedCovering X) where
  r := IsIso
  iseqv := ⟨IsIso.refl, IsIso.symm, IsIso.trans⟩

/-- Over a path-connected base `X`, every connected covering projection is surjective. -/
theorem surjective_proj [PathConnectedSpace X] (C : ConnectedCovering X) :
    Function.Surjective C.proj := by
  obtain ⟨e₀⟩ := (inferInstance : Nonempty C.E)
  intro x
  rcases C.isCoveringMap.comp_subtypeVal_pathComponent_surjective e₀ x with ⟨⟨e, _⟩, he⟩
  exact ⟨e, he⟩

/-- Choose a basepoint in the fiber over `x₀` to view `C` as a `PointedCovering X x₀`. -/
noncomputable def toPointed [PathConnectedSpace X] (x₀ : X) (C : ConnectedCovering X) :
    PointedCovering X x₀ where
  E := C.E
  instTopologicalSpace := C.instTopologicalSpace
  instPathConnectedSpace := C.instPathConnectedSpace
  instLocallyPathConnectedSpace := C.instLocallyPathConnectedSpace
  proj := C.proj
  isCoveringMap := C.isCoveringMap
  basepoint := (C.surjective_proj x₀).choose
  proj_basepoint := (C.surjective_proj x₀).choose_spec

/-- The characteristic subgroup of `C` at a chosen fiber point over `x₀` (well-defined up to
conjugacy in `π₁(X, x₀)`). -/
noncomputable def subgroupAt [PathConnectedSpace X] (x₀ : X) (C : ConnectedCovering X) :
    Subgroup (FundamentalGroup X x₀) :=
  (C.toPointed x₀).subgroup

/-- Any two choices of basepoint in the fiber `C.proj ⁻¹' {x₀}` yield conjugate characteristic
subgroups. -/
theorem subgroup_conj_of_fiber {x₀ : X} (C : ConnectedCovering X)
    {e₁ e₂ : C.E} (h₁ : C.proj e₁ = x₀) (h₂ : C.proj e₂ = x₀) :
    ∃ g : FundamentalGroup X x₀,
      ConjAct.toConjAct g • (FundamentalGroup.mapOfEq C.projMap h₁).range =
        (FundamentalGroup.mapOfEq C.projMap h₂).range := by
  obtain ⟨Γ⟩ := PathConnectedSpace.joined e₁ e₂
  exact ⟨_, (range_mapOfEq_eq_conj_of_path C.isCoveringMap h₁ h₂ Γ).symm⟩

/-- **Unpointed covering isomorphism criterion** (Hatcher, Prop. 1.37):
for path-connected `X`, two connected coverings over `X` are isomorphic if and only if their
characteristic subgroups at `x₀` are conjugate in `π₁(X, x₀)`. -/
theorem isIso_iff_conjugate [PathConnectedSpace X] (x₀ : X) (C₁ C₂ : ConnectedCovering X) :
    C₁.IsIso C₂ ↔ ∃ g : FundamentalGroup X x₀,
      ConjAct.toConjAct g • C₁.subgroupAt x₀ = C₂.subgroupAt x₀ := by
  constructor
  · rintro ⟨e, hproj⟩
    let P₁ := C₁.toPointed x₀
    let P₂ := C₂.toPointed x₀
    have h_ee₁ : C₂.proj (e P₁.basepoint) = x₀ := (hproj P₁.basepoint).trans P₁.proj_basepoint
    have hcompC : C₂.projMap.comp ⟨e, e.continuous⟩ = C₁.projMap := by
      ext y; exact hproj y
    have heq : C₁.subgroupAt x₀ = (FundamentalGroup.mapOfEq C₂.projMap h_ee₁).range :=
      range_mapOfEq_eq_of_homeomorph e hcompC rfl P₁.proj_basepoint h_ee₁
    obtain ⟨g, hg⟩ := C₂.subgroup_conj_of_fiber h_ee₁ P₂.proj_basepoint
    exact ⟨g, heq.symm ▸ hg⟩
  · rintro ⟨g, hg⟩
    let P₁ := C₁.toPointed x₀
    let P₂ := C₂.toPointed x₀
    let e₁' : C₁.proj ⁻¹' {x₀} := C₁.isCoveringMap.monodromy g.asHom ⟨P₁.basepoint, P₁.proj_basepoint⟩
    let P₁' : PointedCovering X x₀ :=
      { E := C₁.E
        instTopologicalSpace := C₁.instTopologicalSpace
        instPathConnectedSpace := C₁.instPathConnectedSpace
        instLocallyPathConnectedSpace := C₁.instLocallyPathConnectedSpace
        proj := C₁.proj
        isCoveringMap := C₁.isCoveringMap
        basepoint := e₁'.1
        proj_basepoint := e₁'.2 }
    have hsub : P₁'.subgroup = P₂.subgroup := by
      calc P₁'.subgroup
          = ConjAct.toConjAct g • P₁.subgroup :=
              range_mapOfEq_monodromy C₁.isCoveringMap P₁.proj_basepoint g
        _ = P₂.subgroup := hg
    obtain ⟨e, hproj, -⟩ := (PointedCovering.isIso_iff_subgroup_eq P₁' P₂).mpr hsub
    exact ⟨e, hproj⟩

/-- Equivalence of unpointed covering isomorphism with the conjugacy orbit relation on subgroups
of `π₁(X, x₀)`. -/
theorem isIso_iff_orbitRel [PathConnectedSpace X] (x₀ : X) (C₁ C₂ : ConnectedCovering X) :
    C₁.IsIso C₂ ↔
      MulAction.orbitRel (ConjAct (FundamentalGroup X x₀)) (Subgroup (FundamentalGroup X x₀))
        (C₁.subgroupAt x₀) (C₂.subgroupAt x₀) := by
  rw [isIso_iff_conjugate x₀ C₁ C₂, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(ConjAct.toConjAct g)⁻¹, by rw [inv_smul_eq_iff]; exact hg.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨ConjAct.ofConjAct g⁻¹, by
      have : ConjAct.toConjAct (ConjAct.ofConjAct g⁻¹) = g⁻¹ := ConjAct.toConjAct_ofConjAct _
      rw [this, inv_smul_eq_iff]
      exact hg.symm⟩

/-- The canonical unpointed connected covering associated to a subgroup `H ≤ π₁(X, x₀)`. -/
def ofSubgroup [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : ConnectedCovering X :=
  ofPointed (PointedCovering.ofSubgroup x₀ H)

theorem subgroupAt_ofSubgroup_orbitRel [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    MulAction.orbitRel (ConjAct (FundamentalGroup X x₀)) (Subgroup (FundamentalGroup X x₀))
      ((ofSubgroup x₀ H).subgroupAt x₀) H := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  have hbp : (ofSubgroup x₀ H).proj (SubgroupCover.basepoint X x₀ H) = x₀ := rfl
  have h1 := (ofSubgroup x₀ H).subgroup_conj_of_fiber hbp
    ((ofSubgroup x₀ H).toPointed x₀).proj_basepoint
  rcases h1 with ⟨g, hg⟩
  refine ⟨ConjAct.toConjAct g, ?_⟩
  have hbase : (FundamentalGroup.mapOfEq (ofSubgroup x₀ H).projMap hbp).range = H :=
    SubgroupCover.range_mapOfEq_proj
  calc ConjAct.toConjAct g • H
      = ConjAct.toConjAct g • (FundamentalGroup.mapOfEq (ofSubgroup x₀ H).projMap hbp).range :=
          congrArg (ConjAct.toConjAct g • ·) hbase.symm
    _ = (ofSubgroup x₀ H).subgroupAt x₀ := hg

end ConnectedCovering

/-- Conjugacy classes of subgroups of `π₁(X, x₀)`. -/
abbrev SubgroupConjugacyClass (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  Quotient (MulAction.orbitRel (ConjAct (FundamentalGroup X x₀))
    (Subgroup (FundamentalGroup X x₀)))

/-- **Unpointed Galois Correspondence for Covering Spaces** (Hatcher, Thm. 1.38):
for a path-connected, locally path-connected, semilocally simply connected space `X` with
basepoint `x₀`, isomorphism classes of connected covering spaces over `X` are in canonical
bijection with conjugacy classes of subgroups of `π₁(X, x₀)`. -/
noncomputable def unpointedClassificationEquiv (X : Type u) [TopologicalSpace X] (x₀ : X)
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    Quotient (ConnectedCovering.setoid X) ≃ SubgroupConjugacyClass X x₀ where
  toFun := Quotient.lift
    (fun C => Quotient.mk _ (C.subgroupAt x₀))
    (fun C₁ C₂ h => Quotient.sound ((ConnectedCovering.isIso_iff_orbitRel x₀ C₁ C₂).mp h))
  invFun := Quotient.lift
    (fun H => Quotient.mk (ConnectedCovering.setoid X) (ConnectedCovering.ofSubgroup x₀ H))
    (fun H₁ H₂ h => by
      apply Quotient.sound
      change ConnectedCovering.IsIso (ConnectedCovering.ofSubgroup x₀ H₁)
        (ConnectedCovering.ofSubgroup x₀ H₂)
      rw [ConnectedCovering.isIso_iff_orbitRel x₀]
      let sRel := MulAction.orbitRel (ConjAct (FundamentalGroup X x₀))
        (Subgroup (FundamentalGroup X x₀))
      have h₁ := ConnectedCovering.subgroupAt_ofSubgroup_orbitRel x₀ H₁
      have h₂ := ConnectedCovering.subgroupAt_ofSubgroup_orbitRel x₀ H₂
      exact sRel.trans h₁ (sRel.trans h (sRel.symm h₂)))
  left_inv q := by
    refine Quotient.inductionOn q fun C => ?_
    change Quotient.mk (ConnectedCovering.setoid X)
      (ConnectedCovering.ofSubgroup x₀ (C.subgroupAt x₀)) =
      Quotient.mk (ConnectedCovering.setoid X) C
    apply Quotient.sound
    change ConnectedCovering.IsIso
      (ConnectedCovering.ofSubgroup x₀ (C.subgroupAt x₀)) C
    rw [ConnectedCovering.isIso_iff_orbitRel x₀]
    exact ConnectedCovering.subgroupAt_ofSubgroup_orbitRel x₀ (C.subgroupAt x₀)
  right_inv q := by
    refine Quotient.inductionOn
      (s := MulAction.orbitRel (ConjAct (FundamentalGroup X x₀))
        (Subgroup (FundamentalGroup X x₀))) q fun H => ?_
    change Quotient.mk _ ((ConnectedCovering.ofSubgroup x₀ H).subgroupAt x₀) = Quotient.mk _ H
    exact Quotient.sound (ConnectedCovering.subgroupAt_ofSubgroup_orbitRel x₀ H)

/-- **Uniqueness of the universal covering space**:
any two simply connected, locally path-connected covering spaces over a path-connected base `X`
are isomorphic as covering spaces over `X`. -/
theorem universalCover_unique {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    {E₁ E₂ : Type u} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [SimplyConnectedSpace E₁] [LocallyPathConnectedSpace E₁]
    [SimplyConnectedSpace E₂] [LocallyPathConnectedSpace E₂]
    {p₁ : E₁ → X} {p₂ : E₂ → X}
    (cov₁ : IsCoveringMap p₁) (cov₂ : IsCoveringMap p₂) :
    ∃ e : E₁ ≃ₜ E₂, ∀ y, p₂ (e y) = p₁ y := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let C₁ : ConnectedCovering X := ⟨E₁, inferInstance, inferInstance, inferInstance, p₁, cov₁⟩
  let C₂ : ConnectedCovering X := ⟨E₂, inferInstance, inferInstance, inferInstance, p₂, cov₂⟩
  have hsub₁ : C₁.subgroupAt x₀ = ⊥ := by
    ext γ
    simp only [Subgroup.mem_bot]
    constructor
    · rintro ⟨η, rfl⟩
      have hη : η = 1 := by
        ext
        refine Quotient.inductionOn η.asHom fun δ => ?_
        exact Path.Homotopic.Quotient.eq.mpr
          ((simply_connected_iff_loops_nullhomotopic.mp ‹SimplyConnectedSpace E₁›).2 _ δ)
      rw [hη, map_one]
    · rintro rfl
      exact (C₁.subgroupAt x₀).one_mem
  have hsub₂ : C₂.subgroupAt x₀ = ⊥ := by
    ext γ
    simp only [Subgroup.mem_bot]
    constructor
    · rintro ⟨η, rfl⟩
      have hη : η = 1 := by
        ext
        refine Quotient.inductionOn η.asHom fun δ => ?_
        exact Path.Homotopic.Quotient.eq.mpr
          ((simply_connected_iff_loops_nullhomotopic.mp ‹SimplyConnectedSpace E₂›).2 _ δ)
      rw [hη, map_one]
    · rintro rfl
      exact (C₂.subgroupAt x₀).one_mem
  exact (ConnectedCovering.isIso_iff_conjugate x₀ C₁ C₂).mpr ⟨1, by simp [hsub₁, hsub₂]⟩

end ConnectedCoverings

end TruthMines.Core.AlgebraicTopology.CoveringClassification
